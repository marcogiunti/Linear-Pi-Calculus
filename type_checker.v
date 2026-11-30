(** * An algorithmic type checker for the linear pi-calculus, and its soundness

    Following Giunti, "Algorithmic type checking for a pi-calculus with
    name matching and session types" (JLAP 82(8), 2013), the checker avoids
    the non-deterministic splitting of rule TPar of [typeCheck]
    (type_system_rules.v): it receives the whole type environment, and
    returns the portion that the process does not use, which is passed to
    the next thread of a parallel composition.

    [tc g p = Some g'] means that [p] can be typed by consuming from [g] the
    capabilities that are not left in [g'].  Entries are updated in place,
    so that [g'] has the same domain as [g], in the same order.
    A process is accepted when the leftover can type the inert process,
    that is, when it holds no linear capability (cf. rule TNil and [cons]).

    Main result: [algTypeCheck_sound], every accepted process is typed by
    [typeCheck]. *)

From Stdlib Require Import
  Bool List PeanoNat Lia Program.Equality.
Require Import
  pairEq pi_syntax type_system type_system_rules
  Domain RemoveEntry no_dup_split_no_dup tc_prelim interpreter.
Require Import CpdtTactics LibTactics.

Require Extraction.
From Stdlib Require Import ExtrOcamlNatInt.

Import ListNotations.

(** ** The checker *)

(** Entry of a name in a type environment. *)
Fixpoint lookup (n : name * name) (g : typeEnv) : option (flag * piType) :=
  match g with
  | [] => None
  | (m, f, t) :: g' => if pair_eq m n then Some (f, t) else lookup n g'
  end.

(** In-place update of the entry of a name. *)
Definition upd (n : name * name) (f : flag) (t : piType) (g : typeEnv) : typeEnv :=
  map (fun e => match e with
                | (m, f0, t0) => if pair_eq m n then (m, f, t) else (m, f0, t0)
                end) g.

(** A type without linear capabilities: it can be discarded (cf. [cons]). *)
Definition exhausted (t : piType) : bool :=
  match t with
  | Top | Chan un _ _ | Chan lin empty _ => true
  | _ => false
  end.

Definition consB (g : typeEnv) : bool :=
  forallb (fun e => match e with (_, _, t) => exhausted t end) g.

Definition can_out (p : pol) : bool :=
  match p with io | out => true | _ => false end.

Definition can_inp (p : pol) : bool :=
  match p with io | inp => true | _ => false end.

(** Side conditions of the input rules on the bound name. *)
Definition fresh (x : name * name) (g : typeEnv) : bool :=
  negb (inB x (domain g)) && (snd x <? max (domain g)).

(** Close the scope of the bound name [x], on top of the environment:
    its residual type must be exhausted. *)
Definition close (x : name * name) (g : typeEnv) : option typeEnv :=
  match g with
  | (y, vis, t) :: g' => if pair_eq y x && exhausted t then Some g' else None
  | _ => None
  end.

(** Under replication, the body consumes no capability: each entry is left
    as it is, except hidden names, which the body may open (cf. the premise
    [cons (vis_proj g ++ ill_proj g)] of rule TInU, and rule [A-Repl] of
    Giunti 2013). *)
Fixpoint unchanged (g g' : typeEnv) : bool :=
  match g, g' with
  | [], [] => true
  | (n, f, t) :: g, (n', f', t') :: g' =>
      pair_eq n n'
      && ((flag_eq f f' && type_eq t t') || (flag_eq f hid && flag_eq f' ill))
      && unchanged g g'
  | _, _ => false
  end.

Fixpoint tc (g : typeEnv) (p : dproc) : option typeEnv :=
  match p with
  | dZero => Some g
  | dPar p1 p2 =>
      match tc g p1 with
      | Some g1 => tc g1 p2
      | None => None
      end
  | dNu a1 a2 q =>
      let a := (a1, a2) in
      match lookup a g with
      | Some (hid, t) =>
          match tc (upd a vis t g) q with
          | Some g' =>
              match lookup a g' with
              | Some (vis, t') => Some (upd a ill t' g')
              | _ => None
              end
          | None => None
          end
      | _ => None
      end
  | dOut u1 u2 v1 v2 q =>
      let u := (u1, u2) in
      let v := (v1, v2) in
      if pair_eq u v then None else
      match lookup u g, lookup v g with
      | Some (vis, Chan lin pu tu), Some (vis, tv) =>
          match tremove (Chan lin pu tu) (Chan lin out tu), tremove tv tu with
          | Some t1, Some t2 => tc (upd v vis t2 (upd u vis t1 g)) q
          | _, _ => None
          end
      | Some (vis, Chan un pu tu), Some (vis, tv) =>
          if can_out pu then
            match tremove tv tu with
            | Some t2 => tc (upd v vis t2 g) q
            | None => None
            end
          else None
      | _, _ => None
      end
  | dInp u1 u2 x1 x2 q =>
      let u := (u1, u2) in
      let x := (x1, x2) in
      if negb (fresh x g) then None else
      match lookup u g with
      | Some (vis, Chan lin pu tu) =>
          match tremove (Chan lin pu tu) (Chan lin inp tu) with
          | Some t1 =>
              match tc ((x, vis, tu) :: upd u vis t1 g) q with
              | Some g' => close x g'
              | None => None
              end
          | None => None
          end
      | Some (vis, Chan un pu tu) =>
          if can_inp pu then
            match tc ((x, vis, tu) :: g) q with
            | Some g' => close x g'
            | None => None
            end
          else None
      | _ => None
      end
  | dBang u1 u2 x1 x2 q =>
      let u := (u1, u2) in
      let x := (x1, x2) in
      if negb (fresh x g) then None else
      match lookup u g with
      | Some (vis, Chan un pu tu) =>
          if can_inp pu then
            match tc ((x, vis, tu) :: g) q with
            | Some g' =>
                match close x g' with
                | Some g'' => if unchanged g g'' then Some g'' else None
                | None => None
                end
            | None => None
            end
          else None
      | _ => None
      end
  end.

(** Top-level check: the environment is a map, and the leftover can be
    discarded. *)
Definition algTypeCheck (g : typeEnv) (p : dproc) : bool :=
  nodupB g &&
  match tc g p with
  | Some g' => consB g'
  | None => false
  end.

(** ** Environments *)

Lemma pair_eq_refl n : pair_eq n n = true.
Proof. apply pairEq_eq; auto. Qed.

Lemma pair_eq_neq n m : n <> m -> pair_eq n m = false.
Proof.
  intro NE; destruct (pair_eq n m) eqn:E; auto.
  apply pairEq_eq in E; contradiction.
Qed.

Lemma pair_eq_true n m : pair_eq n m = true -> n = m.
Proof. intro E; apply pairEq_eq; auto. Qed.

Lemma lookup_In n f t g : lookup n g = Some (f, t) -> In (n, f, t) g.
Proof.
  induction g as [| [[m f0] t0] g IH]; simpl; intro L; try discriminate.
  destruct (pair_eq m n) eqn:E; auto.
  apply pair_eq_true in E; subst. inversion L; subst; auto.
Qed.

Lemma lookup_domain n f t g : lookup n g = Some (f, t) -> In n (domain g).
Proof.
  induction g as [| [[m f0] t0] g IH]; simpl; intro L; try discriminate.
  destruct (pair_eq m n) eqn:E; auto.
  apply pair_eq_true in E; auto.
Qed.

Lemma lookup_none n g : ~ In n (domain g) -> lookup n g = None.
Proof.
  induction g as [| [[m f0] t0] g IH]; simpl; intro NI; auto.
  rewrite pair_eq_neq; [ | intro; subst; tauto ]. auto.
Qed.

Lemma In_lookup n f t g :
  NoDup (domain g) -> In (n, f, t) g -> lookup n g = Some (f, t).
Proof.
  induction g as [| [[m f0] t0] g IH]; simpl; intros ND I; try contradiction.
  inversion ND; subst.
  destruct I as [E | I].
  - inversion E; subst. rewrite pair_eq_refl; auto.
  - rewrite pair_eq_neq; auto.
    intro; subst. apply H1. eapply in_g_in_domain; eauto.
Qed.

Lemma lookup_exists n g :
  In n (domain g) -> exists f t, lookup n g = Some (f, t).
Proof.
  induction g as [| [[m f0] t0] g IH]; simpl; intro I; try contradiction.
  destruct (pair_eq m n) eqn:E; eauto.
  destruct I as [I | I]; auto.
  subst; rewrite pair_eq_refl in E; discriminate.
Qed.

Lemma isMap_nodup g : NoDup (domain g) -> isMap g.
Proof.
  unfold isMap; intros ND x f1 t1 f2 t2 [I1 I2].
  apply In_lookup in I1; apply In_lookup in I2; auto.
  rewrite I1 in I2; inversion I2; auto.
Qed.

Lemma domain_upd n f t g : domain (upd n f t g) = domain g.
Proof.
  induction g as [| [[m f0] t0] g IH]; simpl; auto.
  destruct (pair_eq m n); simpl; rewrite IH; auto.
Qed.

Lemma lookup_upd_same n f t g :
  In n (domain g) -> lookup n (upd n f t g) = Some (f, t).
Proof.
  induction g as [| [[m f0] t0] g IH]; simpl; intro I; try contradiction.
  destruct (pair_eq m n) eqn:E; simpl.
  - apply pair_eq_true in E; subst; rewrite pair_eq_refl; auto.
  - rewrite E. destruct I as [I | I]; auto.
    subst; rewrite pair_eq_refl in E; discriminate.
Qed.

Lemma lookup_upd_other n m f t g :
  n <> m -> lookup m (upd n f t g) = lookup m g.
Proof.
  intro NE.
  induction g as [| [[k f0] t0] g IH]; simpl; auto.
  destruct (pair_eq k n) eqn:E; simpl.
  - apply pair_eq_true in E; subst. rewrite pair_eq_neq; auto.
  - rewrite IH; auto.
Qed.

Lemma upd_upd n f t f' t' g : upd n f t (upd n f' t' g) = upd n f t g.
Proof.
  induction g as [| [[m f0] t0] g IH]; simpl; auto.
  destruct (pair_eq m n) eqn:E; simpl; rewrite E, IH; auto.
Qed.

Lemma upd_comm n m f t f' t' g :
  n <> m -> upd n f t (upd m f' t' g) = upd m f' t' (upd n f t g).
Proof.
  intro NE.
  induction g as [| [[k f0] t0] g IH]; simpl; auto.
  destruct (pair_eq k m) eqn:E1; destruct (pair_eq k n) eqn:E2; simpl;
    try rewrite E1; try rewrite E2; rewrite IH; auto.
  apply pair_eq_true in E1; apply pair_eq_true in E2; subst; tauto.
Qed.

Lemma upd_not_in n f t g : ~ In n (domain g) -> upd n f t g = g.
Proof.
  induction g as [| [[m f0] t0] g IH]; simpl; intro NI; auto.
  rewrite pair_eq_neq; [ | intro; subst; tauto ]. rewrite IH; auto.
Qed.

Lemma upd_id n f t g :
  NoDup (domain g) -> lookup n g = Some (f, t) -> upd n f t g = g.
Proof.
  induction g as [| [[m f0] t0] g IH]; simpl; intros ND L; try discriminate.
  inversion ND; subst.
  destruct (pair_eq m n) eqn:E.
  - inversion L; subst. apply pair_eq_true in E; subst.
    rewrite upd_not_in; auto.
  - rewrite IH; auto.
Qed.

Lemma removeEntry_upd n f t g :
  NoDup (domain g) -> removeEntry n (upd n f t g) = removeEntry n g.
Proof.
  induction g as [| [[m f0] t0] g IH]; simpl; intros ND; auto.
  inversion ND; subst.
  destruct (pair_eq m n) eqn:E; simpl; rewrite E.
  - apply pair_eq_true in E; subst. apply upd_not_in; auto.
  - rewrite IH; auto.
Qed.

Lemma in_removeEntry_neq n x g :
  NoDup (domain g) -> In x (removeEntry n g) -> In x g /\ fst (fst x) <> n.
Proof.
  induction g as [| [[m f0] t0] g IH]; simpl; intros ND I; try contradiction.
  inversion ND; subst.
  destruct (pair_eq m n) eqn:E.
  - apply pair_eq_true in E; subst. split; auto.
    intro EQ. apply H1. destruct x as [[y fy] ty]; simpl in *; subst.
    eapply in_g_in_domain; eauto.
  - destruct I as [I | I].
    + subst; simpl. split; auto. intro; subst. rewrite pair_eq_refl in E; discriminate.
    + destruct (IH H2 I); auto.
Qed.

Lemma in_removeEntry_intro n x g :
  In x g -> fst (fst x) <> n -> In x (removeEntry n g).
Proof.
  induction g as [| [[m f0] t0] g IH]; simpl; intros I NE; try contradiction.
  destruct (pair_eq m n) eqn:E.
  - apply pair_eq_true in E; subst.
    destruct I as [I | I]; auto. subst; simpl in NE; tauto.
  - destruct I as [I | I]; simpl; auto.
Qed.

(** An entry can be moved on top of the environment. *)
Lemma in_equiv_top n f t g :
  NoDup (domain g) -> lookup n g = Some (f, t) ->
  forall x, In x g <-> In x ((n, f, t) :: removeEntry n g).
Proof.
  intros ND L x; split; intro I.
  - destruct x as [[y fy] ty].
    destruct (pair_eq y n) eqn:E.
    + apply pair_eq_true in E; subst.
      apply In_lookup in I; auto. rewrite L in I; inversion I; subst; simpl; auto.
    + right. apply in_removeEntry_intro; auto. simpl.
      intro; subst; rewrite pair_eq_refl in E; discriminate.
  - destruct I as [I | I].
    + subst; apply lookup_In; auto.
    + apply in_removeEntry_neq in I; tauto.
Qed.

Lemma nodup_top n f t g :
  NoDup (domain g) -> NoDup (domain ((n, f, t) :: removeEntry n g)).
Proof. apply no_dup_cons_removeEntry. Qed.

Lemma In_removeEntry_In n x g : In x (removeEntry n g) -> In x g.
Proof.
  induction g as [| [[m f0] t0] g IH]; simpl; auto.
  destruct (pair_eq m n); simpl; intuition.
Qed.

Lemma isMap_incl g h : (forall x, In x h -> In x g) -> isMap g -> isMap h.
Proof. unfold isMap; intros I M x f1 t1 f2 t2 [I1 I2]; eauto. Qed.

Lemma isMap_rem n (g : typeEnv) : isMap g -> isMap (removeEntry n g).
Proof. apply isMap_incl; intros x I; eapply In_removeEntry_In; eauto. Qed.

Lemma isMap_tl e (g : typeEnv) : isMap (e :: g) -> isMap g.
Proof. apply isMap_incl; simpl; auto. Qed.

(** ** Pointwise splitting

    [psplit g1 g2 g] splits [g] into [g1] and [g2] entry by entry, the three
    environments listing the same names in the same order. *)

Inductive tsplit : piType -> piType -> piType -> Prop :=
| ts_top : tsplit Top Top Top
| ts_lin : forall p q p' r,
    pol_plus p q p' -> tsplit (Chan lin p r) (Chan lin q r) (Chan lin p' r)
| ts_un : forall p r, tsplit (Chan un p r) (Chan un p r) (Chan un p r).

Inductive psplit : typeEnv -> typeEnv -> typeEnv -> Prop :=
| ps_nil : psplit [] [] []
| ps_cons : forall n f1 t1 f2 t2 f t g1 g2 g,
    flag_plus f1 f2 f -> tsplit t1 t2 t -> psplit g1 g2 g ->
    psplit ((n, f1, t1) :: g1) ((n, f2, t2) :: g2) ((n, f, t) :: g).

#[local] Hint Constructors tsplit psplit flag_plus pol_plus : core.

Lemma psplit_domain g1 g2 g :
  psplit g1 g2 g -> domain g1 = domain g /\ domain g2 = domain g.
Proof.
  induction 1; simpl; auto.
  destruct IHpsplit as [E1 E2]; rewrite E1, E2; auto.
Qed.

Lemma psplit_split g1 g2 g pf1 pf2 pf :
  psplit g1 g2 g -> tEnv_split g1 g2 g pf1 pf2 pf.
Proof.
  intro PS; revert pf1 pf2 pf.
  induction PS as [| n f1 t1 f2 t2 f t g1 g2 g FP TS PS IH]; intros pf1 pf2 pf.
  - apply SpNil; auto.
  - assert (R1 : removeEntry n ((n, f1, t1) :: g1) = g1)
      by (simpl; rewrite pair_eq_refl; auto).
    assert (R2 : removeEntry n ((n, f2, t2) :: g2) = g2)
      by (simpl; rewrite pair_eq_refl; auto).
    assert (R : removeEntry n ((n, f, t) :: g) = g)
      by (simpl; rewrite pair_eq_refl; auto).
    assert (IH' : forall h1 h2 q1 q2 q3, h1 = g1 -> h2 = g2 -> tEnv_split h1 h2 g q1 q2 q3)
      by (intros; subst; apply IH).
    assert (F : flagOf ((n, f, t) :: g) n f) by (econstructor; left; eauto).
    assert (T : typeOf ((n, f, t) :: g) n t) by (econstructor; left; eauto).
    inversion TS; subst.
    + eapply SpTop with (n := n) (f := f1) (f' := f) (g := f2) (g''' := g)
                        (pf' := isMap_rem n _ pf1) (pf'' := isMap_rem n _ pf2)
                        (pf''' := isMap_tl _ _ pf); simpl; eauto.
    + eapply SpLin with (n := n) (f := f1) (f' := f) (g := f2) (g''' := g)
                        (pf' := isMap_rem n _ pf1) (pf'' := isMap_rem n _ pf2)
                        (pf''' := isMap_tl _ _ pf); simpl; eauto.
    + eapply SpUn with (n := n) (f := f1) (f' := f) (g := f2) (g''' := g)
                       (pf' := isMap_rem n _ pf1) (pf'' := isMap_rem n _ pf2)
                       (pf''' := isMap_tl _ _ pf); simpl; eauto.
    Unshelve. all: eauto using isMap_tl, isMap_rem.
Qed.

Lemma psplit_lookup g1 g2 g m :
  psplit g1 g2 g ->
  (lookup m g1 = None /\ lookup m g2 = None /\ lookup m g = None) \/
  exists f1 t1 f2 t2 f t,
    lookup m g1 = Some (f1, t1) /\ lookup m g2 = Some (f2, t2) /\
    lookup m g = Some (f, t) /\ flag_plus f1 f2 f /\ tsplit t1 t2 t.
Proof.
  induction 1; simpl; auto.
  destruct (pair_eq n m); eauto 20.
Qed.

Lemma psplit_lookup_r g1 g2 g m f t :
  psplit g1 g2 g -> lookup m g = Some (f, t) ->
  exists f1 t1 f2 t2,
    lookup m g1 = Some (f1, t1) /\ lookup m g2 = Some (f2, t2) /\
    flag_plus f1 f2 f /\ tsplit t1 t2 t.
Proof.
  intros PS L; destruct (psplit_lookup _ _ _ m PS)
    as [[_ [_ N]] | [f1 [t1 [f2 [t2 [f' [t' [L1 [L2 [L3 [FP TS]]]]]]]]]]].
  - congruence.
  - rewrite L in L3; inversion L3; subst; eauto 10.
Qed.

Lemma psplit_upd g1 g2 g n f1 t1 f2 t2 f t :
  psplit g1 g2 g -> flag_plus f1 f2 f -> tsplit t1 t2 t ->
  psplit (upd n f1 t1 g1) (upd n f2 t2 g2) (upd n f t g).
Proof.
  induction 1; intros FP TS; simpl; auto.
  destruct (pair_eq n0 n); auto.
Qed.

Lemma flag_assoc fa f1 f fb fr :
  flag_plus fa f1 f -> flag_plus fb fr f1 ->
  exists fab, flag_plus fa fb fab /\ flag_plus fab fr f.
Proof.
  intros H1 H2; inversion H1; subst; inversion H2; subst; eexists; split; constructor.
Qed.

Ltac pick_pol :=
  first [ exists empty; split; constructor
        | exists inp; split; constructor
        | exists out; split; constructor
        | exists io; split; constructor ].

Lemma pol_assoc a p1 p b c :
  pol_plus a p1 p -> pol_plus b c p1 ->
  exists ab, pol_plus a b ab /\ pol_plus ab c p.
Proof.
  intros H1 H2; destruct a, p1, p, b, c;
    try (inversion H1; fail); try (inversion H2; fail); pick_pol.
Qed.

Lemma tsplit_assoc ta t1 t tb tr :
  tsplit ta t1 t -> tsplit tb tr t1 ->
  exists tab, tsplit ta tb tab /\ tsplit tab tr t.
Proof.
  intros H1 H2; inversion H1; subst; inversion H2; subst; eauto.
  destruct (pol_assoc _ _ _ _ _ H H5) as [ab [P1 P2]]; eauto.
Qed.

Lemma psplit_assoc a g1 g b r :
  psplit a g1 g -> psplit b r g1 ->
  exists ab, psplit a b ab /\ psplit ab r g.
Proof.
  intro PS; revert b r.
  induction PS as [| n f1 t1 f2 t2 f t a g1 g FP TS PS IH]; intros b r PS2.
  - inversion PS2; subst; exists (@nil (name * name * flag * piType)); auto.
  - inversion PS2 as [| ? ? ? ? ? ? ? ? ? ? FB TB PSB]; subst.
    destruct (IH _ _ PSB) as [ab [A1 A2]].
    destruct (flag_assoc _ _ _ _ _ FP FB) as [fab [F1 F2]].
    destruct (tsplit_assoc _ _ _ _ _ TS TB) as [tab [T1 T2]].
    exists ((n, fab, tab) :: ab); split; constructor; auto.
Qed.

Definition unitF (f : flag) : flag :=
  match f with vis => vis | _ => ill end.

Definition unitT (t : piType) : piType :=
  match t with Chan lin _ r => Chan lin empty r | _ => t end.

Definition unitEnv (g : typeEnv) : typeEnv :=
  map (fun e => match e with (n, f, t) => (n, unitF f, unitT t) end) g.

Definition exhaustedEnv (g : typeEnv) : Prop :=
  forall n f t, In (n, f, t) g -> exhausted t = true.

Lemma psplit_unit_l g : psplit (unitEnv g) g g.
Proof.
  induction g as [| [[n f] t] g IH]; simpl; auto.
  constructor; auto.
  - destruct f; constructor.
  - destruct t as [[] p r |]; simpl; auto.
Qed.

Lemma psplit_unit_r g : psplit g (unitEnv g) g.
Proof.
  induction g as [| [[n f] t] g IH]; simpl; auto.
  constructor; auto.
  - destruct f; constructor.
  - destruct t as [[] p r |]; simpl; auto.
Qed.

Lemma exhausted_unitEnv g : exhaustedEnv (unitEnv g).
Proof.
  unfold exhaustedEnv; induction g as [| [[m f] t] g IH]; simpl; intros n f' t' I;
    try contradiction.
  destruct I as [E | I]; eauto.
  inversion E; subst. destruct t as [[] p r |]; auto.
Qed.

Lemma psplit_unit_cancel gu h g : psplit gu (unitEnv h) g -> gu = g.
Proof.
  revert gu g; induction h as [| [[m f] t] h IH]; simpl; intros gu g PS;
    inversion PS; subst; auto.
  match goal with
  | H : psplit _ (unitEnv h) _ |- _ => rewrite (IH _ _ H)
  end.
  match goal with
  | H : flag_plus _ (unitF f) _ |- _ => assert (f1 = f0) by (destruct f; inversion H; auto)
  end.
  match goal with
  | H : tsplit _ (unitT t) _ |- _ =>
      assert (t1 = t0)
        by (destruct t as [[] p r |]; simpl in H; inversion H; subst; auto;
            match goal with Hp : pol_plus _ empty _ |- _ => inversion Hp; auto end)
  end.
  subst; auto.
Qed.

Lemma tsplit_cancel a a' b c : tsplit a b c -> tsplit a' b c -> a = a'.
Proof.
  intros H1 H2; inversion H1; subst; inversion H2; subst; auto.
  inversion H; inversion H4; subst; auto; discriminate.
Qed.

Lemma tsplit_exhausted_r a b c : exhausted b = true -> tsplit a b c -> a = c.
Proof.
  intros E H; inversion H; subst; auto.
  destruct q; simpl in E; try discriminate.
  inversion H0; auto.
Qed.

Lemma tsplit_exhausted_self t : exhausted t = true -> tsplit t t t.
Proof.
  destruct t as [[] [] r |]; simpl; intro E; try discriminate; auto.
Qed.

Lemma exhausted_tsplit_l a b c : exhausted c = true -> tsplit a b c -> exhausted a = true.
Proof.
  intros E H; inversion H; subst; simpl in *; auto.
  destruct p'; try discriminate. inversion H0; subst; auto.
Qed.

(** ** Removing a capability from a split type *)

Lemma tremove_split T S T' A R :
  tremove T S = Some T' -> tsplit A R T' ->
  exists B, tsplit B R T /\ tremove B S = Some A.
Proof.
  intros H TS.
  destruct T as [m p r |]; destruct S as [m' p' r' |]; simpl in H; try discriminate;
    try (destruct m; discriminate).
  - destruct m, m'; try discriminate;
      destruct (type_eq r r') eqn:E; try discriminate;
      apply type_eq_eq in E; subst r'.
    + destruct p, p'; simpl in H; inversion H; subst; inversion TS; subst;
        match goal with Hp : pol_plus _ _ _ |- _ => inversion Hp; subst end;
        first [ exists (Chan lin empty r); split;
                [constructor; constructor | simpl; rewrite type_eq_true; reflexivity]
              | exists (Chan lin inp r); split;
                [constructor; constructor | simpl; rewrite type_eq_true; reflexivity]
              | exists (Chan lin out r); split;
                [constructor; constructor | simpl; rewrite type_eq_true; reflexivity]
              | exists (Chan lin io r); split;
                [constructor; constructor | simpl; rewrite type_eq_true; reflexivity] ].
    + destruct p, p'; simpl in H; inversion H; subst; inversion TS; subst;
        (eexists; split; [apply ts_un | simpl; rewrite type_eq_true; auto]).
  - inversion H; subst; inversion TS; subst; exists Top; auto.
Qed.

(** ** Properties of the checker *)

Ltac dm H :=
  repeat match type of H with
         | context [match ?e with _ => _ end] =>
             let E := fresh "E" in destruct e eqn:E; try discriminate
         end; subst.

Lemma close_inv x g g' :
  close x g = Some g' -> exists t, g = (x, vis, t) :: g' /\ exhausted t = true.
Proof.
  destruct g as [| [[y f] t] g]; simpl; intro H; try discriminate.
  destruct f; try discriminate.
  destruct (pair_eq y x) eqn:E; destruct (exhausted t) eqn:Ex; simpl in H; try discriminate.
  inversion H; subst. apply pair_eq_true in E; subst. eauto.
Qed.

Lemma In_inB n l : In n l -> inB n l = true.
Proof.
  induction l as [| a l IH]; simpl; intro I; try contradiction.
  destruct I as [E | I].
  - subst; rewrite pair_eq_refl; auto.
  - rewrite IH; auto; apply orb_true_r.
Qed.

Lemma fresh_inv x g :
  fresh x g = true -> ~ In x (domain g) /\ snd x < max (domain g).
Proof.
  unfold fresh; intro F; apply andb_true_iff in F as [F1 F2].
  split.
  - intro I; apply In_inB in I; rewrite I in F1; discriminate.
  - apply Nat.ltb_lt; auto.
Qed.

Lemma tc_domain p : forall g g', tc g p = Some g' -> domain g' = domain g.
Proof.
  induction p; intros g g' H; simpl in H; dm H;
    repeat match goal with
           | C : close _ _ = Some _ |- _ =>
               apply close_inv in C; destruct C as [? [? ?]]; subst
           end;
    try match goal with
        | T : tc _ _ = Some _ |- _ =>
            first [ apply IHp in T | apply IHp1 in T | apply IHp2 in T ]
        end;
    try match goal with
        | T : tc _ _ = Some _ |- _ =>
            first [ apply IHp in T | apply IHp1 in T | apply IHp2 in T ]
        end;
    simpl in *; repeat rewrite domain_upd in *;
    try congruence.
  all: inversion H; subst; rewrite ?domain_upd in *; auto.
Qed.

Lemma exhausted_upd a f t k :
  exhaustedEnv k -> exhausted t = true -> exhaustedEnv (upd a f t k).
Proof.
  unfold exhaustedEnv, upd; intros EX Et n f' t' I.
  apply in_map_iff in I as [[[m f0] t0] [E I]].
  destruct (pair_eq m a); inversion E; subst; eauto.
Qed.

Lemma exhausted_lookup k n f t :
  exhaustedEnv k -> lookup n k = Some (f, t) -> exhausted t = true.
Proof. intros EX L; apply lookup_In in L; eauto. Qed.

Lemma cons_exhausted g pf : exhaustedEnv g -> cons g pf.
Proof.
  revert pf; induction g as [| [[n f] t] g IH]; intros pf EX.
  - apply Co_nil; auto.
  - assert (R : removeEntry n ((n, f, t) :: g) = g) by (simpl; rewrite pair_eq_refl; auto).
    assert (EXg : exhaustedEnv g) by (intros m f' t' I; eapply EX; right; eauto).
    assert (Et : exhausted t = true) by (eapply EX; left; eauto).
    assert (C : forall pf', cons (removeEntry n ((n, f, t) :: g)) pf')
      by (rewrite R; intro; apply IH; auto).
    assert (T : typeOf ((n, f, t) :: g) n t) by (econstructor; left; eauto).
    destruct t as [[] [] r |]; simpl in Et; try discriminate.
    + eapply Co_lin; eauto. Unshelve. apply isMap_rem; auto.
    + eapply Co_un; eauto. Unshelve. apply isMap_rem; auto.
    + eapply Co_un; eauto. Unshelve. apply isMap_rem; auto.
    + eapply Co_un; eauto. Unshelve. apply isMap_rem; auto.
    + eapply Co_un; eauto. Unshelve. apply isMap_rem; auto.
    + eapply Co_top; eauto. Unshelve. apply isMap_rem; auto.
Qed.

(** ** Soundness *)

Definition SoundFor (p : dproc) :=
  forall g g', tc g p = Some g' -> NoDup (domain g) ->
  forall k r, psplit k r g' -> exhaustedEnv k ->
  exists gu, psplit gu r g /\ forall pf, typeCheck gu pf p.

Lemma psplit_nodup g1 g2 g :
  psplit g1 g2 g -> NoDup (domain g) -> NoDup (domain g1) /\ NoDup (domain g2).
Proof. intros PS ND; destruct (psplit_domain _ _ _ PS) as [E1 E2]; rewrite E1, E2; auto. Qed.

Lemma sound_zero : SoundFor dZero.
Proof.
  intros g g' H ND k r PS EX; simpl in H; inversion H; subst.
  exists k; split; auto.
  intro pf; apply TNil, cons_exhausted; auto.
Qed.

Lemma sound_par p1 p2 : SoundFor p1 -> SoundFor p2 -> SoundFor (dPar p1 p2).
Proof.
  intros S1 S2 g g' H ND k r PS EX; simpl in H.
  destruct (tc g p1) as [g1 |] eqn:E1; try discriminate.
  assert (ND1 : NoDup (domain g1)) by (rewrite (tc_domain _ _ _ E1); auto).
  destruct (S2 _ _ H ND1 _ _ PS EX) as [gu2 [PS2 TC2]].
  destruct (S1 _ _ E1 ND _ _ (psplit_unit_l g1) (exhausted_unitEnv g1)) as [gu1 [PS1 TC1]].
  destruct (psplit_assoc _ _ _ _ _ PS1 PS2) as [gu [PSu PSr]].
  exists gu; split; auto.
  intro pf.
  assert (NDu : NoDup (domain gu)) by (apply (psplit_nodup _ _ _ PSr ND)).
  destruct (psplit_nodup _ _ _ PSu NDu) as [ND1' ND2'].
  eapply TPar with (pf1 := isMap_nodup _ ND1') (pf2 := isMap_nodup _ ND2').
  - apply psplit_split; auto.
  - apply TC1.
  - apply TC2.
Qed.

Lemma sound_nu a1 a2 q : SoundFor q -> SoundFor (dNu a1 a2 q).
Proof.
  intros Sq g g' H ND k r PS EX; simpl in H.
  destruct (lookup (a1, a2) g) as [[[] t] |] eqn:La; try discriminate.
  destruct (tc (upd (a1, a2) vis t g) q) as [g1 |] eqn:E1; try discriminate.
  destruct (lookup (a1, a2) g1) as [[[] t'] |] eqn:La1; try discriminate.
  inversion H; subst g'; clear H.
  remember (a1, a2) as a eqn:Ea.
  assert (NDu : NoDup (domain (upd a vis t g))) by (rewrite domain_upd; auto).
  assert (ND1 : NoDup (domain g1)) by (rewrite (tc_domain _ _ _ E1); auto).
  assert (Ina1 : In a (domain g1)) by (eapply lookup_domain; eauto).
  assert (Ina : In a (domain g)) by (eapply lookup_domain; eauto).
  assert (NDr : NoDup (domain r)).
  { destruct (psplit_nodup _ _ _ PS) as [_ X]; auto; rewrite domain_upd; auto. }
  destruct (psplit_lookup_r _ _ _ a _ _ PS (lookup_upd_same _ ill t' _ Ina1))
    as [fk [tk [fr [tr [Lk [Lr [FP TS]]]]]]].
  inversion FP; subst fk fr.
  assert (PS0 : psplit (upd a vis tk k) (upd a vis tr r) g1).
  { pose proof (psplit_upd _ _ _ a vis tk vis tr vis t' PS Fp_vv TS) as P.
    rewrite upd_upd, (upd_id _ _ _ _ ND1 La1) in P. exact P. }
  assert (EX0 : exhaustedEnv (upd a vis tk k))
    by (apply exhausted_upd; eauto using exhausted_lookup).
  destruct (Sq _ _ E1 NDu _ _ PS0 EX0) as [gq [PSq TCq]].
  assert (Inar : In a (domain r)) by (eapply lookup_domain; eauto).
  destruct (psplit_lookup_r _ _ _ a _ _ PSq (lookup_upd_same _ vis t _ Ina))
    as [fq [tq [fr0 [tr0 [Lq [Lr0 [FPq TSq]]]]]]].
  rewrite lookup_upd_same in Lr0 by auto. inversion Lr0; subst fr0 tr0.
  inversion FPq; subst fq.
  assert (NDq : NoDup (domain gq)) by (destruct (psplit_nodup _ _ _ PSq NDu); auto).
  assert (Inaq : In a (domain gq)) by (eapply lookup_domain; eauto).
  exists (upd a hid tq gq); split.
  - pose proof (psplit_upd _ _ _ a hid tq ill tr hid t PSq Fp_hi TSq) as P.
    rewrite !upd_upd, (upd_id _ _ _ _ NDr Lr), (upd_id _ _ _ _ ND La) in P. exact P.
  - intro pf.
    assert (NDt : NoDup (domain ((a, vis, tq) :: removeEntry a (upd a hid tq gq))))
      by (apply nodup_top; rewrite domain_upd; auto).
    replace (dNu a1 a2 q) with (dNu (fst a) (snd a) q) by (subst; auto).
    eapply TNew with (n := a) (t := tq) (pf1 := isMap_nodup _ NDt).
    + apply lookup_In, lookup_upd_same; auto.
    + eapply typeCheck_impl with (g1 := gq) (pf1 := isMap_nodup _ NDq); auto.
      rewrite (removeEntry_upd _ _ _ _ NDq).
      apply in_equiv_top; auto.
Qed.

Lemma removeEntry_upd_other n m f t g :
  n <> m -> removeEntry m (upd n f t g) = upd n f t (removeEntry m g).
Proof.
  intro NE; induction g as [| [[k f0] t0] g IH]; simpl; auto.
  destruct (pair_eq k n) eqn:E1; destruct (pair_eq k m) eqn:E2; simpl;
    try rewrite E1; try rewrite E2; try rewrite IH; auto;
    apply pair_eq_true in E1; apply pair_eq_true in E2; subst; tauto.
Qed.

Lemma lookup_removeEntry_other n m g :
  n <> m -> lookup m (removeEntry n g) = lookup m g.
Proof.
  intro NE; induction g as [| [[k f0] t0] g IH]; simpl; auto.
  destruct (pair_eq k n) eqn:E1; simpl.
  - apply pair_eq_true in E1; subst. rewrite pair_eq_neq; auto.
  - rewrite IH; auto.
Qed.

Lemma dom_rem_in n m g : In m (domain (removeEntry n g)) -> In m (domain g).
Proof.
  induction g as [| [[k f0] t0] g IH]; simpl; auto.
  destruct (pair_eq k n); simpl; intuition.
Qed.

Lemma nodup_rem n g : NoDup (domain g) -> NoDup (domain (removeEntry n g)).
Proof.
  intro ND; pose proof (nodup_top n vis Top g ND) as X; simpl in X; inversion X; auto.
Qed.

Lemma dom_rem_notin n g : NoDup (domain g) -> ~ In n (domain (removeEntry n g)).
Proof.
  intro ND; pose proof (nodup_top n vis Top g ND) as X; simpl in X; inversion X; auto.
Qed.

Lemma nodup_top2 u v f t f' t' g :
  NoDup (domain g) -> u <> v ->
  NoDup (domain ((u, f, t) :: (v, f', t') :: removeEntry v (removeEntry u g))).
Proof.
  intros ND NE; simpl; constructor.
  - intros [E | I]; [congruence |].
    apply dom_rem_in in I. eapply dom_rem_notin; eauto.
  - constructor.
    + apply dom_rem_notin, nodup_rem; auto.
    + apply nodup_rem, nodup_rem; auto.
Qed.

Lemma in_equiv_top2 u v fu tu fv tv g :
  NoDup (domain g) -> u <> v ->
  lookup u g = Some (fu, tu) -> lookup v g = Some (fv, tv) ->
  forall x, In x g <->
            In x ((u, fu, tu) :: (v, fv, tv) :: removeEntry v (removeEntry u g)).
Proof.
  intros ND NE Lu Lv x.
  pose proof (in_equiv_top _ _ _ _ ND Lu x) as A.
  assert (Lv' : lookup v (removeEntry u g) = Some (fv, tv))
    by (rewrite lookup_removeEntry_other; auto).
  pose proof (in_equiv_top _ _ _ _ (nodup_rem u g ND) Lv' x) as B.
  simpl in *; tauto.
Qed.

Lemma flag_plus_vis f1 f2 : flag_plus f1 f2 vis -> f1 = vis /\ f2 = vis.
Proof. intro F; inversion F; auto. Qed.

Lemma sound_out_lin u1 u2 v1 v2 q pu tu tv t1 t2 :
  SoundFor q -> (u1, u2) <> (v1, v2) ->
  forall g g',
  lookup (u1, u2) g = Some (vis, Chan lin pu tu) ->
  lookup (v1, v2) g = Some (vis, tv) ->
  tremove (Chan lin pu tu) (Chan lin out tu) = Some t1 ->
  tremove tv tu = Some t2 ->
  tc (upd (v1, v2) vis t2 (upd (u1, u2) vis t1 g)) q = Some g' ->
  NoDup (domain g) ->
  forall k r, psplit k r g' -> exhaustedEnv k ->
  exists gu, psplit gu r g /\ forall pf, typeCheck gu pf (dOut u1 u2 v1 v2 q).
Proof.
  intros Sq NE g g' Lu Lv Et1 Et2 H ND k r PS EX.
  remember (u1, u2) as u eqn:Eu. remember (v1, v2) as v eqn:Ev.
  assert (NE' : v <> u) by auto.
  remember (upd v vis t2 (upd u vis t1 g)) as g0 eqn:Eg0.
  assert (ND0 : NoDup (domain g0)) by (subst g0; rewrite !domain_upd; auto).
  destruct (Sq _ _ H ND0 _ _ PS EX) as [gq [PSq TCq]].
  assert (Inu : In u (domain g)) by (eapply lookup_domain; eauto).
  assert (Inv : In v (domain g)) by (eapply lookup_domain; eauto).
  assert (L0u : lookup u g0 = Some (vis, t1))
    by (subst g0; rewrite lookup_upd_other by auto; apply lookup_upd_same; auto).
  assert (L0v : lookup v g0 = Some (vis, t2))
    by (subst g0; apply lookup_upd_same; rewrite domain_upd; auto).
  destruct (psplit_lookup_r _ _ _ _ _ _ PSq L0u) as [fqu [Tqu [fru [Tru [Lqu [Lru [FPu TSu]]]]]]].
  destruct (psplit_lookup_r _ _ _ _ _ _ PSq L0v) as [fqv [Tqv [frv [Trv [Lqv [Lrv [FPv TSv]]]]]]].
  apply flag_plus_vis in FPu as [? ?]; apply flag_plus_vis in FPv as [? ?]; subst fqu fru fqv frv.
  destruct (tremove_split _ _ _ _ _ Et1 TSu) as [BU [TBU RBU]].
  destruct (tremove_split _ _ _ _ _ Et2 TSv) as [BV [TBV RBV]].
  inversion TBU as [| p0 q0 p0' r0 PP | ]; subst r0 BU Tru p0'.
  destruct (psplit_nodup _ _ _ PSq ND0) as [NDq NDr].
  exists (upd v vis BV (upd u vis (Chan lin p0 tu) gq)); split.
  - pose proof (psplit_upd _ _ _ u vis (Chan lin p0 tu) vis _ vis (Chan lin pu tu) PSq Fp_vv TBU) as P1.
    rewrite (upd_id _ _ _ _ NDr Lru) in P1.
    pose proof (psplit_upd _ _ _ v vis BV vis Trv vis tv P1 Fp_vv TBV) as P2.
    rewrite (upd_id _ _ _ _ NDr Lrv) in P2.
    assert (Eg : upd v vis tv (upd u vis (Chan lin pu tu) g0) = g).
    { subst g0. rewrite (upd_comm u v) by auto. rewrite !upd_upd.
      rewrite (upd_id _ _ _ _ ND Lu), (upd_id _ _ _ _ ND Lv); auto. }
    rewrite Eg in P2; exact P2.
  - intro pf.
    assert (Inuq : In u (domain gq)) by (eapply lookup_domain; eauto).
    assert (Invq : In v (domain gq)) by (eapply lookup_domain; eauto).
    assert (EK : removeEntry v (removeEntry u (upd v vis BV (upd u vis (Chan lin p0 tu) gq)))
                 = removeEntry v (removeEntry u gq)).
    { rewrite removeEntry_upd_other by auto. rewrite (removeEntry_upd _ _ _ _ NDq).
      apply removeEntry_upd, nodup_rem; auto. }
    assert (NDK : NoDup (domain ((u, vis, Tqu) :: (v, vis, Tqv) ::
                   removeEntry v (removeEntry u (upd v vis BV (upd u vis (Chan lin p0 tu) gq))))))
      by (rewrite EK; apply nodup_top2; auto).
    replace (dOut u1 u2 v1 v2 q) with (dOut (fst u) (snd u) (fst v) (snd v) q) by (subst; auto).
    eapply TOutL with (u := u) (v := v) (t := tu) (p := p0) (t1 := Tqu) (t2 := Tqv)
                      (t' := BV) (pf1 := isMap_nodup _ NDK).
    + apply tremove_type_remove; auto.
    + apply tremove_type_remove; auto.
    + apply lookup_In. rewrite lookup_upd_other by auto. apply lookup_upd_same; auto.
    + apply lookup_In. apply lookup_upd_same. rewrite domain_upd; auto.
    + eapply typeCheck_impl with (g1 := gq) (pf1 := isMap_nodup _ NDq); auto.
      rewrite EK. apply in_equiv_top2; auto.
Qed.

Lemma sound_out_un u1 u2 v1 v2 q pu tu tv t2 :
  SoundFor q -> (u1, u2) <> (v1, v2) ->
  forall g g',
  lookup (u1, u2) g = Some (vis, Chan un pu tu) ->
  can_out pu = true ->
  lookup (v1, v2) g = Some (vis, tv) ->
  tremove tv tu = Some t2 ->
  tc (upd (v1, v2) vis t2 g) q = Some g' ->
  NoDup (domain g) ->
  forall k r, psplit k r g' -> exhaustedEnv k ->
  exists gu, psplit gu r g /\ forall pf, typeCheck gu pf (dOut u1 u2 v1 v2 q).
Proof.
  intros Sq NE g g' Lu CO Lv Et2 H ND k r PS EX.
  remember (u1, u2) as u eqn:Eu. remember (v1, v2) as v eqn:Ev.
  assert (NE' : v <> u) by auto.
  remember (upd v vis t2 g) as g0 eqn:Eg0.
  assert (ND0 : NoDup (domain g0)) by (subst g0; rewrite !domain_upd; auto).
  destruct (Sq _ _ H ND0 _ _ PS EX) as [gq [PSq TCq]].
  assert (Inv : In v (domain g)) by (eapply lookup_domain; eauto).
  assert (L0u : lookup u g0 = Some (vis, Chan un pu tu))
    by (subst g0; rewrite lookup_upd_other by auto; auto).
  assert (L0v : lookup v g0 = Some (vis, t2))
    by (subst g0; apply lookup_upd_same; auto).
  destruct (psplit_lookup_r _ _ _ _ _ _ PSq L0u) as [fqu [Tqu [fru [Tru [Lqu [Lru [FPu TSu]]]]]]].
  destruct (psplit_lookup_r _ _ _ _ _ _ PSq L0v) as [fqv [Tqv [frv [Trv [Lqv [Lrv [FPv TSv]]]]]]].
  apply flag_plus_vis in FPu as [? ?]; apply flag_plus_vis in FPv as [? ?]; subst fqu fru fqv frv.
  inversion TSu.
  destruct (tremove_split _ _ _ _ _ Et2 TSv) as [BV [TBV RBV]].
  destruct (psplit_nodup _ _ _ PSq ND0) as [NDq NDr].
  exists (upd v vis BV gq); split.
  - pose proof (psplit_upd _ _ _ v vis BV vis Trv vis tv PSq Fp_vv TBV) as P.
    rewrite (upd_id _ _ _ _ NDr Lrv) in P.
    subst g0; rewrite upd_upd, (upd_id _ _ _ _ ND Lv) in P; exact P.
  - intro pf.
    assert (Invq : In v (domain gq)) by (eapply lookup_domain; eauto).
    assert (NDK : NoDup (domain ((v, vis, Tqv) :: removeEntry v (upd v vis BV gq))))
      by (apply nodup_top; rewrite domain_upd; auto).
    replace (dOut u1 u2 v1 v2 q) with (dOut (fst u) (snd u) (fst v) (snd v) q) by (subst; auto).
    eapply TOutUn with (u := u) (v := v) (t := tu) (p := pu) (t2 := Tqv)
                       (t' := BV) (pf1 := isMap_nodup _ NDK).
    + destruct pu; simpl in CO; try discriminate; auto.
    + apply tremove_type_remove; auto.
    + apply lookup_In. rewrite lookup_upd_other by auto. rewrite Lqu; congruence.
    + apply lookup_In, lookup_upd_same; auto.
    + eapply typeCheck_impl with (g1 := gq) (pf1 := isMap_nodup _ NDq); auto.
      rewrite (removeEntry_upd _ _ _ _ NDq). apply in_equiv_top; auto.
Qed.

Lemma psplit_cons_inv gq n f2 t2 r f t g :
  psplit gq ((n, f2, t2) :: r) ((n, f, t) :: g) ->
  exists f1 t1 gq', gq = (n, f1, t1) :: gq' /\ flag_plus f1 f2 f /\ tsplit t1 t2 t /\
                    psplit gq' r g.
Proof. intro PS; inversion PS; subst; eauto 10. Qed.

(** Common part of the input rules: open the scope of the bound name. *)
Lemma sound_scope q x tu g0 g1 g' k r :
  SoundFor q ->
  tc ((x, vis, tu) :: g0) q = Some g1 -> close x g1 = Some g' ->
  ~ In x (domain g0) -> NoDup (domain g0) ->
  psplit k r g' -> exhaustedEnv k ->
  exists gq', psplit gq' r g0 /\ forall pf, typeCheck ((x, vis, tu) :: gq') pf q.
Proof.
  intros Sq H C NI ND PS EX.
  apply close_inv in C as [tx [Eg1 Etx]]; subst g1.
  assert (ND0 : NoDup (domain ((x, vis, tu) :: g0))) by (simpl; constructor; auto).
  assert (PS0 : psplit ((x, vis, tx) :: k) ((x, vis, tx) :: r) ((x, vis, tx) :: g'))
    by (constructor; auto using tsplit_exhausted_self).
  assert (EX0 : exhaustedEnv ((x, vis, tx) :: k))
    by (intros n f t [E | I]; [inversion E; subst; auto | eauto]).
  destruct (Sq _ _ H ND0 _ _ PS0 EX0) as [gq [PSq TCq]].
  destruct (psplit_cons_inv _ _ _ _ _ _ _ _ PSq) as [fx [Tx [gq' [Egq [FPx [TSx PSq']]]]]].
  subst gq. apply flag_plus_vis in FPx as [? _]; subst fx.
  rewrite (tsplit_exhausted_r _ _ _ Etx TSx) in TCq.
  eauto.
Qed.

Lemma pair_eq_false n m : pair_eq n m = false -> n <> m.
Proof. intros E EQ; subst; rewrite pair_eq_refl in E; discriminate. Qed.

Lemma sound_inp_lin u1 u2 x1 x2 q pu tu t1 :
  SoundFor q ->
  forall g g' g1,
  fresh (x1, x2) g = true ->
  lookup (u1, u2) g = Some (vis, Chan lin pu tu) ->
  tremove (Chan lin pu tu) (Chan lin inp tu) = Some t1 ->
  tc (((x1, x2), vis, tu) :: upd (u1, u2) vis t1 g) q = Some g1 ->
  close (x1, x2) g1 = Some g' ->
  NoDup (domain g) ->
  forall k r, psplit k r g' -> exhaustedEnv k ->
  exists gu, psplit gu r g /\ forall pf, typeCheck gu pf (dInp u1 u2 x1 x2 q).
Proof.
  intros Sq g g' g1 F Lu Et1 H C ND k r PS EX.
  remember (u1, u2) as u eqn:Eu. remember (x1, x2) as x eqn:Ex.
  destruct (fresh_inv _ _ F) as [NIx MAX].
  assert (Inu : In u (domain g)) by (eapply lookup_domain; eauto).
  assert (NExu : x <> u) by (intro E; rewrite E in NIx; contradiction).
  assert (NDu : NoDup (domain (upd u vis t1 g))) by (rewrite domain_upd; auto).
  destruct (sound_scope _ _ _ _ _ _ _ _ Sq H C ltac:(rewrite domain_upd; auto) NDu PS EX)
    as [gq' [PSq' TCq]].
  assert (L0u : lookup u (upd u vis t1 g) = Some (vis, t1)) by (apply lookup_upd_same; auto).
  destruct (psplit_lookup_r _ _ _ _ _ _ PSq' L0u) as [fqu [Tqu [fru [Tru [Lqu [Lru [FPu TSu]]]]]]].
  apply flag_plus_vis in FPu as [? ?]; subst fqu fru.
  destruct (tremove_split _ _ _ _ _ Et1 TSu) as [BU [TBU RBU]].
  inversion TBU as [| p0 q0 p0' r0 PP | ]; subst r0 BU p0'.
  destruct (psplit_nodup _ _ _ PSq' NDu) as [NDq NDr].
  assert (Dq : domain gq' = domain g)
    by (rewrite (proj1 (psplit_domain _ _ _ PSq')), domain_upd; auto).
  exists (upd u vis (Chan lin p0 tu) gq'); split.
  - pose proof (psplit_upd _ _ _ u vis (Chan lin p0 tu) vis _ vis (Chan lin pu tu) PSq' Fp_vv TBU) as P.
    rewrite (upd_id _ _ _ _ NDr Lru), upd_upd, (upd_id _ _ _ _ ND Lu) in P; exact P.
  - intro pf.
    assert (Inuq : In u (domain gq')) by (rewrite Dq; auto).
    assert (EK : (x, vis, tu) :: removeEntry u (upd u vis (Chan lin p0 tu) gq')
                 = removeEntry u ((x, vis, tu) :: gq')).
    { rewrite (removeEntry_upd _ _ _ _ NDq). simpl. rewrite pair_eq_neq; auto. }
    assert (NDg : NoDup (domain ((x, vis, tu) :: gq'))) by (simpl; constructor; rewrite ?Dq; auto).
    assert (NDK : NoDup (domain ((u, vis, Tqu) :: (x, vis, tu) ::
                                  removeEntry u (upd u vis (Chan lin p0 tu) gq'))))
      by (rewrite EK; apply nodup_top; auto).
    replace (dInp u1 u2 x1 x2 q) with (dInp (fst u) (snd u) (fst x) (snd x) q) by (subst; auto).
    eapply TInL with (u := u) (x := x) (t := tu) (p := p0) (t1 := Tqu) (pf1 := isMap_nodup _ NDK).
    + apply tremove_type_remove; auto.
    + apply lookup_In, lookup_upd_same; auto.
    + rewrite domain_upd, Dq; auto.
    + rewrite domain_upd, Dq; auto.
    + eapply typeCheck_impl with (g1 := (x, vis, tu) :: gq') (pf1 := isMap_nodup _ NDg); auto.
      rewrite EK. apply in_equiv_top; auto.
      simpl. rewrite pair_eq_neq; auto.
Qed.

Lemma sound_inp_un u1 u2 x1 x2 q pu tu :
  SoundFor q ->
  forall g g' g1,
  fresh (x1, x2) g = true ->
  lookup (u1, u2) g = Some (vis, Chan un pu tu) ->
  can_inp pu = true ->
  tc (((x1, x2), vis, tu) :: g) q = Some g1 ->
  close (x1, x2) g1 = Some g' ->
  NoDup (domain g) ->
  forall k r, psplit k r g' -> exhaustedEnv k ->
  exists gu, psplit gu r g /\ forall pf, typeCheck gu pf (dInp u1 u2 x1 x2 q).
Proof.
  intros Sq g g' g1 F Lu CI H C ND k r PS EX.
  destruct (fresh_inv _ _ F) as [NIx MAX].
  destruct (sound_scope _ _ _ _ _ _ _ _ Sq H C NIx ND PS EX) as [gq' [PSq' TCq]].
  destruct (psplit_lookup_r _ _ _ _ _ _ PSq' Lu) as [fqu [Tqu [fru [Tru [Lqu [Lru [FPu TSu]]]]]]].
  apply flag_plus_vis in FPu as [? ?]; subst fqu fru.
  assert (Dq : domain gq' = domain g) by (apply (psplit_domain _ _ _ PSq')).
  exists gq'; split; auto.
  intro pf.
  assert (NDg : NoDup (domain (((x1, x2), vis, tu) :: gq'))) by (simpl; rewrite Dq; constructor; auto).
  change (dInp u1 u2 x1 x2 q) with (dInp (fst (u1, u2)) (snd (u1, u2)) (fst (x1, x2)) (snd (x1, x2)) q).
  eapply TInUn with (t := tu) (p := pu) (pf1 := isMap_nodup _ NDg).
  - destruct pu; simpl in CI; try discriminate; auto.
  - apply lookup_In; rewrite Lqu; inversion TSu; congruence.
  - rewrite Dq; auto.
  - rewrite Dq; auto.
  - apply TCq.
Qed.

Lemma in_vis_proj e g : In e (vis_proj g) -> In e g /\ snd (fst e) = vis.
Proof.
  induction g as [| [[[a1 a2] f] t] g IH]; simpl; intro I; try contradiction.
  destruct f; simpl in I; try (destruct I as [E | I]; [subst; simpl; auto |]);
    try (destruct (IH I); auto).
Qed.

Lemma in_ill_proj e g : In e (ill_proj g) -> In e g /\ snd (fst e) = ill.
Proof.
  induction g as [| [[[a1 a2] f] t] g IH]; simpl; intro I; try contradiction.
  destruct f; simpl in I; try (destruct I as [E | I]; [subst; simpl; auto |]);
    try (destruct (IH I); auto).
Qed.

Lemma bang_unused gu r g k g' :
  psplit gu r g -> psplit k r g' -> unchanged g g' = true -> exhaustedEnv k ->
  forall n f t, In (n, f, t) gu -> f <> hid -> exhausted t = true.
Proof.
  intro PS; revert k g'.
  induction PS as [| n f1 t1 f2 t2 f t gu r g FP TS PS IH]; intros k g' PS' U EX m f0 t0 I NH;
    try contradiction.
  inversion PS' as [| n' fk tk f2' t2' fg' tg' k' r' g'' FPk TSk PSk]; subst.
  simpl in U. apply andb_true_iff in U as [U U3]. apply andb_true_iff in U as [_ U2].
  assert (EXk : exhaustedEnv k') by (intros a b c J; eapply EX; right; eauto).
  destruct I as [E | I].
  - inversion E; subst m f0 t0.
    apply orb_true_iff in U2 as [U2 | U2]; apply andb_true_iff in U2 as [U21 U22].
    + apply flag_eq_eq in U21; apply type_eq_eq in U22; subst fg' tg'.
      rewrite (tsplit_cancel _ _ _ _ TS TSk). eapply EX; left; eauto.
    + apply flag_eq_eq in U21; apply flag_eq_eq in U22; subst f fg'.
      inversion FPk; subst. inversion FP; subst; tauto.
  - eapply IH; eauto.
Qed.

Lemma sound_bang u1 u2 x1 x2 q pu tu :
  SoundFor q ->
  forall g g' g1,
  fresh (x1, x2) g = true ->
  lookup (u1, u2) g = Some (vis, Chan un pu tu) ->
  can_inp pu = true ->
  tc (((x1, x2), vis, tu) :: g) q = Some g1 ->
  close (x1, x2) g1 = Some g' ->
  unchanged g g' = true ->
  NoDup (domain g) ->
  forall k r, psplit k r g' -> exhaustedEnv k ->
  exists gu, psplit gu r g /\ forall pf, typeCheck gu pf (dBang u1 u2 x1 x2 q).
Proof.
  intros Sq g g' g1 F Lu CI H C U ND k r PS EX.
  destruct (fresh_inv _ _ F) as [NIx MAX].
  destruct (sound_scope _ _ _ _ _ _ _ _ Sq H C NIx ND PS EX) as [gq' [PSq' TCq]].
  destruct (psplit_lookup_r _ _ _ _ _ _ PSq' Lu) as [fqu [Tqu [fru [Tru [Lqu [Lru [FPu TSu]]]]]]].
  apply flag_plus_vis in FPu as [? ?]; subst fqu fru.
  assert (Dq : domain gq' = domain g) by (apply (psplit_domain _ _ _ PSq')).
  exists gq'; split; auto.
  intro pf.
  assert (NDg : NoDup (domain (((x1, x2), vis, tu) :: gq'))) by (simpl; rewrite Dq; constructor; auto).
  assert (Mp : isMap (vis_proj gq' ++ ill_proj gq')).
  { apply (isMap_incl gq'); auto.
    intros e I; apply in_app_or in I as [I | I];
      [apply in_vis_proj in I | apply in_ill_proj in I]; tauto. }
  change (dBang u1 u2 x1 x2 q) with (dBang (fst (u1, u2)) (snd (u1, u2)) (fst (x1, x2)) (snd (x1, x2)) q).
  eapply TInU with (t := tu) (p := pu) (pf1 := isMap_nodup _ NDg) (pf2 := Mp).
  - destruct pu; simpl in CI; try discriminate; auto.
  - apply lookup_In; rewrite Lqu; inversion TSu; congruence.
  - rewrite Dq; auto.
  - rewrite Dq; auto.
  - apply cons_exhausted. intros n f t I.
    apply in_app_or in I as [I | I];
      [apply in_vis_proj in I as [I Ef] | apply in_ill_proj in I as [I Ef]]; simpl in Ef;
      (eapply bang_unused; [exact PSq' | exact PS | exact U | exact EX | exact I | congruence]).
  - apply TCq.
Qed.

Lemma tc_sound p : SoundFor p.
Proof.
  induction p.
  - apply sound_zero.
  - intros g g' H; cbn [tc] in H; dm H;
      repeat match goal with Hn : negb _ = false |- _ => apply negb_false_iff in Hn end;
      inversion H; subst; eapply sound_bang; eauto.
  - apply sound_par; auto.
  - apply sound_nu; auto.
  - intros g g' H; cbn [tc] in H; dm H;
      repeat match goal with Hn : negb _ = false |- _ => apply negb_false_iff in Hn end.
    + eapply sound_inp_lin; eauto.
    + eapply sound_inp_un; eauto.
  - intros g g' H; cbn [tc] in H; dm H;
      repeat match goal with Hn : pair_eq _ _ = false |- _ => apply pair_eq_false in Hn end.
    + eapply sound_out_lin; eauto.
    + eapply sound_out_un; eauto.
Qed.

(** ** Soundness of the checker *)

Theorem algTypeCheck_sound g p pf :
  algTypeCheck g p = true -> typeCheck g pf p.
Proof.
  unfold algTypeCheck; intro T; apply andb_true_iff in T as [NB T].
  apply gen_pf in NB.
  destruct (tc g p) as [g' |] eqn:E; try discriminate.
  assert (EX : exhaustedEnv g').
  { intros n f t I. unfold consB in T. rewrite forallb_forall in T.
    apply (T _ I). }
  destruct (tc_sound p g g' E NB g' (unitEnv g') (psplit_unit_r g') EX) as [gu [PS TC]].
  rewrite (psplit_unit_cancel _ _ _ PS) in TC. apply TC.
Qed.

Set Extraction Optimize.
Recursive Extraction tc algTypeCheck.
