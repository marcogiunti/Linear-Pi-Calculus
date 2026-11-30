(** * Completeness of the algorithmic type checker

    Every process typed by [typeCheck] (type_system_rules.v) in an
    environment without duplicates is accepted by [algTypeCheck]
    (type_checker.v).  Together with [algTypeCheck_sound], the checker decides
    the type system. *)

From Stdlib Require Import
  Bool List PeanoNat Lia Program.Equality.
Require Import
  pairEq pi_syntax type_system type_system_rules
  Domain RemoveEntry interpreter interpreter_complete type_checker.

Import ListNotations.

(** ** Environments as partial maps

    The declarative rules list the entries of an environment in arbitrary
    order, so we compare environments through [lookup]. *)

Definition Env := name * name -> option (flag * piType).

(** [SP A B C]: [C] splits into [A] and [B], name by name. *)
Definition SP (A B C : Env) : Prop :=
  forall n,
    match C n with
    | None => A n = None /\ B n = None
    | Some (f, t) =>
        exists f1 t1 f2 t2,
          A n = Some (f1, t1) /\ B n = Some (f2, t2) /\
          flag_plus f1 f2 f /\ tsplit t1 t2 t
    end.

Definition fsum (f1 f2 : flag) : flag :=
  match f1, f2 with
  | hid, _ | _, hid => hid
  | vis, _ => vis
  | ill, f => f
  end.

Definition psum (p1 p2 : pol) : pol :=
  match p1, p2 with
  | empty, p | p, empty => p
  | _, _ => io
  end.

Definition tsum (t1 t2 : piType) : piType :=
  match t1, t2 with
  | Chan lin p1 r, Chan lin p2 _ => Chan lin (psum p1 p2) r
  | _, _ => t1
  end.

Definition sum (A B : Env) : Env :=
  fun n => match A n, B n with
           | Some (f1, t1), Some (f2, t2) => Some (fsum f1 f2, tsum t1 t2)
           | _, _ => None
           end.

Lemma fsum_plus f1 f2 f : flag_plus f1 f2 f -> fsum f1 f2 = f.
Proof. intro H; inversion H; auto. Qed.

Lemma tsum_split t1 t2 t : tsplit t1 t2 t -> tsum t1 t2 = t.
Proof.
  intro H; inversion H; subst; simpl; auto.
  match goal with Hp : pol_plus _ _ _ |- _ => inversion Hp; subst; auto end.
  destruct p'; auto.
Qed.

Lemma flag_plus_sym f1 f2 f : flag_plus f1 f2 f -> flag_plus f2 f1 f.
Proof. intro H; inversion H; constructor. Qed.

Lemma tsplit_sym t1 t2 t : tsplit t1 t2 t -> tsplit t2 t1 t.
Proof.
  intro H; inversion H; subst; constructor.
  match goal with Hp : pol_plus _ _ _ |- _ => inversion Hp; constructor end.
Qed.

Lemma SP_comm A B C : SP A B C -> SP B A C.
Proof.
  intros S n; specialize (S n); destruct (C n) as [[f t] |].
  - destruct S as [f1 [t1 [f2 [t2 [E1 [E2 [F T]]]]]]].
    exists f2, t2, f1, t1; auto using flag_plus_sym, tsplit_sym.
  - tauto.
Qed.

(** [G = A + M] and [M = B + R] give [G = (A + B) + R]. *)
Lemma SP_assoc A M G B R :
  SP A M G -> SP B R M -> SP (sum A B) R G /\ SP A B (sum A B).
Proof.
  intros S1 S2; split; intro n; specialize (S1 n); unfold sum.
  - destruct (G n) as [[f t] |].
    + destruct S1 as [fa [ta [fm [tm [EA [EM [F T]]]]]]].
      specialize (S2 n); rewrite EM in S2.
      destruct S2 as [fb [tb [fr [tr [EB [ER [F2 T2]]]]]]].
      rewrite EA, EB.
      destruct (flag_assoc _ _ _ _ _ F F2) as [fab [F3 F4]].
      destruct (tsplit_assoc _ _ _ _ _ T T2) as [tab [T3 T4]].
      rewrite (fsum_plus _ _ _ F3), (tsum_split _ _ _ T3).
      exists fab, tab, fr, tr; auto.
    + destruct S1 as [EA EM]. specialize (S2 n); rewrite EM in S2.
      destruct S2 as [EB ER]. rewrite EA; auto.
  - destruct (A n) as [[fa ta] |] eqn:EA.
    + destruct (G n) as [[f t] |]; [| destruct S1; congruence].
      destruct S1 as [fa' [ta' [fm [tm [EA' [EM [F T]]]]]]].
      inversion EA'; subst fa' ta'.
      specialize (S2 n); rewrite EM in S2.
      destruct S2 as [fb [tb [fr [tr [EB [ER [F2 T2]]]]]]].
      rewrite EB.
      destruct (flag_assoc _ _ _ _ _ F F2) as [fab [F3 F4]].
      destruct (tsplit_assoc _ _ _ _ _ T T2) as [tab [T3 T4]].
      rewrite (fsum_plus _ _ _ F3), (tsum_split _ _ _ T3).
      exists fa, ta, fb, tb; auto.
    + destruct (G n) as [[f t] |].
      * destruct S1 as [fa' [ta' [fm [tm [EA' _]]]]]; congruence.
      * destruct S1 as [_ EM]. specialize (S2 n); rewrite EM in S2.
        destruct S2 as [EB _]. rewrite EB; auto.
Qed.

(** ** From the declarative splitting *)

Lemma lookup_isMap n f t g : isMap g -> In (n, f, t) g -> lookup n g = Some (f, t).
Proof.
  intros M I.
  assert (D : In n (domain g)) by (eapply in_g_in_domain; eauto).
  destruct (lookup_exists _ _ D) as [f' [t' L]].
  pose proof (lookup_In _ _ _ _ L) as I'.
  destruct (M n f t f' t' (conj I I')); subst; auto.
Qed.

Lemma lookup_removeEntry_same_none n g :
  isMap g -> lookup n (removeEntry n g) = None \/
             (exists f t, lookup n (removeEntry n g) = Some (f, t) /\ lookup n g = Some (f, t)).
Proof.
  intro M.
  destruct (lookup n (removeEntry n g)) as [[f t] |] eqn:L; auto.
  right; exists f, t; split; auto.
  apply lookup_In in L. apply In_removeEntry_In in L. apply lookup_isMap; auto.
Qed.

Lemma flag_type_lookup g n f t :
  isMap g -> flagOf g n f -> typeOf g n t -> lookup n g = Some (f, t).
Proof.
  intros M F T; inversion F as [ga na fa ta IF]; inversion T as [gb nb fb tb IT]; subst.
  destruct (M n f ta fb t (conj IF IT)); subst. apply lookup_isMap; auto.
Qed.

Lemma SP_step g1 g2 g3 g4 n f1 t1 f2 t2 f t :
  isMap g1 -> isMap g2 -> isMap g3 ->
  In (n, f1, t1) g1 -> In (n, f2, t2) g2 ->
  flagOf g3 n f -> typeOf g3 n t ->
  flag_plus f1 f2 f -> tsplit t1 t2 t -> removeEntry n g3 = g4 ->
  SP (fun m => lookup m (removeEntry n g1)) (fun m => lookup m (removeEntry n g2))
     (fun m => lookup m g4) ->
  SP (fun m => lookup m g1) (fun m => lookup m g2) (fun m => lookup m g3).
Proof.
  intros M1 M2 M3 I1 I2 F T FP TS R IH m.
  destruct (pair_eq n m) eqn:E.
  - apply pair_eq_true in E; subst m.
    rewrite (flag_type_lookup _ _ _ _ M3 F T), (lookup_isMap _ _ _ _ M1 I1),
      (lookup_isMap _ _ _ _ M2 I2).
    exists f1, t1, f2, t2; auto.
  - apply pair_eq_false in E.
    specialize (IH m); simpl in IH.
    rewrite !lookup_removeEntry_other in IH by auto.
    rewrite <- R in IH. rewrite lookup_removeEntry_other in IH by auto. exact IH.
Qed.

Lemma tEnv_split_SP g1 g2 g pf1 pf2 pf :
  tEnv_split g1 g2 g pf1 pf2 pf ->
  SP (fun n => lookup n g1) (fun n => lookup n g2) (fun n => lookup n g).
Proof.
  induction 1.
  - subst; intro m; simpl; auto.
  - eapply SP_step; eauto. constructor; auto.
  - eapply SP_step; eauto. constructor.
  - eapply SP_step; eauto. constructor.
Qed.

(** ** Types *)

Lemma type_sub_no_self t m p : type_sub t (Chan m p t) -> False.
Proof.
  intro H; inversion H; subst;
    match goal with
    | E : _ = Chan _ _ _ |- _ => symmetry in E
    | _ => idtac
    end;
    try (eapply type_not_cyclic; eauto; fail).
Qed.

Lemma tremove_split_c A S A' R T :
  tremove A S = Some A' -> tsplit A R T ->
  exists T', tremove T S = Some T' /\ tsplit A' R T'.
Proof.
  intros H TS.
  destruct A as [m p r |]; destruct S as [m' p' r' |]; simpl in H; try discriminate;
    try (destruct m; discriminate).
  - destruct m, m'; try discriminate;
      destruct (type_eq r r') eqn:E; try discriminate;
      apply type_eq_eq in E; subst r'.
    + inversion TS as [| p0 q0 P r0 PP | ]; subst.
      destruct p, p', q0; simpl in H; inversion H; subst; inversion PP; subst;
        first [ exists (Chan lin empty r); split;
                [simpl; rewrite type_eq_true; reflexivity | constructor; constructor]
              | exists (Chan lin inp r); split;
                [simpl; rewrite type_eq_true; reflexivity | constructor; constructor]
              | exists (Chan lin out r); split;
                [simpl; rewrite type_eq_true; reflexivity | constructor; constructor]
              | exists (Chan lin io r); split;
                [simpl; rewrite type_eq_true; reflexivity | constructor; constructor] ].
    + inversion TS; subst.
      destruct p, p'; simpl in H; inversion H; subst;
        (exists (Chan un p r); split; [simpl; rewrite type_eq_true; reflexivity | constructor])
        || (eexists; split; [simpl; rewrite type_eq_true; reflexivity | constructor]).
  - inversion H; subst; inversion TS; subst; exists Top; split; auto; constructor.
Qed.

Lemma tsplit_unitT t : tsplit t (unitT t) t.
Proof. destruct t as [[] p r |]; simpl; constructor; auto; constructor. Qed.

Lemma exhausted_unitT t : exhausted (unitT t) = true.
Proof. destruct t as [[] [] r |]; auto. Qed.

Lemma exhausted_split a b c :
  exhausted a = true -> exhausted b = true -> tsplit a b c -> exhausted c = true.
Proof.
  intros Ea Eb T; inversion T; subst; simpl in *; auto.
  destruct p, q; try discriminate; inversion H; auto.
Qed.

Lemma exhausted_tsum a b :
  exhausted a = true -> exhausted b = true -> exhausted (tsum a b) = true.
Proof. destruct a as [[] [] r |], b as [[] [] r' |]; simpl; auto. Qed.

Lemma tsplit_exhausted_l a b c : exhausted a = true -> tsplit a b c -> b = c.
Proof.
  intros E H; inversion H; subst; auto.
  destruct p; simpl in E; try discriminate.
  match goal with Hp : pol_plus _ _ _ |- _ => inversion Hp; subst; auto end.
Qed.

(** ** Consistent environments *)

Lemma cons_exhausted_in g pf :
  cons g pf -> forall n f t, In (n, f, t) g -> exhausted t = true.
Proof.
  induction 1 as [ g pf E | g pf n pf' T C IH | g pf n p t pf' T C IH | g pf n t pf' T C IH ];
    intros m f0 t0 I.
  - subst; contradiction.
  - destruct (pair_eq m n) eqn:E.
    + apply pair_eq_true in E; subst.
      inversion T as [? ? f1 ? IT]; subst.
      destruct (pf n f0 t0 f1 Top (conj I IT)); subst; auto.
    + eapply IH, in_removeEntry_intro; eauto. simpl. apply pair_eq_false; auto.
  - destruct (pair_eq m n) eqn:E.
    + apply pair_eq_true in E; subst.
      inversion T as [? ? f1 ? IT]; subst.
      destruct (pf n f0 t0 f1 _ (conj I IT)); subst; auto.
    + eapply IH, in_removeEntry_intro; eauto. simpl. apply pair_eq_false; auto.
  - destruct (pair_eq m n) eqn:E.
    + apply pair_eq_true in E; subst.
      inversion T as [? ? f1 ? IT]; subst.
      destruct (pf n f0 t0 f1 _ (conj I IT)); subst; auto.
    + eapply IH, in_removeEntry_intro; eauto. simpl. apply pair_eq_false; auto.
Qed.

Lemma vis_proj_intro n t g : In (n, vis, t) g -> In (n, vis, t) (vis_proj g).
Proof.
  induction g as [| [[[a1 a2] f] t0] g IH]; simpl; intro I; auto.
  destruct I as [E | I]; [inversion E; subst; simpl; auto |].
  destruct f; simpl; auto.
Qed.

Lemma ill_proj_intro n t g : In (n, ill, t) g -> In (n, ill, t) (ill_proj g).
Proof.
  induction g as [| [[[a1 a2] f] t0] g IH]; simpl; intro I; auto.
  destruct I as [E | I]; [inversion E; subst; simpl; auto |].
  destruct f; simpl; auto.
Qed.

(** ** Domains *)

Lemma max_ge y l : In y l -> snd y <= max l.
Proof.
  induction l as [| [a b] l IH]; simpl; intro I; try contradiction.
  destruct (b <? max l) eqn:E;
    [apply Nat.ltb_lt in E | apply Nat.ltb_ge in E];
    destruct I as [I | I]; subst; simpl; try specialize (IH I); lia.
Qed.

Lemma max_mem l : l = [] \/ exists y, In y l /\ snd y = max l.
Proof.
  induction l as [| [a b] l IH]; simpl; auto.
  right. destruct (b <? max l) eqn:E.
  - destruct IH as [IH | [y [I Ey]]].
    + subst; simpl in E; discriminate.
    + exists y; auto.
  - exists (a, b); auto.
Qed.

Lemma max_eq l1 l2 : (forall x, In x l1 <-> In x l2) -> max l1 = max l2.
Proof.
  intro IFF.
  destruct (max_mem l1) as [E1 | [y1 [I1 M1]]];
  destruct (max_mem l2) as [E2 | [y2 [I2 M2]]].
  - subst; auto.
  - subst; apply IFF in I2; contradiction.
  - subst; apply IFF in I1; contradiction.
  - pose proof (max_ge y1 l2 (proj1 (IFF y1) I1)).
    pose proof (max_ge y2 l1 (proj2 (IFF y2) I2)). lia.
Qed.

Lemma SP_domain (A : typeEnv) R (B : typeEnv) :
  SP (fun n => lookup n A) R (fun n => lookup n B) ->
  forall m, In m (domain A) <-> In m (domain B).
Proof.
  intros S m; specialize (S m); simpl in S; split; intro I.
  - destruct (lookup_exists _ _ I) as [f [t L]].
    destruct (lookup m B) as [[f' t'] |] eqn:LB.
    + eapply lookup_domain; eauto.
    + destruct S; congruence.
  - destruct (lookup_exists _ _ I) as [f [t L]]. rewrite L in S.
    destruct S as [f1 [t1 [_ [_ [L1 _]]]]]. eapply lookup_domain; eauto.
Qed.

Lemma not_In_inB x l : ~ In x l -> inB x l = false.
Proof.
  intro NI; destruct (inB x l) eqn:E; auto.
  apply inB_In in E; contradiction.
Qed.

(** ** Unchanged environments *)

Lemma unchanged_intro g g' :
  domain g' = domain g -> NoDup (domain g) ->
  (forall n f t f' t', lookup n g = Some (f, t) -> lookup n g' = Some (f', t') ->
                       (f = f' /\ t = t') \/ (f = hid /\ f' = ill)) ->
  unchanged g g' = true.
Proof.
  revert g'; induction g as [| [[n f] t] g IH]; intros g' D ND C;
    destruct g' as [| [[n' f'] t'] g']; simpl in *; try discriminate; auto.
  inversion D as [[E0 D']]; subst n'. inversion ND as [| ? ? NIn NDg]; subst.
  rewrite pair_eq_refl; simpl.
  pose proof (C n f t f' t') as Cn; rewrite pair_eq_refl in Cn.
  destruct (Cn eq_refl eq_refl) as [[E1 E2] | [E1 E2]]; subst.
  - rewrite (proj2 (flag_eq_eq _ _) eq_refl), type_eq_true; simpl.
    apply IH; auto.
    intros m f0 t0 f1 t1 L1 L2.
    destruct (pair_eq n m) eqn:E.
    + apply pair_eq_true in E; subst. exfalso; apply NIn; eapply lookup_domain; eauto.
    + specialize (C m f0 t0 f1 t1). rewrite E in C. auto.
  - simpl.
    apply IH; auto.
    intros m f0 t0 f1 t1 L1 L2.
    destruct (pair_eq n m) eqn:E.
    + apply pair_eq_true in E; subst. exfalso; apply NIn; eapply lookup_domain; eauto.
    + specialize (C m f0 t0 f1 t1). rewrite E in C. auto.
Qed.

(** ** The checker only turns hidden names into ill ones *)

Definition HP (g g' : typeEnv) := forall n,
  (forall t, lookup n g = Some (hid, t) ->
             lookup n g' = Some (hid, t) \/ exists t', lookup n g' = Some (ill, t')) /\
  (forall t, lookup n g = Some (ill, t) -> exists t', lookup n g' = Some (ill, t')) /\
  (forall t, lookup n g' = Some (hid, t) -> lookup n g = Some (hid, t)).

Lemma HP_refl g : HP g g.
Proof. intro n; repeat split; eauto. Qed.

Lemma HP_trans g g1 g' : HP g g1 -> HP g1 g' -> HP g g'.
Proof.
  intros H1 H2 n; destruct (H1 n) as [A1 [B1 C1]]; destruct (H2 n) as [A2 [B2 C2]].
  repeat split.
  - intros t L; destruct (A1 t L) as [L1 | [t' L1]]; eauto.
  - intros t L; destruct (B1 t L) as [t' L1]; eauto.
  - intros t L; eauto.
Qed.

Lemma HP_upd_vis u tu t g g' :
  lookup u g = Some (vis, tu) -> HP (upd u vis t g) g' -> HP g g'.
Proof.
  intros Lu H n; destruct (H n) as [A [B C]].
  destruct (pair_eq u n) eqn:E.
  - apply pair_eq_true in E; subst n.
    assert (Lu' : lookup u (upd u vis t g) = Some (vis, t))
      by (apply lookup_upd_same; eapply lookup_domain; eauto).
    repeat split; intros t0 L; try congruence.
    apply C in L; congruence.
  - apply pair_eq_false in E.
    rewrite lookup_upd_other in A, B, C by auto. auto.
Qed.

Lemma HP_cons x f tx f' tx' g g' :
  ~ In x (domain g) -> domain g' = domain g ->
  HP ((x, f, tx) :: g) ((x, f', tx') :: g') -> HP g g'.
Proof.
  intros NI D H n; destruct (H n) as [A [B C]]; simpl in A, B, C.
  destruct (pair_eq x n) eqn:E.
  - apply pair_eq_true in E; subst n.
    rewrite (lookup_none x g NI).
    rewrite (lookup_none x g') by (rewrite D; auto).
    repeat split; intros; discriminate.
  - auto.
Qed.

Lemma HP_nu a t g g1 t' :
  lookup a g = Some (hid, t) -> HP (upd a vis t g) g1 ->
  lookup a g1 = Some (vis, t') -> HP g (upd a ill t' g1).
Proof.
  intros La H La1 n; destruct (H n) as [A [B C]].
  destruct (pair_eq a n) eqn:E.
  - apply pair_eq_true in E; subst n.
    assert (L : lookup a (upd a ill t' g1) = Some (ill, t'))
      by (apply lookup_upd_same; eapply lookup_domain; eauto).
    rewrite L. repeat split; intros t0 L0; try congruence; eauto.
  - apply pair_eq_false in E.
    rewrite lookup_upd_other in A, B, C by auto.
    rewrite !lookup_upd_other by auto. auto.
Qed.

Lemma tc_hid p : forall g g', tc g p = Some g' -> NoDup (domain g) -> HP g g'.
Proof.
  induction p; intros g g' H ND; cbn [tc] in H.
  - inversion H; apply HP_refl.
  - (* replication *)
    dm H.
    repeat match goal with Hn : negb _ = false |- _ => apply negb_false_iff in Hn end.
    match goal with
    | F : fresh _ _ = true, T : tc _ _ = Some ?g1, C : close _ ?g1 = Some ?g2 |- _ =>
        destruct (fresh_inv _ _ F) as [NI _];
        pose proof (tc_domain _ _ _ T) as D;
        apply close_inv in C as [tx [Eg1 _]]; subst g1;
        inversion H; subst;
        eapply HP_cons; [exact NI | simpl in D; inversion D; auto |];
        eapply IHp; eauto; simpl; constructor; auto
    end.
  - destruct (tc g p1) as [g1 |] eqn:E1; try discriminate.
    pose proof (tc_domain _ _ _ E1) as D.
    eapply HP_trans; [eapply IHp1; eauto | eapply IHp2; eauto; rewrite D; auto].
  - dm H.
    match goal with
    | La : lookup _ g = Some (hid, _), T : tc _ p = Some ?g1, La1 : lookup _ ?g1 = Some (vis, _) |- _ =>
        inversion H; subst;
        eapply HP_nu; eauto; eapply IHp; eauto; rewrite domain_upd; auto
    end.
  - dm H;
    repeat match goal with Hn : negb _ = false |- _ => apply negb_false_iff in Hn end;
    match goal with
    | F : fresh _ _ = true, T : tc _ _ = Some ?g1, C : close _ ?g1 = Some ?g2 |- _ =>
        destruct (fresh_inv _ _ F) as [NI _];
        pose proof (tc_domain _ _ _ T) as D;
        apply close_inv in C as [tx [Eg1 _]]; subst g1
    end.
    + eapply HP_upd_vis; [eassumption |].
      eapply HP_cons; [rewrite domain_upd; exact NI | simpl in D; inversion D; eassumption |].
      eapply IHp; eauto; simpl; constructor; rewrite ?domain_upd; auto.
    + eapply HP_cons; [exact NI | simpl in D; inversion D; auto |].
      eapply IHp; eauto; simpl; constructor; auto.
  - dm H; first
      [ match goal with
        | Lu : lookup ?u g = Some (vis, _), Lv : lookup ?v g = Some (vis, _),
          NE : pair_eq ?u ?v = false |- _ =>
            apply pair_eq_false in NE;
            apply IHp in H; [| rewrite !domain_upd; auto];
            eapply (HP_upd_vis u); [exact Lu |];
            eapply (HP_upd_vis v); [| exact H];
            rewrite lookup_upd_other by auto; exact Lv
        end
      | match goal with
        | Lv : lookup ?v g = Some (vis, ?tv), T : tc (upd ?v vis _ g) _ = Some _ |- _ =>
            eapply HP_upd_vis; [exact Lv |]; eapply IHp; eauto; rewrite domain_upd; auto
        end ].
Qed.

(** ** Completeness *)

Definition CompFor (gu : typeEnv) (p : dproc) :=
  forall G (R : Env), NoDup (domain G) ->
  SP (fun n => lookup n gu) R (fun n => lookup n G) ->
  exists G', tc G p = Some G' /\
             exists E : Env, SP E R (fun n => lookup n G') /\
                             (forall n f t, E n = Some (f, t) -> exhausted t = true).

Lemma SP_A A R C n f1 t1 :
  SP A R C -> A n = Some (f1, t1) ->
  exists f2 t2 f t, R n = Some (f2, t2) /\ C n = Some (f, t) /\
                    flag_plus f1 f2 f /\ tsplit t1 t2 t.
Proof.
  intros S L; specialize (S n); destruct (C n) as [[f t] |].
  - destruct S as [f1' [t1' [f2 [t2 [L1 [L2 [F T]]]]]]].
    rewrite L in L1; inversion L1; subst; eauto 10.
  - destruct S; congruence.
Qed.

Lemma SP_C A R C n f t :
  SP A R C -> C n = Some (f, t) ->
  exists f1 t1 f2 t2, A n = Some (f1, t1) /\ R n = Some (f2, t2) /\
                      flag_plus f1 f2 f /\ tsplit t1 t2 t.
Proof. intros S L; specialize (S n); rewrite L in S; auto. Qed.

Lemma SP_C_none A R C n : SP A R C -> C n = None -> A n = None /\ R n = None.
Proof. intros S L; specialize (S n); rewrite L in S; auto. Qed.

Lemma flag_plus_vis_l f2 f : flag_plus vis f2 f -> f2 = vis /\ f = vis.
Proof. intro F; inversion F; auto. Qed.

Lemma flag_plus_r_vis f1 f : flag_plus f1 vis f -> f1 = vis /\ f = vis.
Proof. intro F; inversion F; auto. Qed.

Lemma comp_nil gu pf : cons gu pf -> CompFor gu dZero.
Proof.
  intros C G R ND S. exists G; split; auto.
  exists (fun n => lookup n gu); split; auto.
  intros n f t L. apply lookup_In in L. eapply cons_exhausted_in; eauto.
Qed.

Lemma comp_par g1 g2 gu p1 p2 pf1 pf2 pf :
  tEnv_split g1 g2 gu pf1 pf2 pf -> CompFor g1 p1 -> CompFor g2 p2 ->
  CompFor gu (dPar p1 p2).
Proof.
  intros TS C1 C2 G R ND S.
  pose proof (tEnv_split_SP _ _ _ _ _ _ TS) as SPu.
  destruct (SP_assoc _ _ _ _ _ (SP_comm _ _ _ S) (SP_comm _ _ _ SPu)) as [S1 S2].
  destruct (C1 G _ ND (SP_comm _ _ _ S1)) as [G1 [T1 [E1 [SE1 EX1]]]].
  destruct (SP_assoc _ _ _ _ _ SE1 S2) as [S3 S4].
  assert (ND1 : NoDup (domain G1)) by (rewrite (tc_domain _ _ _ T1); auto).
  destruct (C2 G1 _ ND1 (SP_comm _ _ _ S3)) as [G2 [T2 [E2 [SE2 EX2]]]].
  destruct (SP_assoc _ _ _ _ _ SE2 S4) as [S5 _].
  exists G2; split; [cbn [tc]; rewrite T1; exact T2 |].
  exists (sum E2 E1); split; auto.
  intros n f t Es; unfold sum in Es.
  destruct (E2 n) as [[f2 t2] |] eqn:L2; destruct (E1 n) as [[f1 t1] |] eqn:L1;
    inversion Es; subst. apply exhausted_tsum; eauto.
Qed.

Lemma comp_new p n t gu :
  isMap gu -> In (n, hid, t) gu -> CompFor ((n, vis, t) :: removeEntry n gu) p ->
  CompFor gu (dNu (fst n) (snd n) p).
Proof.
  intros M I IH G R ND S.
  pose proof (lookup_isMap _ _ _ _ M I) as Lgu.
  destruct (SP_A _ _ _ _ _ _ S Lgu) as [f2 [t2 [fg [tg [Ra [LG [FP TS]]]]]]].
  inversion FP; subst f2 fg.
  assert (InG : In n (domain G)) by (eapply lookup_domain; eauto).
  set (R0 := fun m => if pair_eq n m then Some (vis, t2) else R m).
  assert (S0 : SP (fun m => lookup m ((n, vis, t) :: removeEntry n gu)) R0
                  (fun m => lookup m (upd n vis tg G))).
  { intro m; unfold R0; cbn [lookup].
    destruct (pair_eq n m) eqn:E.
    - apply pair_eq_true in E; subst m. rewrite lookup_upd_same by auto.
      exists vis, t, vis, t2; repeat split; auto; constructor.
    - apply pair_eq_false in E.
      rewrite lookup_upd_other by auto. rewrite lookup_removeEntry_other by auto.
      exact (S m). }
  assert (ND0 : NoDup (domain (upd n vis tg G))) by (rewrite domain_upd; auto).
  destruct (IH _ _ ND0 S0) as [G1 [T1 [E1 [SE1 EX1]]]].
  assert (R0n : R0 n = Some (vis, t2)) by (unfold R0; rewrite pair_eq_refl; auto).
  destruct (lookup n G1) as [[f' t'] |] eqn:L1;
    [| destruct (SP_C_none _ _ _ _ SE1 L1); congruence].
  destruct (SP_C _ _ _ _ _ _ SE1 L1) as [fe [te [fr [tr [Ee [Er [FP1 TS1]]]]]]].
  rewrite R0n in Er; inversion Er; subst fr tr.
  apply flag_plus_r_vis in FP1 as [? ?]; subst fe f'.
  assert (InG1 : In n (domain G1)) by (eapply lookup_domain; eauto).
  exists (upd n ill t' G1); split.
  - destruct n as [a1 a2]; cbn [tc fst snd]. rewrite LG; cbv beta iota zeta.
    rewrite T1; cbv beta iota zeta. rewrite L1; reflexivity.
  - exists (fun m => if pair_eq n m then Some (ill, te) else E1 m); split.
    + intro m; cbv beta.
      destruct (pair_eq n m) eqn:E.
      * apply pair_eq_true in E; subst m. rewrite lookup_upd_same by auto.
        exists ill, te, ill, t2; repeat split; auto; constructor.
      * apply pair_eq_false in E as E'. rewrite lookup_upd_other by auto.
        specialize (SE1 m); unfold R0 in SE1; cbv beta in SE1; rewrite E in SE1. exact SE1.
    + intros m f0 t0 Em. destruct (pair_eq n m).
      * inversion Em; subst. eapply EX1; eauto.
      * eapply EX1; eauto.
Qed.

Lemma out_neq (u v : name * name) (gu : typeEnv) m p t t' t2 :
  isMap gu -> In (u, vis, Chan m p t) gu -> In (v, vis, t') gu ->
  type_remove t' t t2 -> u <> v.
Proof.
  intros M Iu Iv [SUB _] E; subst v.
  destruct (M u vis _ vis t' (conj Iu Iv)) as [_ Et]; subst t'.
  eapply type_sub_no_self; eauto.
Qed.

Lemma comp_outl u p t v t' q t1 t2 gu :
  isMap gu ->
  type_remove (Chan lin p t) (Chan lin out t) t1 -> type_remove t' t t2 ->
  In (u, vis, Chan lin p t) gu -> In (v, vis, t') gu ->
  CompFor ((u, vis, t1) :: (v, vis, t2) :: removeEntry v (removeEntry u gu)) q ->
  CompFor gu (dOut (fst u) (snd u) (fst v) (snd v) q).
Proof.
  intros M TR1 TR2 Iu Iv IH G R ND S.
  assert (NE : u <> v) by (eapply out_neq; eauto).
  destruct (SP_A _ _ _ _ _ _ S (lookup_isMap _ _ _ _ M Iu))
    as [fru [tru [fGu [TGu [Ru [LGu [FPu TSu]]]]]]].
  destruct (SP_A _ _ _ _ _ _ S (lookup_isMap _ _ _ _ M Iv))
    as [frv [trv [fGv [TGv [Rv [LGv [FPv TSv]]]]]]].
  apply flag_plus_vis_l in FPu as [? ?]; apply flag_plus_vis_l in FPv as [? ?]; subst.
  destruct (tremove_split_c _ _ _ _ _ (tremove_complete _ _ _ TR1) TSu) as [T1 [RT1 TS1]].
  destruct (tremove_split_c _ _ _ _ _ (tremove_complete _ _ _ TR2) TSv) as [T2 [RT2 TS2]].
  inversion TSu as [| p0 q0 P r0 PP | ]; subst TGu tru r0 p0.
  cbv beta in LGu, LGv.
  assert (InGu : In u (domain G)) by (eapply lookup_domain; eauto).
  assert (InGv : In v (domain G)) by (eapply lookup_domain; eauto).
  assert (ND0 : NoDup (domain (upd v vis T2 (upd u vis T1 G)))) by (rewrite !domain_upd; auto).
  assert (S0 : SP (fun m => lookup m ((u, vis, t1) :: (v, vis, t2) :: removeEntry v (removeEntry u gu)))
                  R (fun m => lookup m (upd v vis T2 (upd u vis T1 G)))).
  { intro m; cbn [lookup].
    destruct (pair_eq u m) eqn:E1.
    - apply pair_eq_true in E1; subst m.
      rewrite lookup_upd_other by auto. rewrite lookup_upd_same by auto.
      exists vis, t1, vis, (Chan lin q0 t); repeat split; auto; constructor.
    - apply pair_eq_false in E1.
      destruct (pair_eq v m) eqn:E2.
      + apply pair_eq_true in E2; subst m.
        rewrite lookup_upd_same by (rewrite domain_upd; auto).
        exists vis, t2, vis, trv; repeat split; auto; constructor.
      + apply pair_eq_false in E2.
        rewrite !lookup_upd_other by auto. rewrite !lookup_removeEntry_other by auto.
        exact (S m). }
  destruct (IH _ _ ND0 S0) as [G' [T' REST]].
  exists G'; split; auto.
  destruct u as [u1 u2], v as [v1 v2]; cbn [tc fst snd].
  rewrite (pair_eq_neq _ _ NE). cbv beta iota zeta.
  rewrite LGu, LGv; cbv beta iota zeta.
  rewrite RT1, RT2; cbv beta iota zeta. exact T'.
Qed.

Lemma comp_outun u p t v t' q t2 gu :
  isMap gu -> (p = io \/ p = out) -> type_remove t' t t2 ->
  In (u, vis, Chan un p t) gu -> In (v, vis, t') gu ->
  CompFor ((v, vis, t2) :: removeEntry v gu) q ->
  CompFor gu (dOut (fst u) (snd u) (fst v) (snd v) q).
Proof.
  intros M P TR2 Iu Iv IH G R ND S.
  assert (NE : u <> v) by (eapply out_neq; eauto).
  destruct (SP_A _ _ _ _ _ _ S (lookup_isMap _ _ _ _ M Iu))
    as [fru [tru [fGu [TGu [Ru [LGu [FPu TSu]]]]]]].
  destruct (SP_A _ _ _ _ _ _ S (lookup_isMap _ _ _ _ M Iv))
    as [frv [trv [fGv [TGv [Rv [LGv [FPv TSv]]]]]]].
  apply flag_plus_vis_l in FPu as [? ?]; apply flag_plus_vis_l in FPv as [? ?]; subst.
  destruct (tremove_split_c _ _ _ _ _ (tremove_complete _ _ _ TR2) TSv) as [T2 [RT2 TS2]].
  inversion TSu; subst TGu tru.
  cbv beta in LGu, LGv.
  assert (InGv : In v (domain G)) by (eapply lookup_domain; eauto).
  assert (ND0 : NoDup (domain (upd v vis T2 G))) by (rewrite !domain_upd; auto).
  assert (S0 : SP (fun m => lookup m ((v, vis, t2) :: removeEntry v gu))
                  R (fun m => lookup m (upd v vis T2 G))).
  { intro m; cbn [lookup].
    destruct (pair_eq v m) eqn:E2.
    - apply pair_eq_true in E2; subst m.
      rewrite lookup_upd_same by auto.
      exists vis, t2, vis, trv; repeat split; auto; constructor.
    - apply pair_eq_false in E2.
      rewrite !lookup_upd_other by auto. rewrite !lookup_removeEntry_other by auto.
      exact (S m). }
  destruct (IH _ _ ND0 S0) as [G' [T' REST]].
  exists G'; split; auto.
  assert (CO : can_out p = true) by (destruct P; subst; auto).
  destruct u as [u1 u2], v as [v1 v2]; cbn [tc fst snd].
  rewrite (pair_eq_neq _ _ NE). cbv beta iota zeta.
  rewrite LGu, LGv; cbv beta iota zeta.
  rewrite CO; cbv beta iota zeta.
  rewrite RT2; cbv beta iota zeta. exact T'.
Qed.

Definition EXf (E : Env) := forall n f t, E n = Some (f, t) -> exhausted t = true.

(** The body of an input, under the bound name [x]. *)
Lemma comp_close x t gb gu0 G1 R q :
  ~ In x (domain G1) -> NoDup (domain G1) ->
  (forall m, lookup m gu0 = if pair_eq x m then Some (vis, t) else lookup m gb) ->
  SP (fun m => lookup m gb) R (fun m => lookup m G1) ->
  CompFor gu0 q ->
  exists G'' ty, tc ((x, vis, t) :: G1) q = Some ((x, vis, ty) :: G'') /\
                 exhausted ty = true /\ domain G'' = domain G1 /\
                 exists E, SP E R (fun m => lookup m G'') /\ EXf E.
Proof.
  intros NI ND Hgu S1 IH.
  set (R0 := fun m => if pair_eq x m then Some (vis, unitT t) else R m).
  assert (S0 : SP (fun m => lookup m gu0) R0 (fun m => lookup m ((x, vis, t) :: G1))).
  { intro m; cbv beta; rewrite Hgu; unfold R0; cbn [lookup].
    destruct (pair_eq x m) eqn:E.
    - exists vis, t, vis, (unitT t); repeat split; auto using tsplit_unitT; constructor.
    - exact (S1 m). }
  assert (ND0 : NoDup (domain ((x, vis, t) :: G1))) by (simpl; constructor; auto).
  destruct (IH _ _ ND0 S0) as [G' [T' [E1 [SE1 EX1]]]].
  pose proof (tc_domain _ _ _ T') as D.
  destruct G' as [| [[y fy] ty] G'']; simpl in D; inversion D as [[Ey D']]; subst y.
  pose proof (SE1 x) as SEx; cbn [lookup] in SEx; rewrite pair_eq_refl in SEx.
  destruct SEx as [fe [te [fr [tr [Ee [Er [FP TS]]]]]]].
  unfold R0 in Er; rewrite pair_eq_refl in Er; inversion Er; subst fr tr.
  apply flag_plus_r_vis in FP as [? ?]; subst fe fy.
  assert (Ety : exhausted ty = true)
    by (eapply exhausted_split; [eapply EX1; eauto | apply exhausted_unitT | exact TS]).
  exists G'', ty; repeat split; auto.
  exists (fun m => if pair_eq x m then None else E1 m); split.
  - intro m; cbv beta.
    destruct (pair_eq x m) eqn:E.
    + apply pair_eq_true in E; subst m.
      rewrite (lookup_none x G'') by (rewrite D'; auto).
      split; auto.
      destruct (SP_C_none _ _ _ x S1 (lookup_none x G1 NI)); auto.
    + specialize (SE1 m); cbn [lookup] in SE1; unfold R0 in SE1; rewrite E in SE1.
      exact SE1.
  - intros m f0 t0 Em; destruct (pair_eq x m); [discriminate | eauto].
Qed.

Lemma fresh_SP x gu R G :
  SP (fun n => lookup n gu) R (fun n => lookup n G) ->
  ~ In x (domain gu) -> snd x < max (domain gu) ->
  fresh x G = true /\ ~ In x (domain G).
Proof.
  intros S NI LT.
  pose proof (SP_domain _ _ _ S) as IFF.
  assert (NIG : ~ In x (domain G)) by (intro I; apply NI, IFF, I).
  split; auto.
  unfold fresh; rewrite not_In_inB by auto; simpl.
  rewrite <- (max_eq _ _ IFF). apply Nat.ltb_lt; auto.
Qed.

Lemma comp_inl u p t x q t1 gu :
  isMap gu ->
  type_remove (Chan lin p t) (Chan lin inp t) t1 ->
  In (u, vis, Chan lin p t) gu ->
  ~ In x (domain gu) -> snd x < max (domain gu) ->
  CompFor ((u, vis, t1) :: (x, vis, t) :: removeEntry u gu) q ->
  CompFor gu (dInp (fst u) (snd u) (fst x) (snd x) q).
Proof.
  intros M TR1 Iu NI LT IH G R ND S.
  destruct (fresh_SP _ _ _ _ S NI LT) as [F NIG].
  pose proof (lookup_isMap _ _ _ _ M Iu) as Lu.
  assert (Iud : In u (domain gu)) by (eapply lookup_domain; eauto).
  destruct (SP_A _ _ _ _ _ _ S Lu) as [fru [tru [fGu [TGu [Ru [LGu [FPu TSu]]]]]]].
  apply flag_plus_vis_l in FPu as [? ?]; subst.
  destruct (tremove_split_c _ _ _ _ _ (tremove_complete _ _ _ TR1) TSu) as [T1 [RT1 TS1]].
  inversion TSu as [| p0 q0 P r0 PP | ]; subst TGu tru r0 p0.
  cbv beta in LGu.
  assert (InGu : In u (domain G)) by (eapply lookup_domain; eauto).
  assert (Hgu : forall m, lookup m ((u, vis, t1) :: (x, vis, t) :: removeEntry u gu) =
                     if pair_eq x m then Some (vis, t)
                     else lookup m ((u, vis, t1) :: removeEntry u gu)).
  { intro m; cbn [lookup].
    destruct (pair_eq u m) eqn:E1; destruct (pair_eq x m) eqn:E2; auto.
    apply pair_eq_true in E1; apply pair_eq_true in E2; subst. contradiction. }
  assert (S1 : SP (fun m => lookup m ((u, vis, t1) :: removeEntry u gu)) R
                  (fun m => lookup m (upd u vis T1 G))).
  { intro m; cbn [lookup].
    destruct (pair_eq u m) eqn:E1.
    - apply pair_eq_true in E1; subst m. rewrite lookup_upd_same by auto.
      exists vis, t1, vis, (Chan lin q0 t); repeat split; auto; constructor.
    - apply pair_eq_false in E1.
      rewrite lookup_upd_other by auto. rewrite lookup_removeEntry_other by auto.
      exact (S m). }
  destruct (comp_close x t _ _ (upd u vis T1 G) R q
              ltac:(rewrite domain_upd; auto) ltac:(rewrite domain_upd; auto) Hgu S1 IH)
    as [G'' [ty [T' [Ety [D' REST]]]]].
  exists G''; split; auto.
  destruct u as [u1 u2], x as [x1 x2]; cbn [tc fst snd].
  rewrite F; cbn [negb]; cbv beta iota zeta.
  rewrite LGu; cbv beta iota zeta.
  rewrite RT1; cbv beta iota zeta.
  rewrite T'; simpl. rewrite pair_eq_refl, Ety; reflexivity.
Qed.

Lemma comp_inun u p t x q gu :
  isMap gu -> (p = io \/ p = inp) ->
  In (u, vis, Chan un p t) gu ->
  ~ In x (domain gu) -> snd x < max (domain gu) ->
  CompFor ((x, vis, t) :: gu) q ->
  CompFor gu (dInp (fst u) (snd u) (fst x) (snd x) q).
Proof.
  intros M P Iu NI LT IH G R ND S.
  destruct (fresh_SP _ _ _ _ S NI LT) as [F NIG].
  pose proof (lookup_isMap _ _ _ _ M Iu) as Lu.
  destruct (SP_A _ _ _ _ _ _ S Lu) as [fru [tru [fGu [TGu [Ru [LGu [FPu TSu]]]]]]].
  apply flag_plus_vis_l in FPu as [? ?]; subst.
  inversion TSu; subst TGu tru.
  cbv beta in LGu.
  destruct (comp_close x t gu ((x, vis, t) :: gu) G R q NIG ND (fun m => eq_refl) S IH)
    as [G'' [ty [T' [Ety [D' REST]]]]].
  exists G''; split; auto.
  assert (CI : can_inp p = true) by (destruct P; subst; auto).
  destruct u as [u1 u2], x as [x1 x2]; cbn [tc fst snd].
  rewrite F; cbn [negb]; cbv beta iota zeta.
  rewrite LGu; cbv beta iota zeta.
  rewrite CI; cbv beta iota zeta.
  rewrite T'; simpl. rewrite pair_eq_refl, Ety; reflexivity.
Qed.

Lemma bang_unch gu G G'' E R pf2 :
  cons (vis_proj gu ++ ill_proj gu) pf2 ->
  SP (fun n => lookup n gu) R (fun n => lookup n G) ->
  SP E R (fun n => lookup n G'') -> EXf E -> HP G G'' ->
  forall n f t f' t', lookup n G = Some (f, t) -> lookup n G'' = Some (f', t') ->
                      (f = f' /\ t = t') \/ (f = hid /\ f' = ill).
Proof.
  intros C S1 S2 EX H n f t f' t' L L'.
  destruct (H n) as [Ha [Hb Hc]].
  destruct f.
  - destruct (Ha t L) as [L2 | [t2 L2]]; rewrite L' in L2; inversion L2; subst; auto.
  - assert (f' <> hid) by (intro; subst; apply Hc in L'; congruence).
    destruct (SP_C _ _ _ _ _ _ S1 L) as [f1 [t1 [f2 [t2 [A [B [FP TS]]]]]]].
    destruct (SP_C _ _ _ _ _ _ S2 L') as [f3 [t3 [f4 [t4 [A' [B' [FP' TS']]]]]]].
    cbv beta in A; rewrite B in B'; inversion B'; subst f4 t4.
    assert (Et1 : exhausted t1 = true).
    { inversion FP; subst. eapply cons_exhausted_in; [exact C |].
      apply in_or_app; right; apply ill_proj_intro, lookup_In; eauto. }
    inversion FP; subst; inversion FP'; subst; try congruence.
    left; split; auto.
    rewrite <- (tsplit_exhausted_l _ _ _ Et1 TS).
    apply (tsplit_exhausted_l _ _ _ (EX _ _ _ A') TS').
  - assert (f' <> hid) by (intro; subst; apply Hc in L'; congruence).
    destruct (SP_C _ _ _ _ _ _ S1 L) as [f1 [t1 [f2 [t2 [A [B [FP TS]]]]]]].
    destruct (SP_C _ _ _ _ _ _ S2 L') as [f3 [t3 [f4 [t4 [A' [B' [FP' TS']]]]]]].
    cbv beta in A; rewrite B in B'; inversion B'; subst f4 t4.
    assert (Et1 : exhausted t1 = true).
    { inversion FP; subst. eapply cons_exhausted_in; [exact C |].
      apply in_or_app; left; apply vis_proj_intro, lookup_In; eauto. }
    inversion FP; subst; inversion FP'; subst; try congruence.
    left; split; auto.
    rewrite <- (tsplit_exhausted_l _ _ _ Et1 TS).
    apply (tsplit_exhausted_l _ _ _ (EX _ _ _ A') TS').
Qed.

Lemma comp_bang u p t x q gu pf2 :
  isMap gu -> (p = io \/ p = inp) ->
  In (u, vis, Chan un p t) gu ->
  ~ In x (domain gu) -> snd x < max (domain gu) ->
  cons (vis_proj gu ++ ill_proj gu) pf2 ->
  CompFor ((x, vis, t) :: gu) q ->
  CompFor gu (dBang (fst u) (snd u) (fst x) (snd x) q).
Proof.
  intros M P Iu NI LT C IH G R ND S.
  destruct (fresh_SP _ _ _ _ S NI LT) as [F NIG].
  pose proof (lookup_isMap _ _ _ _ M Iu) as Lu.
  destruct (SP_A _ _ _ _ _ _ S Lu) as [fru [tru [fGu [TGu [Ru [LGu [FPu TSu]]]]]]].
  apply flag_plus_vis_l in FPu as [? ?]; subst.
  inversion TSu; subst TGu tru.
  cbv beta in LGu.
  destruct (comp_close x t gu ((x, vis, t) :: gu) G R q NIG ND (fun m => eq_refl) S IH)
    as [G'' [ty [T' [Ety [D' [E [SE EX]]]]]]].
  assert (HPG : HP G G'').
  { eapply HP_cons; [exact NIG | exact D' |].
    eapply tc_hid; [exact T' | simpl; constructor; auto]. }
  assert (U : unchanged G G'' = true).
  { apply unchanged_intro; auto.
    intros n f t0 f' t' L L'. eapply bang_unch; eauto. }
  exists G''; split; [| exists E; auto].
  assert (CI : can_inp p = true) by (destruct P; subst; auto).
  destruct u as [u1 u2], x as [x1 x2]; cbn [tc fst snd].
  rewrite F; cbn [negb]; cbv beta iota zeta.
  rewrite LGu; cbv beta iota zeta.
  rewrite CI; cbv beta iota zeta.
  rewrite T'; simpl. rewrite pair_eq_refl, Ety; simpl. rewrite U; reflexivity.
Qed.

Theorem tc_complete g pf p : typeCheck g pf p -> CompFor g p.
Proof.
  induction 1.
  - eapply comp_nil; eauto.
  - eapply comp_new; eauto.
  - eapply comp_par; eauto.
  - eapply comp_outl; eauto.
  - eapply comp_outun; eauto.
  - eapply comp_inl; eauto.
  - eapply comp_inun; eauto.
  - eapply comp_bang; eauto.
Qed.

Lemma flag_plus_unitF f : flag_plus f (unitF f) f.
Proof. destruct f; constructor. Qed.

(** ** Completeness of the type checker *)

Theorem algTypeCheck_complete g pf p :
  NoDup (domain g) -> typeCheck g pf p -> algTypeCheck g p = true.
Proof.
  intros ND T.
  set (R := fun n => match lookup n g with
                     | Some (f, t) => Some (unitF f, unitT t)
                     | None => None
                     end).
  assert (S : SP (fun n => lookup n g) R (fun n => lookup n g)).
  { intro n; unfold R; cbv beta.
    destruct (lookup n g) as [[f t] |]; auto.
    exists f, t, (unitF f), (unitT t); repeat split; auto using flag_plus_unitF, tsplit_unitT. }
  destruct (tc_complete _ _ _ T g R ND S) as [G' [TG [E [SE EX]]]].
  unfold algTypeCheck; rewrite (pf_gen _ ND), TG; simpl.
  assert (ND' : NoDup (domain G')) by (rewrite (tc_domain _ _ _ TG); auto).
  unfold consB; apply forallb_forall; intros [[n f] t] I.
  pose proof (lookup_isMap _ _ _ _ (isMap_nodup _ ND') I) as L.
  destruct (SP_C _ _ _ _ _ _ SE L) as [f1 [t1 [f2 [t2 [A [B [_ TS]]]]]]].
  unfold R in B; destruct (lookup n g) as [[f0 t0] |]; inversion B; subst.
  eapply exhausted_split; [eapply EX; eauto | apply exhausted_unitT | exact TS].
Qed.

(** The checker decides the type system. *)
Corollary algTypeCheck_correct g pf p :
  NoDup (domain g) -> (algTypeCheck g p = true <-> typeCheck g pf p).
Proof.
  intro ND; split; [apply algTypeCheck_sound | apply algTypeCheck_complete; auto].
Qed.

