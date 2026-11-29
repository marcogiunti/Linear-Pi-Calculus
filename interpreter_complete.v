(** Completeness of the interpreter [elts] (interpreter.v) w.r.t. the
    full LTS [lts] (semantics.v): every transition of [lts] is computed by
    [elts] for some schedule and tau payload, provided the secret labels of
    the process are positive, distinct, and in the domain of the
    environment.  These side conditions are those that [elts] checks in its
    [hide] branches (the [max] check follows from the inclusion), and are
    the ones of [split_not_exists_lts].  The tau payload is [None] for
    input and output actions. *)
Require Import
  Bool List Lia PeanoNat
  Domain RemoveEntry
  header operations pi_syntax
  pairEq type_system
  semantics
  split_operations_4
  lts_no_dup
  proposition27
  operations
  par_equiv
  type_operations_1
  disjoint_newEntries
  interpreter.
Require Import CpdtTactics LibTactics.
Require Import Coq.Program.Equality.

Import ListNotations.

(** * Converses of the boolean checks used by [elts] *)

Lemma type_not_cyclic : forall t m p, t <> Chan m p t.
Proof.
  induction t; introv EQ; inversion EQ; subst; eapply IHt; eauto.
Qed.

Lemma type_eq_refl t : type_eq t t = true.
Proof. eapply type_eq_eq; auto. Qed.

Lemma typeEnv_eq_refl g : typeEnv_eq g g = true.
Proof. eapply typeEnv_eq_eq; auto. Qed.

Lemma tplus_complete t1 t2 t :
  type_plus t1 t2 t -> tplus t1 t2 = Some t.
Proof.
  introv TP; inversion TP; subst; simpl;
    try rewrite type_eq_refl; auto.
  match goal with H : pol_plus _ _ _ |- _ => inversion H; subst end;
    try destruct p; reflexivity.
Qed.

Lemma tremove_complete t1 t2 t :
  type_remove t1 t2 t -> tremove t1 t2 = Some t.
Proof.
  introv (_ & TP & UN).
  inversion TP; subst; simpl; try rewrite type_eq_refl; auto.
  - match goal with H : pol_plus _ _ _ |- _ => inversion H; subst end;
      try destruct p; reflexivity.
  - assert (EQ : Chan un p2 t0 = Chan un (pol_cup p1 p2) t0)
      by (eapply UN; eexists; eexists; eauto).
    inversion EQ as [EQ2]; rewrite <- EQ2.
    destruct p1, p2; simpl in *; try discriminate; reflexivity.
Qed.

Lemma InB_complete g x f t :
  NoDup (domain g) -> In (x, f, t) g -> InB x g = ((f, t), true).
Proof.
  introv ND IN; eapply in_implies_InB; eauto using no_dup_isMap.
Qed.

Lemma In_unique g x f1 t1 f2 t2 :
  NoDup (domain g) -> In (x, f1, t1) g -> In (x, f2, t2) g ->
  f1 = f2 /\ t1 = t2.
Proof.
  introv ND IN1 IN2.
  eapply InB_complete in IN1; eapply InB_complete in IN2; eauto.
  rewrite IN1 in IN2; inversion IN2; auto.
Qed.

Lemma inclB_complete l1 l2 : incl l1 l2 -> inclB l1 l2 = true.
Proof.
  induction l1; introv INC; simpl; auto.
  rewrite in_inB, IHl1; eauto using incl_cons_inv.
  eapply incl_cons_inv in INC; tauto.
Qed.

Lemma posB_complete l : pos l -> posB l = true.
Proof.
  induction l as [| [x1 x2] tl IH]; introv POS; simpl; auto.
  rewrite IH by (eapply pos_cons; eauto).
  assert (x2 > 0) by (eapply POS; left; eauto).
  rewrite andb_true_r; eapply Nat.ltb_lt; lia.
Qed.

Lemma nodupb_complete l : NoDup l -> nodupb l = true.
Proof.
  induction 1; simpl; auto.
  rewrite IHNoDup, andb_true_r, negb_true_iff.
  case_eq (inB x l); intros K; auto.
  eapply inB_In in K; contradiction.
Qed.

Lemma le_max x l : In x l -> snd x <= max l.
Proof.
  induction l as [| [y1 y2] tl IH]; introv IN; inversion IN; subst; simpl;
    destruct (Nat.ltb_spec y2 (max tl)); simpl; try lia;
    specialize (IH H); lia.
Qed.

Lemma max_le l n : (forall x, In x l -> snd x <= n) -> max l <= n.
Proof.
  induction l as [| [y1 y2] tl IH]; introv H; simpl; try lia.
  assert (y2 <= n) by (eapply (H (y1, y2)); left; auto).
  assert (max tl <= n) by (eapply IH; intros; eapply H; right; auto).
  destruct (y2 <? max tl); lia.
Qed.

Lemma max_incl l1 l2 : incl l1 l2 -> max l1 <= max l2.
Proof.
  introv INC; eapply max_le; intros; eapply le_max; eauto.
Qed.

Lemma pair_eq_false a b : a <> b -> pair_eq a b = false.
Proof. eapply pairEq_neq. Qed.

Lemma pair_eq_refl a : pair_eq a a = true.
Proof. eapply pairEq_eq; auto. Qed.

Lemma flag_eq_hid_false f : f <> hid -> flag_eq f hid = false.
Proof. destruct f; simpl; congruence. Qed.

(** * Domains of the environments in the premises of [lts] *)

Lemma incl_domain_cons_removeEntry g x f t :
  incl (domain g) (domain ((x, f, t) :: removeEntry x g)).
Proof.
  induction g as [| [[y fy] ty] tl IH]; simpl; intros z IN; [tauto |].
  case_eq (pair_eq y x); intros EQ.
  - eapply pairEq_eq in EQ; subst.
    destruct IN as [-> | IN]; [left; auto | right; auto].
  - simpl. destruct IN as [-> | IN]; [right; left; auto |].
    eapply IH in IN; simpl in IN; tauto.
Qed.

Lemma incl_domain_cons2_removeEntry g x fx tx y fy ty :
  incl (domain g)
       (domain ((x, fx, tx) :: (y, fy, ty) :: removeEntry x (removeEntry y g))).
Proof.
  intros z IN.
  eapply (incl_domain_cons_removeEntry g y fy ty) in IN.
  simpl in IN; destruct IN as [-> | IN]; [simpl; tauto |].
  eapply (incl_domain_cons_removeEntry _ x fx tx) in IN; simpl in *; tauto.
Qed.

(** * Invariant on secret labels *)

Definition elts_inv g p :=
  incl (secLabs p) (domain g) /\ pos (secLabs p) /\ NoDup (secLabs p).

Lemma elts_inv_domain g g' p :
  incl (domain g) (domain g') -> elts_inv g p -> elts_inv g' p.
Proof.
  unfold elts_inv; intuition; eapply incl_tran; eauto.
Qed.

Lemma elts_inv_parL g p q : elts_inv g (dPar p q) -> elts_inv g p.
Proof.
  unfold elts_inv; simpl; introv (INC & POS & ND).
  eapply no_dup_iff in ND as (ND1 & ND2 & _).
  split; [| split].
  - eapply incl_tran; [eapply incl_appr, incl_refl | exact INC].
  - eapply incl_pos; [eapply incl_appr, incl_refl | exact POS].
  - exact ND2.
Qed.

Lemma elts_inv_parR g p q : elts_inv g (dPar p q) -> elts_inv g q.
Proof.
  unfold elts_inv; simpl; introv (INC & POS & ND).
  eapply no_dup_iff in ND as (ND1 & ND2 & _).
  split; [| split].
  - eapply incl_tran; [eapply incl_appl, incl_refl | exact INC].
  - eapply incl_pos; [eapply incl_appl, incl_refl | exact POS].
  - exact ND1.
Qed.

Lemma elts_inv_nu g b1 b2 p : elts_inv g (dNu b1 b2 p) -> elts_inv g p.
Proof.
  unfold elts_inv; simpl; introv (INC & POS & ND).
  eapply no_dup_iff in ND as (ND1 & ND2 & _).
  split; [| split].
  - eapply incl_tran; [eapply incl_appl, incl_refl | exact INC].
  - eapply incl_pos; [eapply incl_appl, incl_refl | exact POS].
  - exact ND1.
Qed.

Lemma elts_inv_guard g p :
  NoDup (domain g) -> elts_inv g p ->
  inclB (secLabs p) (domain g) && posB (secLabs p) && nodupb (secLabs p)
  && (max (secLabs p) <=? max (domain g)) = true.
Proof.
  introv ND (INC & POS & NDS).
  rewrite inclB_complete, posB_complete, nodupb_complete; auto; simpl.
  eapply Nat.leb_le, max_incl; auto.
Qed.

Lemma lts_no_dup_inv g p a g' p' pf :
  lts g p a g' p' pf -> elts_inv g p -> NoDup (domain g').
Proof.
  introv LTS (INC & POS & NDS).
  eapply lts_no_dup_full; eauto.
  eapply incl_incl2; eauto.
Qed.

(** * Outputs never carry their own subject *)

Lemma lts_out_neq g p a1 a2 b1 b2 g' p' pf :
  lts g p (aOut a1 a2 b1 b2) g' p' pf -> (a1, a2) <> (b1, b2).
Proof.
  introv LTS; dependent induction LTS; eauto; introv EQ; inversion EQ; subst.
  - match goal with
    | H1 : In (?x, _, _) g, H2 : In (?x, _, _) g |- _ =>
        destruct (In_unique _ _ _ _ _ _ pf H1 H2); subst
    end.
    match goal with H : type_remove _ _ _ |- _ => destruct H as (_ & TP & _) end.
    inversion TP; subst; eapply type_not_cyclic; eauto.
  - match goal with
    | H1 : In (?x, _, _) g, H2 : In (?x, _, _) g |- _ =>
        destruct (In_unique _ _ _ _ _ _ pf H1 H2); subst
    end.
    match goal with H : type_remove _ _ _ |- _ => destruct H as (_ & TP & _) end.
    inversion TP; subst; eapply type_not_cyclic; eauto.
Qed.

(** * Completeness *)

Lemma nodupB_irr g (e1 e2 : nodupB g = true) : e1 = e2.
Proof. eapply Eqdep_dec.UIP_dec, bool_dec. Qed.

Lemma elts_any g p a tau s r (e0 : nodupB g = true) :
  elts g p a tau s e0 = r -> forall e, elts g p a tau s e = r.
Proof. intros EL e; rewrite (nodupB_irr _ e e0); auto. Qed.

Definition notTau a :=
  match a with aTau _ _ => False | _ => True end.

Lemma domain_flag h1 h2 b f1 f2 (t : piType) :
  domain (h1 ++ (b, f1, t) :: h2) = domain (h1 ++ (b, f2, t) :: h2).
Proof. rewrite !domain_distr; reflexivity. Qed.

Lemma In_mid h1 h2 (x : name * name * flag * piType) : In x (h1 ++ x :: h2).
Proof. eapply in_or_app; right; left; auto. Qed.

Local Arguments pair_eq : simpl never.
Local Arguments InB : simpl never.
Local Arguments tremove : simpl never.
Local Arguments tplus : simpl never.
Local Arguments typeEnv_eq : simpl never.
Local Arguments type_eq : simpl never.
Local Arguments flag_eq : simpl never.
Local Arguments removeEntry : simpl never.
Local Arguments secLabs : simpl never.
Local Arguments domain : simpl never.
Local Arguments max : simpl never.
Local Arguments inclB : simpl never.
Local Arguments posB : simpl never.
Local Arguments nodupb : simpl never.
Local Arguments changeVis : simpl never.
Local Arguments changeHid : simpl never.
Local Arguments newEntries : simpl never.
Local Arguments dep_relabel : simpl never.
Local Arguments pmap : simpl never.

(* Instantiate an induction hypothesis on a premise whose environment has
   no duplicates ([ND]), for any proof that [elts] passes to it. *)
Ltac inv_sub INV :=
  first [ exact INV
        | (eapply elts_inv_parL; exact INV)
        | (eapply elts_inv_parR; exact INV)
        | (eapply elts_inv_nu; exact INV) ].

Ltac inv_solve g INV :=
  first [ inv_sub INV
        | (eapply elts_inv_domain with (g := g);
           [ first [ eapply incl_domain_cons2_removeEntry
                   | eapply incl_domain_cons_removeEntry
                   | (subst g; rewrite domain_flag; eapply incl_refl) ]
           | inv_sub INV ]) ].

(* Instantiate an induction hypothesis on a premise whose environment has
   no duplicates ([ND]); the result holds for any proof passed to [elts]. *)
Ltac use_ih IH ND g INV EL SC :=
  let T := fresh "T" in
  edestruct (IH (pf_gen _ ND)) as (?tau & SC & EL & T); [ inv_solve g INV | ];
  first [ specialize (T I); subst | idtac ];
  let EL' := fresh EL in
  pose proof (elts_any _ _ _ _ _ _ _ EL) as EL'; clear EL; rename EL' into EL.

Ltac inB_rw :=
  repeat match goal with
  | ND : NoDup (domain ?g), H : In (?x, ?f, ?t) ?g |- context [InB ?x ?g] =>
      rewrite (InB_complete g x f t ND H)
  end.

Ltac finish :=
  repeat first
    [ rewrite typeEnv_eq_refl | rewrite type_eq_refl
    | rewrite pair_eq_refl ];
  simpl; try reflexivity.

Lemma pair_eq_false_sym a b : a <> b -> pair_eq b a = false.
Proof. intros; eapply pair_eq_false; congruence. Qed.

(* Communication: [EL1]/[EL2] are the instantiated induction hypotheses. *)
Ltac comm EL1 EL2 :=
  simpl; destruct nat_pair_eq_dec; [contradiction |];
  inB_rw; simpl;
  match goal with TR : type_remove _ _ _ |- _ =>
    rewrite (tremove_complete _ _ _ TR) end; simpl;
  rewrite EL1, EL2; simpl; inB_rw; simpl; finish.

Ltac comm_case :=
  match goal with
  | H2 : lts _ _ (aOut _ _ ?x1 ?x2) _ _ ?pf1, H3 : lts _ _ (aIn _ _ _ _) ?g3 _ ?pf2,
    IH1 : context [elts _ _ (aOut _ _ _ _) _ _ _],
    IH2 : context [elts _ _ (aIn _ _ _ _) _ _ _],
    INV : elts_inv ?g _ |- _ =>
      let EL1 := fresh "EL1" in let EL2 := fresh "EL2" in
      let sc1 := fresh "sc1" in let sc2 := fresh "sc2" in
      pose proof (lts_out_neq _ _ _ _ _ _ _ _ _ H2);
      use_ih IH1 pf1 g INV EL1 sc1;
      use_ih IH2 pf2 g INV EL2 sc2;
      try (assert (NoDup (domain g3))
             by (eapply lts_no_dup_inv; [eexact H3 | inv_solve g INV]));
      first [ exists (Some (x1, x2)) (SComL sc1 sc2); split; [comm EL1 EL2 | simpl; tauto]
            | exists (Some (x1, x2)) (SComR sc1 sc2); split; [comm EL1 EL2 | simpl; tauto] ]
  end.

Lemma elts_complete_gen g p a g' p' pf :
  lts g p a g' p' pf ->
  forall pfb, elts_inv g p ->
  exists tau_arg s,
    elts g p a tau_arg s pfb = Some (g', p') /\
    (notTau a -> tau_arg = None).
Proof.
  induction 1; intros pfb INV;
    repeat match goal with x := _ |- _ => subst x end.
  - (* parL *)
    destruct (IHlts pfb (elts_inv_parL _ _ _ INV)) as (tau & s & EL & T).
    exists tau (SParL s); destruct a; simpl; rewrite EL; auto.
  - (* lOut *)
    exists (@None (name * name)) SLeaf; split; auto; simpl.
    rewrite !pair_eq_refl; simpl; inB_rw; simpl.
    rewrite (tremove_complete _ _ _ H); reflexivity.
  - (* uOut *)
    exists (@None (name * name)) SLeaf; split; auto; simpl.
    rewrite !pair_eq_refl; simpl; inB_rw; simpl.
    destruct H; subst; simpl; rewrite (tremove_complete _ _ _ H0); reflexivity.
  - (* lIn *)
    exists (@None (name * name)) SLeaf; split; auto; simpl.
    rewrite pair_eq_refl; simpl; inB_rw; simpl.
    rewrite flag_eq_hid_false, (tplus_complete _ _ _ H); auto.
  - (* uIn *)
    exists (@None (name * name)) SLeaf; split; auto; simpl.
    rewrite pair_eq_refl; simpl; inB_rw; simpl.
    rewrite flag_eq_hid_false by auto.
    destruct H; subst; simpl; rewrite (tplus_complete _ _ _ H0); reflexivity.
  - (* uRin *)
    exists (@None (name * name)) SLeaf; split; auto; simpl.
    rewrite pair_eq_refl; simpl; inB_rw; simpl.
    rewrite flag_eq_hid_false by auto.
    destruct H; subst; simpl; rewrite (tplus_complete _ _ _ H0);
      rewrite (dep_relabel_rewrite_pf p g (gen_pf g pfb) pf); reflexivity.
  - (* lcomL *) comm_case.
  - (* lclsL *) comm_case.
  - (* ucomL *) comm_case.
  - (* uclsL *) comm_case.
  - (* open *)
    pose proof (lts_out_neq _ _ _ _ _ _ _ _ _ H0) as NEQ.
    use_ih IHlts pf1 g INV EL sc.
    exists (@None (name * name)) sc; split; auto; simpl.
    rewrite (pair_eq_false_sym _ _ NEQ), pair_eq_refl; simpl.
    inB_rw; simpl; rewrite EL; reflexivity.
  - (* hide *)
    assert (INV' : elts_inv (h1 ++ (b1, b2, vis, t) :: h2) p).
    { eapply elts_inv_domain with (g := g); [| eapply elts_inv_nu; exact INV].
      rewrite H1, (domain_flag h1 h2 (b1, b2) hid vis); apply incl_refl. }
    assert (NDg2 : NoDup (domain (h' ++ (b1, b2, vis, t') :: h'')))
      by (eapply lts_no_dup_inv; [eexact H | exact INV']).
    assert (INB : In (b1, b2, hid, t) g) by (rewrite H1; apply In_mid).
    assert (INB2 : In (b1, b2, vis, t') (h' ++ (b1, b2, vis, t') :: h''))
      by apply In_mid.
    assert (CV : changeVis (b1, b2) g = h1 ++ (b1, b2, vis, t) :: h2)
      by (eapply changeVis_app; eauto).
    assert (CH : changeHid (b1, b2) (h' ++ (b1, b2, vis, t') :: h'')
                 = h' ++ (b1, b2, hid, t') :: h'')
      by (eapply changeHid_app; eauto).
    pose proof (elts_inv_guard _ _ pf INV) as GUARD.
    destruct a; use_ih IHlts pf1 g INV' EL sc;
      rewrite <- CV in EL;
      [ exists (@None (name * name)) sc; split; auto
      | exists (@None (name * name)) sc; split; auto
      | exists tau sc; split; [| simpl; tauto] ];
      simpl;
      try (destruct H0 as (NA & NC);
           rewrite (pair_eq_false_sym _ _ NA), (pair_eq_false_sym _ _ NC); simpl);
      inB_rw; simpl; rewrite GUARD; simpl; rewrite EL; simpl;
      inB_rw; simpl; rewrite CH; reflexivity.
  - (* parR *)
    destruct (IHlts pfb (elts_inv_parR _ _ _ INV)) as (tau & s & EL & T).
    exists tau (SParR s); destruct a; simpl; rewrite EL; auto.
  - (* lcomR *) comm_case.
  - (* lclsR *) comm_case.
  - (* ucomR *) comm_case.
  - (* uclsR *) comm_case.
Qed.

(** Completeness of the interpreter *)
Theorem elts_complete g p act d q pf (pfb : nodupB g = true) :
  lts g p act d q pf ->
  incl (secLabs p) (domain g) -> sl_pos p -> NoDup (secLabs p) ->
  exists tau_arg s, elts g p act tau_arg s pfb = Some (d, q).
Proof.
  introv LTS INC POS ND.
  edestruct elts_complete_gen as (tau & s & EL & _); eauto.
  unfold elts_inv; eauto.
Qed.
