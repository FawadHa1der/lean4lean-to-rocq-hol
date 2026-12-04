(* SPDX-License-Identifier: Apache-2.0
   Copyright 2026 Fawad Haider.

   Non-vacuity counterexample and constructive preservation of
   `DefEqInjectivity` (`PatternConfluence.v`) across declaration extensions:
   - Explicit counterexample `not_all_VEnvWF_DefEqInjectivity`:
     `~ (forall env, VEnvWF env -> DefEqInjectivity env)` via a well-formed
     `VDefEq` equating `VSort VLZero` with `VForallE (VSort VLZero) (VSort VLZero)`
     at type `VSort (VLSucc VLZero)`.
   - Unconditional preservation `DefEqInjectivity_add_def` of ALL 4 fields of
     `DefEqInjectivity` under `venv_add_const` + `venv_add_defeq (vdef_to_defeq dv)`
     via syntactic delta-unfolding `vunfold_const` and 1-step `VHTSt_defeq`
     stratified-depth alignment.
   - Unconditional preservation `DefEqInjectivity_add_const` of ALL 4 fields of
     `DefEqInjectivity` under `venv_add_const` via finite `VDF_constDF`
     connected components, bottom context variables, `VIsDefEq_substDF`, and
     `VIsDefEq_eqUpToLevels`.
   - Unconditional preservation of sort injectivity & sort/Pi disjointness under
     `venv_add_quot` via the identity-quotient syntactic interpretation.

   Zero axioms, zero `Admitted`. *)

From Stdlib Require Import List Bool Arith PeanoNat Lia.
From LeanPort Require Import Syntax Universes UniverseSoundness SemanticModel
  DeclarativeTyping TypingLemmas SubstTheory StrongTyping PatternConfluence
  EnvDeclTheory Quotient.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

(* ========================================================================= *)
(* 1. Counterexample: VEnvWF Alone Does NOT Imply DefEqInjectivity           *)
(* ========================================================================= *)

Definition bad_sort_forall_df : VDefEq := {|
  vdf_uvars := 0;
  vdf_lhs   := VSort VLZero;
  vdf_rhs   := VForallE (VSort VLZero) (VSort VLZero);
  vdf_type  := VSort (VLSucc VLZero)
|}.

Lemma bad_sort_forall_df_WF :
  VDefEqWF venv_empty bad_sort_forall_df.
Proof.
  unfold VDefEqWF, bad_sort_forall_df; simpl.
  split; [apply VHasType_sort; exact I |].
  split.
  - eapply VDF_defeqDF.
    + apply (@VDF_sortDF venv_empty 0 []
               (VLIMax (VLSucc VLZero) (VLSucc VLZero)) (VLSucc VLZero));
        [simpl; auto | exact I | intros ls; simpl; lia].
    + eapply VDF_forallEDF; apply VHasType_sort; exact I.
  - unfold vclosed; simpl; tauto.
Qed.

Theorem not_all_VEnvWF_DefEqInjectivity :
  ~ (forall env, VEnvWF env -> DefEqInjectivity env).
Proof.
  intros Hall.
  set (env_bad := venv_add_defeq venv_empty bad_sort_forall_df).
  assert (Hwf : VEnvWF env_bad)
    by (eapply VEnvWF_add_defeq; [exact VEnvWF_empty | exact bad_sort_forall_df_WF]).
  pose proof (Hall env_bad Hwf) as Hinj.
  apply (defeq_sort_forallE_inv Hinj (U := 0) (G := [])
           (u := VLZero) (A := VSort VLZero) (B := VSort VLZero) I).
  exists (VSort (VLSucc VLZero)).
  exact (@VDF_extra env_bad 0 [] bad_sort_forall_df []
           (or_introl eq_refl) (Forall_nil _) eq_refl).
Qed.

(* ========================================================================= *)
(* 2. Constant-Absence Invariant & Level-Parameter Helpers                   *)
(* ========================================================================= *)

Fixpoint vexpr_no_const (c : name) (e : VExpr) : Prop :=
  match e with
  | VBVar _ | VSort _ => True
  | VConst c' _ => c' <> c
  | VApp f a | VLam f a | VForallE f a => vexpr_no_const c f /\ vexpr_no_const c a
  end.

Lemma vexpr_no_const_vliftN c e :
  vexpr_no_const c e -> forall n k, vexpr_no_const c (vliftN n k e).
Proof.
  induction e; intros H n0 k; simpl in *; try exact I; try exact H;
    destruct H; split; auto.
Qed.

Lemma vexpr_no_const_vinst c e v :
  vexpr_no_const c e -> vexpr_no_const c v -> forall k, vexpr_no_const c (vinst e v k).
Proof.
  induction e; intros He Hv k; simpl in *; try exact I; try exact He.
  - unfold vinstVar. destruct (n <? k); [exact I |].
    destruct (Nat.eqb n k); [apply vexpr_no_const_vliftN; exact Hv | exact I].
  - destruct He; split; auto.
  - destruct He; split; auto.
  - destruct He; split; auto.
Qed.

Lemma vexpr_no_const_vinstL c e ls :
  vexpr_no_const c e -> vexpr_no_const c (vinstL ls e).
Proof.
  induction e; intros H; simpl in *; try exact I; try exact H;
    destruct H; split; auto.
Qed.

Lemma VLookup_no_const c G i A :
  Forall (vexpr_no_const c) G ->
  VLookup G i A ->
  vexpr_no_const c A.
Proof.
  intros HG Hlk. induction Hlk; inversion HG; subst.
  - apply vexpr_no_const_vliftN. assumption.
  - apply vexpr_no_const_vliftN. apply IHHlk. assumption.
Qed.

Lemma VIsDefEq_no_const env c :
  venv_constants env c = None ->
  (forall m ci, venv_constants env m = Some ci -> vexpr_no_const c (vc_type ci)) ->
  (forall df, venv_defeqs env df ->
     vexpr_no_const c (vdf_lhs df) /\
     vexpr_no_const c (vdf_rhs df) /\
     vexpr_no_const c (vdf_type df)) ->
  forall U G e1 e2 A,
    Forall (vexpr_no_const c) G ->
    VIsDefEq env U G e1 e2 A ->
    vexpr_no_const c e1 /\ vexpr_no_const c e2 /\ vexpr_no_const c A.
Proof.
  intros Hnone Hcs Hdfs U G e1 e2 A HG H.
  revert HG. induction H; intros HG.
  - pose proof (VLookup_no_const HG H). repeat split; try exact I; assumption.
  - destruct (IHVIsDefEq HG); tauto.
  - destruct (IHVIsDefEq1 HG), (IHVIsDefEq2 HG); tauto.
  - repeat split; exact I.
  - assert (Hne : c0 <> c) by (intros ->; rewrite Hnone in H; discriminate).
    pose proof (Hcs _ _ H) as Hty.
    repeat split; try exact Hne. apply vexpr_no_const_vinstL. exact Hty.
  - destruct (IHVIsDefEq1 HG) as [Hf1 [Hf2 [_ HB]]].
    destruct (IHVIsDefEq2 HG) as [Ha1 [Ha2 _]].
    repeat split; try assumption. apply vexpr_no_const_vinst; assumption.
  - destruct (IHVIsDefEq1 HG) as [HA1 [HA2 _]].
    destruct (IHVIsDefEq2 (Forall_cons _ HA1 HG)) as [Hb1 [Hb2 HB]].
    repeat split; assumption.
  - destruct (IHVIsDefEq1 HG) as [HA1 [HA2 _]].
    destruct (IHVIsDefEq2 (Forall_cons _ HA1 HG)) as [HB1 [HB2 _]].
    repeat split; try exact I; assumption.
  - destruct (IHVIsDefEq1 HG) as [_ [HB _]].
    destruct (IHVIsDefEq2 HG) as [He1 [He2 _]].
    repeat split; assumption.
  - destruct (IHVIsDefEq2 HG) as [Ha [_ HA]].
    destruct (IHVIsDefEq1 (Forall_cons _ HA HG)) as [He [_ HB]].
    repeat split; try assumption;
      apply vexpr_no_const_vinst; assumption.
  - destruct (IHVIsDefEq HG) as [He [_ [HA HB]]].
    repeat split; try assumption; try exact I.
    apply vexpr_no_const_vliftN. exact He.
  - destruct (IHVIsDefEq2 HG) as [Hh _].
    destruct (IHVIsDefEq3 HG) as [Hh' [_ Hp]].
    repeat split; assumption.
  - destruct (Hdfs _ H) as [Hl [Hr Ht]].
    repeat split; apply vexpr_no_const_vinstL; assumption.
Qed.

Lemma VEnvWF_no_const env :
  VEnvWF env ->
  forall c, venv_constants env c = None ->
    (forall m ci, venv_constants env m = Some ci -> vexpr_no_const c (vc_type ci)) /\
    (forall df, venv_defeqs env df ->
       vexpr_no_const c (vdf_lhs df) /\
       vexpr_no_const c (vdf_rhs df) /\
       vexpr_no_const c (vdf_type df)).
Proof.
  induction 1 as [| env n ci env' Hwf IH Hcwf Hadd | env df Hwf IH Hdf];
    intros c Hnone.
  - split; intros; [discriminate | contradiction].
  - unfold venv_add_const in Hadd.
    destruct (venv_constants env n) eqn:Hn; [discriminate |].
    inversion Hadd; subst env'; clear Hadd.
    simpl in Hnone.
    destruct (name_eqb c n) eqn:Ecn; [discriminate |].
    destruct (IH c Hnone) as [Hcs Hdfs].
    split; [| exact Hdfs].
    intros m ci0 Hm. simpl in Hm.
    destruct (name_eqb m n) eqn:Emn.
    + inversion Hm; subst ci0.
      destruct Hcwf as [[u Hu] _].
      destruct (VIsDefEq_no_const Hnone Hcs Hdfs (Forall_nil _) Hu) as [Hty _].
      exact Hty.
    + exact (Hcs m ci0 Hm).
  - simpl in Hnone.
    destruct (IH c Hnone) as [Hcs Hdfs].
    split; [exact Hcs |].
    intros df0 [<- | Hin]; [| exact (Hdfs df0 Hin)].
    destruct Hdf as [Hl [Hr _]].
    destruct (VIsDefEq_no_const Hnone Hcs Hdfs (Forall_nil _) Hl) as [H1 [_ H3]].
    destruct (VIsDefEq_no_const Hnone Hcs Hdfs (Forall_nil _) Hr) as [H2 _].
    repeat split; assumption.
Qed.

Lemma map_vlevel_inst_params U ls :
  List.length ls = U ->
  map (vlevel_inst ls) (vlevel_params U) = ls.
Proof.
  intros Hlen. unfold vlevel_params.
  rewrite map_map.
  apply nth_ext with (d := VLZero) (d' := VLZero).
  - rewrite length_map, length_seq. symmetry; exact Hlen.
  - intros i Hi. rewrite length_map, length_seq in Hi.
    replace (nth i (map (fun x => vlevel_inst ls (VLParam x)) (seq 0 U)) VLZero)
      with (vlevel_inst ls (VLParam (nth i (seq 0 U) 0))).
    + rewrite seq_nth by exact Hi. reflexivity.
    + rewrite <- map_nth with (f := fun x => vlevel_inst ls (VLParam x)).
      apply nth_indep. rewrite length_map, length_seq. exact Hi.
Qed.

Lemma VCtxWF_no_const env c U G :
  VEnvWF env ->
  venv_constants env c = None ->
  VCtxWF env U G ->
  Forall (vexpr_no_const c) G.
Proof.
  intros Hwf Hnone.
  destruct (VEnvWF_no_const Hwf Hnone) as [Hcs Hdfs].
  induction G as [|A G IH]; simpl; intros HG; [constructor |].
  destruct HG as [HG [u HA]].
  pose proof (IH HG) as HF.
  constructor; [| exact HF].
  exact (proj1 (VIsDefEq_no_const Hnone Hcs Hdfs HF HA)).
Qed.

Lemma VCtxLiftN_map_f (f : VExpr -> VExpr) n k G G' :
  (forall e m j, vliftN m j (f e) = f (vliftN m j e)) ->
  VCtxLiftN n k G G' ->
  VCtxLiftN n k (map f G) (map f G').
Proof.
  intros Hcomm H.
  induction H as [As G Hlen | k G G' A H IH]; simpl.
  - rewrite map_app. constructor. rewrite length_map. exact Hlen.
  - rewrite <- Hcomm. constructor. exact IH.
Qed.

Lemma VLookup_map_f (f : VExpr -> VExpr) G i A :
  (forall e, vlift (f e) = f (vlift e)) ->
  VLookup G i A ->
  VLookup (map f G) i (f A).
Proof.
  intros Hcomm H.
  induction H; simpl; rewrite <- Hcomm; constructor; assumption.
Qed.

Lemma VCtxSubstEq_of_VIsDefEqCtx env U G1 G2 :
  VEnvWF env ->
  VIsDefEqCtx env U [] G1 G2 ->
  VCtxWF env U G2 ->
  VCtxSubstEq env U G2 vsubst_id vsubst_id G1.
Proof.
  intros Hwf Hctx. pose proof (VEnvWF_closed Hwf) as Hcl.
  induction Hctx as [| G1 G2 A1 A2 u Hctx IH H12]; intros HG2.
  - constructor.
  - simpl in HG2. destruct HG2 as [HG2' [u2 HA2]].
    pose proof (IH HG2') as W.
    assert (Htail : vsubst_eq (vsubst_lift_r vsubst_id (VLSkip VLRefl)) (vsubst_tail vsubst_id))
      by (intros i; reflexivity).
    eapply VCtxSubstEq_cons.
    + eapply VCtxSubstEq_ext; [exact Htail | exact Htail |].
      apply VCtxSubstEq_skip; [exact Hcl | exact W].
    + exact (VIsDefEq_refl_l H12).
    + simpl.
      rewrite <- (vsubst_ext A1 Htail), <- vlift'_vsubst, vsubst_id_eq, <- vlift_eq_vlift'.
      assert (H12_G2 : VIsDefEq env U G2 A1 A2 (VSort u)).
      { pose proof (VIsDefEq_substDF Hwf HG2' W H12) as Hs.
        rewrite !vsubst_id_eq in Hs. exact Hs. }
      eapply VDF_defeqDF.
      * exact (VIsDefEq_weak A2 Hcl (VDF_symm H12_G2)).
      * apply VDF_bvar. constructor.
Qed.

Lemma VIsDefEq_ctx_conv env U G1 G2 e1 e2 A :
  VEnvWF env ->
  VCtxWF env U G2 ->
  VIsDefEqCtx env U [] G1 G2 ->
  VIsDefEq env U G1 e1 e2 A ->
  VIsDefEq env U G2 e1 e2 A.
Proof.
  intros Hwf HG2 Hctx H.
  pose proof (VCtxSubstEq_of_VIsDefEqCtx Hwf Hctx HG2) as W.
  pose proof (VIsDefEq_substDF Hwf HG2 W H) as Hs.
  rewrite !vsubst_id_eq in Hs. exact Hs.
Qed.

Lemma VCtxWF_levelWF env U G :
  VEnvWF env -> VCtxWF env U G -> VCtxLevelWF U G.
Proof.
  intros Hwf HG. exact (VCtxStrong_levelWF (VCtxStrong_strong Hwf HG)).
Qed.

Lemma VHasTypeStratified_forallE_inv env U G A B V n :
  VHasTypeStratified env U G (VForallE A B) V true n ->
  exists m u v,
    m < n /\
    vlevel_wf U u /\
    vlevel_wf U v /\
    VHasTypeStratified env U G A (VSort u) true m /\
    VHasTypeStratified env U (A :: G) B (VSort v) true m.
Proof.
  intros H.
  destruct (VHasTypeStratified_to_core H) as [V0 Hcore].
  inversion Hcore; subst.
  exists n0, u, v. repeat split; [lia | assumption | assumption | assumption | assumption].
Qed.

(* ========================================================================= *)
(* 3. Preservation of ALL 4 Fields of DefEqInjectivity under venv_add_def    *)
(* ========================================================================= *)

Fixpoint vunfold_const (c : name) (rhs : VExpr) (e : VExpr) : VExpr :=
  match e with
  | VBVar i => VBVar i
  | VSort u => VSort u
  | VConst c' ls => if name_eqb c' c then vinstL ls rhs else VConst c' ls
  | VApp f a => VApp (vunfold_const c rhs f) (vunfold_const c rhs a)
  | VLam A b => VLam (vunfold_const c rhs A) (vunfold_const c rhs b)
  | VForallE A B => VForallE (vunfold_const c rhs A) (vunfold_const c rhs B)
  end.

Lemma vunfold_const_no_const c rhs e :
  vexpr_no_const c e -> vunfold_const c rhs e = e.
Proof.
  induction e; intros H; simpl in *; try reflexivity.
  - destruct (name_eqb n c) eqn:E; [apply name_eqb_eq in E; contradiction | reflexivity].
  - destruct H; f_equal; auto.
  - destruct H; f_equal; auto.
  - destruct H; f_equal; auto.
Qed.

Lemma vunfold_const_out_no_const c rhs e :
  vexpr_no_const c rhs -> vexpr_no_const c (vunfold_const c rhs e).
Proof.
  intros Hrhs. induction e; simpl; try exact I; try (split; assumption).
  destruct (name_eqb n c) eqn:E.
  - apply vexpr_no_const_vinstL. exact Hrhs.
  - intros ->. rewrite name_eqb_refl in E. discriminate.
Qed.

Lemma vunfold_const_idemp c rhs e :
  vexpr_no_const c rhs ->
  vunfold_const c rhs (vunfold_const c rhs e) = vunfold_const c rhs e.
Proof.
  intros Hrhs. apply vunfold_const_no_const. apply vunfold_const_out_no_const. exact Hrhs.
Qed.

Lemma vunfold_const_vliftN c rhs e :
  vclosed rhs ->
  forall n k, vliftN n k (vunfold_const c rhs e) = vunfold_const c rhs (vliftN n k e).
Proof.
  intros Hcl. induction e; intros n0 k; simpl; try reflexivity.
  - destruct (name_eqb n c); [| reflexivity].
    apply vclosedN_vliftN_eq.
    apply vclosedN_mono with (k1 := 0); [lia | apply vinstL_preserves_vclosedN; exact Hcl].
  - f_equal; auto.
  - f_equal; auto.
  - f_equal; auto.
Qed.

Lemma vunfold_const_vlift c rhs e :
  vclosed rhs ->
  vlift (vunfold_const c rhs e) = vunfold_const c rhs (vlift e).
Proof.
  intros Hcl. unfold vlift. apply vunfold_const_vliftN. exact Hcl.
Qed.

Lemma vunfold_const_vinst c rhs e v :
  vclosed rhs ->
  forall k, vinst (vunfold_const c rhs e) (vunfold_const c rhs v) k =
            vunfold_const c rhs (vinst e v k).
Proof.
  intros Hcl. induction e; intros k; simpl; try reflexivity.
  - unfold vinstVar. destruct (n <? k); [reflexivity |].
    destruct (Nat.eqb n k); [apply vunfold_const_vliftN; exact Hcl | reflexivity].
  - destruct (name_eqb n c); [| reflexivity].
    apply vclosedN_vinst_eq.
    apply vclosedN_mono with (k1 := 0); [lia | apply vinstL_preserves_vclosedN; exact Hcl].
  - f_equal; auto.
  - f_equal; auto.
  - f_equal; auto.
Qed.

Lemma vunfold_const_vinstL c rhs e ls :
  vunfold_const c rhs (vinstL ls e) = vinstL ls (vunfold_const c rhs e).
Proof.
  induction e; simpl; try reflexivity.
  - destruct (name_eqb n c); [rewrite vinstL_vinstL; reflexivity | reflexivity].
  - f_equal; auto.
  - f_equal; auto.
  - f_equal; auto.
Qed.

Section AddDefPreservation.

Variable env : VEnv.
Variable dv : VDefVal.
Variable env1 : VEnv.

Hypothesis Hwf : VEnvWF env.
Hypothesis Hinj : DefEqInjectivity env.
Hypothesis Hval : VDefValWF env dv.
Hypothesis Hadd1 : venv_add_const env (vdv_name dv) (vdv_to_constant dv) = Some env1.

Let c : name := vdv_name dv.
Let ci : VConstant := vdv_to_constant dv.
Let rhs : VExpr := vdv_value dv.
Let ty0 : VExpr := vdv_type dv.
Let U0 : nat := vdv_uvars dv.
Let env2 : VEnv := venv_add_defeq env1 (vdef_to_defeq dv).
Let unf : VExpr -> VExpr := vunfold_const c rhs.

Lemma ad_none : venv_constants env c = None.
Proof.
  unfold c. pose proof Hadd1 as H. unfold venv_add_const in H.
  destruct (venv_constants env (vdv_name dv)); [discriminate | reflexivity].
Qed.

Lemma ad_ord1 : venv_ordered env env1.
Proof. exact (venv_add_const_ordered _ _ _ Hadd1). Qed.

Lemma ad_ord12 : venv_ordered env1 env2.
Proof. exact (venv_add_defeq_ordered env1 (vdef_to_defeq dv)). Qed.

Lemma ad_ord : venv_ordered env env2.
Proof. exact (venv_ordered_trans ad_ord1 ad_ord12). Qed.

Lemma ad_wf1 : VEnvWF env1.
Proof.
  eapply VEnvWF_add_const; [exact Hwf | exact (VDefValWF_to_VConstantWF Hwf Hval) | exact Hadd1].
Qed.

Lemma ad_const1 : venv_constants env1 c = Some ci.
Proof. exact (venv_add_const_lookup_self _ _ _ Hadd1). Qed.

Lemma ad_wf2 : VEnvWF env2.
Proof.
  apply VEnvWF_add_defeq; [exact ad_wf1 |].
  exact (VDefValWF_to_VDefEqWF ad_wf1 ad_const1 (VDefValWF_mono ad_ord1 Hval)).
Qed.

Lemma ad_rhs_closed : vclosed rhs.
Proof.
  destruct (VIsDefEq_closedN (VEnvWF_closed Hwf) Hval (I : VCtxClosed [])) as [Hr _]. exact Hr.
Qed.

Lemma ad_ty_closed : vclosed ty0.
Proof.
  destruct (VIsDefEq_closedN (VEnvWF_closed Hwf) Hval (I : VCtxClosed [])) as [_ [_ Ht]]. exact Ht.
Qed.

Lemma ad_rhs_no_const : vexpr_no_const c rhs.
Proof.
  destruct (VEnvWF_no_const Hwf ad_none) as [Hcs Hdfs].
  exact (proj1 (VIsDefEq_no_const ad_none Hcs Hdfs (Forall_nil _) Hval)).
Qed.

Lemma ad_ty_no_const : vexpr_no_const c ty0.
Proof.
  destruct (VEnvWF_no_const Hwf ad_none) as [Hcs Hdfs].
  exact (proj2 (proj2 (VIsDefEq_no_const ad_none Hcs Hdfs (Forall_nil _) Hval))).
Qed.

Lemma ad_const_other m ci' :
  venv_constants env2 m = Some ci' ->
  (m = c /\ ci' = ci) \/ (m <> c /\ venv_constants env m = Some ci').
Proof.
  intros Hm. unfold env2, venv_add_defeq in Hm; simpl in Hm.
  rewrite (venv_add_const_constants_eq m Hadd1) in Hm. fold c ci in Hm.
  destruct (name_eqb m c) eqn:E.
  - apply name_eqb_eq in E. inversion Hm; subst. left; auto.
  - right. split; [intros ->; rewrite name_eqb_refl in E; discriminate | exact Hm].
Qed.

(* Forward translation: every derivation in env2 unfolds into env *)
Theorem ad_forward U G e1 e2 A :
  VIsDefEq env2 U G e1 e2 A ->
  VIsDefEq env U (map unf G) (unf e1) (unf e2) (unf A).
Proof.
  intros H.
  destruct (VEnvWF_no_const Hwf ad_none) as [Hcs Hdfs].
  pose proof (VEnvWF_closed Hwf) as Hcl.
  induction H.
  - apply VDF_bvar. apply VLookup_map_f; [intro e; apply (@vunfold_const_vlift c rhs e ad_rhs_closed) | exact H].
  - apply VDF_symm. exact IHVIsDefEq.
  - eapply VDF_trans; eassumption.
  - apply VDF_sortDF; assumption.
  - destruct (ad_const_other H) as [[-> ->] | [Hne Hm]].
    + unfold unf; simpl. rewrite name_eqb_refl.
      rewrite vunfold_const_vinstL, (vunfold_const_no_const _ ad_ty_no_const).
      apply (VIsDefEq_weak0 (map unf G) Hcl).
      eapply VIsDefEq_eqUpToLevels; [exact Hwf | exact I | |].
      * exact (VIsDefEq_instL H0 Hval).
      * apply VEqUpToLevels_vinstL_any; assumption.
    + unfold unf; simpl.
      destruct (name_eqb c0 c) eqn:E; [apply name_eqb_eq in E; contradiction |].
      rewrite vunfold_const_vinstL, (vunfold_const_no_const _ (Hcs _ _ Hm)).
      eapply VDF_constDF; eassumption.
  - unfold unf; simpl. unfold vinst0 in *.
    rewrite <- (@vunfold_const_vinst c rhs _ _ ad_rhs_closed).
    eapply VDF_appDF; eassumption.
  - unfold unf; simpl. eapply VDF_lamDF; eassumption.
  - unfold unf; simpl. eapply VDF_forallEDF; eassumption.
  - eapply VDF_defeqDF; eassumption.
  - unfold unf; simpl. unfold vinst0 in *.
    rewrite <- !(@vunfold_const_vinst c rhs _ _ ad_rhs_closed).
    eapply VDF_beta; eassumption.
  - unfold unf; simpl. rewrite <- (@vunfold_const_vlift c rhs _ ad_rhs_closed).
    apply VDF_eta. exact IHVIsDefEq.
  - eapply VDF_proofIrrel; eassumption.
  - unfold env2, venv_add_defeq in H; simpl in H.
    destruct H as [-> | Hin].
    + unfold vdef_to_defeq, unf; simpl.
      rewrite !vunfold_const_vinstL; simpl. rewrite name_eqb_refl.
      rewrite (vunfold_const_no_const _ ad_rhs_no_const).
      rewrite (vunfold_const_no_const _ ad_ty_no_const).
      simpl in H1. rewrite (map_vlevel_inst_params H1).
      apply (VIsDefEq_weak0 (map unf G) Hcl).
      exact (VIsDefEq_instL H0 Hval).
    + pose proof Hadd1 as Hadd1'. unfold venv_add_const in Hadd1'.
      fold c in Hadd1'. rewrite ad_none in Hadd1'.
      inversion Hadd1'; subst env1; clear Hadd1'. simpl in Hin.
      destruct (Hdfs _ Hin) as [Hnl [Hnr Hnt]].
      unfold unf.
      rewrite !vunfold_const_vinstL.
      rewrite (vunfold_const_no_const _ Hnl),
              (vunfold_const_no_const _ Hnr),
              (vunfold_const_no_const _ Hnt).
      eapply VDF_extra; eassumption.
Qed.

Lemma ad_forward_ctx U G :
  VCtxWF env2 U G -> VCtxWF env U (map unf G).
Proof.
  induction G as [|A G IH]; simpl; intros HG; [exact I |].
  destruct HG as [HG [u HA]]. split; [exact (IH HG) |].
  exists u. exact (ad_forward HA).
Qed.

(* Backward equivalence: every well-typed term in env2 is defeq to its unfolding *)
Lemma ad_hasTypeStrong_unf U G e A b :
  VHasTypeStrong env2 U G e A b ->
  VIsDefEq env2 U G e (unf e) A.
Proof.
  induction 1; unfold unf; simpl.
  - apply VDF_bvar. exact H.
  - eapply VDF_defeqDF;
      [apply (@VDF_sortDF env2 U G (VLSucc l) (VLSucc l'));
         [exact H | exact H0 | apply vlevel_succ_congr; exact H1]
      | apply VHasType_sort; exact H].
  - destruct (ad_const_other H) as [[-> ->] | [Hne Hm]].
    + rewrite name_eqb_refl.
      pose proof (@VDF_extra env2 U G (vdef_to_defeq dv) ls (or_introl eq_refl) H0 H1) as Hex.
      unfold vdef_to_defeq in Hex; simpl in Hex.
      assert (Hlen' : List.length ls = vdv_uvars dv) by exact H1.
      rewrite (map_vlevel_inst_params Hlen') in Hex. exact Hex.
    + destruct (name_eqb c0 c) eqn:E; [apply name_eqb_eq in E; contradiction |].
      apply VHasType_const; assumption.
  - eapply VDF_appDF; [exact IHVHasTypeStrong4 | exact IHVHasTypeStrong5].
  - eapply VDF_lamDF; [exact IHVHasTypeStrong1 | exact IHVHasTypeStrong3].
  - eapply VDF_forallEDF; [exact IHVHasTypeStrong1 | exact IHVHasTypeStrong2].
  - exact IHVHasTypeStrong.
  - eapply VDF_defeqDF; [exact (VIsDefEqStrong_defeq H0) | exact IHVHasTypeStrong3].
Qed.

Lemma ad_hasType_unf U G e A :
  VCtxWF env2 U G ->
  VHasType env2 U G e A ->
  VIsDefEq env2 U G e (unf e) A.
Proof.
  intros HG H.
  apply ad_hasTypeStrong_unf with (b := true).
  exact (proj1 (VIsDefEqStrong_hasType' (VIsDefEq_strong ad_wf2 HG H))).
Qed.

Lemma ad_ctx_unf U G :
  VCtxWF env2 U G ->
  VIsDefEqCtx env2 U [] (map unf G) G.
Proof.
  induction G as [|A G IH]; simpl; intros HG; [constructor |].
  destruct HG as [HG [u HA]].
  eapply VIsDefEqCtx_succ; [exact (IH HG) |].
  apply (VIsDefEq_defeqDFC (VEnvWF_closed ad_wf2)
           (VIsDefEqCtx_symm (VEnvWF_closed ad_wf2) (IH HG))).
  apply VDF_symm. exact (ad_hasType_unf HG HA).
Qed.

Lemma ad_lift_back U G e1 e2 A :
  VCtxWF env2 U G ->
  VIsDefEq env U (map unf G) e1 e2 A ->
  VIsDefEq env2 U G e1 e2 A.
Proof.
  intros HG H.
  eapply VIsDefEq_defeqDFC; [exact (VEnvWF_closed ad_wf2) | exact (ad_ctx_unf HG) |].
  exact (VEnvOrdered_preserve_VIsDefEq ad_ord H).
Qed.

(* Uniqueness-assisted type alignment in env2 via env *)
Lemma ad_type_conv U G e A B :
  VCtxWF env2 U G ->
  VHasType env2 U G e A ->
  VHasType env2 U G e B ->
  exists u, VIsDefEq env2 U G A B (VSort u).
Proof.
  intros HG HA HB.
  pose proof (ad_forward HA) as HA'.
  pose proof (ad_forward HB) as HB'.
  pose proof (ad_forward_ctx HG) as HG'.
  destruct (VIsDefEq_uniq_same Hwf Hinj HG' HA' HB') as [u Hu].
  pose proof (ad_lift_back HG Hu) as Hu2.
  destruct (VIsDefEq_isType ad_wf2 HG HA) as [uA HuA].
  destruct (VIsDefEq_isType ad_wf2 HG HB) as [uB HuB].
  pose proof (ad_hasType_unf HG HuA) as HA_unf.
  pose proof (ad_hasType_unf HG HuB) as HB_unf.
  (* Align uA, uB with u via VIsDefEq_uniq_same in env *)
  pose proof (ad_forward HuA) as HuA'.
  pose proof (ad_forward HuB) as HuB'.
  destruct (VIsDefEq_uniq_same Hwf Hinj HG' HuA' (VIsDefEq_refl_l Hu)) as [wsA HsortA].
  destruct (VIsDefEq_uniq_same Hwf Hinj HG' HuB' (VIsDefEq_refl_r Hu)) as [wsB HsortB].
  pose proof (defeq_sort_inv Hinj HG' (ex_intro _ _ HsortA)) as Heq_uA.
  pose proof (defeq_sort_inv Hinj HG' (ex_intro _ _ HsortB)) as Heq_uB.
  destruct (VIsDefEq_levelWF HuA (VCtxWF_levelWF ad_wf2 HG)) as [_ [_ HwuA]].
  destruct (VIsDefEq_levelWF HuB (VCtxWF_levelWF ad_wf2 HG)) as [_ [_ HwuB]].
  destruct (VIsDefEq_levelWF Hu (VCtxWF_levelWF Hwf HG')) as [_ [_ Hwu]].
  exists u.
  eapply VDF_trans; [| eapply VDF_trans; [exact Hu2 |]].
  - eapply VDF_defeqDF;
      [apply (@VDF_sortDF env2 U G uA u HwuA Hwu Heq_uA) | exact HA_unf].
  - apply VDF_symm.
    eapply VDF_defeqDF;
      [apply (@VDF_sortDF env2 U G uB u HwuB Hwu Heq_uB) | exact HB_unf].
Qed.

Lemma ad_hasType_conv_U U G e A B :
  VCtxWF env2 U G ->
  VHasType env2 U G e A ->
  VIsDefEqU env2 U G A B ->
  VHasType env2 U G e B.
Proof.
  intros HG He [T HAB].
  destruct (VIsDefEq_isType ad_wf2 HG He) as [u Hu].
  destruct (ad_type_conv HG Hu (VIsDefEq_refl_l HAB)) as [v Hconv].
  eapply VDF_defeqDF; [eapply VDF_defeqDF; [exact (VDF_symm Hconv) | exact HAB] | exact He].
Qed.

Lemma ad_hasType_sort_of_weakN U n k G G' A TA u :
  VCtxWF env2 U G ->
  VCtxWF env2 U G' ->
  VCtxLiftN n k G G' ->
  VHasType env2 U G A TA ->
  VHasType env2 U G' (vliftN n k A) (VSort u) ->
  VHasType env2 U G A (VSort u).
Proof.
  intros HG HG' W HTA HA'.
  pose proof (ad_forward HA') as HA'_u.
  rewrite <- (@vunfold_const_vliftN c rhs _ ad_rhs_closed) in HA'_u.
  pose proof (ad_forward_ctx HG') as HG'_u.
  pose proof (ad_forward_ctx HG) as HG_u.
  pose proof (VCtxLiftN_map_f (fun e m j => @vunfold_const_vliftN c rhs e ad_rhs_closed m j) W) as W_u.
  pose proof (ad_forward HTA) as HTA_u.
  pose proof (VIsDefEq_weakN (VEnvWF_closed Hwf) HTA_u W_u) as HTA_w.
  destruct (VIsDefEq_uniq_same Hwf Hinj HG'_u HTA_w HA'_u) as [us Hconv_w].
  change (unf (VSort u)) with (vliftN n k (VSort u)) in Hconv_w.
  destruct (proj1 (defeq_weakN_iff Hinj HG'_u W_u) (ex_intro _ _ Hconv_w)) as [Ts HTs].
  pose proof (ad_lift_back HG HTs) as HTs2.
  destruct (VIsDefEq_isType ad_wf2 HG HTA) as [uT HuT].
  pose proof (ad_hasType_unf HG HuT) as HTA_unf.
  destruct (ad_type_conv HG (VIsDefEq_refl_r HTA_unf) (VIsDefEq_refl_l HTs2)) as [uv Hconv].
  assert (HTs_uT : VIsDefEq env2 U G (unf TA) (VSort u) (VSort uT))
    by (eapply VDF_defeqDF; [exact (VDF_symm Hconv) | exact HTs2]).
  eapply VDF_defeqDF; [eapply VDF_trans; [exact HTA_unf | exact HTs_uT] | exact HTA].
Qed.

(* Structural weakening inversion for VExprWF in env2 (given VCtxWF env2 U G) *)
Lemma ad_weakN_exprWF U :
  forall e n k G G',
    VCtxWF env2 U G ->
    VCtxWF env2 U G' ->
    VCtxLiftN n k G G' ->
    VExprWF env2 U G' (vliftN n k e) ->
    VExprWF env2 U G e.
Proof.
  induction e as [i|u|c' ls|f IHf a IHa|A IHA b IHb|A IHA B IHB];
    intros n k G G' HG HG' W [T HT]; simpl in HT.
  - (* VBVar i *)
    destruct (VHasType_bvar_inv ad_wf2 HG' HT) as [A0 Hlk'].
    assert (Hex : exists B0, VLookup G i B0).
    { clear HT HG HG'. revert i A0 Hlk'.
      induction W as [As G0 Hlen | k0 G0 G0' C W0 IHW]; intros i A0 Hlk'.
      - subst n. unfold vliftVar in Hlk'. simpl in Hlk'.
        assert (Hlt : List.length As + i < List.length (As ++ G0))
          by (exact (VLookup_length_lt Hlk')).
        rewrite length_app in Hlt.
        assert (Hi : i < List.length G0) by lia.
        destruct (nth_error G0 i) as [B0|] eqn:E;
          [| apply nth_error_None in E; lia].
        exists (vliftN (S i) 0 B0).
        clear -E. revert i B0 E. induction G0 as [|X Xs IH]; intros [|i] B0 E; simpl in E; try discriminate.
        + inversion E; subst. constructor.
        + replace (vliftN (S (S i)) 0 B0) with (vlift (vliftN (S i) 0 B0))
            by (unfold vlift; rewrite vliftN_vliftN by lia; reflexivity).
          constructor. apply IH. exact E.
      - destruct i as [|i'].
        + exists (vlift C). constructor.
        + unfold vliftVar in Hlk'.
          replace (S i' <? S k0) with (i' <? k0) in Hlk' by reflexivity.
          replace (if i' <? k0 then S i' else n + S i') with (S (vliftVar n i' k0)) in Hlk'
            by (unfold vliftVar; destruct (i' <? k0); lia).
          inversion Hlk' as [| ? ? ? ? Hlk_prev]; subst.
          destruct (IHW i' _ Hlk_prev) as [B0 HB0].
          exists (vlift B0). constructor. exact HB0. }
    destruct Hex as [B0 HB0]. exists B0. apply VDF_bvar. exact HB0.
  - (* VSort u *)
    pose proof (VIsDefEq_sort_inv' HT (or_introl eq_refl)) as Hu.
    exists (VSort (VLSucc u)). apply VHasType_sort. exact Hu.
  - (* VConst c' ls *)
    destruct (VHasType_const_inv ad_wf2 HG' HT) as [ci' [Hci' [Hls Hlen]]].
    exists (vinstL ls (vc_type ci')). apply VHasType_const; assumption.
  - (* VApp f a *)
    destruct (VHasType_app_inv ad_wf2 HG' HT) as [A0 [B0 [Hf' Ha']]].
    destruct (IHf n k G G' HG HG' W (ex_intro _ _ Hf')) as [Tf HTf].
    destruct (IHa n k G G' HG HG' W (ex_intro _ _ Ha')) as [Ta HTa].
    pose proof (ad_forward HT) as HT_u. unfold unf in HT_u; simpl in HT_u.
    rewrite <- !(@vunfold_const_vliftN c rhs _ ad_rhs_closed) in HT_u.
    pose proof (ad_forward_ctx HG') as HG'_u.
    pose proof (ad_forward_ctx HG) as HG_u.
    pose proof (VCtxLiftN_map_f (fun e m j => @vunfold_const_vliftN c rhs e ad_rhs_closed m j) W) as W_u.
    destruct (proj1 (defeq_weakN_iff Hinj HG'_u W_u)
                (ex_intro _ _ HT_u : VIsDefEqU env U (map unf G')
                  (vliftN n k (VApp (unf f) (unf a))) (vliftN n k (VApp (unf f) (unf a)))))
      as [Tu HTu].
    destruct (VHasType_app_inv Hwf HG_u HTu) as [Au [Bu [Hfu Hau]]].
    pose proof (ad_lift_back HG Hfu) as Hfu2.
    pose proof (ad_lift_back HG Hau) as Hau2.
    pose proof (ad_hasType_unf HG HTf) as Hf_eq.
    pose proof (ad_hasType_unf HG HTa) as Ha_eq.
    destruct (ad_type_conv HG (VIsDefEq_refl_r Hf_eq) Hfu2) as [uf Hconv_f].
    destruct (ad_type_conv HG (VIsDefEq_refl_r Ha_eq) Hau2) as [ua Hconv_a].
    assert (Hf2 : VHasType env2 U G f (VForallE Au Bu))
      by (eapply VDF_defeqDF; [exact Hconv_f | exact HTf]).
    assert (Ha2 : VHasType env2 U G a Au)
      by (eapply VDF_defeqDF; [exact Hconv_a | exact HTa]).
    exists (vinst0 Bu a). eapply VDF_appDF; [exact Hf2 | exact Ha2].
  - (* VLam A b *)
    destruct (VHasType_lam_inv ad_wf2 HG' HT) as [[u HA'] [B0 Hb']].
    destruct (IHA n k G G' HG HG' W (ex_intro _ _ HA')) as [TA HTA].
    pose proof (ad_hasType_sort_of_weakN HG HG' W HTA HA') as HA_sort.
    assert (HAG : VCtxWF env2 U (A :: G)) by (split; [exact HG | exists u; exact HA_sort]).
    assert (HAG' : VCtxWF env2 U (vliftN n k A :: G')) by (split; [exact HG' | exists u; exact HA']).
    destruct (IHb n (S k) (A :: G) (vliftN n k A :: G') HAG HAG' (VCtxLiftN_succ A W)
                (ex_intro _ _ Hb')) as [Tb HTb].
    exists (VForallE A Tb). eapply VDF_lamDF; [exact HA_sort | exact HTb].
  - (* VForallE A B *)
    destruct (VHasType_forallE_inv ad_wf2 HT) as [[u HA'] [v HB']].
    destruct (IHA n k G G' HG HG' W (ex_intro _ _ HA')) as [TA HTA].
    pose proof (ad_hasType_sort_of_weakN HG HG' W HTA HA') as HA_sort.
    assert (HAG : VCtxWF env2 U (A :: G)) by (split; [exact HG | exists u; exact HA_sort]).
    assert (HAG' : VCtxWF env2 U (vliftN n k A :: G')) by (split; [exact HG' | exists u; exact HA']).
    destruct (IHB n (S k) (A :: G) (vliftN n k A :: G') HAG HAG' (VCtxLiftN_succ A W)
                (ex_intro _ _ HB')) as [TB HTB].
    pose proof (ad_hasType_sort_of_weakN HAG HAG' (VCtxLiftN_succ A W) HTB HB') as HB_sort.
    exists (VSort (VLIMax u v)). eapply VDF_forallEDF; [exact HA_sort | exact HB_sort].
Qed.

Lemma ad_weakN_ctxWF U n k G G' :
  VCtxWF env2 U G' ->
  VCtxLiftN n k G G' ->
  VCtxWF env2 U G.
Proof.
  intros HG' W.
  induction W as [As G0 Hlen | k0 G0 G0' C W0 IHW].
  - clear Hlen. induction As as [|X Xs IH]; simpl in *; [exact HG' | destruct HG' as [HG' _]; exact (IH HG')].
  - simpl in HG'. destruct HG' as [HG0' [u HC']].
    pose proof (IHW HG0') as HG0.
    split; [exact HG0 |].
    destruct (ad_weakN_exprWF HG0 HG0' W0 (ex_intro _ _ HC')) as [TC HTC].
    exists u. exact (ad_hasType_sort_of_weakN HG0 HG0' W0 HTC HC').
Qed.

Theorem DefEqInjectivity_add_def_aux : DefEqInjectivity env2.
Proof.
  constructor.
  - (* 1. defeq_sort_inv *)
    intros U G u v HG [T H].
    eapply (defeq_sort_inv Hinj (ad_forward_ctx HG)).
    exists (unf T). exact (ad_forward H).
  - (* 2. defeq_forallE_inv_stratified *)
    intros U G A B A' B' V V' n n' HG [T Heq] Hst1 Hst2.
    destruct (VHasTypeStratified_forallE_inv Hst1) as [m1 [u1 [v1 [Hm1 [Hwu1 [Hwv1 [HA1 HB1]]]]]]].
    destruct (VHasTypeStratified_forallE_inv Hst2) as [m2 [u2 [v2 [Hm2 [Hwu2 [Hwv2 [HA2 HB2]]]]]]].
    pose proof (VHasTypeStratified_hasType HA1) as HA1_t.
    pose proof (VHasTypeStratified_hasType HB1) as HB1_t.
    pose proof (VHasTypeStratified_hasType HA2) as HA2_t.
    pose proof (VHasTypeStratified_hasType HB2) as HB2_t.
    pose proof (ad_forward_ctx HG) as HG_u.
    pose proof (ad_forward Heq) as Heq_u. unfold unf in Heq_u; simpl in Heq_u.
    destruct (VIsDefEqU_forallE_inv Hwf Hinj HG_u (ex_intro _ _ Heq_u))
      as [[u0 HA0] [v0 HB0]].
    (* Align u0 with u1 and v0 with v1 and v2 via VIsDefEq_uniq_same in env *)
    pose proof (ad_forward HA1_t) as HA1_u. simpl in HA1_u.
    pose proof (ad_forward HB1_t) as HB1_u. simpl in HB1_u.
    pose proof (ad_forward HB2_t) as HB2_u. simpl in HB2_u.
    destruct (VIsDefEq_uniq_same Hwf Hinj HG_u (VIsDefEq_refl_l HA0) HA1_u) as [ws1 Hu01].
    pose proof (defeq_sort_inv Hinj HG_u (ex_intro _ _ Hu01)) as Heq_u01.
    destruct (VIsDefEq_levelWF HA0 (VCtxWF_levelWF Hwf HG_u)) as [_ [_ Hwu0]].
    assert (HA_u1 : VIsDefEq env U (map unf G) (unf A) (unf A') (VSort u1))
      by (eapply VDF_defeqDF; [apply (@VDF_sortDF env U (map unf G) u0 u1 Hwu0 Hwu1 Heq_u01) | exact HA0]).
    assert (HAG_u : VCtxWF env U (unf A :: map unf G))
      by (split; [exact HG_u | exists u1; exact HA1_u]).
    destruct (VIsDefEq_uniq_same Hwf Hinj HAG_u (VIsDefEq_refl_l HB0) HB1_u) as [ws2 Hv01].
    pose proof (defeq_sort_inv Hinj HAG_u (ex_intro _ _ Hv01)) as Heq_v01.
    destruct (VIsDefEq_levelWF HB0 (VCtxWF_levelWF Hwf HAG_u)) as [_ [_ Hwv0]].
    assert (HB_v1 : VIsDefEq env U (unf A :: map unf G) (unf B) (unf B') (VSort v1))
      by (eapply VDF_defeqDF; [apply (@VDF_sortDF env U (unf A :: map unf G) v0 v1 Hwv0 Hwv1 Heq_v01) | exact HB0]).
    (* Also show vlevel_equiv v1 v2 by comparing B' in unf A' :: map unf G *)
    assert (HAG'_u : VCtxWF env U (unf A' :: map unf G))
      by (split; [exact HG_u | exists u2; exact (ad_forward HA2_t)]).
    assert (HB'_v1_in_A' : VHasType env U (unf A' :: map unf G) (unf B') (VSort v1)).
    { eapply VIsDefEq_defeqDFC; [exact (VEnvWF_closed Hwf) | | exact (VIsDefEq_refl_r HB_v1)].
      eapply VIsDefEqCtx_succ; [apply VIsDefEqCtx_zero | exact HA_u1]. }
    destruct (VIsDefEq_uniq_same Hwf Hinj HAG'_u HB'_v1_in_A' HB2_u) as [ws3 Hv12].
    pose proof (defeq_sort_inv Hinj HAG'_u (ex_intro _ _ Hv12)) as Heq_v12.
    (* Lift HA_u1 and HB_v1 back to env2 and bridge A <-> unf A, B <-> unf B *)
    pose proof (ad_lift_back HG HA_u1) as HA_u1_2.
    assert (HAG : VCtxWF env2 U (A :: G)) by (split; [exact HG | exists u1; exact HA1_t]).
    assert (HAG' : VCtxWF env2 U (A' :: G)) by (split; [exact HG | exists u2; exact HA2_t]).
    pose proof (ad_lift_back HAG HB_v1) as HB_v1_2.
    pose proof (ad_hasType_unf HG HA1_t) as HA_eq1.
    pose proof (ad_hasType_unf HG HA2_t) as HA_eq2.
    (* Align u2 with u1 for HA_eq2 *)
    destruct (VIsDefEq_uniq_same Hwf Hinj HG_u (VIsDefEq_refl_r HA_u1) (ad_forward HA2_t)) as [ws4 Hu12].
    pose proof (defeq_sort_inv Hinj HG_u (ex_intro _ _ Hu12)) as Heq_u12.
    assert (HA_eq2_u1 : VIsDefEq env2 U G A' (unf A') (VSort u1))
      by (eapply VDF_defeqDF; [apply (@VDF_sortDF env2 U G u2 u1 Hwu2 Hwu1 (vlevel_equiv_symm Heq_u12)) | exact HA_eq2]).
    assert (HAA' : VIsDefEq env2 U G A A' (VSort u1))
      by (eapply VDF_trans; [exact HA_eq1 | eapply VDF_trans; [exact HA_u1_2 | apply VDF_symm; exact HA_eq2_u1]]).
    pose proof (ad_hasType_unf HAG HB1_t) as HB_eq1.
    pose proof (ad_hasType_unf HAG' HB2_t) as HB_eq2'.
    assert (HB_eq2_v1' : VIsDefEq env2 U (A' :: G) B' (unf B') (VSort v1))
      by (eapply VDF_defeqDF; [apply (@VDF_sortDF env2 U (A' :: G) v2 v1 Hwv2 Hwv1 (vlevel_equiv_symm Heq_v12)) | exact HB_eq2']).
    assert (HB_eq2_v1 : VIsDefEq env2 U (A :: G) B' (unf B') (VSort v1)).
    { eapply VIsDefEq_defeqDFC; [exact (VEnvWF_closed ad_wf2) | | exact HB_eq2_v1'].
      eapply VIsDefEqCtx_succ; [apply VIsDefEqCtx_zero | apply VDF_symm; exact HAA']. }
    assert (HBB' : VIsDefEq env2 U (A :: G) B B' (VSort v1))
      by (eapply VDF_trans; [exact HB_eq1 | eapply VDF_trans; [exact HB_v1_2 | apply VDF_symm; exact HB_eq2_v1]]).
    split.
    + exists u1. split; [exact HAA' |].
      apply VHasTypeStratified_mono with (m := m1); [lia | exact HA1].
    + exists v1. repeat split; [exact HBB' | apply VHasTypeStratified_mono with (m := m1); [lia | exact HB1] |].
      apply VHasTypeStratified_mono with (m := S m2); [lia |].
      eapply VHTSt_defeq with (u := VLSucc v2).
      * exact Hwv2.
      * apply VDF_sortDF; [exact Hwv2 | exact Hwv1 | apply vlevel_equiv_symm; exact Heq_v12].
      * apply VHTSt_base. apply VHTSt_sort'; [exact Hwv2 | exact Hwv2 | apply vlevel_equiv_refl].
      * apply VHTSt_base. apply VHTSt_sort'; [exact Hwv1 | exact Hwv2 | exact Heq_v12].
      * exact HB2.
  - (* 3. defeq_sort_forallE_inv *)
    intros U G u A B HG [T H].
    apply (defeq_sort_forallE_inv Hinj (ad_forward_ctx HG) (u := u) (A := unf A) (B := unf B)).
    exists (unf T). exact (ad_forward H).
  - (* 4. defeq_weakN_iff *)
    intros U n k G G' e1 e2 HG' W. split.
    + intros [T H].
      pose proof (ad_weakN_ctxWF HG' W) as HG.
      destruct (ad_weakN_exprWF HG HG' W (ex_intro _ _ (VIsDefEq_refl_l H))) as [T1 HT1].
      destruct (ad_weakN_exprWF HG HG' W (ex_intro _ _ (VIsDefEq_refl_r H))) as [T2 HT2].
      pose proof (ad_forward H) as H_u. unfold unf in H_u.
      rewrite <- !(@vunfold_const_vliftN c rhs _ ad_rhs_closed) in H_u.
      pose proof (ad_forward_ctx HG') as HG'_u.
      pose proof (VCtxLiftN_map_f (fun e m j => @vunfold_const_vliftN c rhs e ad_rhs_closed m j) W) as W_u.
      destruct (proj1 (defeq_weakN_iff Hinj HG'_u W_u) (ex_intro _ _ H_u)) as [Tu HTu].
      pose proof (ad_lift_back HG HTu) as HTu2.
      pose proof (ad_hasType_unf HG HT1) as He1_unf.
      pose proof (ad_hasType_unf HG HT2) as He2_unf.
      destruct (ad_type_conv HG (VIsDefEq_refl_r He1_unf) (VIsDefEq_refl_l HTu2)) as [u1 Hc1].
      destruct (ad_type_conv HG (VIsDefEq_refl_r He2_unf) (VIsDefEq_refl_r HTu2)) as [u2 Hc2].
      exists Tu.
      eapply VDF_trans;
        [eapply VDF_defeqDF; [exact Hc1 | exact He1_unf]
        | eapply VDF_trans; [exact HTu2 | apply VDF_symm; eapply VDF_defeqDF; [exact Hc2 | exact He2_unf]]].
    + intros [T H]. exists (vliftN n k T).
      exact (VIsDefEq_weakN (VEnvWF_closed ad_wf2) H W).
Qed.

End AddDefPreservation.

Theorem DefEqInjectivity_add_def env dv env1 :
  VEnvWF env ->
  DefEqInjectivity env ->
  VDefValWF env dv ->
  venv_add_const env (vdv_name dv) (vdv_to_constant dv) = Some env1 ->
  DefEqInjectivity (venv_add_defeq env1 (vdef_to_defeq dv)).
Proof.
  intros Hwf Hinj Hval Hadd1.
  exact (@DefEqInjectivity_add_def_aux env dv env1 Hwf Hinj Hval Hadd1).
Qed.



(* ========================================================================= *)
(* 4. Preservation of ALL 4 Fields of DefEqInjectivity under venv_add_const  *)
(* ========================================================================= *)

Lemma VLevel_eq_dec : forall u v : VLevel, {u = v} + {u <> v}.
Proof. decide equality; apply Nat.eq_dec. Qed.

Lemma list_VLevel_eq_dec : forall us vs : list VLevel, {us = vs} + {us <> vs}.
Proof. apply list_eq_dec. apply VLevel_eq_dec. Qed.

Definition ls_eqb (us vs : list VLevel) : bool :=
  if list_VLevel_eq_dec us vs then true else false.

Lemma ls_eqb_eq us vs : ls_eqb us vs = true <-> us = vs.
Proof.
  unfold ls_eqb. destruct (list_VLevel_eq_dec us vs); split; intros; congruence.
Qed.

Lemma ls_eqb_refl us : ls_eqb us us = true.
Proof. apply ls_eqb_eq; reflexivity. Qed.

(* Finite-graph union-find on level lists (zero axioms, zero classical choice) *)
Definition merge_edge (a b : list VLevel) (f : list VLevel -> list VLevel)
  : list VLevel -> list VLevel :=
  let ra := f a in
  let rb := f b in
  fun x => if ls_eqb (f x) rb then ra else f x.

Fixpoint union_find (E : list (list VLevel * list VLevel))
  : list VLevel -> list VLevel :=
  match E with
  | [] => fun x => x
  | (a, b) :: E' => merge_edge a b (union_find E')
  end.

Lemma uf_edge_eq E a b :
  In (a, b) E -> union_find E a = union_find E b.
Proof.
  induction E as [|[x y] E' IH]; intros Hin; simpl in *; [contradiction |].
  destruct Hin as [Heq | Hin].
  - inversion Heq; subst x y. unfold merge_edge.
    rewrite ls_eqb_refl.
    destruct (ls_eqb (union_find E' a) (union_find E' b)); reflexivity.
  - unfold merge_edge. rewrite (IH Hin). reflexivity.
Qed.

Lemma uf_equiv E :
  Forall (fun p => Forall2 vlevel_equiv (fst p) (snd p)) E ->
  forall x, Forall2 vlevel_equiv (union_find E x) x.
Proof.
  induction E as [|[a b] E' IH]; intros Hvalid x; simpl.
  - apply Forall2_vlevel_equiv_refl.
  - inversion Hvalid as [| ? ? Hab Hrest]; subst; simpl in Hab.
    unfold merge_edge.
    destruct (ls_eqb (union_find E' x) (union_find E' b)) eqn:Heq.
    + apply ls_eqb_eq in Heq.
      eapply Forall2_vlevel_equiv_trans; [exact (IH Hrest a) |].
      eapply Forall2_vlevel_equiv_trans; [exact Hab |].
      eapply Forall2_vlevel_equiv_trans; [apply Forall2_vlevel_equiv_symm; exact (IH Hrest b) |].
      rewrite <- Heq. exact (IH Hrest x).
    + exact (IH Hrest x).
Qed.

Lemma uf_in_verts E V :
  (forall a b, In (a, b) E -> In a V /\ In b V) ->
  forall x, In x V -> In (union_find E x) V.
Proof.
  induction E as [|[a b] E' IH]; intros Hcov x Hx; simpl; [exact Hx |].
  assert (Hcov' : forall u v, In (u, v) E' -> In u V /\ In v V)
    by (intros u v Huv; apply Hcov; right; exact Huv).
  unfold merge_edge.
  destruct (ls_eqb (union_find E' x) (union_find E' b)).
  - apply (IH Hcov' a). exact (proj1 (Hcov a b (or_introl eq_refl))).
  - apply (IH Hcov' x Hx).
Qed.

Fixpoint list_index (V : list (list VLevel)) (x : list VLevel) : nat :=
  match V with
  | [] => 0
  | y :: V' => if ls_eqb y x then 0 else S (list_index V' x)
  end.

Lemma list_index_spec V x :
  In x V ->
  list_index V x < List.length V /\ nth (list_index V x) V [] = x.
Proof.
  induction V as [|y V' IH]; intros Hin; simpl in *; [contradiction |].
  destruct (ls_eqb y x) eqn:Heq.
  - apply ls_eqb_eq in Heq; subst. split; [lia | reflexivity].
  - destruct Hin as [Hy | Hin].
    + subst. rewrite ls_eqb_refl in Heq; discriminate.
    + destruct (IH Hin) as [Hlt Hnth]. split; [lia | exact Hnth].
Qed.

Definition edge_endpoints (E : list (list VLevel * list VLevel)) : list (list VLevel) :=
  flat_map (fun p => [fst p; snd p]) E.

Lemma edge_endpoints_in E a b :
  In (a, b) E -> In a (edge_endpoints E) /\ In b (edge_endpoints E).
Proof.
  intros Hin. unfold edge_endpoints. split; apply in_flat_map;
    exists (a, b); simpl; auto.
Qed.

Lemma edge_endpoints_app E1 E2 :
  edge_endpoints (E1 ++ E2) = edge_endpoints E1 ++ edge_endpoints E2.
Proof. unfold edge_endpoints. apply flat_map_app. Qed.

Lemma edge_endpoints_incl E1 E2 :
  incl E1 E2 -> incl (edge_endpoints E1) (edge_endpoints E2).
Proof.
  intros Hincl x Hx. unfold edge_endpoints in *.
  apply in_flat_map in Hx. destruct Hx as [[a b] [Hp Hmem]].
  apply in_flat_map. exists (a, b). split; [exact (Hincl _ Hp) | exact Hmem].
Qed.

(* Constant-to-de-Bruijn-variable erasure *)
Fixpoint erase_c (c : name) (idx : list VLevel -> nat) (depth : nat) (e : VExpr) : VExpr :=
  match e with
  | VBVar i => VBVar i
  | VSort u => VSort u
  | VConst c' ls => if name_eqb c' c then VBVar (depth + idx ls) else VConst c' ls
  | VApp f a => VApp (erase_c c idx depth f) (erase_c c idx depth a)
  | VLam A b => VLam (erase_c c idx depth A) (erase_c c idx (S depth) b)
  | VForallE A B => VForallE (erase_c c idx depth A) (erase_c c idx (S depth) B)
  end.

Fixpoint erase_c_ctx (c : name) (idx : list VLevel -> nat) (G : list VExpr) : list VExpr :=
  match G with
  | [] => []
  | A :: G' => erase_c c idx (List.length G') A :: erase_c_ctx c idx G'
  end.

Lemma erase_c_ctx_length c idx G :
  List.length (erase_c_ctx c idx G) = List.length G.
Proof. induction G; simpl; auto. Qed.

Lemma erase_c_no_const c idx d e :
  vexpr_no_const c e -> erase_c c idx d e = e.
Proof.
  revert d. induction e; intros d H; simpl in *; try reflexivity.
  - destruct (name_eqb n c) eqn:E; [apply name_eqb_eq in E; contradiction | reflexivity].
  - destruct H; f_equal; auto.
  - destruct H; f_equal; auto.
  - destruct H; f_equal; auto.
Qed.

Lemma erase_c_vliftN c idx e :
  forall d n k, k <= d ->
    vliftN n k (erase_c c idx d e) = erase_c c idx (n + d) (vliftN n k e).
Proof.
  induction e; intros d n0 k Hkd; simpl; try reflexivity.
  - destruct (name_eqb n c) eqn:E; [| reflexivity].
    simpl. unfold vliftVar.
    assert (Hlt : (d + idx l <? k) = false) by (apply Nat.ltb_ge; lia).
    rewrite Hlt. f_equal. lia.
  - f_equal; auto.
  - f_equal; [auto |].
    replace (S (n0 + d)) with (n0 + S d) by lia.
    apply IHe2; lia.
  - f_equal; [auto |].
    replace (S (n0 + d)) with (n0 + S d) by lia.
    apply IHe2; lia.
Qed.

Lemma erase_c_vlift c idx d e :
  vlift (erase_c c idx d e) = erase_c c idx (S d) (vlift e).
Proof.
  unfold vlift. exact (@erase_c_vliftN c idx e d 1 0 (Nat.le_0_l d)).
Qed.

Lemma erase_c_vinst c idx e v :
  forall d k,
    vinst (erase_c c idx (S (k + d)) e) (erase_c c idx d v) k =
    erase_c c idx (k + d) (vinst e v k).
Proof.
  induction e; intros d k; simpl; try reflexivity.
  - unfold vinstVar. destruct (n <? k); [reflexivity |].
    destruct (Nat.eqb n k); [| reflexivity].
    apply erase_c_vliftN; lia.
  - destruct (name_eqb n c) eqn:E; [| reflexivity].
    simpl. unfold vinstVar.
    assert (Hlt : (S (k + d + idx l) <? k) = false) by (apply Nat.ltb_ge; lia).
    assert (Heq : Nat.eqb (S (k + d + idx l)) k = false) by (apply Nat.eqb_neq; lia).
    rewrite Hlt, Heq. f_equal.
  - f_equal; auto.
  - f_equal; [auto |].
    replace (S (S (k + d))) with (S (S k + d)) by lia.
    replace (S (k + d)) with (S k + d) by lia.
    apply IHe2.
  - f_equal; [auto |].
    replace (S (S (k + d))) with (S (S k + d)) by lia.
    replace (S (k + d)) with (S k + d) by lia.
    apply IHe2.
Qed.

Lemma erase_c_vinst0 c idx d e v :
  vinst0 (erase_c c idx (S d) e) (erase_c c idx d v) =
  erase_c c idx d (vinst0 e v).
Proof.
  unfold vinst0. exact (@erase_c_vinst c idx e v d 0).
Qed.

Lemma erase_c_VLookup c idx G C_bot i ty :
  VLookup G i ty ->
  VLookup (erase_c_ctx c idx G ++ C_bot) i (erase_c c idx (List.length G) ty).
Proof.
  induction 1 as [G A | G A B i Hlk IH]; simpl.
  - rewrite <- erase_c_vlift. constructor.
  - rewrite <- erase_c_vlift. constructor. exact IH.
Qed.

Lemma VLookup_cbot G_pre C_bot k A :
  k < List.length C_bot ->
  vclosed (nth k C_bot (VSort VLZero)) ->
  nth k C_bot (VSort VLZero) = A ->
  VLookup (G_pre ++ C_bot) (List.length G_pre + k) A.
Proof.
  intros Hlt Hcl Heq. subst A.
  induction G_pre as [|X Xs IH]; simpl.
  - revert k Hlt Hcl.
    induction C_bot as [|Y Ys IHY]; intros k Hlt Hcl; simpl in *; [lia |].
    destruct k as [|k'].
    + replace Y with (vlift Y) at 2
        by (unfold vlift; apply vclosedN_vliftN_eq; exact Hcl).
      constructor.
    + replace (nth k' Ys (VSort VLZero)) with (vlift (nth k' Ys (VSort VLZero)))
        by (unfold vlift; apply vclosedN_vliftN_eq; exact Hcl).
      constructor. apply IHY; [lia | exact Hcl].
  - replace (nth k C_bot (VSort VLZero)) with (vlift (nth k C_bot (VSort VLZero)))
      by (unfold vlift; apply vclosedN_vliftN_eq; exact Hcl).
    constructor. exact IH.
Qed.

Lemma VCtxLiftN_k_le n k G G' :
  VCtxLiftN n k G G' ->
  k <= List.length G /\ List.length G' = n + List.length G.
Proof.
  induction 1 as [As G0 Hlen | k0 G0 G0' C W0 [Hk Hlen]]; simpl.
  - subst n. rewrite length_app. lia.
  - lia.
Qed.

Lemma erase_c_ctx_app c idx As G :
  exists As',
    List.length As' = List.length As /\
    erase_c_ctx c idx (As ++ G) = As' ++ erase_c_ctx c idx G.
Proof.
  induction As as [|A As IH]; simpl.
  - exists []. split; reflexivity.
  - destruct IH as [As' [Hlen Heq]].
    exists (erase_c c idx (List.length (As ++ G)) A :: As').
    simpl. split; [lia | congruence].
Qed.

Lemma erase_c_VCtxLiftN c idx C_bot n k G G' :
  VCtxLiftN n k G G' ->
  VCtxLiftN n k (erase_c_ctx c idx G ++ C_bot) (erase_c_ctx c idx G' ++ C_bot).
Proof.
  induction 1 as [As G0 Hlen | k0 G0 G0' C W0 IH]; simpl.
  - destruct (erase_c_ctx_app c idx As G0) as [As' [Hlen' Heq]].
    rewrite Heq, <- app_assoc.
    constructor. lia.
  - pose proof (VCtxLiftN_k_le W0) as [Hk0 Hlen0].
    rewrite Hlen0, <- (@erase_c_vliftN c idx C (List.length G0) n k0 Hk0).
    constructor. exact IH.
Qed.

(* Syntactic occurrences of `VConst c ls` *)
Fixpoint expr_c_levels (c : name) (e : VExpr) : list (list VLevel) :=
  match e with
  | VBVar _ | VSort _ => []
  | VConst c' ls => if name_eqb c' c then [ls] else []
  | VApp f a => expr_c_levels c f ++ expr_c_levels c a
  | VLam A b => expr_c_levels c A ++ expr_c_levels c b
  | VForallE A B => expr_c_levels c A ++ expr_c_levels c B
  end.

Definition ctx_c_levels (c : name) (G : list VExpr) : list (list VLevel) :=
  flat_map (expr_c_levels c) G.

Lemma expr_c_levels_no_const c e :
  vexpr_no_const c e -> expr_c_levels c e = [].
Proof.
  induction e; intros H; simpl in *; try reflexivity.
  - destruct (name_eqb n c) eqn:E; [apply name_eqb_eq in E; contradiction | reflexivity].
  - destruct H; rewrite IHe1, IHe2 by assumption; reflexivity.
  - destruct H; rewrite IHe1, IHe2 by assumption; reflexivity.
  - destruct H; rewrite IHe1, IHe2 by assumption; reflexivity.
Qed.

Lemma expr_c_levels_vliftN c n k e :
  expr_c_levels c (vliftN n k e) = expr_c_levels c e.
Proof.
  revert k. induction e; intros k; simpl; try reflexivity;
    rewrite IHe1, IHe2; reflexivity.
Qed.

Lemma expr_c_levels_vinst c e v k :
  incl (expr_c_levels c (vinst e v k)) (expr_c_levels c e ++ expr_c_levels c v).
Proof.
  revert k. induction e; intros k x Hx; simpl in *.
  - unfold vinstVar in Hx. destruct (n <? k); simpl in Hx; [contradiction |].
    destruct (Nat.eqb n k); simpl in Hx; [| contradiction].
    rewrite expr_c_levels_vliftN in Hx. exact Hx.
  - contradiction.
  - apply in_or_app; left; exact Hx.
  - apply in_app_or in Hx as [Hx | Hx].
    + pose proof (IHe1 k x Hx) as H1. apply in_app_or in H1 as [H1 | H1];
        apply in_or_app; [left; apply in_or_app; left; exact H1 | right; exact H1].
    + pose proof (IHe2 k x Hx) as H2. apply in_app_or in H2 as [H2 | H2];
        apply in_or_app; [left; apply in_or_app; right; exact H2 | right; exact H2].
  - apply in_app_or in Hx as [Hx | Hx].
    + pose proof (IHe1 k x Hx) as H1. apply in_app_or in H1 as [H1 | H1];
        apply in_or_app; [left; apply in_or_app; left; exact H1 | right; exact H1].
    + pose proof (IHe2 (S k) x Hx) as H2. apply in_app_or in H2 as [H2 | H2];
        apply in_or_app; [left; apply in_or_app; right; exact H2 | right; exact H2].
  - apply in_app_or in Hx as [Hx | Hx].
    + pose proof (IHe1 k x Hx) as H1. apply in_app_or in H1 as [H1 | H1];
        apply in_or_app; [left; apply in_or_app; left; exact H1 | right; exact H1].
    + pose proof (IHe2 (S k) x Hx) as H2. apply in_app_or in H2 as [H2 | H2];
        apply in_or_app; [left; apply in_or_app; right; exact H2 | right; exact H2].
Qed.

Lemma expr_c_levels_VLookup c G i ty :
  VLookup G i ty -> incl (expr_c_levels c ty) (ctx_c_levels c G).
Proof.
  induction 1 as [G A | G A B i Hlk IH]; unfold vlift; intros x Hx;
    rewrite expr_c_levels_vliftN in Hx; unfold ctx_c_levels in *; simpl;
    apply in_or_app; [left; exact Hx | right; exact (IH x Hx)].
Qed.

Lemma vclosedN_vliftN_inv n k d e :
  k <= d -> vclosedN (n + d) (vliftN n k e) -> vclosedN d e.
Proof.
  revert k d. induction e; intros k d Hkd H; simpl in *; try exact I.
  - unfold vliftVar in H. destruct (n0 <? k) eqn:E.
    + apply Nat.ltb_lt in E. lia.
    + lia.
  - destruct H; split; [eapply IHe1 | eapply IHe2]; eassumption.
  - destruct H as [H1 H2]; split; [eapply IHe1; eassumption |].
    eapply IHe2 with (k := S k); [lia | replace (n + S d) with (S (n + d)) by lia; exact H2].
  - destruct H as [H1 H2]; split; [eapply IHe1; eassumption |].
    eapply IHe2 with (k := S k); [lia | replace (n + S d) with (S (n + d)) by lia; exact H2].
Qed.

Lemma vlevelWF_vliftN_inv U n k e :
  vlevelWF U (vliftN n k e) -> vlevelWF U e.
Proof.
  revert k. induction e; intros k H; simpl in *; try assumption.
  - destruct H; split; eauto.
  - destruct H; split; eauto.
  - destruct H; split; eauto.
Qed.

Section AddConstPreservation.

Variable env : VEnv.
Variable c : name.
Variable ci : VConstant.
Variable env1 : VEnv.

Hypothesis Hwf : VEnvWF env.
Hypothesis Hinj : DefEqInjectivity env.
Hypothesis Hci : VConstantWF env ci.
Hypothesis Hadd : venv_add_const env c ci = Some env1.

Let ty0 : VExpr := vc_type ci.
Let U0 : nat := vc_uvars ci.

Lemma ac_none : venv_constants env c = None.
Proof.
  pose proof Hadd as H. unfold venv_add_const in H.
  destruct (venv_constants env c); [discriminate | reflexivity].
Qed.

Lemma ac_ord : venv_ordered env env1.
Proof. exact (venv_add_const_ordered _ _ _ Hadd). Qed.

Lemma ac_wf1 : VEnvWF env1.
Proof. eapply VEnvWF_add_const; eassumption. Qed.

Lemma ac_const1 : venv_constants env1 c = Some ci.
Proof. exact (venv_add_const_lookup_self _ _ _ Hadd). Qed.

Lemma ac_ty_closed : vclosed ty0.
Proof. exact (proj2 Hci). Qed.

Lemma ac_ty_no_const : vexpr_no_const c ty0.
Proof.
  destruct (proj1 Hci) as [u Hu].
  destruct (VEnvWF_no_const Hwf ac_none) as [Hcs Hdfs].
  exact (proj1 (VIsDefEq_no_const ac_none Hcs Hdfs (Forall_nil _) Hu)).
Qed.

Lemma ac_const_other m ci' :
  venv_constants env1 m = Some ci' ->
  (m = c /\ ci' = ci) \/ (m <> c /\ venv_constants env m = Some ci').
Proof.
  intros Hm. rewrite (venv_add_const_constants_eq m Hadd) in Hm.
  destruct (name_eqb m c) eqn:E.
  - apply name_eqb_eq in E. inversion Hm; subst. left; auto.
  - right. split; [intros ->; rewrite name_eqb_refl in E; discriminate | exact Hm].
Qed.

Definition ac_edges_valid (U : nat) (E : list (list VLevel * list VLevel)) : Prop :=
  Forall (fun p =>
    Forall (vlevel_wf U) (fst p) /\
    Forall (vlevel_wf U) (snd p) /\
    List.length (fst p) = U0 /\
    Forall2 vlevel_equiv (fst p) (snd p)) E.

Definition ac_verts_valid (U : nat) (V : list (list VLevel)) : Prop :=
  Forall (fun ls => Forall (vlevel_wf U) ls /\ List.length ls = U0) V.

Definition ac_cbot (V : list (list VLevel)) : list VExpr :=
  map (fun ls => vinstL ls ty0) V.

Definition ac_idx (E : list (list VLevel * list VLevel)) (V : list (list VLevel))
  (ls : list VLevel) : nat :=
  list_index V (union_find E ls).

Lemma ac_edges_valid_app U E1 E2 :
  ac_edges_valid U E1 -> ac_edges_valid U E2 -> ac_edges_valid U (E1 ++ E2).
Proof. intros H1 H2. unfold ac_edges_valid in *. apply Forall_app; auto. Qed.

Lemma ac_edges_to_equiv U E :
  ac_edges_valid U E ->
  Forall (fun p => Forall2 vlevel_equiv (fst p) (snd p)) E.
Proof.
  intros H. eapply Forall_impl; [| exact H].
  intros p [_ [_ [_ Heq]]]. exact Heq.
Qed.

Lemma ac_verts_valid_endpoints U E :
  ac_edges_valid U E -> ac_verts_valid U (edge_endpoints E).
Proof.
  induction E as [|[a b] E' IH]; intros H; simpl; [constructor |].
  inversion H as [| ? ? [Hwa [Hwb [Hla Hab]]] Hrest]; subst; simpl in *.
  pose proof (Forall2_length Hab) as Hlab.
  constructor; [split; assumption |].
  constructor; [split; [exact Hwb | congruence] |].
  exact (IH Hrest).
Qed.

Lemma ac_cbot_wf U V :
  ac_verts_valid U V -> VCtxWF env U (ac_cbot V).
Proof.
  induction V as [|ls V' IH]; intros HV; simpl; [exact I |].
  inversion HV as [| ? ? [Hls Hlen] Hrest]; subst.
  split; [exact (IH Hrest) |].
  destruct (proj1 Hci) as [u_ci Hu_ci].
  exists (vlevel_inst ls u_ci).
  apply (VIsDefEq_weak0 (ac_cbot V') (VEnvWF_closed Hwf)).
  exact (VIsDefEq_instL Hls Hu_ci).
Qed.

Lemma ac_forward_exists U G e1 e2 A :
  VIsDefEq env1 U G e1 e2 A ->
  exists E,
    ac_edges_valid U E /\
    incl (expr_c_levels c e1) (edge_endpoints E ++ ctx_c_levels c G) /\
    incl (expr_c_levels c e2) (edge_endpoints E ++ ctx_c_levels c G) /\
    incl (expr_c_levels c A)  (edge_endpoints E ++ ctx_c_levels c G) /\
    (forall E' V,
       incl E E' ->
       ac_edges_valid U E' ->
       ac_verts_valid U V ->
       (forall a b, In (a, b) E' -> In a V /\ In b V) ->
       let idx := ac_idx E' V in
       VIsDefEq env U (erase_c_ctx c idx G ++ ac_cbot V)
         (erase_c c idx (List.length G) e1)
         (erase_c c idx (List.length G) e2)
         (erase_c c idx (List.length G) A)).
Proof.
  intros H.
  destruct (VEnvWF_no_const Hwf ac_none) as [Hcs Hdfs].
  pose proof (VEnvWF_closed Hwf) as Hcl.
  induction H.
  - (* VDF_bvar *)
    exists []. repeat split; [constructor | | | |].
    + intros x Hx; simpl in Hx; contradiction.
    + intros x Hx; simpl in Hx; contradiction.
    + intros x Hx; simpl. exact (expr_c_levels_VLookup H Hx).
    + intros E' V _ _ _ _ idx. apply VDF_bvar. apply erase_c_VLookup. exact H.
  - (* VDF_symm *)
    destruct IHVIsDefEq as [E [Hv [Hi1 [Hi2 [HiA Htr]]]]].
    exists E. repeat split; try assumption.
    intros E' V Hincl Hv' HV Hcov idx.
    apply VDF_symm. exact (Htr E' V Hincl Hv' HV Hcov).
  - (* VDF_trans *)
    destruct IHVIsDefEq1 as [E1 [Hv1 [Hi1a [Hi1b [Hi1A Htr1]]]]].
    destruct IHVIsDefEq2 as [E2 [Hv2 [Hi2a [Hi2b [Hi2A Htr2]]]]].
    exists (E1 ++ E2). repeat split.
    + apply ac_edges_valid_app; assumption.
    + intros x Hx. rewrite edge_endpoints_app.
      destruct (in_app_or _ _ _ (Hi1a x Hx)) as [Hin0 | Hin0];
        [apply in_or_app; left; apply in_or_app; left; exact Hin0 | apply in_or_app; right; exact Hin0].
    + intros x Hx. rewrite edge_endpoints_app.
      destruct (in_app_or _ _ _ (Hi2b x Hx)) as [Hin0 | Hin0];
        [apply in_or_app; left; apply in_or_app; right; exact Hin0 | apply in_or_app; right; exact Hin0].
    + intros x Hx. rewrite edge_endpoints_app.
      destruct (in_app_or _ _ _ (Hi1A x Hx)) as [Hin0 | Hin0];
        [apply in_or_app; left; apply in_or_app; left; exact Hin0 | apply in_or_app; right; exact Hin0].
    + intros E' V Hincl Hv' HV Hcov idx.
      apply incl_app_inv in Hincl as [Hincl1 Hincl2].
      eapply VDF_trans; [exact (Htr1 E' V Hincl1 Hv' HV Hcov) | exact (Htr2 E' V Hincl2 Hv' HV Hcov)].
  - (* VDF_sortDF *)
    exists []. repeat split; [constructor | intros x Hx; simpl in Hx; contradiction | intros x Hx; simpl in Hx; contradiction | intros x Hx; simpl in Hx; contradiction |].
    intros E' V _ _ _ _ idx. apply VDF_sortDF; assumption.
  - (* VDF_constDF *)
    destruct (ac_const_other H) as [[-> ->] | [Hne Hm]].
    + exists [(ls1, ls2)]. repeat split.
      * constructor; [simpl; repeat split; assumption | constructor].
      * intros x Hx; simpl in Hx; rewrite name_eqb_refl in Hx.
        destruct Hx as [<- | []]; simpl; auto.
      * intros x Hx; simpl in Hx; rewrite name_eqb_refl in Hx.
        destruct Hx as [<- | []]; simpl; auto.
      * rewrite expr_c_levels_no_const by (apply vexpr_no_const_vinstL; exact ac_ty_no_const).
        intros x [].
      * intros E' V Hincl Hv' HV Hcov idx.
        simpl. rewrite name_eqb_refl.
        rewrite erase_c_no_const by (apply vexpr_no_const_vinstL; exact ac_ty_no_const).
        assert (Hin12 : In (ls1, ls2) E') by (apply Hincl; left; reflexivity).
        pose proof (Hcov ls1 ls2 Hin12) as [Hv1 Hv2].
        assert (Huf_eq : union_find E' ls1 = union_find E' ls2) by (exact (uf_edge_eq Hin12)).
        unfold idx, ac_idx. rewrite Huf_eq.
        pose proof (uf_in_verts Hcov Hv2) as Huf_in.
        destruct (list_index_spec Huf_in) as [Hk_lt Hk_nth].
        set (k := list_index V (union_find E' ls2)) in *.
        pose proof (uf_equiv (ac_edges_to_equiv Hv') ls1) as Hrep_eq1.
        rewrite Huf_eq, <- Hk_nth in Hrep_eq1.
        pose proof (proj1 (Forall_forall _ _) HV _ (nth_In V [] Hk_lt)) as [Hrep_wf Hrep_len].
        destruct (proj1 Hci) as [u_ci Hu_ci].
        assert (Hty_eq : VIsDefEq env U (erase_c_ctx c (ac_idx E' V) G ++ ac_cbot V)
                           (vinstL (nth k V []) ty0) (vinstL ls1 ty0)
                           (VSort (vlevel_inst (nth k V []) u_ci))).
        { apply (VIsDefEq_weak0 (erase_c_ctx c (ac_idx E' V) G ++ ac_cbot V) Hcl).
          eapply VIsDefEq_eqUpToLevels; [exact Hwf | exact I | exact (VIsDefEq_instL Hrep_wf Hu_ci) |].
          apply VEqUpToLevels_vinstL_any; assumption. }
        eapply VDF_defeqDF; [exact Hty_eq |].
        apply VDF_bvar.
        rewrite <- (erase_c_ctx_length c (ac_idx E' V) G).
        eapply VLookup_cbot.
        -- unfold ac_cbot. rewrite length_map. exact Hk_lt.
        -- unfold ac_cbot.
           rewrite (nth_indep _ (VSort VLZero) (vinstL [] ty0)) by (rewrite length_map; exact Hk_lt).
           rewrite (map_nth (fun ls => vinstL ls ty0) V [] k).
           apply vinstL_preserves_vclosedN; exact ac_ty_closed.
        -- unfold ac_cbot.
           rewrite (nth_indep _ (VSort VLZero) (vinstL [] ty0)) by (rewrite length_map; exact Hk_lt).
           rewrite (map_nth (fun ls => vinstL ls ty0) V [] k). reflexivity.
    + exists []. repeat split; [constructor | | | |].
      * intros x Hx; simpl in Hx.
        destruct (name_eqb c0 c) eqn:E; [apply name_eqb_eq in E; contradiction | contradiction].
      * intros x Hx; simpl in Hx.
        destruct (name_eqb c0 c) eqn:E; [apply name_eqb_eq in E; contradiction | contradiction].
      * rewrite expr_c_levels_no_const by (apply vexpr_no_const_vinstL; exact (Hcs _ _ Hm)).
        intros x [].
      * intros E' V _ _ _ _ idx. simpl.
        destruct (name_eqb c0 c) eqn:E; [apply name_eqb_eq in E; contradiction |].
        rewrite erase_c_no_const by (apply vexpr_no_const_vinstL; exact (Hcs _ _ Hm)).
        eapply VDF_constDF; eassumption.
  - (* VDF_appDF *)
    destruct IHVIsDefEq1 as [E1 [Hv1 [Hif1 [Hif2 [HiAB Htr1]]]]].
    destruct IHVIsDefEq2 as [E2 [Hv2 [Hia1 [Hia2 [HiA Htr2]]]]].
    exists (E1 ++ E2). repeat split.
    + apply ac_edges_valid_app; assumption.
    + intros x Hx; simpl in Hx; rewrite edge_endpoints_app.
      apply in_app_or in Hx as [Hx | Hx].
      * destruct (in_app_or _ _ _ (Hif1 x Hx)) as [Hin0 | Hin0];
          [apply in_or_app; left; apply in_or_app; left; exact Hin0 | apply in_or_app; right; exact Hin0].
      * destruct (in_app_or _ _ _ (Hia1 x Hx)) as [Hin0 | Hin0];
          [apply in_or_app; left; apply in_or_app; right; exact Hin0 | apply in_or_app; right; exact Hin0].
    + intros x Hx; simpl in Hx; rewrite edge_endpoints_app.
      apply in_app_or in Hx as [Hx | Hx].
      * destruct (in_app_or _ _ _ (Hif2 x Hx)) as [Hin0 | Hin0];
          [apply in_or_app; left; apply in_or_app; left; exact Hin0 | apply in_or_app; right; exact Hin0].
      * destruct (in_app_or _ _ _ (Hia2 x Hx)) as [Hin0 | Hin0];
          [apply in_or_app; left; apply in_or_app; right; exact Hin0 | apply in_or_app; right; exact Hin0].
    + intros x Hx; rewrite edge_endpoints_app.
      pose proof (@expr_c_levels_vinst c _ _ 0 x Hx) as Hba.
      apply in_app_or in Hba as [Hb | Ha].
      * assert (Hab : In x (expr_c_levels c (VForallE A B))) by (simpl; apply in_or_app; right; exact Hb).
        destruct (in_app_or _ _ _ (HiAB x Hab)) as [Hin0 | Hin0];
          [apply in_or_app; left; apply in_or_app; left; exact Hin0 | apply in_or_app; right; exact Hin0].
      * destruct (in_app_or _ _ _ (Hia1 x Ha)) as [Hin0 | Hin0];
          [apply in_or_app; left; apply in_or_app; right; exact Hin0 | apply in_or_app; right; exact Hin0].
    + intros E' V Hincl Hv' HV Hcov idx.
      apply incl_app_inv in Hincl as [Hincl1 Hincl2].
      simpl. rewrite <- erase_c_vinst0.
      eapply VDF_appDF; [exact (Htr1 E' V Hincl1 Hv' HV Hcov) | exact (Htr2 E' V Hincl2 Hv' HV Hcov)].
  - (* VDF_lamDF *)
    destruct IHVIsDefEq1 as [E1 [Hv1 [HiA1 [HiA2 [_ Htr1]]]]].
    destruct IHVIsDefEq2 as [E2 [Hv2 [Hib1 [Hib2 [HiB Htr2]]]]].
    exists (E1 ++ E2).
    assert (Hlift_G : forall x, In x (edge_endpoints E2 ++ ctx_c_levels c (A1 :: G)) ->
                                In x (edge_endpoints (E1 ++ E2) ++ ctx_c_levels c G)).
    { intros x Hx. rewrite edge_endpoints_app.
      apply in_app_or in Hx as [Hx | Hx].
      - apply in_or_app; left; apply in_or_app; right; exact Hx.
      - unfold ctx_c_levels in Hx; simpl in Hx.
        apply in_app_or in Hx as [Hx | Hx].
        + destruct (in_app_or _ _ _ (HiA1 x Hx)) as [Hin0 | Hin0];
            [apply in_or_app; left; apply in_or_app; left; exact Hin0 | apply in_or_app; right; exact Hin0].
        + apply in_or_app; right; exact Hx. }
    repeat split.
    + apply ac_edges_valid_app; assumption.
    + intros x Hx; simpl in Hx; apply in_app_or in Hx as [Hx | Hx].
      * rewrite edge_endpoints_app. destruct (in_app_or _ _ _ (HiA1 x Hx)) as [Hin0 | Hin0];
          [apply in_or_app; left; apply in_or_app; left; exact Hin0 | apply in_or_app; right; exact Hin0].
      * apply Hlift_G. exact (Hib1 x Hx).
    + intros x Hx; simpl in Hx; apply in_app_or in Hx as [Hx | Hx].
      * rewrite edge_endpoints_app. destruct (in_app_or _ _ _ (HiA2 x Hx)) as [Hin0 | Hin0];
          [apply in_or_app; left; apply in_or_app; left; exact Hin0 | apply in_or_app; right; exact Hin0].
      * apply Hlift_G. exact (Hib2 x Hx).
    + intros x Hx; simpl in Hx; apply in_app_or in Hx as [Hx | Hx].
      * rewrite edge_endpoints_app. destruct (in_app_or _ _ _ (HiA1 x Hx)) as [Hin0 | Hin0];
          [apply in_or_app; left; apply in_or_app; left; exact Hin0 | apply in_or_app; right; exact Hin0].
      * apply Hlift_G. exact (HiB x Hx).
    + intros E' V Hincl Hv' HV Hcov idx.
      apply incl_app_inv in Hincl as [Hincl1 Hincl2].
      simpl. eapply VDF_lamDF; [exact (Htr1 E' V Hincl1 Hv' HV Hcov) | exact (Htr2 E' V Hincl2 Hv' HV Hcov)].
  - (* VDF_forallEDF *)
    destruct IHVIsDefEq1 as [E1 [Hv1 [HiA1 [HiA2 [_ Htr1]]]]].
    destruct IHVIsDefEq2 as [E2 [Hv2 [HiB1 [HiB2 [_ Htr2]]]]].
    exists (E1 ++ E2).
    assert (Hlift_G : forall x, In x (edge_endpoints E2 ++ ctx_c_levels c (A1 :: G)) ->
                                In x (edge_endpoints (E1 ++ E2) ++ ctx_c_levels c G)).
    { intros x Hx. rewrite edge_endpoints_app.
      apply in_app_or in Hx as [Hx | Hx].
      - apply in_or_app; left; apply in_or_app; right; exact Hx.
      - unfold ctx_c_levels in Hx; simpl in Hx.
        apply in_app_or in Hx as [Hx | Hx].
        + destruct (in_app_or _ _ _ (HiA1 x Hx)) as [Hin0 | Hin0];
            [apply in_or_app; left; apply in_or_app; left; exact Hin0 | apply in_or_app; right; exact Hin0].
        + apply in_or_app; right; exact Hx. }
    repeat split.
    + apply ac_edges_valid_app; assumption.
    + intros x Hx; simpl in Hx; apply in_app_or in Hx as [Hx | Hx].
      * rewrite edge_endpoints_app. destruct (in_app_or _ _ _ (HiA1 x Hx)) as [Hin0 | Hin0];
          [apply in_or_app; left; apply in_or_app; left; exact Hin0 | apply in_or_app; right; exact Hin0].
      * apply Hlift_G. exact (HiB1 x Hx).
    + intros x Hx; simpl in Hx; apply in_app_or in Hx as [Hx | Hx].
      * rewrite edge_endpoints_app. destruct (in_app_or _ _ _ (HiA2 x Hx)) as [Hin0 | Hin0];
          [apply in_or_app; left; apply in_or_app; left; exact Hin0 | apply in_or_app; right; exact Hin0].
      * apply Hlift_G. exact (HiB2 x Hx).
    + intros x [].
    + intros E' V Hincl Hv' HV Hcov idx.
      apply incl_app_inv in Hincl as [Hincl1 Hincl2].
      simpl. eapply VDF_forallEDF; [exact (Htr1 E' V Hincl1 Hv' HV Hcov) | exact (Htr2 E' V Hincl2 Hv' HV Hcov)].
  - (* VDF_defeqDF *)
    destruct IHVIsDefEq1 as [E1 [Hv1 [_ [HiB [_ Htr1]]]]].
    destruct IHVIsDefEq2 as [E2 [Hv2 [Hi1 [Hi2 [_ Htr2]]]]].
    exists (E1 ++ E2). repeat split.
    + apply ac_edges_valid_app; assumption.
    + intros x Hx; rewrite edge_endpoints_app.
      destruct (in_app_or _ _ _ (Hi1 x Hx)) as [Hin0 | Hin0];
        [apply in_or_app; left; apply in_or_app; right; exact Hin0 | apply in_or_app; right; exact Hin0].
    + intros x Hx; rewrite edge_endpoints_app.
      destruct (in_app_or _ _ _ (Hi2 x Hx)) as [Hin0 | Hin0];
        [apply in_or_app; left; apply in_or_app; right; exact Hin0 | apply in_or_app; right; exact Hin0].
    + intros x Hx; rewrite edge_endpoints_app.
      destruct (in_app_or _ _ _ (HiB x Hx)) as [Hin0 | Hin0];
        [apply in_or_app; left; apply in_or_app; left; exact Hin0 | apply in_or_app; right; exact Hin0].
    + intros E' V Hincl Hv' HV Hcov idx.
      apply incl_app_inv in Hincl as [Hincl1 Hincl2].
      eapply VDF_defeqDF; [exact (Htr1 E' V Hincl1 Hv' HV Hcov) | exact (Htr2 E' V Hincl2 Hv' HV Hcov)].
  - (* VDF_beta *)
    destruct IHVIsDefEq1 as [E1 [Hv1 [Hie1 [Hie2 [HiB Htr1]]]]].
    destruct IHVIsDefEq2 as [E2 [Hv2 [Hie'1 [Hie'2 [HiA Htr2]]]]].
    exists (E1 ++ E2).
    assert (Hlift_G : forall x, In x (edge_endpoints E1 ++ ctx_c_levels c (A :: G)) ->
                                In x (edge_endpoints (E1 ++ E2) ++ ctx_c_levels c G)).
    { intros x Hx. rewrite edge_endpoints_app.
      apply in_app_or in Hx as [Hx | Hx].
      - apply in_or_app; left; apply in_or_app; left; exact Hx.
      - unfold ctx_c_levels in Hx; simpl in Hx.
        apply in_app_or in Hx as [Hx | Hx].
        + destruct (in_app_or _ _ _ (HiA x Hx)) as [Hin0 | Hin0];
            [apply in_or_app; left; apply in_or_app; right; exact Hin0 | apply in_or_app; right; exact Hin0].
        + apply in_or_app; right; exact Hx. }
    repeat split.
    + apply ac_edges_valid_app; assumption.
    + intros x Hx; simpl in Hx; apply in_app_or in Hx as [Hx | Hx].
      * apply in_app_or in Hx as [Hx | Hx].
        -- rewrite edge_endpoints_app. destruct (in_app_or _ _ _ (HiA x Hx)) as [Hin0 | Hin0];
             [apply in_or_app; left; apply in_or_app; right; exact Hin0 | apply in_or_app; right; exact Hin0].
        -- apply Hlift_G. exact (Hie1 x Hx).
      * rewrite edge_endpoints_app. destruct (in_app_or _ _ _ (Hie'1 x Hx)) as [Hin0 | Hin0];
          [apply in_or_app; left; apply in_or_app; right; exact Hin0 | apply in_or_app; right; exact Hin0].
    + intros x Hx. pose proof (@expr_c_levels_vinst c _ _ 0 x Hx) as Hin0.
      apply in_app_or in Hin0 as [Hin0 | Hin0].
      * apply Hlift_G. exact (Hie2 x Hin0).
      * rewrite edge_endpoints_app. destruct (in_app_or _ _ _ (Hie'2 x Hin0)) as [Hin1 | Hin1];
          [apply in_or_app; left; apply in_or_app; right; exact Hin1 | apply in_or_app; right; exact Hin1].
    + intros x Hx. pose proof (@expr_c_levels_vinst c _ _ 0 x Hx) as Hin0.
      apply in_app_or in Hin0 as [Hin0 | Hin0].
      * apply Hlift_G. exact (HiB x Hin0).
      * rewrite edge_endpoints_app. destruct (in_app_or _ _ _ (Hie'1 x Hin0)) as [Hin1 | Hin1];
          [apply in_or_app; left; apply in_or_app; right; exact Hin1 | apply in_or_app; right; exact Hin1].
    + intros E' V Hincl Hv' HV Hcov idx.
      apply incl_app_inv in Hincl as [Hincl1 Hincl2].
      simpl. rewrite <- !erase_c_vinst0.
      eapply VDF_beta; [exact (Htr1 E' V Hincl1 Hv' HV Hcov) | exact (Htr2 E' V Hincl2 Hv' HV Hcov)].
  - (* VDF_eta *)
    destruct IHVIsDefEq as [E1 [Hv1 [Hif [_ [HiAB Htr1]]]]].
    exists E1. repeat split; try assumption.
    + intros x Hx; simpl in Hx; apply in_app_or in Hx as [Hx | Hx].
      * apply HiAB; simpl; apply in_or_app; left; exact Hx.
      * rewrite app_nil_r in Hx. unfold vlift in Hx. rewrite expr_c_levels_vliftN in Hx.
        exact (Hif x Hx).
    + intros E' V Hincl Hv' HV Hcov idx.
      simpl. rewrite <- erase_c_vlift.
      apply VDF_eta. exact (Htr1 E' V Hincl Hv' HV Hcov).
  - (* VDF_proofIrrel *)
    destruct IHVIsDefEq1 as [E1 [Hv1 [Hip [_ [_ Htr1]]]]].
    destruct IHVIsDefEq2 as [E2 [Hv2 [Hih [_ [_ Htr2]]]]].
    destruct IHVIsDefEq3 as [E3 [Hv3 [Hih' [_ [_ Htr3]]]]].
    exists (E1 ++ E2 ++ E3). repeat split.
    + apply ac_edges_valid_app; [exact Hv1 | apply ac_edges_valid_app; assumption].
    + intros x Hx; rewrite !edge_endpoints_app.
      destruct (in_app_or _ _ _ (Hih x Hx)) as [Hin0 | Hin0];
        [apply in_or_app; left; apply in_or_app; right; apply in_or_app; left; exact Hin0
        | apply in_or_app; right; exact Hin0].
    + intros x Hx; rewrite !edge_endpoints_app.
      destruct (in_app_or _ _ _ (Hih' x Hx)) as [Hin0 | Hin0];
        [apply in_or_app; left; apply in_or_app; right; apply in_or_app; right; exact Hin0
        | apply in_or_app; right; exact Hin0].
    + intros x Hx; rewrite !edge_endpoints_app.
      destruct (in_app_or _ _ _ (Hip x Hx)) as [Hin0 | Hin0];
        [apply in_or_app; left; apply in_or_app; left; exact Hin0
        | apply in_or_app; right; exact Hin0].
    + intros E' V Hincl Hv' HV Hcov idx.
      apply incl_app_inv in Hincl as [Hincl1 Hincl23].
      apply incl_app_inv in Hincl23 as [Hincl2 Hincl3].
      eapply VDF_proofIrrel;
        [exact (Htr1 E' V Hincl1 Hv' HV Hcov)
        | exact (Htr2 E' V Hincl2 Hv' HV Hcov)
        | exact (Htr3 E' V Hincl3 Hv' HV Hcov)].
  - (* VDF_extra *)
    pose proof Hadd as Hadd'. unfold venv_add_const in Hadd'.
    rewrite ac_none in Hadd'. inversion Hadd'; subst env1; clear Hadd'. simpl in H.
    destruct (Hdfs _ H) as [Hnl [Hnr Hnt]].
    exists []. repeat split; [constructor | | | |].
    + rewrite expr_c_levels_no_const by (apply vexpr_no_const_vinstL; exact Hnl); intros x [].
    + rewrite expr_c_levels_no_const by (apply vexpr_no_const_vinstL; exact Hnr); intros x [].
    + rewrite expr_c_levels_no_const by (apply vexpr_no_const_vinstL; exact Hnt); intros x [].
    + intros E' V _ _ _ _ idx.
      rewrite !erase_c_no_const by (apply vexpr_no_const_vinstL; assumption).
      eapply VDF_extra; eassumption.
Qed.

Lemma ac_forward_ctx_exists U G :
  VCtxWF env1 U G ->
  exists E,
    ac_edges_valid U E /\
    incl (ctx_c_levels c G) (edge_endpoints E) /\
    (forall E' V,
       incl E E' ->
       ac_edges_valid U E' ->
       ac_verts_valid U V ->
       (forall a b, In (a, b) E' -> In a V /\ In b V) ->
       let idx := ac_idx E' V in
       VCtxWF env U (erase_c_ctx c idx G ++ ac_cbot V)).
Proof.
  induction G as [|A G IH]; intros HG; simpl in *.
  - exists []. repeat split; [constructor | intros x [] |].
    intros E' V _ _ HV _. exact (ac_cbot_wf HV).
  - destruct HG as [HG [u HA]].
    destruct (IH HG) as [E1 [Hv1 [Hc1 Htr1]]].
    destruct (ac_forward_exists HA) as [E2 [Hv2 [HiA [_ [_ Htr2]]]]].
    exists (E1 ++ E2). split; [| split].
    + apply ac_edges_valid_app; assumption.
    + intros x Hx. unfold ctx_c_levels in Hx; simpl in Hx.
      rewrite edge_endpoints_app.
      apply in_app_or in Hx as [Hx | Hx].
      * destruct (in_app_or _ _ _ (HiA x Hx)) as [Hin0 | Hin0];
          [apply in_or_app; right; exact Hin0 | apply in_or_app; left; exact (Hc1 x Hin0)].
      * apply in_or_app; left; exact (Hc1 x Hx).
    + intros E' V Hincl Hv' HV Hcov.
      apply incl_app_inv in Hincl as [Hincl1 Hincl2].
      split; [exact (Htr1 E' V Hincl1 Hv' HV Hcov) |].
      exists u. exact (Htr2 E' V Hincl2 Hv' HV Hcov).
Qed.

(* Backward substitution: sends bottom context slots back to `VConst c (nth k V [])` *)
Definition ac_subst (V : list (list VLevel)) (d : nat) : VSubst :=
  fun i =>
    if i <? d then VBVar i
    else if i - d <? List.length V then VConst c (nth (i - d) V [])
    else VSort VLZero.

Lemma ac_subst_lift V d :
  vsubst_eq (vsubst_lift (ac_subst V d)) (ac_subst V (S d)).
Proof.
  intros [|i]; simpl; [reflexivity |].
  unfold ac_subst. change (S i <? S d) with (i <? d).
  destruct (i <? d) eqn:Hlt; simpl.
  - reflexivity.
  - destruct (i - d <? List.length V) eqn:Hv; simpl; reflexivity.
Qed.

Lemma ac_subst_tail_skip V d :
  vsubst_eq (vsubst_lift_r (ac_subst V d) (VLSkip VLRefl))
            (vsubst_tail (ac_subst V (S d))).
Proof.
  intros i; simpl. unfold vsubst_lift_r, vsubst_tail, ac_subst.
  change (S i <? S d) with (i <? d).
  destruct (i <? d) eqn:Hlt; simpl.
  - reflexivity.
  - destruct (i - d <? List.length V) eqn:Hv; simpl; reflexivity.
Qed.

Lemma ac_subst_erase_eqUpToLevels U E' V :
  ac_edges_valid U E' ->
  ac_verts_valid U V ->
  (forall a b, In (a, b) E' -> In a V /\ In b V) ->
  forall d e,
    vclosedN d e ->
    vlevelWF U e ->
    incl (expr_c_levels c e) V ->
    VEqUpToLevels U (vsubst (ac_subst V d) (erase_c c (ac_idx E' V) d e)) e.
Proof.
  intros Hv' HV Hcov d e. revert d.
  induction e as [i|u|c' ls|f IHf a IHa|A IHA b IHb|A IHA B IHB];
    intros d Hcl Hlw Hincl; simpl in *.
  - unfold ac_subst. replace (i <? d) with true by (symmetry; apply Nat.ltb_lt; exact Hcl).
    constructor.
  - constructor; [exact Hlw | exact Hlw | apply vlevel_equiv_refl].
  - destruct (name_eqb c' c) eqn:Ec.
    + apply name_eqb_eq in Ec; subst c'.
      simpl. unfold ac_subst.
      assert (Hin : In ls V) by (apply Hincl; left; reflexivity).
      pose proof (uf_in_verts Hcov Hin) as Huf_in.
      destruct (list_index_spec Huf_in) as [Hk_lt Hk_nth].
      unfold ac_idx.
      set (k := list_index V (union_find E' ls)) in *.
      replace (d + k <? d) with false by (symmetry; apply Nat.ltb_ge; lia).
      replace (d + k - d) with k by lia.
      replace (k <? List.length V) with true by (symmetry; apply Nat.ltb_lt; exact Hk_lt).
      pose proof (proj1 (Forall_forall _ _) HV _ (nth_In V [] Hk_lt)) as [Hrep_wf _].
      pose proof (uf_equiv (ac_edges_to_equiv Hv') ls) as Hrep_eq.
      rewrite <- Hk_nth in Hrep_eq.
      constructor; assumption.
    + simpl. constructor; [exact Hlw | exact Hlw | apply Forall2_vlevel_equiv_refl].
  - destruct Hcl as [Hf Ha], Hlw as [Hlf Hla].
    apply incl_app_inv in Hincl as [Hif Hia].
    constructor; [exact (IHf d Hf Hlf Hif) | exact (IHa d Ha Hla Hia)].
  - destruct Hcl as [HA Hb], Hlw as [HlA Hlb].
    apply incl_app_inv in Hincl as [HiA Hib].
    constructor; [exact (IHA d HA HlA HiA) |].
    rewrite (vsubst_ext _ (ac_subst_lift V d)).
    exact (IHb (S d) Hb Hlb Hib).
  - destruct Hcl as [HA HB], Hlw as [HlA HlB].
    apply incl_app_inv in Hincl as [HiA HiB].
    constructor; [exact (IHA d HA HlA HiA) |].
    rewrite (vsubst_ext _ (ac_subst_lift V d)).
    exact (IHB (S d) HB HlB HiB).
Qed.

Lemma ac_subst_cbot_ctx U V :
  ac_verts_valid U V ->
  VCtxSubstEq env1 U [] (ac_subst V 0) (ac_subst V 0) (ac_cbot V).
Proof.
  induction V as [|ls V' IH]; intros HV; simpl.
  - constructor.
  - inversion HV as [| ? ? [Hls Hlen] Hrest]; subst.
    destruct (proj1 Hci) as [u_ci Hu_ci].
    eapply VCtxSubstEq_cons.
    + eapply VCtxSubstEq_ext; [| | exact (IH Hrest)].
      * intros i; simpl; unfold vsubst_tail, ac_subst; simpl; rewrite !Nat.sub_0_r; reflexivity.
      * intros i; simpl; unfold vsubst_tail, ac_subst; simpl; rewrite !Nat.sub_0_r; reflexivity.
    + pose proof (VEnvOrdered_preserve_VIsDefEq ac_ord (VIsDefEq_instL Hls Hu_ci)) as Ht.
      exact (VIsDefEq_weak0 (ac_cbot V') (VEnvWF_closed ac_wf1) Ht).
    + unfold ac_subst; simpl.
      rewrite vclosed_vsubst_eq by (apply vinstL_preserves_vclosedN; exact ac_ty_closed).
      eapply VHasType_const; [exact ac_const1 | exact Hls | exact Hlen].
Qed.

Lemma VEqUpToLevels_symm U e1 e2 :
  VEqUpToLevels U e1 e2 -> VEqUpToLevels U e2 e1.
Proof.
  induction 1; constructor; auto;
    [apply Forall2_vlevel_equiv_symm | apply vlevel_equiv_symm]; assumption.
Qed.

Lemma ac_subst_ctx U E' V G :
  ac_edges_valid U E' ->
  ac_verts_valid U V ->
  (forall a b, In (a, b) E' -> In a V /\ In b V) ->
  VCtxWF env1 U G ->
  VCtxWF env U (erase_c_ctx c (ac_idx E' V) G ++ ac_cbot V) ->
  incl (ctx_c_levels c G) V ->
  VCtxSubstEq env1 U G (ac_subst V (List.length G)) (ac_subst V (List.length G))
    (erase_c_ctx c (ac_idx E' V) G ++ ac_cbot V).
Proof.
  intros Hv' HV Hcov.
  induction G as [|A G IH]; intros HG HG_u Hincl; simpl in *.
  - exact (ac_subst_cbot_ctx HV).
  - destruct HG as [HG [u HA]].
    destruct HG_u as [HG_u [u' HA_u]].
    unfold ctx_c_levels in Hincl; simpl in Hincl.
    apply incl_app_inv in Hincl as [HiA HiG].
    pose proof (IH HG HG_u HiG) as W_prev.
    pose proof (VEnvWF_closed ac_wf1) as Hcl1.
    assert (HA_cl : vclosedN (List.length G) A)
      by (exact (proj1 (VIsDefEq_closedN Hcl1 HA (VCtxWF_closed Hcl1 HG)))).
    assert (HA_lw : vlevelWF U A)
      by (exact (proj1 (VIsDefEq_levelWF HA (VCtxWF_levelWF ac_wf1 HG)))).
    pose proof (ac_subst_erase_eqUpToLevels Hv' HV Hcov HA_cl HA_lw HiA) as Heul.
    assert (HA_eul : VIsDefEq env1 U G A (vsubst (ac_subst V (List.length G)) (erase_c c (ac_idx E' V) (List.length G) A)) (VSort u)).
    { eapply VIsDefEq_eqUpToLevels; [exact ac_wf1 | exact HG | exact HA | exact (VEqUpToLevels_symm Heul)]. }
    eapply VCtxSubstEq_cons.
    + eapply VCtxSubstEq_ext; [exact (ac_subst_tail_skip V (List.length G)) | exact (ac_subst_tail_skip V (List.length G)) |].
      apply VCtxSubstEq_skip; [exact Hcl1 | exact W_prev].
    + exact (VEnvOrdered_preserve_VIsDefEq ac_ord HA_u).
    + simpl. unfold ac_subst; simpl.
      rewrite <- (vsubst_ext _ (ac_subst_tail_skip V (List.length G))).
      rewrite <- vlift'_vsubst, <- vlift_eq_vlift'.
      eapply VDF_defeqDF;
        [exact (VIsDefEq_weak A Hcl1 HA_eul) | apply VDF_bvar; constructor].
Qed.

Lemma ac_lift_back U E' V G e1 e2 T :
  ac_edges_valid U E' ->
  ac_verts_valid U V ->
  (forall a b, In (a, b) E' -> In a V /\ In b V) ->
  VCtxWF env1 U G ->
  VCtxWF env U (erase_c_ctx c (ac_idx E' V) G ++ ac_cbot V) ->
  incl (ctx_c_levels c G) V ->
  vclosedN (List.length G) e1 -> vlevelWF U e1 -> incl (expr_c_levels c e1) V ->
  vclosedN (List.length G) e2 -> vlevelWF U e2 -> incl (expr_c_levels c e2) V ->
  VIsDefEq env U (erase_c_ctx c (ac_idx E' V) G ++ ac_cbot V)
    (erase_c c (ac_idx E' V) (List.length G) e1)
    (erase_c c (ac_idx E' V) (List.length G) e2) T ->
  VIsDefEq env1 U G e1 e2 (vsubst (ac_subst V (List.length G)) T).
Proof.
  intros Hv' HV Hcov HG HG_u HiG Hcl1 Hlw1 Hi1 Hcl2 Hlw2 Hi2 H.
  pose proof (ac_subst_ctx Hv' HV Hcov HG HG_u HiG) as W.
  pose proof (VIsDefEq_substDF ac_wf1 HG W (VEnvOrdered_preserve_VIsDefEq ac_ord H)) as Hs.
  pose proof (ac_subst_erase_eqUpToLevels Hv' HV Hcov Hcl1 Hlw1 Hi1) as Heul1.
  pose proof (ac_subst_erase_eqUpToLevels Hv' HV Hcov Hcl2 Hlw2 Hi2) as Heul2.
  apply VDF_symm.
  eapply VIsDefEq_eqUpToLevels; [exact ac_wf1 | exact HG | | exact Heul1].
  apply VDF_symm.
  eapply VIsDefEq_eqUpToLevels; [exact ac_wf1 | exact HG | exact Hs | exact Heul2].
Qed.

Lemma ac_weakN_ctxWF U E' V n k G G' :
  ac_edges_valid U E' ->
  ac_verts_valid U V ->
  (forall a b, In (a, b) E' -> In a V /\ In b V) ->
  VCtxWF env1 U G' ->
  incl (ctx_c_levels c G') V ->
  VCtxWF env U (erase_c_ctx c (ac_idx E' V) G' ++ ac_cbot V) ->
  VCtxLiftN n k G G' ->
  VCtxWF env1 U G /\
  VCtxWF env U (erase_c_ctx c (ac_idx E' V) G ++ ac_cbot V) /\
  incl (ctx_c_levels c G) V.
Proof.
  intros Hv' HV Hcov HG' HiG' HG'_u W.
  induction W as [As G0 Hlen | k0 G0 G0' C W0 IHW].
  - clear Hlen. induction As as [|X Xs IH]; simpl in *.
    + repeat split; assumption.
    + destruct HG' as [HG' _].
      unfold ctx_c_levels in HiG'; simpl in HiG'.
      apply incl_app_inv in HiG' as [_ HiG'].
      destruct HG'_u as [HG'_u _].
      exact (IH HG' HiG' HG'_u).
  - simpl in HG', HG'_u.
    destruct HG' as [HG0' [u HC']].
    destruct HG'_u as [HG0'_u [u' HC'_u]].
    unfold ctx_c_levels in HiG'; simpl in HiG'.
    apply incl_app_inv in HiG' as [HiC' HiG0'].
    rewrite expr_c_levels_vliftN in HiC'.
    destruct (IHW HG0' HiG0' HG0'_u) as [HG0 [HG0_u HiG0]].
    pose proof (VCtxLiftN_k_le W0) as [Hk0 Hlen0].
    pose proof (@erase_c_VCtxLiftN c (ac_idx E' V) (ac_cbot V) n k0 G0 G0' W0) as W0_u.
    rewrite Hlen0, <- (@erase_c_vliftN c (ac_idx E' V) C (List.length G0) n k0 Hk0) in HC'_u.
    change (VSort u') with (vliftN n k0 (VSort u')) in HC'_u.
    pose proof (proj1 (@VHasType_weakN_iff env U n k0
                         (erase_c_ctx c (ac_idx E' V) G0 ++ ac_cbot V)
                         (erase_c_ctx c (ac_idx E' V) G0' ++ ac_cbot V)
                         (erase_c c (ac_idx E' V) (List.length G0) C) (VSort u')
                         Hwf Hinj HG0'_u W0_u) HC'_u) as HC_u.
    pose proof (VEnvWF_closed ac_wf1) as Hcl1.
    assert (HC'_cl : vclosedN (List.length G0') (vliftN n k0 C))
      by (exact (proj1 (VIsDefEq_closedN Hcl1 HC' (VCtxWF_closed Hcl1 HG0')))).
    rewrite Hlen0 in HC'_cl.
    pose proof (vclosedN_vliftN_inv Hk0 HC'_cl) as HC_cl.
    assert (HC'_lw : vlevelWF U (vliftN n k0 C))
      by (exact (proj1 (VIsDefEq_levelWF HC' (VCtxWF_levelWF ac_wf1 HG0')))).
    pose proof (vlevelWF_vliftN_inv HC'_lw) as HC_lw.
    pose proof (ac_lift_back Hv' HV Hcov HG0 HG0_u HiG0 HC_cl HC_lw HiC' HC_cl HC_lw HiC' HC_u) as HC.
    simpl in HC.
    repeat split.
    + exact HG0.
    + exists u'; exact HC.
    + exact HG0_u.
    + exists u'; exact HC_u.
    + unfold ctx_c_levels; simpl; apply incl_app; assumption.
Qed.

Theorem DefEqInjectivity_add_const_aux : DefEqInjectivity env1.
Proof.
  constructor.
  - (* 1. defeq_sort_inv *)
    intros U G u v HG [T H].
    destruct (ac_forward_ctx_exists HG) as [E1 [Hv1 [_ Htr1]]].
    destruct (ac_forward_exists H) as [E2 [Hv2 [_ [_ [_ Htr2]]]]].
    set (E' := E1 ++ E2).
    set (V := edge_endpoints E').
    assert (Hv' : ac_edges_valid U E') by (apply ac_edges_valid_app; assumption).
    assert (HV : ac_verts_valid U V) by (exact (ac_verts_valid_endpoints Hv')).
    assert (Hcov : forall a b, In (a, b) E' -> In a V /\ In b V)
      by (intros a b Hab; exact (edge_endpoints_in Hab)).
    eapply (defeq_sort_inv Hinj (Htr1 E' V (incl_appl _ (incl_refl _)) Hv' HV Hcov)).
    exists (erase_c c (ac_idx E' V) (List.length G) T).
    exact (Htr2 E' V (incl_appr _ (incl_refl _)) Hv' HV Hcov).
  - (* 2. defeq_forallE_inv_stratified *)
    intros U G A B A' B' V0 V0' n n' HG [T Heq] Hst1 Hst2.
    destruct (VHasTypeStratified_forallE_inv Hst1) as [m1 [u1 [v1 [Hm1 [Hwu1 [Hwv1 [HA1 HB1]]]]]]].
    destruct (VHasTypeStratified_forallE_inv Hst2) as [m2 [u2 [v2 [Hm2 [Hwu2 [Hwv2 [HA2 HB2]]]]]]].
    pose proof (VHasTypeStratified_hasType HA1) as HA1_t.
    pose proof (VHasTypeStratified_hasType HB1) as HB1_t.
    pose proof (VHasTypeStratified_hasType HA2) as HA2_t.
    pose proof (VHasTypeStratified_hasType HB2) as HB2_t.
    destruct (ac_forward_ctx_exists HG) as [EG [HvG [HiG HtrG]]].
    destruct (ac_forward_exists Heq) as [Eeq [Hveq [HiAB [HiAB' [_ Htreq]]]]].
    destruct (ac_forward_exists HA1_t) as [EA1 [HvA1 [_ [_ [_ HtrA1]]]]].
    destruct (ac_forward_exists HB1_t) as [EB1 [HvB1 [_ [_ [_ HtrB1]]]]].
    destruct (ac_forward_exists HA2_t) as [EA2 [HvA2 [_ [_ [_ HtrA2]]]]].
    destruct (ac_forward_exists HB2_t) as [EB2 [HvB2 [_ [_ [_ HtrB2]]]]].
    set (E' := EG ++ Eeq ++ EA1 ++ EB1 ++ EA2 ++ EB2).
    set (V := edge_endpoints E').
    assert (Hv' : ac_edges_valid U E')
      by (repeat apply ac_edges_valid_app; assumption).
    assert (HV : ac_verts_valid U V) by (exact (ac_verts_valid_endpoints Hv')).
    assert (Hcov : forall a b, In (a, b) E' -> In a V /\ In b V)
      by (intros a b Hab; exact (edge_endpoints_in Hab)).
    assert (HinG : incl EG E') by (unfold E'; auto with datatypes).
    assert (Hineq : incl Eeq E') by (unfold E'; intros x Hx; repeat (apply in_or_app; ((left; exact Hx) || right))).
    assert (HinA1 : incl EA1 E') by (unfold E'; intros x Hx; repeat (apply in_or_app; ((left; exact Hx) || right))).
    assert (HinB1 : incl EB1 E') by (unfold E'; intros x Hx; repeat (apply in_or_app; ((left; exact Hx) || right))).
    assert (HinA2 : incl EA2 E') by (unfold E'; intros x Hx; repeat (apply in_or_app; ((left; exact Hx) || right))).
    assert (HinB2 : incl EB2 E') by (unfold E'; intros x Hx; repeat (apply in_or_app; right); exact Hx).
    set (idx := ac_idx E' V).
    pose proof (HtrG E' V HinG Hv' HV Hcov) as HG_u. fold idx in HG_u.
    pose proof (Htreq E' V Hineq Hv' HV Hcov) as Heq_u. simpl in Heq_u. fold idx in Heq_u.
    pose proof (HtrA1 E' V HinA1 Hv' HV Hcov) as HA1_u. simpl in HA1_u. fold idx in HA1_u.
    pose proof (HtrB1 E' V HinB1 Hv' HV Hcov) as HB1_u. simpl in HB1_u. fold idx in HB1_u.
    pose proof (HtrA2 E' V HinA2 Hv' HV Hcov) as HA2_u. simpl in HA2_u. fold idx in HA2_u.
    pose proof (HtrB2 E' V HinB2 Hv' HV Hcov) as HB2_u. simpl in HB2_u. fold idx in HB2_u.
    destruct (VIsDefEqU_forallE_inv Hwf Hinj HG_u (ex_intro _ _ Heq_u))
      as [[u0 HA0] [v0 HB0]].
    destruct (VIsDefEq_uniq_same Hwf Hinj HG_u (VIsDefEq_refl_l HA0) HA1_u) as [ws1 Hu01].
    pose proof (defeq_sort_inv Hinj HG_u (ex_intro _ _ Hu01)) as Heq_u01.
    destruct (VIsDefEq_levelWF HA0 (VCtxWF_levelWF Hwf HG_u)) as [_ [_ Hwu0]].
    assert (HA_u1 : VIsDefEq env U (erase_c_ctx c idx G ++ ac_cbot V)
                      (erase_c c idx (List.length G) A)
                      (erase_c c idx (List.length G) A') (VSort u1))
      by (eapply VDF_defeqDF;
            [apply (@VDF_sortDF env U (erase_c_ctx c idx G ++ ac_cbot V) u0 u1 Hwu0 Hwu1 Heq_u01)
            | exact HA0]).
    assert (HAG_u : VCtxWF env U (erase_c c idx (List.length G) A :: erase_c_ctx c idx G ++ ac_cbot V))
      by (split; [exact HG_u | exists u1; exact HA1_u]).
    destruct (VIsDefEq_uniq_same Hwf Hinj HAG_u (VIsDefEq_refl_l HB0) HB1_u) as [ws2 Hv01].
    pose proof (defeq_sort_inv Hinj HAG_u (ex_intro _ _ Hv01)) as Heq_v01.
    destruct (VIsDefEq_levelWF HB0 (VCtxWF_levelWF Hwf HAG_u)) as [_ [_ Hwv0]].
    assert (HB_v1 : VIsDefEq env U (erase_c c idx (List.length G) A :: erase_c_ctx c idx G ++ ac_cbot V)
                      (erase_c c idx (S (List.length G)) B)
                      (erase_c c idx (S (List.length G)) B') (VSort v1))
      by (eapply VDF_defeqDF;
            [apply (@VDF_sortDF env U _ v0 v1 Hwv0 Hwv1 Heq_v01) | exact HB0]).
    assert (HAG'_u : VCtxWF env U (erase_c c idx (List.length G) A' :: erase_c_ctx c idx G ++ ac_cbot V))
      by (split; [exact HG_u | exists u2; exact HA2_u]).
    assert (HB'_v1_in_A' : VHasType env U (erase_c c idx (List.length G) A' :: erase_c_ctx c idx G ++ ac_cbot V)
                             (erase_c c idx (S (List.length G)) B') (VSort v1)).
    { eapply VIsDefEq_defeqDFC; [exact (VEnvWF_closed Hwf) | | exact (VIsDefEq_refl_r HB_v1)].
      eapply VIsDefEqCtx_succ; [apply VIsDefEqCtx_zero | exact HA_u1]. }
    destruct (VIsDefEq_uniq_same Hwf Hinj HAG'_u HB'_v1_in_A' HB2_u) as [ws3 Hv12].
    pose proof (defeq_sort_inv Hinj HAG'_u (ex_intro _ _ Hv12)) as Heq_v12.
    (* Check coverage in V, closedness, and levelWF for A, A', B, B' *)
    assert (HiG_V : incl (ctx_c_levels c G) V)
      by (intros x Hx; exact (edge_endpoints_incl HinG (HiG x Hx))).
    assert (HiAB_V : incl (expr_c_levels c (VForallE A B)) V).
    { intros x Hx. destruct (in_app_or _ _ _ (HiAB x Hx)) as [Hin0 | Hin0];
        [exact (edge_endpoints_incl Hineq Hin0) | exact (HiG_V _ Hin0)]. }
    assert (HiAB'_V : incl (expr_c_levels c (VForallE A' B')) V).
    { intros x Hx. destruct (in_app_or _ _ _ (HiAB' x Hx)) as [Hin0 | Hin0];
        [exact (edge_endpoints_incl Hineq Hin0) | exact (HiG_V _ Hin0)]. }
    simpl in HiAB_V, HiAB'_V.
    apply incl_app_inv in HiAB_V as [HiA_V HiB_V].
    apply incl_app_inv in HiAB'_V as [HiA'_V HiB'_V].
    pose proof (VEnvWF_closed ac_wf1) as Hcl1.
    destruct (VIsDefEq_closedN Hcl1 Heq (VCtxWF_closed Hcl1 HG)) as [[HclA HclB] [[HclA' HclB'] _]].
    destruct (VIsDefEq_levelWF Heq (VCtxWF_levelWF ac_wf1 HG)) as [[HlwA HlwB] [[HlwA' HlwB'] _]].
    pose proof (ac_lift_back Hv' HV Hcov HG HG_u HiG_V HclA HlwA HiA_V HclA' HlwA' HiA'_V HA_u1) as HAA'.
    simpl in HAA'.
    assert (HAG : VCtxWF env1 U (A :: G)) by (split; [exact HG | exists u1; exact HA1_t]).
    assert (HiAG_V : incl (ctx_c_levels c (A :: G)) V)
      by (unfold ctx_c_levels; simpl; apply incl_app; assumption).
    pose proof (ac_lift_back (G := A :: G) Hv' HV Hcov HAG HAG_u HiAG_V HclB HlwB HiB_V HclB' HlwB' HiB'_V HB_v1) as HBB'.
    simpl in HBB'.
    split.
    + exists u1. split; [exact HAA' |].
      apply VHasTypeStratified_mono with (m := m1); [lia | exact HA1].
    + exists v1. repeat split; [exact HBB' | apply VHasTypeStratified_mono with (m := m1); [lia | exact HB1] |].
      apply VHasTypeStratified_mono with (m := S m2); [lia |].
      eapply VHTSt_defeq with (u := VLSucc v2).
      * exact Hwv2.
      * apply VDF_sortDF; [exact Hwv2 | exact Hwv1 | apply vlevel_equiv_symm; exact Heq_v12].
      * apply VHTSt_base. apply VHTSt_sort'; [exact Hwv2 | exact Hwv2 | apply vlevel_equiv_refl].
      * apply VHTSt_base. apply VHTSt_sort'; [exact Hwv1 | exact Hwv2 | exact Heq_v12].
      * exact HB2.
  - (* 3. defeq_sort_forallE_inv *)
    intros U G u A B HG [T H].
    destruct (ac_forward_ctx_exists HG) as [E1 [Hv1 [_ Htr1]]].
    destruct (ac_forward_exists H) as [E2 [Hv2 [_ [_ [_ Htr2]]]]].
    set (E' := E1 ++ E2).
    set (V := edge_endpoints E').
    assert (Hv' : ac_edges_valid U E') by (apply ac_edges_valid_app; assumption).
    assert (HV : ac_verts_valid U V) by (exact (ac_verts_valid_endpoints Hv')).
    assert (Hcov : forall a b, In (a, b) E' -> In a V /\ In b V)
      by (intros a b Hab; exact (edge_endpoints_in Hab)).
    eapply (defeq_sort_forallE_inv Hinj (Htr1 E' V (incl_appl _ (incl_refl _)) Hv' HV Hcov)).
    exists (erase_c c (ac_idx E' V) (List.length G) T).
    exact (Htr2 E' V (incl_appr _ (incl_refl _)) Hv' HV Hcov).
  - (* 4. defeq_weakN_iff *)
    intros U n k G G' e1 e2 HG' W. split.
    + intros [T H].
      destruct (ac_forward_ctx_exists HG') as [E1 [Hv1 [HiG' Htr1]]].
      destruct (ac_forward_exists H) as [E2 [Hv2 [Hie1 [Hie2 [_ Htr2]]]]].
      set (E' := E1 ++ E2).
      set (V := edge_endpoints E').
      assert (Hv' : ac_edges_valid U E') by (apply ac_edges_valid_app; assumption).
      assert (HV : ac_verts_valid U V) by (exact (ac_verts_valid_endpoints Hv')).
      assert (Hcov : forall a b, In (a, b) E' -> In a V /\ In b V)
        by (intros a b Hab; exact (edge_endpoints_in Hab)).
      set (idx := ac_idx E' V).
      pose proof (Htr1 E' V (incl_appl _ (incl_refl _)) Hv' HV Hcov) as HG'_u. cbv zeta in HG'_u; fold idx in HG'_u.
      pose proof (Htr2 E' V (incl_appr _ (incl_refl _)) Hv' HV Hcov) as H_u. cbv zeta in H_u; fold idx in H_u.
      assert (HiG'_V : incl (ctx_c_levels c G') V)
        by (intros x Hx; exact (edge_endpoints_incl (incl_appl _ (incl_refl _)) (HiG' x Hx))).
      destruct (ac_weakN_ctxWF Hv' HV Hcov HG' HiG'_V HG'_u W) as [HG [HG_u HiG_V]].
      pose proof (VCtxLiftN_k_le W) as [Hk Hlen].
      pose proof (@erase_c_VCtxLiftN c idx (ac_cbot V) n k G G' W) as W_u.
      rewrite Hlen, <- (@erase_c_vliftN c idx e1 (List.length G) n k Hk),
              <- (@erase_c_vliftN c idx e2 (List.length G) n k Hk) in H_u.
      destruct (proj1 (defeq_weakN_iff Hinj HG'_u W_u) (ex_intro _ _ H_u)) as [Tu HTu].
      pose proof (VEnvWF_closed ac_wf1) as Hcl1.
      destruct (VIsDefEq_closedN Hcl1 H (VCtxWF_closed Hcl1 HG')) as [Hcl1' [Hcl2' _]].
      rewrite Hlen in Hcl1', Hcl2'.
      pose proof (vclosedN_vliftN_inv Hk Hcl1') as He1_cl.
      pose proof (vclosedN_vliftN_inv Hk Hcl2') as He2_cl.
      destruct (VIsDefEq_levelWF H (VCtxWF_levelWF ac_wf1 HG')) as [Hlw1' [Hlw2' _]].
      pose proof (vlevelWF_vliftN_inv Hlw1') as He1_lw.
      pose proof (vlevelWF_vliftN_inv Hlw2') as He2_lw.
      assert (Hi1_V : incl (expr_c_levels c e1) V).
      { intros x Hx. rewrite <- (expr_c_levels_vliftN c n k e1) in Hx.
        destruct (in_app_or _ _ _ (Hie1 x Hx)) as [Hin0 | Hin0];
          [exact (edge_endpoints_incl (incl_appr _ (incl_refl _)) Hin0) | exact (HiG'_V _ Hin0)]. }
      assert (Hi2_V : incl (expr_c_levels c e2) V).
      { intros x Hx. rewrite <- (expr_c_levels_vliftN c n k e2) in Hx.
        destruct (in_app_or _ _ _ (Hie2 x Hx)) as [Hin0 | Hin0];
          [exact (edge_endpoints_incl (incl_appr _ (incl_refl _)) Hin0) | exact (HiG'_V _ Hin0)]. }
      exists (vsubst (ac_subst V (List.length G)) Tu).
      exact (ac_lift_back Hv' HV Hcov HG HG_u HiG_V He1_cl He1_lw Hi1_V He2_cl He2_lw Hi2_V HTu).
    + intros [T H]. exists (vliftN n k T).
      exact (VIsDefEq_weakN (VEnvWF_closed ac_wf1) H W).
Qed.

End AddConstPreservation.

Theorem DefEqInjectivity_add_const env c ci env1 :
  VEnvWF env ->
  DefEqInjectivity env ->
  VConstantWF env ci ->
  venv_add_const env c ci = Some env1 ->
  DefEqInjectivity env1.
Proof.
  intros Hwf Hinj Hci Hadd.
  exact (@DefEqInjectivity_add_const_aux env c ci env1 Hwf Hinj Hci Hadd).
Qed.

(* ========================================================================= *)
(* 5. Identity-Quotient Model: Sort Injectivity & Sort/Pi Disjointness for   *)
(*    venv_add_quot (preserves defeq_sort_inv and defeq_sort_forallE_inv)    *)
(* ========================================================================= *)

Definition q_id_quot : VExpr :=
  VLam (VSort (VLParam 0))
    (VLam (vrel_type (VBVar 0))
      (VBVar 1)).

Definition q_id_mk : VExpr :=
  VLam (VSort (VLParam 0))
    (VLam (vrel_type (VBVar 0))
      (VLam (VBVar 1)
        (VBVar 0))).

Definition q_id_lift : VExpr :=
  VLam (VSort (VLParam 0))
    (VLam (vrel_type (VBVar 0))
      (VLam (VSort (VLParam 1))
        (VLam (VForallE (VBVar 2) (VBVar 1))
          (VLam (ql_sanity_type (VLParam 1))
            (VLam (VBVar 4)
              (VApp (VBVar 2) (VBVar 0))))))).

Definition q_id_ind : VExpr :=
  VLam (VSort (VLParam 0))
    (VLam (vrel_type (VBVar 0))
      (VLam (VForallE (VBVar 1) (VSort VLZero))
        (VLam (VForallE (VBVar 2) (VApp (VBVar 1) (VBVar 0)))
          (VLam (VBVar 3)
            (VApp (VBVar 1) (VBVar 0)))))).

Lemma q_id_quot_closed : vclosed q_id_quot.
Proof. unfold vclosed, q_id_quot, vrel_type, vlift. cbn. repeat split; lia. Qed.

Lemma q_id_mk_closed : vclosed q_id_mk.
Proof. unfold vclosed, q_id_mk, vrel_type, vlift. cbn. repeat split; lia. Qed.

Lemma q_id_lift_closed : vclosed q_id_lift.
Proof. unfold vclosed, q_id_lift, vrel_type, ql_sanity_type, veq_app, vlift. cbn. repeat split; lia. Qed.

Lemma q_id_ind_closed : vclosed q_id_ind.
Proof. unfold vclosed, q_id_ind, vrel_type, vlift. cbn. repeat split; lia. Qed.

Fixpoint vquot_id_tr (e : VExpr) : VExpr :=
  match e with
  | VBVar i => VBVar i
  | VSort u => VSort u
  | VConst c ls =>
      if name_eqb c q_name then vinstL ls q_id_quot
      else if name_eqb c q_mk_name then vinstL ls q_id_mk
      else if name_eqb c q_lift_name then vinstL ls q_id_lift
      else if name_eqb c q_ind_name then vinstL ls q_id_ind
      else VConst c ls
  | VApp f a => VApp (vquot_id_tr f) (vquot_id_tr a)
  | VLam A b => VLam (vquot_id_tr A) (vquot_id_tr b)
  | VForallE A B => VForallE (vquot_id_tr A) (vquot_id_tr B)
  end.

Lemma vquot_id_tr_no_quot e :
  vexpr_no_const q_name e ->
  vexpr_no_const q_mk_name e ->
  vexpr_no_const q_lift_name e ->
  vexpr_no_const q_ind_name e ->
  vquot_id_tr e = e.
Proof.
  induction e; intros H1 H2 H3 H4; simpl in *; try reflexivity.
  - destruct (name_eqb n q_name) eqn:E1; [apply name_eqb_eq in E1; contradiction |].
    destruct (name_eqb n q_mk_name) eqn:E2; [apply name_eqb_eq in E2; contradiction |].
    destruct (name_eqb n q_lift_name) eqn:E3; [apply name_eqb_eq in E3; contradiction |].
    destruct (name_eqb n q_ind_name) eqn:E4; [apply name_eqb_eq in E4; contradiction |].
    reflexivity.
  - destruct H1, H2, H3, H4; f_equal; auto.
  - destruct H1, H2, H3, H4; f_equal; auto.
  - destruct H1, H2, H3, H4; f_equal; auto.
Qed.

Lemma vquot_id_tr_vliftN e n k :
  vliftN n k (vquot_id_tr e) = vquot_id_tr (vliftN n k e).
Proof.
  revert k. induction e; intros k; cbn [vquot_id_tr vliftN]; try reflexivity.
  - destruct (name_eqb n0 q_name);
      [apply vclosedN_vliftN_eq, (@vclosedN_mono _ 0 k); [lia | apply vinstL_preserves_vclosedN; exact q_id_quot_closed] |].
    destruct (name_eqb n0 q_mk_name);
      [apply vclosedN_vliftN_eq, (@vclosedN_mono _ 0 k); [lia | apply vinstL_preserves_vclosedN; exact q_id_mk_closed] |].
    destruct (name_eqb n0 q_lift_name);
      [apply vclosedN_vliftN_eq, (@vclosedN_mono _ 0 k); [lia | apply vinstL_preserves_vclosedN; exact q_id_lift_closed] |].
    destruct (name_eqb n0 q_ind_name);
      [apply vclosedN_vliftN_eq, (@vclosedN_mono _ 0 k); [lia | apply vinstL_preserves_vclosedN; exact q_id_ind_closed] |].
    reflexivity.
  - f_equal; auto.
  - f_equal; auto.
  - f_equal; auto.
Qed.

Lemma vquot_id_tr_vlift e : vlift (vquot_id_tr e) = vquot_id_tr (vlift e).
Proof. unfold vlift. apply vquot_id_tr_vliftN. Qed.

Lemma vquot_id_tr_vinst e v k :
  vinst (vquot_id_tr e) (vquot_id_tr v) k = vquot_id_tr (vinst e v k).
Proof.
  revert k. induction e; intros k; cbn [vquot_id_tr vinst]; try reflexivity.
  - unfold vinstVar. destruct (n <? k); [reflexivity |].
    destruct (Nat.eqb n k); [apply vquot_id_tr_vliftN | reflexivity].
  - destruct (name_eqb n q_name);
      [apply vclosedN_vinst_eq, (@vclosedN_mono _ 0 k); [lia | apply vinstL_preserves_vclosedN; exact q_id_quot_closed] |].
    destruct (name_eqb n q_mk_name);
      [apply vclosedN_vinst_eq, (@vclosedN_mono _ 0 k); [lia | apply vinstL_preserves_vclosedN; exact q_id_mk_closed] |].
    destruct (name_eqb n q_lift_name);
      [apply vclosedN_vinst_eq, (@vclosedN_mono _ 0 k); [lia | apply vinstL_preserves_vclosedN; exact q_id_lift_closed] |].
    destruct (name_eqb n q_ind_name);
      [apply vclosedN_vinst_eq, (@vclosedN_mono _ 0 k); [lia | apply vinstL_preserves_vclosedN; exact q_id_ind_closed] |].
    reflexivity.
  - f_equal; auto.
  - f_equal; auto.
  - f_equal; auto.
Qed.

Lemma vquot_id_tr_vinstL ls e :
  vquot_id_tr (vinstL ls e) = vinstL ls (vquot_id_tr e).
Proof.
  induction e; cbn [vquot_id_tr vinstL]; try reflexivity.
  - destruct (name_eqb n q_name); [rewrite vinstL_vinstL; reflexivity |].
    destruct (name_eqb n q_mk_name); [rewrite vinstL_vinstL; reflexivity |].
    destruct (name_eqb n q_lift_name); [rewrite vinstL_vinstL; reflexivity |].
    destruct (name_eqb n q_ind_name); [rewrite vinstL_vinstL; reflexivity |].
    reflexivity.
  - f_equal; auto.
  - f_equal; auto.
  - f_equal; auto.
Qed.

Section AddQuotSortsPreservation.

Variable env : VEnv.
Variable env' : VEnv.

Hypothesis Hwf : VEnvWF env.
Hypothesis Hready : VQuotReady env.
Hypothesis Hadd : venv_add_quot env = Some env'.

Lemma aq_cl : VEnvClosed env.
Proof. exact (VEnvWF_closed Hwf). Qed.

Lemma aq_nones :
  venv_constants env q_name = None /\
  venv_constants env q_mk_name = None /\
  venv_constants env q_lift_name = None /\
  venv_constants env q_ind_name = None.
Proof.
  destruct (addQuot_decomp Hadd) as [e1 [e2 [e3 [e4 [H1 [H2 [H3 [H4 _]]]]]]]].
  assert (Hn1 : venv_constants env q_name = None)
    by (unfold venv_add_const in H1; destruct (venv_constants env q_name); [discriminate | reflexivity]).
  assert (Hn2 : venv_constants e1 q_mk_name = None)
    by (unfold venv_add_const in H2; destruct (venv_constants e1 q_mk_name); [discriminate | reflexivity]).
  assert (Hn3 : venv_constants e2 q_lift_name = None)
    by (unfold venv_add_const in H3; destruct (venv_constants e2 q_lift_name); [discriminate | reflexivity]).
  assert (Hn4 : venv_constants e3 q_ind_name = None)
    by (unfold venv_add_const in H4; destruct (venv_constants e3 q_ind_name); [discriminate | reflexivity]).
  rewrite (venv_add_const_constants_eq q_mk_name H1) in Hn2.
  rewrite (venv_add_const_constants_eq q_lift_name H2), (venv_add_const_constants_eq q_lift_name H1) in Hn3.
  rewrite (venv_add_const_constants_eq q_ind_name H3), (venv_add_const_constants_eq q_ind_name H2),
          (venv_add_const_constants_eq q_ind_name H1) in Hn4.
  repeat split; assumption.
Qed.

Lemma aq_const_cases m ci :
  venv_constants env' m = Some ci ->
  (m = q_name /\ ci = quotConst) \/
  (m = q_mk_name /\ ci = quotMkConst) \/
  (m = q_lift_name /\ ci = quotLiftConst) \/
  (m = q_ind_name /\ ci = quotIndConst) \/
  (m <> q_name /\ m <> q_mk_name /\ m <> q_lift_name /\ m <> q_ind_name /\
   venv_constants env m = Some ci).
Proof.
  intros Hm.
  destruct (addQuot_decomp Hadd) as [e1 [e2 [e3 [e4 [H1 [H2 [H3 [H4 ->]]]]]]]].
  unfold venv_add_defeq in Hm; simpl in Hm.
  rewrite (venv_add_const_constants_eq m H4), (venv_add_const_constants_eq m H3),
          (venv_add_const_constants_eq m H2), (venv_add_const_constants_eq m H1) in Hm.
  destruct (name_eqb m q_ind_name) eqn:E4; [apply name_eqb_eq in E4; inversion Hm; subst; right; right; right; left; auto |].
  destruct (name_eqb m q_lift_name) eqn:E3; [apply name_eqb_eq in E3; inversion Hm; subst; right; right; left; auto |].
  destruct (name_eqb m q_mk_name) eqn:E2; [apply name_eqb_eq in E2; inversion Hm; subst; right; left; auto |].
  destruct (name_eqb m q_name) eqn:E1; [apply name_eqb_eq in E1; inversion Hm; subst; left; auto |].
  right; right; right; right; repeat split;
    try (intros ->; rewrite name_eqb_refl in *; discriminate); exact Hm.
Qed.

Lemma aq_defeq_cases df :
  venv_defeqs env' df -> df = quotDefEq \/ venv_defeqs env df.
Proof.
  intros Hdf.
  destruct (addQuot_decomp Hadd) as [e1 [e2 [e3 [e4 [H1 [H2 [H3 [H4 ->]]]]]]]].
  unfold venv_add_defeq in Hdf; simpl in Hdf.
  destruct Hdf as [Heq | Hin]; [left; exact Heq | right].
  unfold venv_add_const in H1, H2, H3, H4.
  destruct (venv_constants env q_name); [discriminate | inversion H1; subst e1; clear H1].
  destruct (venv_constants _ q_mk_name); [discriminate | inversion H2; subst e2; clear H2].
  destruct (venv_constants _ q_lift_name); [discriminate | inversion H3; subst e3; clear H3].
  destruct (venv_constants _ q_ind_name); [discriminate | inversion H4; subst e4; clear H4].
  exact Hin.
Qed.

(* Beta reduction for q_id_quot *)
Lemma q_id_quot_beta U G u alpha r :
  vlevel_wf U u ->
  VHasType env U G alpha (VSort u) ->
  VHasType env U G r (vrel_type alpha) ->
  VIsDefEq env U G (VApp (VApp (vinstL [u] q_id_quot) alpha) r) alpha (VSort u).
Proof.
  intros Hu Ha Hr.
  unfold q_id_quot; simpl.
  assert (Hinner : VHasType env U (VSort u :: G) (VLam (vrel_type (VBVar 0)) (VBVar 1))
                     (VForallE (vrel_type (VBVar 0)) (VSort u))).
  { eapply VDF_lamDF.
    - exact (VHasType_vrel_type aq_cl (@VDF_bvar env U (VSort u :: G) 0 (VSort u) (VLookupZero _ _))).
    - apply VDF_bvar. exact (VLookupSucc _ (VLookupZero (VSort u) G)). }
  assert (Hstep1 : VIsDefEq env U G
                     (VApp (VLam (VSort u) (VLam (vrel_type (VBVar 0)) (VBVar 1))) alpha)
                     (VLam (vrel_type alpha) (vlift alpha))
                     (VForallE (vrel_type alpha) (VSort u))).
  { pose proof (@VDF_beta env U G (VSort u) (VLam (vrel_type (VBVar 0)) (VBVar 1)) alpha
                  (VForallE (vrel_type (VBVar 0)) (VSort u)) Hinner Ha) as Hb.
    unfold vinst0, vrel_type, vlift in Hb |- *. simpl in Hb. unfold vinstVar, vliftVar in Hb. simpl in Hb.
    rewrite !vliftN_zero in Hb.
    exact Hb. }
  assert (Hstep2 : VIsDefEq env U G
                     (VApp (VLam (vrel_type alpha) (vlift alpha)) r)
                     alpha (VSort u)).
  { assert (Hbody : VHasType env U (vrel_type alpha :: G) (vlift alpha) (VSort u))
      by (exact (VIsDefEq_weak (vrel_type alpha) aq_cl Ha)).
    pose proof (@VDF_beta env U G (vrel_type alpha) (vlift alpha) r (VSort u) Hbody Hr) as Hb.
    rewrite vinst0_vlift in Hb. exact Hb. }
  eapply VDF_trans; [exact (VDF_appDF Hstep1 Hr) | exact Hstep2].
Qed.

(* Beta reduction for q_id_mk *)
Lemma q_id_mk_beta U G u alpha r a :
  vlevel_wf U u ->
  VHasType env U G alpha (VSort u) ->
  VHasType env U G r (vrel_type alpha) ->
  VHasType env U G a alpha ->
  VIsDefEq env U G (VApp (VApp (VApp (vinstL [u] q_id_mk) alpha) r) a) a alpha.
Proof.
  intros Hu Ha Hr Hta.
  unfold q_id_mk; simpl.
  set (G1 := VSort u :: G).
  set (G2 := vrel_type (VBVar 0) :: G1).
  assert (Hlam2 : VHasType env U G2 (VLam (VBVar 1) (VBVar 0)) (VForallE (VBVar 1) (VBVar 2))).
  { eapply VDF_lamDF; [apply VDF_bvar; exact (VLookupSucc _ (VLookupZero (VSort u) G)) |].
    apply VDF_bvar. constructor. }
  assert (Hlam1 : VHasType env U G1 (VLam (vrel_type (VBVar 0)) (VLam (VBVar 1) (VBVar 0)))
                    (VForallE (vrel_type (VBVar 0)) (VForallE (VBVar 1) (VBVar 2)))).
  { eapply VDF_lamDF; [| exact Hlam2].
    exact (VHasType_vrel_type aq_cl (@VDF_bvar env U G1 0 (VSort u) (VLookupZero _ _))). }
  assert (Hstep1 : VIsDefEq env U G
                     (VApp (VLam (VSort u) (VLam (vrel_type (VBVar 0)) (VLam (VBVar 1) (VBVar 0)))) alpha)
                     (VLam (vrel_type alpha) (VLam (vlift alpha) (VBVar 0)))
                     (VForallE (vrel_type alpha) (VForallE (vlift alpha) (vlift (vlift alpha))))).
  { pose proof (@VDF_beta env U G (VSort u) _ alpha _ Hlam1 Ha) as Hb.
    unfold vinst0, vrel_type, vlift in Hb |- *. simpl in Hb. unfold vinstVar, vliftVar in Hb. simpl in Hb.
    rewrite !vliftN_zero in Hb.
    rewrite vliftN_vliftN by lia.
    exact Hb. }
  assert (Hlam1' : VHasType env U (vrel_type alpha :: G) (VLam (vlift alpha) (VBVar 0))
                     (VForallE (vlift alpha) (vlift (vlift alpha)))).
  { eapply VDF_lamDF; [exact (VIsDefEq_weak (vrel_type alpha) aq_cl Ha) | apply VDF_bvar; constructor]. }
  assert (Hstep2 : VIsDefEq env U G
                     (VApp (VLam (vrel_type alpha) (VLam (vlift alpha) (VBVar 0))) r)
                     (VLam alpha (VBVar 0))
                     (VForallE alpha (vlift alpha))).
  { pose proof (@VDF_beta env U G (vrel_type alpha) _ r _ Hlam1' Hr) as Hb.
    cbn [vinst0 vinst] in Hb. unfold vinstVar in Hb. simpl in Hb.
    change (vinst (vlift alpha) r 0) with (vinst0 (vlift alpha) r) in Hb.
    rewrite !vinst0_vlift in Hb.
    replace (vinst (vlift (vlift alpha)) r 1) with (vlift alpha) in Hb.
    - exact Hb.
    - unfold vlift. rewrite vliftN_vliftN by lia. simpl (1 + 1).
      replace (vliftN 2 0 alpha) with (vliftN 1 1 (vliftN 1 0 alpha))
        by (rewrite vliftN_vliftN by lia; reflexivity).
      symmetry; apply vinst_vliftN_one. }
  assert (Hstep3 : VIsDefEq env U G (VApp (VLam alpha (VBVar 0)) a) a alpha).
  { pose proof (@VDF_beta env U G alpha (VBVar 0) a (vlift alpha)
                  (@VDF_bvar env U (alpha :: G) 0 (vlift alpha) (VLookupZero _ _)) Hta) as Hb.
    cbn [vinst0 vinst] in Hb. unfold vinstVar in Hb. simpl in Hb.
    change (vinst (vlift alpha) a 0) with (vinst0 (vlift alpha) a) in Hb.
    rewrite vliftN_zero, vinst0_vlift in Hb. exact Hb. }
  assert (H12 : VIsDefEq env U G
                  (VApp (VApp (VLam (VSort u) (VLam (vrel_type (VBVar 0)) (VLam (VBVar 1) (VBVar 0)))) alpha) r)
                  (VLam alpha (VBVar 0)) (VForallE alpha (vlift alpha))).
  { pose proof (VDF_appDF Hstep1 Hr) as Ha1.
    cbn [vinst0 vinst] in Ha1.
    change (vinst (vlift alpha) r 0) with (vinst0 (vlift alpha) r) in Ha1.
    rewrite vinst0_vlift in Ha1.
    replace (vinst (vlift (vlift alpha)) r 1) with (vlift alpha) in Ha1.
    - exact (VDF_trans Ha1 Hstep2).
    - unfold vlift. rewrite vliftN_vliftN by lia. simpl (1 + 1).
      replace (vliftN 2 0 alpha) with (vliftN 1 1 (vliftN 1 0 alpha))
        by (rewrite vliftN_vliftN by lia; reflexivity).
      symmetry; apply vinst_vliftN_one. }
  pose proof (VDF_appDF H12 Hta) as Ha2.
  rewrite vinst0_vlift in Ha2.
  exact (VDF_trans Ha2 Hstep3).
Qed.

(* Typing of the 4 identity-quotient combinators in env *)
Lemma q_id_quot_typed :
  VHasType env 1 [] q_id_quot (vquot_id_tr (vc_type quotConst)).
Proof.
  unfold q_id_quot, quotConst; simpl.
  eapply VDF_lamDF; [apply VHasType_sort; simpl; lia |].
  eapply VDF_lamDF.
  - exact (VHasType_vrel_type aq_cl (@VDF_bvar env 1 _ 0 (VSort (VLParam 0)) (VLookupZero (VSort (VLParam 0)) []))).
  - apply VDF_bvar. exact (VLookupSucc _ (VLookupZero (VSort (VLParam 0)) [])).
Qed.

Lemma q_id_mk_typed :
  VHasType env 1 [] q_id_mk (vquot_id_tr (vc_type quotMkConst)).
Proof.
  unfold q_id_mk, quotMkConst, vquot_app; simpl.
  set (G1 := [VSort (VLParam 0)]).
  set (G2 := vrel_type (VBVar 0) :: G1).
  set (G3 := VBVar 1 :: G2).
  assert (Ha1 : VHasType env 1 G1 (VBVar 0) (VSort (VLParam 0)))
    by (apply VDF_bvar; exact (VLookupZero (VSort (VLParam 0)) [])).
  assert (Hr1 : VHasType env 1 G1 (vrel_type (VBVar 0)) (VSort (VLIMax (VLParam 0) (VLIMax (VLParam 0) (VLSucc VLZero)))))
    by (exact (VHasType_vrel_type aq_cl Ha1)).
  assert (Ha2 : VHasType env 1 G2 (VBVar 1) (VSort (VLParam 0)))
    by (apply VDF_bvar; exact (VLookupSucc _ (VLookupZero (VSort (VLParam 0)) []))).
  assert (Ha3 : VHasType env 1 G3 (VBVar 2) (VSort (VLParam 0)))
    by (apply VDF_bvar; exact (VLookupSucc _ (VLookupSucc _ (VLookupZero (VSort (VLParam 0)) [])))).
  assert (Hr3 : VHasType env 1 G3 (VBVar 1) (vrel_type (VBVar 2))).
  { apply VDF_bvar.
    pose proof (VLookupSucc (VBVar 1) (VLookupZero (vrel_type (VBVar 0)) G1)) as H.
    unfold vrel_type, vlift in H |- *. simpl in H. unfold vliftVar in H. simpl in H. exact H. }
  assert (Hu1 : vlevel_wf 1 (VLParam 0)) by (simpl; lia).
  pose proof (q_id_quot_beta Hu1 Ha3 Hr3) as Hq.
  eapply VDF_lamDF; [apply VHasType_sort; exact Hu1 |].
  eapply VDF_lamDF; [exact Hr1 |].
  eapply VDF_lamDF; [exact Ha2 |].
  eapply VDF_defeqDF; [exact (VDF_symm Hq) |].
  apply VDF_bvar. exact (VLookupZero (VBVar 1) G2).
Qed.

Local Ltac simp_lk H :=
  unfold vrel_type, vlift in H |- *; simpl in H; unfold vliftVar in H; simpl in H; exact H.

Local Ltac simp_inst H :=
  unfold vinst0 in H; simpl in H; unfold vinstVar in H; simpl in H; exact H.

Lemma q_id_lift_typed :
  VHasType env 2 [] q_id_lift (vquot_id_tr (vc_type quotLiftConst)).
Proof.
  unfold q_id_lift, quotLiftConst, vquot_app; simpl.
  assert (Hu0 : vlevel_wf 2 (VLParam 0)) by (simpl; lia).
  assert (Hu1 : vlevel_wf 2 (VLParam 1)) by (simpl; lia).
  set (G1 := [VSort (VLParam 0)]).
  set (G2 := vrel_type (VBVar 0) :: G1).
  set (G3 := VSort (VLParam 1) :: G2).
  set (G4 := VForallE (VBVar 2) (VBVar 1) :: G3).
  set (G5 := ql_sanity_type (VLParam 1) :: G4).
  assert (Ha1 : VHasType env 2 G1 (VBVar 0) (VSort (VLParam 0)))
    by (apply VDF_bvar; exact (VLookupZero (VSort (VLParam 0)) [])).
  assert (Hr1 : VHasType env 2 G1 (vrel_type (VBVar 0)) _) by (exact (VHasType_vrel_type aq_cl Ha1)).
  assert (Ha3 : VHasType env 2 G3 (VBVar 2) (VSort (VLParam 0)))
    by (apply VDF_bvar; exact (VLookupSucc _ (VLookupSucc _ (VLookupZero (VSort (VLParam 0)) [])))).
  assert (Hb3 : VHasType env 2 (VBVar 2 :: G3) (VBVar 1) (VSort (VLParam 1)))
    by (apply VDF_bvar; exact (VLookupSucc _ (VLookupZero (VSort (VLParam 1)) G2))).
  assert (Hf3 : VHasType env 2 G3 (VForallE (VBVar 2) (VBVar 1)) (VSort (VLIMax (VLParam 0) (VLParam 1))))
    by (eapply VDF_forallEDF; [exact Ha3 | exact Hb3]).
  assert (Hs4 : exists u4, VHasType env 2 G4 (ql_sanity_type (VLParam 1)) (VSort u4)).
  { eexists. eapply VHasType_ql_sanity with (u0 := VLParam 0); [exact Hready | exact Hu0 | exact Hu1 | | | |].
    - exact (VLookupSucc _ (VLookupSucc _ (VLookupSucc _ (VLookupZero (VSort (VLParam 0)) [])))).
    - pose proof (VLookupSucc (VForallE (VBVar 2) (VBVar 1))
                    (VLookupSucc (VSort (VLParam 1)) (VLookupZero (vrel_type (VBVar 0)) G1))) as H.
      simp_lk H.
    - exact (VLookupSucc _ (VLookupZero (VSort (VLParam 1)) G2)).
    - pose proof (VLookupZero (VForallE (VBVar 2) (VBVar 1)) G3) as H.
      simp_lk H. }
  destruct Hs4 as [u4 Hs4].
  assert (Ha5 : VHasType env 2 G5 (VBVar 4) (VSort (VLParam 0)))
    by (apply VDF_bvar; exact (VLookupSucc _ (VLookupSucc _ (VLookupSucc _ (VLookupSucc _ (VLookupZero (VSort (VLParam 0)) [])))))).
  assert (Hr5 : VHasType env 2 G5 (VBVar 3) (vrel_type (VBVar 4))).
  { apply VDF_bvar.
    pose proof (VLookupSucc (ql_sanity_type (VLParam 1))
                  (VLookupSucc (VForallE (VBVar 2) (VBVar 1))
                    (VLookupSucc (VSort (VLParam 1)) (VLookupZero (vrel_type (VBVar 0)) G1)))) as H.
    simp_lk H. }
  assert (Hq5 : VIsDefEq env 2 G5 (VApp (VApp (vinstL [VLParam 0] q_id_quot) (VBVar 4)) (VBVar 3))
                  (VBVar 4) (VSort (VLParam 0)))
    by (exact (q_id_quot_beta Hu0 Ha5 Hr5)).
  assert (Hbody5 : VHasType env 2 G5 (VLam (VBVar 4) (VApp (VBVar 2) (VBVar 0)))
                     (VForallE (VBVar 4) (VBVar 3))).
  { eapply VDF_lamDF; [exact Ha5 |].
    assert (Hf6 : VHasType env 2 (VBVar 4 :: G5) (VBVar 2) (VForallE (VBVar 5) (VBVar 4))).
    { apply VDF_bvar.
      pose proof (VLookupSucc (VBVar 4) (VLookupSucc (ql_sanity_type (VLParam 1))
                    (VLookupZero (VForallE (VBVar 2) (VBVar 1)) G3))) as H.
      simp_lk H. }
    assert (Hx6 : VHasType env 2 (VBVar 4 :: G5) (VBVar 0) (VBVar 5))
      by (apply VDF_bvar; exact (VLookupZero (VBVar 4) G5)).
    pose proof (VDF_appDF Hf6 Hx6) as Happ.
    simp_inst Happ. }
  assert (Hpi_eq : VIsDefEq env 2 G5 (VForallE (VBVar 4) (VBVar 3))
                     (VForallE (VApp (VApp (vinstL [VLParam 0] q_id_quot) (VBVar 4)) (VBVar 3)) (VBVar 3))
                     (VSort (VLIMax (VLParam 0) (VLParam 1)))).
  { eapply VDF_forallEDF; [exact (VDF_symm Hq5) |].
    apply VDF_bvar. exact (VLookupSucc _ (VLookupSucc _ (VLookupSucc _ (VLookupZero (VSort (VLParam 1)) G2)))). }
  eapply VDF_lamDF; [apply VHasType_sort; exact Hu0 |].
  eapply VDF_lamDF; [exact Hr1 |].
  eapply VDF_lamDF; [apply VHasType_sort; exact Hu1 |].
  eapply VDF_lamDF; [exact Hf3 |].
  eapply VDF_lamDF; [exact Hs4 |].
  eapply VDF_defeqDF; [exact Hpi_eq | exact Hbody5].
Qed.

Lemma q_id_ind_typed :
  VHasType env 1 [] q_id_ind (vquot_id_tr (vc_type quotIndConst)).
Proof.
  unfold q_id_ind, quotIndConst, vquot_app, vquot_mk_app; simpl.
  assert (Hu0 : vlevel_wf 1 (VLParam 0)) by (simpl; lia).
  set (G1 := [VSort (VLParam 0)]).
  set (G2 := vrel_type (VBVar 0) :: G1).
  set (G3 := VForallE (VBVar 1) (VSort VLZero) :: G2).
  set (G4 := VForallE (VBVar 2) (VApp (VBVar 1) (VBVar 0)) :: G3).
  assert (Ha1 : VHasType env 1 G1 (VBVar 0) (VSort (VLParam 0)))
    by (apply VDF_bvar; exact (VLookupZero (VSort (VLParam 0)) [])).
  assert (Hr1 : VHasType env 1 G1 (vrel_type (VBVar 0)) _) by (exact (VHasType_vrel_type aq_cl Ha1)).
  assert (Ha2 : VHasType env 1 G2 (VBVar 1) (VSort (VLParam 0)))
    by (apply VDF_bvar; exact (VLookupSucc _ (VLookupZero (VSort (VLParam 0)) []))).
  assert (Hr2 : VHasType env 1 G2 (VBVar 0) (vrel_type (VBVar 1))).
  { apply VDF_bvar. pose proof (VLookupZero (vrel_type (VBVar 0)) G1) as H. simp_lk H. }
  assert (Hq2 : VIsDefEq env 1 G2 (VApp (VApp (vinstL [VLParam 0] q_id_quot) (VBVar 1)) (VBVar 0))
                  (VBVar 1) (VSort (VLParam 0)))
    by (exact (q_id_quot_beta Hu0 Ha2 Hr2)).
  assert (Hbeta_dom_eq : VIsDefEq env 1 G2
                           (VForallE (VBVar 1) (VSort VLZero))
                           (VForallE (VApp (VApp (vinstL [VLParam 0] q_id_quot) (VBVar 1)) (VBVar 0)) (VSort VLZero))
                           (VSort (VLIMax (VLParam 0) (VLSucc VLZero)))).
  { eapply VDF_forallEDF; [exact (VDF_symm Hq2) | apply VHasType_sort; exact I]. }
  assert (Ha3 : VHasType env 1 G3 (VBVar 2) (VSort (VLParam 0)))
    by (apply VDF_bvar; exact (VLookupSucc _ (VLookupSucc _ (VLookupZero (VSort (VLParam 0)) [])))).
  assert (Hb3_ty : VHasType env 1 (VBVar 2 :: G3) (VApp (VBVar 1) (VBVar 0)) (VSort VLZero)).
  { assert (Hbf : VHasType env 1 (VBVar 2 :: G3) (VBVar 1) (VForallE (VBVar 3) (VSort VLZero))).
    { apply VDF_bvar.
      pose proof (VLookupSucc (VBVar 2) (VLookupZero (VForallE (VBVar 1) (VSort VLZero)) G2)) as H.
      simp_lk H. }
    exact (VDF_appDF Hbf (@VDF_bvar env 1 _ 0 (VBVar 3) (VLookupZero (VBVar 2) G3))). }
  assert (Hmk3 : VIsDefEq env 1 (VBVar 2 :: G3)
                   (VApp (VApp (VApp (vinstL [VLParam 0] q_id_mk) (VBVar 3)) (VBVar 2)) (VBVar 0))
                   (VBVar 0) (VBVar 3)).
  { eapply q_id_mk_beta with (u := VLParam 0); [exact Hu0 | | |].
    - apply VDF_bvar. exact (VLookupSucc _ (VLookupSucc _ (VLookupSucc _ (VLookupZero (VSort (VLParam 0)) [])))).
    - apply VDF_bvar.
      pose proof (VLookupSucc (VBVar 2) (VLookupSucc (VForallE (VBVar 1) (VSort VLZero))
                    (VLookupZero (vrel_type (VBVar 0)) G1))) as H.
      simp_lk H.
    - apply VDF_bvar; exact (VLookupZero (VBVar 2) G3). }
  assert (Hh_dom_eq : VIsDefEq env 1 G3
                        (VForallE (VBVar 2) (VApp (VBVar 1) (VBVar 0)))
                        (VForallE (VBVar 2)
                          (VApp (VBVar 1)
                            (VApp (VApp (VApp (vinstL [VLParam 0] q_id_mk) (VBVar 3)) (VBVar 2)) (VBVar 0))))
                        (VSort (VLIMax (VLParam 0) VLZero))).
  { eapply VDF_forallEDF; [exact Ha3 |].
    assert (Hbf : VHasType env 1 (VBVar 2 :: G3) (VBVar 1) (VForallE (VBVar 3) (VSort VLZero))).
    { apply VDF_bvar.
      pose proof (VLookupSucc (VBVar 2) (VLookupZero (VForallE (VBVar 1) (VSort VLZero)) G2)) as H.
      simp_lk H. }
    exact (VDF_appDF Hbf (VDF_symm Hmk3)). }
  assert (Ha4 : VHasType env 1 G4 (VBVar 3) (VSort (VLParam 0)))
    by (apply VDF_bvar; exact (VLookupSucc _ (VLookupSucc _ (VLookupSucc _ (VLookupZero (VSort (VLParam 0)) []))))).
  assert (Hr4 : VHasType env 1 G4 (VBVar 2) (vrel_type (VBVar 3))).
  { apply VDF_bvar.
    pose proof (VLookupSucc (VForallE (VBVar 2) (VApp (VBVar 1) (VBVar 0)))
                  (VLookupSucc (VForallE (VBVar 1) (VSort VLZero))
                    (VLookupZero (vrel_type (VBVar 0)) G1))) as H.
    simp_lk H. }
  assert (Hq4 : VIsDefEq env 1 G4 (VApp (VApp (vinstL [VLParam 0] q_id_quot) (VBVar 3)) (VBVar 2))
                  (VBVar 3) (VSort (VLParam 0)))
    by (exact (q_id_quot_beta Hu0 Ha4 Hr4)).
  assert (Hbody4 : VHasType env 1 G4 (VLam (VBVar 3) (VApp (VBVar 1) (VBVar 0)))
                     (VForallE (VBVar 3) (VApp (VBVar 2) (VBVar 0)))).
  { eapply VDF_lamDF; [exact Ha4 |].
    assert (Hh5 : VHasType env 1 (VBVar 3 :: G4) (VBVar 1) (VForallE (VBVar 4) (VApp (VBVar 3) (VBVar 0)))).
    { apply VDF_bvar.
      pose proof (VLookupSucc (VBVar 3) (VLookupZero (VForallE (VBVar 2) (VApp (VBVar 1) (VBVar 0))) G3)) as H.
      simp_lk H. }
    pose proof (VDF_appDF Hh5 (@VDF_bvar env 1 _ 0 (VBVar 4) (VLookupZero (VBVar 3) G4))) as Happ.
    simp_inst Happ. }
  assert (Hpi4_eq : VIsDefEq env 1 G4
                      (VForallE (VBVar 3) (VApp (VBVar 2) (VBVar 0)))
                      (VForallE (VApp (VApp (vinstL [VLParam 0] q_id_quot) (VBVar 3)) (VBVar 2))
                        (VApp (VBVar 2) (VBVar 0)))
                      (VSort (VLIMax (VLParam 0) VLZero))).
  { eapply VDF_forallEDF; [exact (VDF_symm Hq4) |].
    assert (Hbf : VHasType env 1 (VBVar 3 :: G4) (VBVar 2) (VForallE (VBVar 4) (VSort VLZero))).
    { apply VDF_bvar.
      pose proof (VLookupSucc (VBVar 3) (VLookupSucc (VForallE (VBVar 2) (VApp (VBVar 1) (VBVar 0)))
                    (VLookupZero (VForallE (VBVar 1) (VSort VLZero)) G2))) as H.
      simp_lk H. }
    exact (VDF_appDF Hbf (@VDF_bvar env 1 _ 0 (VBVar 4) (VLookupZero (VBVar 3) G4))). }
  assert (Hstep4 : VHasType env 1 G3
                     (VLam (VForallE (VBVar 2) (VApp (VBVar 1) (VBVar 0)))
                       (VLam (VBVar 3) (VApp (VBVar 1) (VBVar 0))))
                     (VForallE (VForallE (VBVar 2) (VApp (VBVar 1) (VBVar 0)))
                       (VForallE (VApp (VApp (vinstL [VLParam 0] q_id_quot) (VBVar 3)) (VBVar 2))
                         (VApp (VBVar 2) (VBVar 0))))).
  { eapply VDF_lamDF; [exact (VIsDefEq_refl_l Hh_dom_eq) |].
    eapply VDF_defeqDF; [exact Hpi4_eq | exact Hbody4]. }
  assert (Hpi3_eq : VIsDefEq env 1 G3
                      (VForallE (VForallE (VBVar 2) (VApp (VBVar 1) (VBVar 0)))
                        (VForallE (VApp (VApp (vinstL [VLParam 0] q_id_quot) (VBVar 3)) (VBVar 2))
                          (VApp (VBVar 2) (VBVar 0))))
                      (VForallE (VForallE (VBVar 2)
                                  (VApp (VBVar 1)
                                    (VApp (VApp (VApp (vinstL [VLParam 0] q_id_mk) (VBVar 3)) (VBVar 2)) (VBVar 0))))
                        (VForallE (VApp (VApp (vinstL [VLParam 0] q_id_quot) (VBVar 3)) (VBVar 2))
                          (VApp (VBVar 2) (VBVar 0))))
                      (VSort (VLIMax (VLIMax (VLParam 0) VLZero) (VLIMax (VLParam 0) VLZero)))).
  { eapply VDF_forallEDF; [exact Hh_dom_eq | exact (VIsDefEq_refl_r Hpi4_eq)]. }
  assert (Hstep3 : VHasType env 1 G2
                     (VLam (VForallE (VBVar 1) (VSort VLZero))
                       (VLam (VForallE (VBVar 2) (VApp (VBVar 1) (VBVar 0)))
                         (VLam (VBVar 3) (VApp (VBVar 1) (VBVar 0)))))
                     (VForallE (VForallE (VBVar 1) (VSort VLZero))
                       (VForallE (VForallE (VBVar 2)
                                   (VApp (VBVar 1)
                                     (VApp (VApp (VApp (vinstL [VLParam 0] q_id_mk) (VBVar 3)) (VBVar 2)) (VBVar 0))))
                         (VForallE (VApp (VApp (vinstL [VLParam 0] q_id_quot) (VBVar 3)) (VBVar 2))
                           (VApp (VBVar 2) (VBVar 0)))))).
  { eapply VDF_lamDF; [exact (VIsDefEq_refl_l Hbeta_dom_eq) |].
    eapply VDF_defeqDF; [exact Hpi3_eq | exact Hstep4]. }
  assert (Hpi2_eq : VIsDefEq env 1 G2
                      (VForallE (VForallE (VBVar 1) (VSort VLZero))
                        (VForallE (VForallE (VBVar 2)
                                    (VApp (VBVar 1)
                                      (VApp (VApp (VApp (vinstL [VLParam 0] q_id_mk) (VBVar 3)) (VBVar 2)) (VBVar 0))))
                          (VForallE (VApp (VApp (vinstL [VLParam 0] q_id_quot) (VBVar 3)) (VBVar 2))
                            (VApp (VBVar 2) (VBVar 0)))))
                      (VForallE (VForallE (VApp (VApp (vinstL [VLParam 0] q_id_quot) (VBVar 1)) (VBVar 0)) (VSort VLZero))
                        (VForallE (VForallE (VBVar 2)
                                    (VApp (VBVar 1)
                                      (VApp (VApp (VApp (vinstL [VLParam 0] q_id_mk) (VBVar 3)) (VBVar 2)) (VBVar 0))))
                          (VForallE (VApp (VApp (vinstL [VLParam 0] q_id_quot) (VBVar 3)) (VBVar 2))
                            (VApp (VBVar 2) (VBVar 0)))))
                      (VSort (VLIMax (VLIMax (VLParam 0) (VLSucc VLZero))
                                (VLIMax (VLIMax (VLParam 0) VLZero) (VLIMax (VLParam 0) VLZero))))).
  { eapply VDF_forallEDF; [exact Hbeta_dom_eq | exact (VIsDefEq_refl_r Hpi3_eq)]. }
  eapply VDF_lamDF; [apply VHasType_sort; exact Hu0 |].
  eapply VDF_lamDF; [exact Hr1 |].
  eapply VDF_defeqDF; [exact Hpi2_eq | exact Hstep3].
Qed.

(* Helper: single beta step under parallel substitution (avoids manual index shifts) *)
Lemma vbeta_subst_step U Delta s Gamma A u body B x :
  VCtxWF env U Delta ->
  VCtxSubstEq env U Delta s s Gamma ->
  VHasType env U Gamma A (VSort u) ->
  VHasType env U (A :: Gamma) body B ->
  VHasType env U Delta x (vsubst s A) ->
  VIsDefEq env U Delta
    (VApp (VLam (vsubst s A) (vsubst (vsubst_lift s) body)) x)
    (vsubst (vsubst_cons s x) body)
    (vsubst (vsubst_cons s x) B).
Proof.
  intros HDelta W HA Hbody Hx.
  assert (Wlift : VCtxSubstEq env U (vsubst s A :: Delta) (vsubst_lift s) (vsubst_lift s) (A :: Gamma))
    by (eapply VCtxSubstEq_lift; [exact aq_cl | exact W | exact HA]).
  assert (HA_Delta : VHasType env U Delta (vsubst s A) (VSort u))
    by (exact (VIsDefEq_substDF Hwf HDelta W HA)).
  assert (HDelta' : VCtxWF env U (vsubst s A :: Delta))
    by (split; [exact HDelta | exists u; exact HA_Delta]).
  pose proof (VIsDefEq_substDF Hwf HDelta' Wlift Hbody) as Hbody_Delta.
  pose proof (VDF_beta Hbody_Delta Hx) as Hb.
  rewrite !vinst_vlift_cons in Hb.
  exact Hb.
Qed.

(* Direct proof that vquot_id_tr satisfies quotDefEq in env at U = 2, G = [] *)
Lemma q_id_quotDefEq :
  VIsDefEq env 2 []
    (vquot_id_tr (vdf_lhs quotDefEq))
    (vquot_id_tr (vdf_rhs quotDefEq))
    (vquot_id_tr (vdf_type quotDefEq)).
Proof.
  unfold quotDefEq, vquot_lift_app, vquot_mk_app; simpl.
  assert (Hu0 : vlevel_wf 2 (VLParam 0)) by (simpl; lia).
  assert (Hu1 : vlevel_wf 2 (VLParam 1)) by (simpl; lia).
  set (T0 := VSort (VLParam 0)).
  set (T1 := vrel_type (VBVar 0)).
  set (T2 := VSort (VLParam 1)).
  set (T3 := VForallE (VBVar 2) (VBVar 1)).
  set (T4 := ql_sanity_type (VLParam 1)).
  set (T5 := VBVar 4).
  set (G1 := [T0]).
  set (G2 := T1 :: G1).
  set (G3 := T2 :: G2).
  set (G4 := T3 :: G3).
  set (G5 := T4 :: G4).
  set (G6 := T5 :: G5).
  assert (HT0 : VHasType env 2 [] T0 (VSort (VLSucc (VLParam 0))))
    by (apply VHasType_sort; exact Hu0).
  assert (Ha1 : VHasType env 2 G1 (VBVar 0) (VSort (VLParam 0)))
    by (apply VDF_bvar; exact (VLookupZero T0 [])).
  assert (HT1 : VHasType env 2 G1 T1 (VSort (VLIMax (VLParam 0) (VLIMax (VLParam 0) (VLSucc VLZero)))))
    by (exact (VHasType_vrel_type aq_cl Ha1)).
  assert (HT2 : VHasType env 2 G2 T2 (VSort (VLSucc (VLParam 1))))
    by (apply VHasType_sort; exact Hu1).
  assert (Ha3 : VHasType env 2 G3 (VBVar 2) (VSort (VLParam 0)))
    by (apply VDF_bvar; exact (VLookupSucc _ (VLookupSucc _ (VLookupZero T0 [])))).
  assert (Hb3 : VHasType env 2 (VBVar 2 :: G3) (VBVar 1) (VSort (VLParam 1)))
    by (apply VDF_bvar; exact (VLookupSucc _ (VLookupZero T2 G2))).
  assert (HT3 : VHasType env 2 G3 T3 (VSort (VLIMax (VLParam 0) (VLParam 1))))
    by (eapply VDF_forallEDF; [exact Ha3 | exact Hb3]).
  assert (HT4 : exists u4, VHasType env 2 G4 T4 (VSort u4)).
  { eexists. eapply VHasType_ql_sanity with (u0 := VLParam 0);
      [exact Hready | exact Hu0 | exact Hu1 | | | |].
    - exact (VLookupSucc _ (VLookupSucc _ (VLookupSucc _ (VLookupZero T0 [])))).
    - pose proof (VLookupSucc T3 (VLookupSucc T2 (VLookupZero T1 G1))) as H.
      unfold T1 in H; simp_lk H.
    - exact (VLookupSucc _ (VLookupZero T2 G2)).
    - pose proof (VLookupZero T3 G3) as H.
      unfold T3 in H; simp_lk H. }
  destruct HT4 as [u4 HT4].
  assert (HT5 : VHasType env 2 G5 T5 (VSort (VLParam 0)))
    by (apply VDF_bvar; exact (VLookupSucc _ (VLookupSucc _ (VLookupSucc _ (VLookupSucc _ (VLookupZero T0 [])))))).
  eapply VDF_lamDF; [exact HT0 |].
  eapply VDF_lamDF; [exact HT1 |].
  eapply VDF_lamDF; [exact HT2 |].
  eapply VDF_lamDF; [exact HT3 |].
  eapply VDF_lamDF; [exact HT4 |].
  eapply VDF_lamDF; [exact HT5 |].
  (* Context well-formedness for G6 *)
  assert (HG6_wf : VCtxWF env 2 G6).
  { repeat split; try exact I; eexists; eassumption. }
  (* Typing of the 6 variables in G6 *)
  assert (Ha6 : VHasType env 2 G6 (VBVar 5) (VSort (VLParam 0)))
    by (apply VDF_bvar; exact (VLookupSucc _ (VLookupSucc _ (VLookupSucc _ (VLookupSucc _ (VLookupSucc _ (VLookupZero T0 []))))))).
  assert (Hr6 : VHasType env 2 G6 (VBVar 4) (vrel_type (VBVar 5))).
  { apply VDF_bvar.
    pose proof (VLookupSucc T5 (VLookupSucc T4 (VLookupSucc T3 (VLookupSucc T2 (VLookupZero T1 G1))))) as H.
    unfold T1 in H; simp_lk H. }
  assert (Hb6 : VHasType env 2 G6 (VBVar 3) (VSort (VLParam 1)))
    by (apply VDF_bvar; exact (VLookupSucc _ (VLookupSucc _ (VLookupSucc _ (VLookupZero T2 G2))))).
  assert (Hf6 : VHasType env 2 G6 (VBVar 2) (VForallE (VBVar 5) (VBVar 4))).
  { apply VDF_bvar.
    pose proof (VLookupSucc T5 (VLookupSucc T4 (VLookupZero T3 G3))) as H.
    unfold T3 in H; simp_lk H. }
  assert (Hs6 : VHasType env 2 G6 (VBVar 1) (vlift (vlift T4))).
  { apply VDF_bvar. exact (VLookupSucc _ (VLookupZero T4 G4)). }
  assert (Hx6 : VHasType env 2 G6 (VBVar 0) (VBVar 5))
    by (apply VDF_bvar; exact (VLookupZero T5 G5)).
  (* Step A: q_id_mk reduces to identity on VBVar 0 *)
  pose proof (q_id_mk_beta Hu0 Ha6 Hr6 Hx6) as Hmk_red.
  (* Step B: 6-step beta reduction of q_id_lift applied to VBVar 5..0 via vbeta_subst_step *)
  set (L6 := VApp (VBVar 2) (VBVar 0)).
  set (P6 := VBVar 3).
  set (L5 := VLam T5 L6).         set (P5 := VForallE T5 P6).
  set (L4 := VLam T4 L5).         set (P4 := VForallE T4 P5).
  set (L3 := VLam T3 L4).         set (P3 := VForallE T3 P4).
  set (L2 := VLam T2 L3).         set (P2 := VForallE T2 P3).
  set (L1 := VLam T1 L2).         set (P1 := VForallE T1 P2).
  assert (HL6 : VHasType env 2 G6 L6 P6).
  { pose proof (VDF_appDF Hf6 Hx6) as H.
    cbn [vinst0 vinst vinstVar Nat.ltb Nat.eqb] in H. exact H. }
  assert (HL5 : VHasType env 2 G5 L5 P5) by (eapply VDF_lamDF; [exact HT5 | exact HL6]).
  assert (HL4 : VHasType env 2 G4 L4 P4) by (eapply VDF_lamDF; [exact HT4 | exact HL5]).
  assert (HL3 : VHasType env 2 G3 L3 P3) by (eapply VDF_lamDF; [exact HT3 | exact HL4]).
  assert (HL2 : VHasType env 2 G2 L2 P2) by (eapply VDF_lamDF; [exact HT2 | exact HL3]).
  assert (HL1 : VHasType env 2 G1 L1 P1) by (eapply VDF_lamDF; [exact HT1 | exact HL2]).
  (* Parallel substitutions s0..s6 mapping G0..G6 into G6 *)
  set (s0 := vsubst_id).
  set (s1 := vsubst_cons s0 (VBVar 5)).
  set (s2 := vsubst_cons s1 (VBVar 4)).
  set (s3 := vsubst_cons s2 (VBVar 3)).
  set (s4 := vsubst_cons s3 (VBVar 2)).
  set (s5 := vsubst_cons s4 (VBVar 1)).
  set (s6 := vsubst_cons s5 (VBVar 0)).
  assert (W0 : VCtxSubstEq env 2 G6 s0 s0 []) by constructor.
  assert (W1 : VCtxSubstEq env 2 G6 s1 s1 G1)
    by (eapply VCtxSubstEq_cons_explicit; [exact W0 | exact HT0 | exact Ha6]).
  assert (W2 : VCtxSubstEq env 2 G6 s2 s2 G2)
    by (eapply VCtxSubstEq_cons_explicit; [exact W1 | exact HT1 | exact Hr6]).
  assert (W3 : VCtxSubstEq env 2 G6 s3 s3 G3)
    by (eapply VCtxSubstEq_cons_explicit; [exact W2 | exact HT2 | exact Hb6]).
  assert (W4 : VCtxSubstEq env 2 G6 s4 s4 G4).
  { eapply VCtxSubstEq_cons_explicit; [exact W3 | exact HT3 |].
    change (vsubst s3 T3) with (VForallE (VBVar 5) (VBVar 4)). exact Hf6. }
  assert (Hs4_eq : vsubst s4 T4 = vlift (vlift T4))
    by (unfold T4, ql_sanity_type, veq_app, vlift; reflexivity).
  assert (W5 : VCtxSubstEq env 2 G6 s5 s5 G5).
  { eapply VCtxSubstEq_cons_explicit; [exact W4 | exact HT4 |].
    rewrite Hs4_eq. exact Hs6. }
  (* Apply vbeta_subst_step 6 times *)
  pose proof (vbeta_subst_step HG6_wf W0 HT0 HL1 Ha6) as B1.
  pose proof (vbeta_subst_step HG6_wf W1 HT1 HL2 Hr6) as B2.
  pose proof (vbeta_subst_step HG6_wf W2 HT2 HL3 Hb6) as B3.
  pose proof (vbeta_subst_step HG6_wf W3 HT3 HL4
                (ltac:(change (vsubst s3 T3) with (VForallE (VBVar 5) (VBVar 4)); exact Hf6))) as B4.
  pose proof (vbeta_subst_step HG6_wf W4 HT4 HL5
                (ltac:(rewrite Hs4_eq; exact Hs6))) as B5.
  pose proof (vbeta_subst_step HG6_wf W5 HT5 HL6 Hx6) as B6.
  (* Notice vsubst s0 (VLam T0 L1) = q_id_lift = vinstL [VLParam 0; VLParam 1] q_id_lift *)
  assert (Hq0 : VLam (vsubst s0 T0) (vsubst (vsubst_lift s0) L1) =
                vinstL [VLParam 0; VLParam 1] q_id_lift).
  { change (VLam (vsubst s0 T0) (vsubst (vsubst_lift s0) L1)) with (vsubst s0 (VLam T0 L1)).
    unfold s0. rewrite vsubst_id_eq.
    unfold q_id_lift, L1, L2, L3, L4, L5, L6, T0, T1, T2, T3, T4, T5,
           vrel_type, ql_sanity_type, veq_app; reflexivity. }
  rewrite Hq0 in B1.
  (* Chain B1..B6 with VDF_appDF and vinst_vlift_cons *)
  change (vsubst_cons s0 (VBVar 5)) with s1 in B1.
  change (vsubst_cons s1 (VBVar 4)) with s2 in B2.
  change (vsubst_cons s2 (VBVar 3)) with s3 in B3.
  change (vsubst_cons s3 (VBVar 2)) with s4 in B4.
  change (vsubst_cons s4 (VBVar 1)) with s5 in B5.
  change (vsubst_cons s5 (VBVar 0)) with s6 in B6.
  assert (C2 : VIsDefEq env 2 G6
                 (VApp (VApp (vinstL [VLParam 0; VLParam 1] q_id_lift) (VBVar 5)) (VBVar 4))
                 (vsubst s2 L2) (vsubst s2 P2)).
  { eapply VDF_trans; [| exact B2].
    change (vsubst s1 P1) with (VForallE (vsubst s1 T1) (vsubst (vsubst_lift s1) P2)) in B1.
    pose proof (VDF_appDF B1 Hr6) as H'.
    rewrite vinst_vlift_cons in H'. exact H'. }
  assert (C3 : VIsDefEq env 2 G6
                 (VApp (VApp (VApp (vinstL [VLParam 0; VLParam 1] q_id_lift) (VBVar 5)) (VBVar 4)) (VBVar 3))
                 (vsubst s3 L3) (vsubst s3 P3)).
  { eapply VDF_trans; [| exact B3].
    change (vsubst s2 P2) with (VForallE (vsubst s2 T2) (vsubst (vsubst_lift s2) P3)) in C2.
    pose proof (VDF_appDF C2 Hb6) as H'.
    rewrite vinst_vlift_cons in H'. exact H'. }
  assert (C4 : VIsDefEq env 2 G6
                 (VApp (VApp (VApp (VApp (vinstL [VLParam 0; VLParam 1] q_id_lift) (VBVar 5)) (VBVar 4)) (VBVar 3)) (VBVar 2))
                 (vsubst s4 L4) (vsubst s4 P4)).
  { eapply VDF_trans; [| exact B4].
    change (vsubst s3 P3) with (VForallE (vsubst s3 T3) (vsubst (vsubst_lift s3) P4)) in C3.
    assert (Hf6' : VHasType env 2 G6 (VBVar 2) (vsubst s3 T3))
      by (change (vsubst s3 T3) with (VForallE (VBVar 5) (VBVar 4)); exact Hf6).
    pose proof (VDF_appDF C3 Hf6') as H'.
    rewrite vinst_vlift_cons in H'. exact H'. }
  assert (C5 : VIsDefEq env 2 G6
                 (VApp (VApp (VApp (VApp (VApp (vinstL [VLParam 0; VLParam 1] q_id_lift) (VBVar 5)) (VBVar 4)) (VBVar 3)) (VBVar 2)) (VBVar 1))
                 (vsubst s5 L5) (vsubst s5 P5)).
  { eapply VDF_trans; [| exact B5].
    change (vsubst s4 P4) with (VForallE (vsubst s4 T4) (vsubst (vsubst_lift s4) P5)) in C4.
    assert (Hs6' : VHasType env 2 G6 (VBVar 1) (vsubst s4 T4))
      by (rewrite Hs4_eq; exact Hs6).
    pose proof (VDF_appDF C4 Hs6') as H'.
    rewrite vinst_vlift_cons in H'. exact H'. }
  assert (C6 : VIsDefEq env 2 G6
                 (VApp (VApp (VApp (VApp (VApp (VApp (vinstL [VLParam 0; VLParam 1] q_id_lift)
                   (VBVar 5)) (VBVar 4)) (VBVar 3)) (VBVar 2)) (VBVar 1))
                   (VApp (VApp (VApp (vinstL [VLParam 0] q_id_mk) (VBVar 5)) (VBVar 4)) (VBVar 0)))
                 (vsubst s6 L6) (vsubst s6 P6)).
  { eapply VDF_trans; [| exact B6].
    change (vsubst s5 P5) with (VForallE (VBVar 5) (VBVar 4)) in C5.
    pose proof (VDF_appDF C5 Hmk_red) as H'.
    unfold vinst0 in H'; simpl in H'; unfold vinstVar in H'; simpl in H'.
    exact H'. }
  change (vsubst s6 L6) with (VApp (VBVar 2) (VBVar 0)) in C6.
  change (vsubst s6 P6) with (VBVar 3) in C6.
  exact C6.
Qed.

(* Forward translation theorem: VIsDefEq in env' translates to VIsDefEq in env! *)
Theorem vquot_id_tr_forward U G e1 e2 A :
  VIsDefEq env' U G e1 e2 A ->
  VIsDefEq env U (map vquot_id_tr G) (vquot_id_tr e1) (vquot_id_tr e2) (vquot_id_tr A).
Proof.
  destruct aq_nones as [Hn1 [Hn2 [Hn3 Hn4]]].
  destruct (VEnvWF_no_const Hwf Hn1) as [Hnc1_c Hnc1_d].
  destruct (VEnvWF_no_const Hwf Hn2) as [Hnc2_c Hnc2_d].
  destruct (VEnvWF_no_const Hwf Hn3) as [Hnc3_c Hnc3_d].
  destruct (VEnvWF_no_const Hwf Hn4) as [Hnc4_c Hnc4_d].
  intro H. induction H.
  - (* VDF_bvar *)
    apply VDF_bvar. eapply VLookup_map_f; [exact vquot_id_tr_vlift | exact H].
  - (* VDF_symm *)
    exact (VDF_symm IHVIsDefEq).
  - (* VDF_trans *)
    exact (VDF_trans IHVIsDefEq1 IHVIsDefEq2).
  - (* VDF_sortDF *)
    simpl. apply VDF_sortDF; assumption.
  - (* VDF_constDF *)
    cbn [vquot_id_tr]. rewrite vquot_id_tr_vinstL.
    destruct (aq_const_cases H) as [[-> ->] | [[-> ->] | [[-> ->] | [[-> ->] | [Hne1 [Hne2 [Hne3 [Hne4 Hm]]]]]]]].
    + (* q_name *)
      rewrite name_eqb_refl.
      apply (VIsDefEq_weak0 (map vquot_id_tr G) aq_cl).
      eapply VIsDefEq_eqUpToLevels; [exact Hwf | exact I | |].
      * exact (VIsDefEq_instL H0 q_id_quot_typed).
      * apply VEqUpToLevels_vinstL_any; assumption.
    + (* q_mk_name *)
      rewrite name_eqb_refl.
      destruct (name_eqb q_mk_name q_name) eqn:E; [vm_compute in E; discriminate |].
      apply (VIsDefEq_weak0 (map vquot_id_tr G) aq_cl).
      eapply VIsDefEq_eqUpToLevels; [exact Hwf | exact I | |].
      * exact (VIsDefEq_instL H0 q_id_mk_typed).
      * apply VEqUpToLevels_vinstL_any; assumption.
    + (* q_lift_name *)
      rewrite name_eqb_refl.
      destruct (name_eqb q_lift_name q_name) eqn:E1; [vm_compute in E1; discriminate |].
      destruct (name_eqb q_lift_name q_mk_name) eqn:E2; [vm_compute in E2; discriminate |].
      apply (VIsDefEq_weak0 (map vquot_id_tr G) aq_cl).
      eapply VIsDefEq_eqUpToLevels; [exact Hwf | exact I | |].
      * exact (VIsDefEq_instL H0 q_id_lift_typed).
      * apply VEqUpToLevels_vinstL_any; assumption.
    + (* q_ind_name *)
      rewrite name_eqb_refl.
      destruct (name_eqb q_ind_name q_name) eqn:E1; [vm_compute in E1; discriminate |].
      destruct (name_eqb q_ind_name q_mk_name) eqn:E2; [vm_compute in E2; discriminate |].
      destruct (name_eqb q_ind_name q_lift_name) eqn:E3; [vm_compute in E3; discriminate |].
      apply (VIsDefEq_weak0 (map vquot_id_tr G) aq_cl).
      eapply VIsDefEq_eqUpToLevels; [exact Hwf | exact I | |].
      * exact (VIsDefEq_instL H0 q_id_ind_typed).
      * apply VEqUpToLevels_vinstL_any; assumption.
    + (* existing constant in env *)
      destruct (name_eqb c q_name) eqn:E1; [apply name_eqb_eq in E1; contradiction |].
      destruct (name_eqb c q_mk_name) eqn:E2; [apply name_eqb_eq in E2; contradiction |].
      destruct (name_eqb c q_lift_name) eqn:E3; [apply name_eqb_eq in E3; contradiction |].
      destruct (name_eqb c q_ind_name) eqn:E4; [apply name_eqb_eq in E4; contradiction |].
      rewrite (vquot_id_tr_no_quot (Hnc1_c _ _ Hm) (Hnc2_c _ _ Hm) (Hnc3_c _ _ Hm) (Hnc4_c _ _ Hm)).
      eapply VDF_constDF; eassumption.
  - (* VDF_appDF *)
    simpl. unfold vinst0 in *. rewrite <- vquot_id_tr_vinst.
    eapply VDF_appDF; eassumption.
  - (* VDF_lamDF *)
    simpl in *. eapply VDF_lamDF; eassumption.
  - (* VDF_forallEDF *)
    simpl in *. eapply VDF_forallEDF; eassumption.
  - (* VDF_defeqDF *)
    eapply VDF_defeqDF; eassumption.
  - (* VDF_beta *)
    simpl in *. unfold vinst0 in *. rewrite <- !vquot_id_tr_vinst.
    eapply VDF_beta; eassumption.
  - (* VDF_eta *)
    simpl in *. rewrite <- vquot_id_tr_vlift.
    eapply VDF_eta; eassumption.
  - (* VDF_proofIrrel *)
    simpl in *. eapply VDF_proofIrrel; eassumption.
  - (* VDF_extra *)
    rewrite !vquot_id_tr_vinstL.
    destruct (aq_defeq_cases H) as [-> | Hin].
    + apply (VIsDefEq_weak0 (map vquot_id_tr G) aq_cl).
      exact (VIsDefEq_instL H0 q_id_quotDefEq).
    + destruct (Hnc1_d _ Hin) as [H1l [H1r H1t]].
      destruct (Hnc2_d _ Hin) as [H2l [H2r H2t]].
      destruct (Hnc3_d _ Hin) as [H3l [H3r H3t]].
      destruct (Hnc4_d _ Hin) as [H4l [H4r H4t]].
      rewrite (vquot_id_tr_no_quot H1l H2l H3l H4l),
              (vquot_id_tr_no_quot H1r H2r H3r H4r),
              (vquot_id_tr_no_quot H1t H2t H3t H4t).
      eapply VDF_extra; eassumption.
Qed.

Lemma vquot_id_tr_ctx_wf U G :
  VCtxWF env' U G -> VCtxWF env U (map vquot_id_tr G).
Proof.
  induction G as [|A G IH]; simpl; [intros _; exact I |].
  intros [HG [u HA]].
  split; [exact (IH HG) | exists u; exact (vquot_id_tr_forward HA)].
Qed.

Theorem DefEqInjectivity_add_quot_sort_inv :
  DefEqInjectivity env ->
  forall U G u1 u2,
    VCtxWF env' U G ->
    VIsDefEqU env' U G (VSort u1) (VSort u2) ->
    vlevel_equiv u1 u2.
Proof.
  intros Hinj U G u1 u2 Hctx [A H].
  eapply (defeq_sort_inv Hinj);
    [exact (vquot_id_tr_ctx_wf Hctx) | exists (vquot_id_tr A); exact (vquot_id_tr_forward H)].
Qed.

Theorem DefEqInjectivity_add_quot_sort_forallE_inv :
  DefEqInjectivity env ->
  forall U G u A B,
    VCtxWF env' U G ->
    VIsDefEqU env' U G (VSort u) (VForallE A B) ->
    False.
Proof.
  intros Hinj U G u A B Hctx [T H].
  eapply (defeq_sort_forallE_inv Hinj);
    [exact (vquot_id_tr_ctx_wf Hctx) | exists (vquot_id_tr T); exact (vquot_id_tr_forward H)].
Qed.

End AddQuotSortsPreservation.

(* ========================================================================= *)
(* Part 6: Inductive Pure Environment Reachability -> DefEqInjectivity       *)
(* ========================================================================= *)

(* Pure declaration sequence built from venv_empty via axioms, definitions,
   opaques, and examples (every declaration admitted without arbitrary extra
   defeqs). Any reachable environment preserves all 4 fields of
   DefEqInjectivity from ONLY DefEqInjectivity venv_empty. *)
Inductive VEnvPureWF : VEnv -> Prop :=
| VEP_empty : VEnvPureWF venv_empty
| VEP_add_const env c ci env' :
    VEnvPureWF env ->
    VConstantWF env ci ->
    venv_add_const env c ci = Some env' ->
    VEnvPureWF env'
| VEP_add_def env dv env1 :
    VEnvPureWF env ->
    VDefValWF env dv ->
    venv_add_const env (vdv_name dv) (vdv_to_constant dv) = Some env1 ->
    VEnvPureWF (venv_add_defeq env1 (vdef_to_defeq dv)).

Theorem VEnvPureWF_wf env :
  VEnvPureWF env -> VEnvWF env.
Proof.
  induction 1.
  - exact VEnvWF_empty.
  - eapply VEnvWF_add_const; eassumption.
  - assert (Hwf1 : VEnvWF env1).
    { eapply VEnvWF_add_const;
        [exact IHVEnvPureWF | exact (VDefValWF_to_VConstantWF IHVEnvPureWF H0) | exact H1]. }
    eapply VEnvWF_add_defeq; [exact Hwf1 |].
    eapply VDefValWF_to_VDefEqWF; [exact Hwf1 | |].
    + rewrite (venv_add_const_constants_eq (vdv_name dv) H1), name_eqb_refl. reflexivity.
    + exact (VDefValWF_mono (venv_add_const_ordered _ _ _ H1) H0).
Qed.

Theorem VEnvPureWF_DefEqInjectivity env :
  DefEqInjectivity venv_empty ->
  VEnvPureWF env ->
  DefEqInjectivity env.
Proof.
  intros Hempty Hpure.
  induction Hpure.
  - exact Hempty.
  - eapply DefEqInjectivity_add_const;
      [exact (VEnvPureWF_wf Hpure) | exact IHHpure | exact H | exact H0].
  - eapply DefEqInjectivity_add_def;
      [exact (VEnvPureWF_wf Hpure) | exact IHHpure | exact H | exact H0].
Qed.

(* ========================================================================= *)
(* Axiom Audit                                                               *)
(* ========================================================================= *)

Print Assumptions not_all_VEnvWF_DefEqInjectivity.
Print Assumptions DefEqInjectivity_add_def.
Print Assumptions DefEqInjectivity_add_const.
Print Assumptions DefEqInjectivity_add_quot_sort_inv.
Print Assumptions DefEqInjectivity_add_quot_sort_forallE_inv.
Print Assumptions VEnvPureWF_DefEqInjectivity.

