(* SPDX-License-Identifier: Apache-2.0
   Copyright 2026 Fawad Haider.

   Whole-checker formal soundness of the finalized pure-Gallina runtime engine
   (`CachedChecker.v` / `ArenaExtract.v` / `build/rocq-check`) against the
   declarative typing judgment `VIsDefEq` (`DeclarativeTyping.v`) and
   environment soundness invariant `VEnvSound` (`VerifyExpr.v`).

   Builds on `VerifyCachedCore.v` (metadata, hash-consing, arena, `CStateSound`
   cache invariants, union-find congruence closure, `CMethodsSound`, and cached
   WHNF soundness) to prove:
   - Section 6.4: Cached type inference (`c_apply_type_sound`,
     `c_projection_field_sound`, `c_infer_projection_sound`, `c_infer_step_sound`)
   - Section 6.5: Cached definitional equality (`c_defeq_step_sound`) and the
     master fuel induction `c_checker_mode_sound`
   - Section 7: Canonical path-trie DAG inference (`c_dag_infer_sound`,
     `c_run_dag_infer_sound`), cached DAG/batch admission (`c_admit_dag_delta_sound`,
     `admit_batch_cached_sound`, `cached_transaction_sound`), and end-to-end
     unified stream soundness (`cached_stream_unified_from_initial_sound`,
     `cached_stream_from_initial_sound`) requiring ONLY `DefEqInjectivity venv_empty`.

   Zero axioms, zero `Admitted`. *)

From Stdlib Require Import List Bool String Arith PeanoNat NArith PArith.BinPos Lia
  FSets.FMapPositive.
From LeanPort Require Import
  Syntax Universes UniverseSoundness WhnfPolicy EagerPolicy NatProbeDispatch
  Checker LookupCore LookupIntegration LookupRefinement Primitives Declarations
  InductiveUtils Inductive NestedTransform NestedAdmission Quotient Safety
  InductiveSafety DagScope DagArena DagMemo IndexedDagAdmission PersistentIndex
  AdmissionDelta CombinedAdmissionRefinement PersistentAdmission FuelConfig
  DefEqCache CachedChecker SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping EnvDeclTheory PatternConfluence InjectivityPreservation
  CheckerSoundness InferSoundness VerifyExpr VerifyTypeChecker VerifyEnvironment
  VerifyCachedCore.
Import ListNotations.
Open Scope nat_scope.
Open Scope list_scope.

Set Implicit Arguments.
Unset Strict Implicit.

(* ========================================================================= *)
(* 6.4 Cached Type Inference Soundness                                       *)
(* ========================================================================= *)

Lemma c_infer_cache_wrap_sound env venv ps lookup nat_r str_r bool_r
    amap cmap st checking g e (compute : c_act cexpr) ty st' :
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_ctx_wf env venv ps amap cmap g ->
  c_wf amap e ->
  (checking = true \/ ExprWT env venv ps (c_ctx_erase g) (c_erase e)) ->
  (forall a0 c0 s0 ty0 s1,
     amap_extends amap a0 ->
     cmap_extends cmap c0 ->
     CStateSound env venv ps lookup nat_r str_r bool_r a0 c0 s0 ->
     compute s0 = (Accept ty0, s1) ->
     exists a1 c1,
       amap_extends a0 a1 /\
       cmap_extends c0 c1 /\
       CStateSound env venv ps lookup nat_r str_r bool_r a1 c1 s1 /\
       c_wf a1 ty0 /\
       (checking = true -> InferChkSound env venv ps (c_ctx_erase g) (c_erase e) (c_erase ty0)) /\
       InferNoChkSound env venv ps (c_ctx_erase g) (c_erase e) (c_erase ty0)) ->
  (if negb (c_should_cache_infer e) then compute st
   else
     let '(_, eid, hc1) := hc_intern e (cs_hc st) in
     let st1 := st_set_hc hc1 st in
     let cid := if c_is_closed_no_fvar e then 1%positive else cc_id g in
     match c_infer_find checking cid eid st1 with
     | Some ty0 => (Accept ty0, st1)
     | None =>
         let '(res, st0) := compute st1 in
         match res with
         | Accept ty0 => (Accept ty0, c_infer_put checking cid eid ty0 st0)
         | other => (other, st0)
         end
     end) = (Accept ty, st') ->
  exists amap' cmap',
    amap_extends amap amap' /\
    cmap_extends cmap cmap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
    c_wf amap' ty /\
    (checking = true -> InferChkSound env venv ps (c_ctx_erase g) (c_erase e) (c_erase ty)) /\
    InferNoChkSound env venv ps (c_ctx_erase g) (c_erase e) (c_erase ty).
Proof.
  intros Hst Hcg Hwe Hmode Hcomp Hact.
  destruct (negb (c_should_cache_infer e)).
  - exact (Hcomp amap cmap st ty st' (@amap_extends_refl _) (@cmap_extends_refl _) Hst Hact).
  - pose proof (hc_intern_sound (css_hc Hst) Hwe) as Hi.
    destruct (hc_intern e (cs_hc st)) as [[e' eid] hc1].
    cbv zeta in Hact.
    destruct Hi as [a1 [e0 [Ha1 [Hhc1 [Hae0 [_ [He_eq [He_e0 _]]]]]]]].
    pose proof (CStateSound_set_hc Hst Ha1 Hhc1) as Hst1.
    set (st1 := st_set_hc hc1 st) in *.
    assert (He_to_e0 : expr_eqb (c_erase e) e0 = true)
      by (eapply expr_eqb_trans; [apply expr_eqb_sym; exact He_eq | exact He_e0]).
    assert (Hfg : free_context (c_ctx_erase g) = [])
      by (unfold c_ctx_erase; simpl; rewrite (proj1 Hcg); reflexivity).
    set (cid := if c_is_closed_no_fvar e then 1%positive else cc_id g) in *.
    destruct (c_infer_find checking cid eid st1) as [cached|] eqn:Hhit.
    + inversion Hact; subst ty st'; clear Hact.
      exists a1, cmap; split_conj; [exact Ha1 | apply cmap_extends_refl | exact Hst1 | | |].
      * destruct checking; simpl in Hhit.
        -- destruct (css_infer_chk Hst1 Hhit) as [_ [_ [_ [_ [Hwc _]]]]]; exact Hwc.
        -- destruct (css_infer_nochk Hst1 Hhit) as [_ [_ [_ [_ [Hwc _]]]]]; exact Hwc.
      * intro Hchk; subst checking; simpl in Hhit.
        destruct (css_infer_chk Hst1 Hhit) as [g0 [e1 [Hcm0 [Hae1 [_ Hic0]]]]].
        rewrite Hae0 in Hae1; inversion Hae1; subst e1.
        unfold cid in Hcm0; destruct (c_is_closed_no_fvar e) eqn:Hcl.
        -- rewrite (css_cmap_empty Hst1) in Hcm0; inversion Hcm0; subst g0.
           pose proof (expr_scoped_of_c_is_closed_no_fvar Hwe Hcl) as Hsc0.
           apply InferChkSound_from_closed; [exact Hsc0 |].
           exact (InferChkSound_alpha (ctx_alpha_eq_refl (g := empty_context) eq_refl) (expr_eqb_sym He_to_e0) (expr_eqb_refl _) Hic0).
        -- destruct Hcg as [_ [_ [[g1 [Hcm1 Haeq1]] _]]].
           rewrite Hcm0 in Hcm1; inversion Hcm1; subst g1.
           exact (InferChkSound_alpha (ctx_alpha_eq_sym Haeq1) (expr_eqb_sym He_to_e0) (expr_eqb_refl _) Hic0).
      * destruct checking; simpl in Hhit.
        -- apply (InferChkSound_to_NoChk (css_env_sound Hst)).
           destruct (css_infer_chk Hst1 Hhit) as [g0 [e1 [Hcm0 [Hae1 [_ Hic0]]]]].
           rewrite Hae0 in Hae1; inversion Hae1; subst e1.
           unfold cid in Hcm0; destruct (c_is_closed_no_fvar e) eqn:Hcl.
           ++ rewrite (css_cmap_empty Hst1) in Hcm0; inversion Hcm0; subst g0.
              pose proof (expr_scoped_of_c_is_closed_no_fvar Hwe Hcl) as Hsc0.
              apply InferChkSound_from_closed; [exact Hsc0 |].
              exact (InferChkSound_alpha (ctx_alpha_eq_refl (g := empty_context) eq_refl) (expr_eqb_sym He_to_e0) (expr_eqb_refl _) Hic0).
           ++ destruct Hcg as [_ [_ [[g1 [Hcm1 Haeq1]] _]]].
              rewrite Hcm0 in Hcm1; inversion Hcm1; subst g1.
              exact (InferChkSound_alpha (ctx_alpha_eq_sym Haeq1) (expr_eqb_sym He_to_e0) (expr_eqb_refl _) Hic0).
        -- destruct (css_infer_nochk Hst1 Hhit) as [g0 [e1 [Hcm0 [Hae1 [_ Hin0]]]]].
           rewrite Hae0 in Hae1; inversion Hae1; subst e1.
           unfold cid in Hcm0; destruct (c_is_closed_no_fvar e) eqn:Hcl.
           ++ rewrite (css_cmap_empty Hst1) in Hcm0; inversion Hcm0; subst g0.
              pose proof (expr_scoped_of_c_is_closed_no_fvar Hwe Hcl) as Hsc0.
              apply InferNoChkSound_from_closed; [exact Hsc0 |].
              exact (InferNoChkSound_alpha (ctx_alpha_eq_refl (g := empty_context) eq_refl) (expr_eqb_sym He_to_e0) (expr_eqb_refl _) Hin0).
           ++ destruct Hcg as [_ [_ [[g1 [Hcm1 Haeq1]] _]]].
              rewrite Hcm0 in Hcm1; inversion Hcm1; subst g1.
              exact (InferNoChkSound_alpha (ctx_alpha_eq_sym Haeq1) (expr_eqb_sym He_to_e0) (expr_eqb_refl _) Hin0).
    + destruct (compute st1) as [[ty1| |] st2] eqn:Hc; try discriminate.
      inversion Hact; subst ty1 st'; clear Hact.
      destruct (Hcomp a1 cmap st1 ty st2 Ha1 (@cmap_extends_refl _) Hst1 Hc)
        as [a2 [c2 [Ha2 [Hc2 [Hst2 [Hwty [Hic2 Hin2]]]]]]].
      exists a2, c2; split_conj;
        [ eapply amap_extends_trans; eassumption
        | exact Hc2 | | exact Hwty | exact Hic2 | exact Hin2 ].
      unfold cid; destruct (c_is_closed_no_fvar e) eqn:Hcl.
      * eapply c_infer_put_sound; [exact Hst2 | exact (css_cmap_empty Hst2) | apply Ha2; exact Hae0 | exact Hwty |].
        pose proof (expr_scoped_of_c_is_closed_no_fvar Hwe Hcl) as Hsc0.
        assert (Hsc_e0 : expr_scoped 0 e0) by (eapply expr_scoped_expr_eqb; [exact He_to_e0 | exact Hsc0]).
        destruct checking.
        -- apply InferChkSound_to_closed with (g := c_ctx_erase g);
             [exact Hfg | exact Hsc_e0 | exact (InferChkSound_alpha (ctx_alpha_eq_refl Hfg) He_to_e0 (expr_eqb_refl _) (Hic2 eq_refl))].
        -- apply InferNoChkSound_to_closed with (g := c_ctx_erase g);
             [exact Hfg | exact Hsc_e0 | exact (InferNoChkSound_alpha (ctx_alpha_eq_refl Hfg) He_to_e0 (expr_eqb_refl _) Hin2)].
      * destruct Hcg as [_ [_ [[g1 [Hcm1 Haeq1]] _]]].
        eapply c_infer_put_sound; [exact Hst2 | apply Hc2; exact Hcm1 | apply Ha2; exact Hae0 | exact Hwty |].
        destruct checking.
        -- exact (InferChkSound_alpha Haeq1 He_to_e0 (expr_eqb_refl _) (Hic2 eq_refl)).
        -- exact (InferNoChkSound_alpha Haeq1 He_to_e0 (expr_eqb_refl _) Hin2).
Qed.

Lemma c_apply_type_sound env venv ps lookup nat_r str_r bool_r chk rec g :
  CMethodsSound env venv ps lookup nat_r str_r bool_r chk rec ->
  forall args amap cmap st ty res st',
    CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
    c_ctx_wf env venv ps amap cmap g ->
    c_wf amap ty ->
    Forall (c_wf amap) args ->
    c_apply_type rec g ty args st = (Accept res, st') ->
    exists amap' cmap',
      amap_extends amap amap' /\
      cmap_extends cmap cmap' /\
      CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
      c_wf amap' res /\
      (forall k g2 L2 h ty' args',
         ctx_top_closed k (c_ctx_erase g) ->
         expr_scoped k (c_erase ty) ->
         Forall (expr_scoped k) (map c_erase args) ->
         VTrTopCtx env venv ps k (c_ctx_erase g) g2 L2 ->
         VTrExpr env venv ps L2 (c_erase ty) ty' ->
         Forall2 (VTrExpr env venv ps L2) (map c_erase args) args' ->
         VHasType venv (List.length ps) (vl_ctx L2) h ty' ->
         VExprWF venv (List.length ps) (vl_ctx L2) (vapps h args') ->
         expr_scoped k (c_erase res) /\
         exists res',
           VTrExpr env venv ps L2 (c_erase res) res' /\
           VHasType venv (List.length ps) (vl_ctx L2) (vapps h args') res').
Proof.
  intro Hrec.
  induction args as [|arg rest IH]; intros amap cmap st ty res st' Hst Hcg Hwty Hwargs Hcat;
    unfold c_apply_type in Hcat; cbn [c_bind c_pure c_ret] in Hcat.
  - inversion Hcat; subst res st'; clear Hcat.
    exists amap, cmap; split_conj; [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | exact Hwty |].
    intros k g2 L2 h ty' args' _ Hsc_ty _ _ Hty_tr Hargs_tr Hh _.
    inversion Hargs_tr; subst; split; [exact Hsc_ty | exists ty'; split; assumption].
  - unfold c_bind, c_pure, c_ret in Hcat.
    inversion Hwargs as [|? ? Hwarg Hwrest]; subst.
    destruct (cm_whnf rec g ty st) as [[tyw| |] st1] eqn:Hw; try discriminate.
    destruct (cms_whnf Hrec Hst Hcg Hwty Hw) as [a1 [c1 [Ha1 [Hc1 [Hst1 [Hwtyw Hws]]]]]].
    destruct tyw as [| | | | | | |? ? ? dom body| | | |]; try discriminate.
    destruct Hwtyw as [[_ [_ Hlb]] [[_ [_ Hfb]] [[_ [_ Hpb]] [_ [_ Hdb]]]]].
    assert (Hwb : c_wf a1 body) by (repeat split; assumption).
    pose proof (c_id_op_sound Hst1
      (f := cm_instantiate_id body arg)
      (P := fun a' r => c_wf a' r /\ expr_eqb (c_erase r) (instantiate (c_erase body) (c_erase arg)) = true)
      (fun nid Hfr => cm_instantiate_id_sound Hfr (c_wf_mono Ha1 Hwarg) Hwb)) as Hi.
    destruct (c_id_op (cm_instantiate_id body arg) st1) as [r2 st2].
    destruct Hi as [ty' [a2 [Hr2 [Ha2 [Hst2 [Hwty' Heqty']]]]]]; subst r2.
    assert (Ha12 : amap_extends amap a2) by (eapply amap_extends_trans; eassumption).
    assert (Hwrest2 : Forall (c_wf a2) rest)
      by (eapply Forall_impl; [|exact Hwrest]; intros x Hx; exact (c_wf_mono Ha12 Hx)).
    destruct (IH a2 c1 st2 ty' res st' Hst2 (c_ctx_wf_mono Ha12 Hc1 Hcg) Hwty' Hwrest2 Hcat)
      as [a3 [c3 [Ha3 [Hc3 [Hst3 [Hwres Hsem]]]]]].
    exists a3, c3; split_conj;
      [ eapply amap_extends_trans; [exact Ha12 | exact Ha3]
      | eapply cmap_extends_trans; eassumption
      | exact Hst3 | exact Hwres |].
    intros k g2 L2 h ty_v args' Htc Hsc_ty Hsc_args Htop Hty_tr Hargs_tr Hh Hwf_app.
    inversion Hsc_args as [|? ? Hsc_arg Hsc_rest]; subst.
    inversion Hargs_tr as [|? arg_v ? rest_v Harg_tr Hrest_tr]; subst.
    destruct (Hws k g2 L2 ty_v Htc Hsc_ty Htop Hty_tr) as [Hsc_pi Hpi_tr].
    destruct Hsc_pi as [Hr_pi Hf_pi]; simpl in Hr_pi, Hf_pi.
    apply orb_false_iff in Hf_pi as [_ Hf_body].
    assert (Hsc_body : expr_scoped (S k) (c_erase body)) by (split; [lia | exact Hf_body]).
    assert (Hsc_ty' : expr_scoped k (c_erase ty'))
      by (eapply expr_scoped_expr_eqb; [apply expr_eqb_sym; exact Heqty' | apply expr_scoped_instantiate; assumption]).
    destruct Htop as [Hfg' [Hkle' [Hfg2' [Hbase' Hctx2]]]].
    assert (Htop' : VTrTopCtx env venv ps k (c_ctx_erase g) g2 L2) by (unfold VTrTopCtx; split_conj; assumption).
    pose proof (css_env_sound Hst) as Hves.
    pose proof (ves_wf Hves) as Hwf.
    pose proof (ves_inj Hves) as Hinj.
    pose proof (VTrCtx_to_VLCtxWF Hctx2) as HwfL2.
    pose proof (VLCtxWF_to_VCtxWF HwfL2) as HG2.
    destruct (VTrExpr_inv_pi Hpi_tr) as [dom' [body' [_ [_ [_ [Hbody_tr Hpi_eq]]]]]].
    assert (Hh_pi : VHasType venv (List.length ps) (vl_ctx L2) h (VForallE dom' body'))
      by (eapply VHasType_conv_U; [exact Hwf | exact Hinj | exact HG2 | exact Hh | apply VIsDefEqU_symm; exact Hpi_eq]).
    assert (Hha_wf : VExprWF venv (List.length ps) (vl_ctx L2) (VApp h arg_v)).
    { change (VApp h arg_v) with (vapps (VApp h arg_v) []).
      eapply vapps_wf_prefix with (ys := rest_v); [exact Hwf | exact HG2 | exact Hwf_app]. }
    destruct Hha_wf as [Tha HTha].
    destruct (VHasType_app_inv Hwf HG2 HTha) as [A1 [B1 [Hh1 Ha1_t]]].
    destruct (VIsDefEqU_forallE_inv Hwf Hinj HG2 (VIsDefEq_uniqU Hwf Hinj HG2 Hh1 Hh_pi)) as [[uA HA_eq] _].
    assert (Ha_dom : VHasType venv (List.length ps) (vl_ctx L2) arg_v dom')
      by (eapply VDF_defeqDF; [exact HA_eq | exact Ha1_t]).
    assert (Hha_ty : VHasType venv (List.length ps) (vl_ctx L2) (VApp h arg_v) (vinst0 body' arg_v))
      by (eapply VHasType_app; [exact Hh_pi | exact Ha_dom]).
    assert (Hinst_tr : VTrExpr env venv ps L2 (c_erase ty') (vinst0 body' arg_v)).
    { eapply VTrExpr_expr_eqb_transfer; [apply expr_eqb_sym; exact Heqty' |].
      eapply VTrExpr_instantiate_lam; [exact Hves | exact HwfL2 | exact Ha_dom | exact Harg_tr | exact Hbody_tr]. }
    exact (Hsem k g2 L2 (VApp h arg_v) (vinst0 body' arg_v) rest_v
                Htc Hsc_ty' Hsc_rest Htop' Hinst_tr Hrest_tr Hha_ty Hwf_app).
Qed.

Definition ProjFieldSetup env venv ps owner info ctor (c : constructor_data) d (ci_c : VConstant) maybe_prop g val
    k g2 L2 sv us' params' indices' u_sort ty_p : Prop :=
  ctx_top_closed k (c_ctx_erase g) /\
  expr_scoped k (c_erase val) /\
  VTrTopCtx env venv ps k (c_ctx_erase g) g2 L2 /\
  List.length params' = ind_num_params info /\
  List.length indices' = ind_num_indices info /\
  Forall (vlevel_wf (List.length ps)) us' /\
  List.length us' = List.length (decl_params d) /\
  VTrExpr env venv ps L2 (c_erase val) sv /\
  VHasType venv (List.length ps) (vl_ctx L2) sv (vapps (VConst owner us') (params' ++ indices')) /\
  VHasType venv (List.length ps) (vl_ctx L2) (vapps (VConst owner us') (params' ++ indices')) (VSort u_sort) /\
  (maybe_prop = false -> ~ vlevel_equiv u_sort VLZero) /\
  VHasType venv (List.length ps) (vl_ctx L2) (vapps (VConst ctor us') params') ty_p.

Lemma c_projection_field_sound env venv ps lookup nat_r str_r bool_r chk rec fuel g
    owner info ctor c d ci_c maybe_prop val :
  CMethodsSound env venv ps lookup nat_r str_r bool_r chk rec ->
  Checker.core_inductive env owner = Some info ->
  ind_ctors info = [ctor] ->
  find_decl ctor env = Some d ->
  decl_kind_of d = DConstructor c ->
  venv_constants venv ctor = Some ci_c ->
  (forall L, VTrCtx env venv ps (c_ctx_erase g) L ->
     exists sv us' params' indices' u_sort ty_p,
       ProjFieldSetup env venv ps owner info ctor c d ci_c maybe_prop g val
         (List.length (bound_context (c_ctx_erase g))) (c_ctx_erase g) L
         sv us' params' indices' u_sort ty_p) ->
  forall skip index amap cmap st ty res st',
    CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
    c_ctx_wf env venv ps amap cmap g ->
    c_wf amap val ->
    c_wf amap ty ->
    skip + index < ctor_num_fields c ->
    (forall k g2 L2 sv us' params' indices' u_sort ty_p,
       ProjFieldSetup env venv ps owner info ctor c d ci_c maybe_prop g val
         k g2 L2 sv us' params' indices' u_sort ty_p ->
       expr_scoped k (c_erase ty) /\
       exists ty',
         VTrExpr env venv ps L2 (c_erase ty) ty' /\
         (forall m fty,
            VProjTelescope env venv (List.length ps) (vl_ctx L2) owner us' params' sv maybe_prop m index ty' fty ->
            VProjTelescope env venv (List.length ps) (vl_ctx L2) owner us' params' sv maybe_prop (m + index) 0 ty_p fty)) ->
    c_projection_field rec fuel g owner val maybe_prop skip index ty st = (Accept res, st') ->
    exists amap' cmap',
      amap_extends amap amap' /\
      cmap_extends cmap cmap' /\
      CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
      c_wf amap' res /\
      (forall k g2 L2 sv us' params' indices' u_sort ty_p,
         ProjFieldSetup env venv ps owner info ctor c d ci_c maybe_prop g val
           k g2 L2 sv us' params' indices' u_sort ty_p ->
         expr_scoped k (c_erase res) /\
         exists fty,
           VTrExpr env venv ps L2 (c_erase res) fty /\
           VHasType venv (List.length ps) (vl_ctx L2) (vproj_expr owner (skip + index) us' params' sv) fty).
Proof.
  intros Hrec Hi Hctors Hd Hk Hcic Hhas_setup.
  induction skip as [|skip IH]; intros index amap cmap st ty res st' Hst Hcg Hwval Hwty Hlt Hinv Hpf;
    cbn [c_projection_field] in Hpf; unfold c_bind, c_pure, c_ret in Hpf; cbv zeta in Hpf.
  - (* skip = 0 *)
    destruct (cm_whnf rec g ty st) as [[red| |] st1] eqn:Hw; try discriminate.
    destruct (cms_whnf Hrec Hst Hcg Hwty Hw) as [a1 [c1 [Ha1 [Hc1 [Hst1 [Hwred Hws]]]]]].
    destruct red as [| | | | | | |? ? ? dom body| | | |]; try discriminate.
    destruct Hwred as [[_ [Hld _]] [[_ [Hfd _]] [[_ [Hpd _]] [_ [Hdd _]]]]].
    assert (Hwdom : c_wf a1 dom) by (repeat split; assumption).
    assert (Hfg : free_context (c_ctx_erase g) = [])
      by (unfold c_ctx_erase; simpl; rewrite (proj1 Hcg); reflexivity).
    assert (Hwt_ty : ExprWT env venv ps (c_ctx_erase g) (c_erase ty)).
    { intros L Hctx. destruct (Hhas_setup L Hctx) as [sv [us' [ps' [is' [us0 [typ Hset]]]]]].
      destruct (Hinv _ _ _ _ _ _ _ _ _ Hset) as [_ [ty' [Hty' _]]]. exists ty'; exact Hty'. }
    pose proof (ExprWT_whnf Hfg Hws Hwt_ty) as Hwt_pi.
    destruct (ExprWT_pi_inv (css_env_sound Hst) Hfg Hwt_pi) as [Hwt_dom _].
    assert (Hvp : exists a2 c2,
      amap_extends a1 a2 /\ cmap_extends c1 c2 /\
      CStateSound env venv ps lookup nat_r str_r bool_r a2 c2 st' /\
      res = dom /\
      (maybe_prop = true ->
         forall k g2 L2 dom',
           ctx_top_closed k (c_ctx_erase g) ->
           expr_scoped k (c_erase dom) ->
           VTrTopCtx env venv ps k (c_ctx_erase g) g2 L2 ->
           VTrExpr env venv ps L2 (c_erase dom) dom' ->
           VHasType venv (List.length ps) (vl_ctx L2) dom' (VSort VLZero))).
    { destruct maybe_prop.
      - destruct (cm_sort_of rec g dom st1) as [[du| |] st2] eqn:Hdu; try discriminate.
        destruct (cm_sort_of_sound Hrec Hst1 (c_ctx_wf_mono Ha1 Hc1 Hcg) Hwdom (or_intror Hwt_dom) Hdu)
          as [a2 [c2 [Ha2 [Hc2 [Hst2 [_ Hso]]]]]].
        destruct (c_is_prop_level fuel du) as [ok| |] eqn:Hok; try discriminate.
        destruct ok; [|discriminate].
        inversion Hpf; subst res st2; clear Hpf.
        exists a2, c2; split_conj; [exact Ha2 | exact Hc2 | exact Hst2 | reflexivity |].
        intros _ k g2 L2 dom' Htc Hsc_d Htop Hdom_tr.
        destruct (Hso k g2 L2 dom' Htc Hsc_d Htop Hdom_tr) as [du' [Hdu' [Hdu_wf Hdom_du]]].
        eapply VDF_defeqDF;
          [ eapply VDF_sortDF; [exact Hdu_wf | exact I | exact (c_is_prop_level_sound Hdu' Hok)]
          | exact Hdom_du ].
      - inversion Hpf; subst res st1; clear Hpf.
        exists a1, c1; split_conj;
          [apply amap_extends_refl | apply cmap_extends_refl | exact Hst1 | reflexivity | intro H; discriminate]. }
    destruct Hvp as [a2 [c2 [Ha2 [Hc2 [Hst2 [Hres Hprop_s]]]]]].
    subst res.
    exists a2, c2; split_conj;
      [ eapply amap_extends_trans; eassumption
      | eapply cmap_extends_trans; eassumption
      | exact Hst2 | exact (c_wf_mono Ha2 Hwdom) |].
    intros k g2 L2 sv us' params' indices' u_sort ty_p Hset.
    destruct (Hinv k g2 L2 sv us' params' indices' u_sort ty_p Hset) as [Hsc_ty [ty' [Hty_tr Hcont]]].
    destruct Hset as [Htc [Hsc_v [Htop [Hlp [Hli [Hwus [Hlu [Hval_tr [Hsv_ty [Hown_s [Hmp Hctor_typ]]]]]]]]]]].
    destruct (Hws k g2 L2 ty' Htc Hsc_ty Htop Hty_tr) as [Hsc_pi Hred_tr].
    destruct Hsc_pi as [Hr_pi Hf_pi]; simpl in Hr_pi, Hf_pi.
    apply orb_false_iff in Hf_pi as [Hf_d _].
    assert (Hsc_d : expr_scoped k (c_erase dom)) by (split; [lia | exact Hf_d]).
    split; [exact Hsc_d |].
    destruct (VTrExpr_inv_pi Hred_tr) as [dom' [body' [_ [_ [Hdom_tr [_ Hpi_eq]]]]]].
    assert (Hprop_ok : maybe_prop = true -> VHasType venv (List.length ps) (vl_ctx L2) dom' (VSort VLZero))
      by (intro Hm; exact (Hprop_s Hm k g2 L2 dom' Htc Hsc_d Htop Hdom_tr)).
    pose proof (@VPT_zero env venv (List.length ps) (vl_ctx L2) owner us' params' sv maybe_prop
                  index ty' dom' body' (VIsDefEqU_symm Hpi_eq) Hprop_ok) as Hpt0.
    specialize (Hcont 0 dom' Hpt0). simpl in Hcont.
    destruct Htop as [_ [_ [_ [_ Hctx2]]]].
    exists dom'; split; [exact Hdom_tr |].
    eapply ves_proj_telescope;
      [ exact (css_env_sound Hst) | exact (VTrCtx_to_VCtxWF Hctx2)
      | exact Hi | exact Hctors | exact Hd | exact Hk | exact Hcic | exact Hlt
      | exact Hlp | exact Hli | exact Hwus | exact Hlu | exact Hsv_ty | exact Hown_s
      | exact Hmp | exact Hctor_typ | exact Hcont ].
  - (* skip = S skip *)
    destruct (cm_whnf rec g ty st) as [[red| |] st1] eqn:Hw; try discriminate.
    destruct (cms_whnf Hrec Hst Hcg Hwty Hw) as [a1 [c1 [Ha1 [Hc1 [Hst1 [Hwred Hws]]]]]].
    destruct red as [| | | | | | |? ? ? dom body| | | |]; try discriminate.
    destruct Hwred as [[_ [Hld Hlb]] [[_ [Hfd Hfb]] [[_ [Hpd Hpb]] [_ [Hdd Hdb]]]]].
    assert (Hwdom : c_wf a1 dom) by (repeat split; assumption).
    assert (Hwb : c_wf a1 body) by (repeat split; assumption).
    assert (Hfg : free_context (c_ctx_erase g) = [])
      by (unfold c_ctx_erase; simpl; rewrite (proj1 Hcg); reflexivity).
    assert (Hwt_ty : ExprWT env venv ps (c_ctx_erase g) (c_erase ty)).
    { intros L Hctx. destruct (Hhas_setup L Hctx) as [sv [us' [ps' [is' [us0 [typ Hset]]]]]].
      destruct (Hinv _ _ _ _ _ _ _ _ _ Hset) as [_ [ty' [Hty' _]]]. exists ty'; exact Hty'. }
    pose proof (ExprWT_whnf Hfg Hws Hwt_ty) as Hwt_pi.
    destruct (ExprWT_pi_inv (css_env_sound Hst) Hfg Hwt_pi) as [Hwt_dom _].
    assert (Hocc_eq : c_occurs 0 body = Checker.core_occurs 0 (c_erase body))
      by (eapply c_occurs_eq; exact Hwb).
    assert (Hvp : exists a2 c2 st2,
      amap_extends a1 a2 /\ cmap_extends c1 c2 /\
      CStateSound env venv ps lookup nat_r str_r bool_r a2 c2 st2 /\
      (maybe_prop && c_occurs 0 body = true ->
         forall k g2 L2 dom',
           ctx_top_closed k (c_ctx_erase g) ->
           expr_scoped k (c_erase dom) ->
           VTrTopCtx env venv ps k (c_ctx_erase g) g2 L2 ->
           VTrExpr env venv ps L2 (c_erase dom) dom' ->
           VHasType venv (List.length ps) (vl_ctx L2) dom' (VSort VLZero)) /\
      (p <-- c_id_op (fun nid => (c_tag_dag nid (mk_cproj owner index val), Pos.succ nid)) ;;
       ty' <-- c_id_op (cm_instantiate_id body p) ;;
       c_projection_field rec fuel g owner val maybe_prop skip (S index) ty') st2 = (Accept res, st')).
    { destruct (maybe_prop && c_occurs 0 body) eqn:Echk.
      - destruct (cm_sort_of rec g dom st1) as [[du| |] st2] eqn:Hdu; try discriminate.
        destruct (cm_sort_of_sound Hrec Hst1 (c_ctx_wf_mono Ha1 Hc1 Hcg) Hwdom (or_intror Hwt_dom) Hdu)
          as [a2 [c2 [Ha2 [Hc2 [Hst2 [_ Hso]]]]]].
        destruct (c_is_prop_level fuel du) as [ok| |] eqn:Hok; try discriminate.
        destruct ok; [|discriminate].
        exists a2, c2, st2; split_conj; [exact Ha2 | exact Hc2 | exact Hst2 | | exact Hpf].
        intros _ k g2 L2 dom' Htc Hsc_d Htop Hdom_tr.
        destruct (Hso k g2 L2 dom' Htc Hsc_d Htop Hdom_tr) as [du' [Hdu' [Hdu_wf Hdom_du]]].
        eapply VDF_defeqDF;
          [ eapply VDF_sortDF; [exact Hdu_wf | exact I | exact (c_is_prop_level_sound Hdu' Hok)]
          | exact Hdom_du ].
      - exists a1, c1, st1; split_conj;
          [apply amap_extends_refl | apply cmap_extends_refl | exact Hst1 | intro H; discriminate | exact Hpf]. }
    destruct Hvp as [a2 [c2 [st2 [Ha2 [Hc2 [Hst2 [Hprop_s Hnext]]]]]]].
    unfold c_bind in Hnext.
    pose proof (c_id_op_tag_sound Hst2 (c_wf_mk_cproj owner index (c_wf_mono (amap_extends_trans Ha1 Ha2) Hwval))) as Hp.
    destruct (c_id_op (fun nid => (c_tag_dag nid (mk_cproj owner index val), Pos.succ nid)) st2) as [rp st3].
    destruct Hp as [p [a3 [Hrp [Ha3 [Hst3 [Hwp Hep]]]]]]; subst rp.
    pose proof (c_id_op_sound Hst3
      (f := cm_instantiate_id body p)
      (P := fun a' r => c_wf a' r /\ expr_eqb (c_erase r) (instantiate (c_erase body) (c_erase p)) = true)
      (fun nid Hfr => cm_instantiate_id_sound Hfr Hwp (c_wf_mono (amap_extends_trans Ha2 Ha3) Hwb))) as Hi_ty.
    destruct (c_id_op (cm_instantiate_id body p) st3) as [rt st4].
    destruct Hi_ty as [ty' [a4 [Hrt [Ha4 [Hst4 [Hwty' Heqty']]]]]]; subst rt.
    assert (Ha14 : amap_extends amap a4)
      by (eapply amap_extends_trans; [exact Ha1 | eapply amap_extends_trans; [exact Ha2 | eapply amap_extends_trans; eassumption]]).
    assert (Hc12 : cmap_extends cmap c2) by (eapply cmap_extends_trans; eassumption).
    assert (Hinv' : forall k g2 L2 sv us' params' indices' u_sort ty_p,
      ProjFieldSetup env venv ps owner info ctor c d ci_c maybe_prop g val
        k g2 L2 sv us' params' indices' u_sort ty_p ->
      expr_scoped k (c_erase ty') /\
      exists ty_v',
        VTrExpr env venv ps L2 (c_erase ty') ty_v' /\
        (forall m fty,
           VProjTelescope env venv (List.length ps) (vl_ctx L2) owner us' params' sv maybe_prop m (S index) ty_v' fty ->
           VProjTelescope env venv (List.length ps) (vl_ctx L2) owner us' params' sv maybe_prop (m + S index) 0 ty_p fty)).
    { intros k g2 L2 sv us' params' indices' u_sort ty_p Hset.
      destruct (Hinv k g2 L2 sv us' params' indices' u_sort ty_p Hset) as [Hsc_ty [ty_v [Hty_tr Hcont]]].
      destruct Hset as [Htc [Hsc_v [Htop [Hlp [Hli [Hwus [Hlu [Hval_tr [Hsv_ty [Hown_s [Hmp Hctor_typ]]]]]]]]]]].
      destruct (Hws k g2 L2 ty_v Htc Hsc_ty Htop Hty_tr) as [Hsc_pi Hred_tr].
      destruct Hsc_pi as [Hr_pi Hf_pi]; simpl in Hr_pi, Hf_pi.
      apply orb_false_iff in Hf_pi as [Hf_d Hf_b].
      assert (Hsc_d : expr_scoped k (c_erase dom)) by (split; [lia | exact Hf_d]).
      assert (Hsc_b : expr_scoped (S k) (c_erase body)) by (split; [lia | exact Hf_b]).
      assert (Hsc_p : expr_scoped k (c_erase p)) by (rewrite Hep; exact Hsc_v).
      split; [eapply expr_scoped_expr_eqb; [apply expr_eqb_sym; exact Heqty' | apply expr_scoped_instantiate; assumption] |].
      destruct (VTrExpr_inv_pi Hred_tr) as [dom' [body' [Hdom_is [Hbody_is [Hdom_tr [Hbody_tr Hpi_eq]]]]]].
      destruct Htop as [Hfg' [Hkle' [Hfg2' [Hbase' Hctx2]]]].
      assert (Htop' : VTrTopCtx env venv ps k (c_ctx_erase g) g2 L2) by (unfold VTrTopCtx; split_conj; assumption).
      pose proof (css_env_sound Hst) as Hves.
      pose proof (ves_wf Hves) as Hwf.
      pose proof (ves_inj Hves) as Hinj.
      pose proof (VTrCtx_to_VLCtxWF Hctx2) as HwfL2.
      pose proof (VLCtxWF_to_VCtxWF HwfL2) as HG2.
      destruct (c_occurs 0 body) eqn:Hocc.
      - (* Dependent field *)
        assert (Hprop_ok : maybe_prop = true -> VHasType venv (List.length ps) (vl_ctx L2) dom' (VSort VLZero)).
        { intro Hm. eapply Hprop_s; [rewrite Hm; reflexivity | exact Htc | exact Hsc_d | exact Htop' | exact Hdom_tr]. }
        pose proof (@VPT_zero env venv (List.length ps) (vl_ctx L2) owner us' params' sv maybe_prop
                      index ty_v dom' body' (VIsDefEqU_symm Hpi_eq) Hprop_ok) as Hpt0.
        pose proof (Hcont 0 dom' Hpt0) as Hpt_idx; simpl in Hpt_idx.
        assert (Hidx_lt : index < ctor_num_fields c) by lia.
        pose proof (ves_proj_telescope Hves HG2 Hi Hctors Hd Hk Hcic Hidx_lt Hlp Hli Hwus Hlu
                      Hsv_ty Hown_s Hmp Hctor_typ Hpt_idx) as Hproj_idx_ty.
        assert (Hproj_idx_tr : VTrExpr env venv ps L2 (EProj owner index (c_erase val))
                                 (vproj_expr owner index us' params' sv)).
        { destruct Hval_tr as [v0 [Hv0 [Tv Hveq]]].
          assert (Hsv0 : VHasType venv (List.length ps) (vl_ctx L2) v0
                           (vapps (VConst owner us') (params' ++ indices')))
            by (eapply VIsDefEqU_hasType_r; [exact Hwf | exact Hinj | exact HG2 | exact Hsv_ty |
                  apply VIsDefEqU_symm; exists Tv; exact Hveq]).
          assert (Hpv_eq : VIsDefEqU venv (List.length ps) (vl_ctx L2)
              (vproj_expr owner index us' params' v0) (vproj_expr owner index us' params' sv)).
          { unfold vproj_expr in *.
            destruct (VHasType_app_inv Hwf HG2 Hproj_idx_ty) as [Ap [Bp [Hpf_a Hpe_a]]].
            destruct (VIsDefEq_uniq_same Hwf Hinj HG2 Hpe_a (VIsDefEq_refl_r Hveq)) as [up Hcp].
            exists (vinst0 Bp v0).
            eapply VDF_appDF; [exact Hpf_a | eapply VDF_defeqDF; [exact (VDF_symm Hcp) | exact Hveq]]. }
          destruct Hpv_eq as [Tpv Hpv_eq'].
          exists (vproj_expr owner index us' params' v0); split.
          - eapply VTrExprS_proj; [exact Hv0 |].
            eapply VTrProj_intro; try eassumption; [reflexivity | exact (VIsDefEq_refl_l Hpv_eq')].
          - exists Tpv; exact Hpv_eq'. }
        exists (vinst0 body' (vproj_expr owner index us' params' sv)); split.
        + eapply VTrExpr_expr_eqb_transfer; [apply expr_eqb_sym; rewrite Hep in Heqty'; exact Heqty' |].
          eapply VTrExpr_instantiate_lam; [exact Hves | exact HwfL2 | exact Hproj_idx_ty | exact Hproj_idx_tr | exact Hbody_tr].
        + intros m fty Hrest.
          replace (m + S index) with (S m + index) by lia.
          apply Hcont.
          eapply VPT_succ; [apply VIsDefEqU_symm; exact Hpi_eq | intros Hm _; exact (Hprop_ok Hm) | exact Hrest].
      - (* Non-dependent field *)
        assert (Hocc_core : Checker.core_occurs 0 (c_erase body) = false) by (symmetry; exact Hocc_eq).
        assert (HwfL' : VLCtxWF venv (List.length ps) (vl_push_lam L2 dom'))
          by (apply VLCtxWF_push_lam; assumption).
        destruct (VTrExpr_no_occurs_instantiate (EProj owner index (c_erase val)) Hves HwfL' Hocc_core Hbody_tr)
          as [b0 [Hlift_b0 Hb0_tr]].
        assert (Hpi_eq2 : VIsDefEqU venv (List.length ps) (vl_ctx L2) ty_v (VForallE dom' (vlift b0))).
        { destruct Hdom_is as [u Hu]. destruct Hbody_is as [v Hv]. destruct Hlift_b0 as [Tb Hlb0].
          assert (HG' : VCtxWF venv (List.length ps) (dom' :: vl_ctx L2))
            by (split; [exact HG2 | exists u; exact Hu]).
          destruct (VIsDefEq_uniq_same Hwf Hinj HG' Hv (VIsDefEq_refl_r Hlb0)) as [vb Hcb].
          assert (Hlb' : VIsDefEq venv (List.length ps) (dom' :: vl_ctx L2) (vlift b0) body' (VSort v))
            by (eapply VDF_defeqDF; [exact (VDF_symm Hcb) | exact Hlb0]).
          eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 | apply VIsDefEqU_symm; exact Hpi_eq |].
          exists (VSort (VLIMax u v)). eapply VDF_forallEDF; [exact Hu | exact (VDF_symm Hlb')]. }
        exists b0; split.
        + eapply VTrExpr_expr_eqb_transfer; [apply expr_eqb_sym; rewrite Hep in Heqty'; exact Heqty' | exact Hb0_tr].
        + intros m fty Hrest.
          replace (m + S index) with (S m + index) by lia.
          apply Hcont.
          eapply VPT_succ with (dom := dom') (body := vlift b0);
            [exact Hpi_eq2 | intros _ Hne; exfalso; exact (Hne b0 eq_refl) | rewrite vinst0_vlift; exact Hrest]. }
    destruct (IH (S index) a4 c2 st4 ty' res st' Hst4 (c_ctx_wf_mono Ha14 Hc12 Hcg)
                (c_wf_mono Ha14 Hwval) Hwty' ltac:(lia) Hinv' Hnext)
      as [a5 [c5 [Ha5 [Hc5 [Hst5 [Hwres Hsem]]]]]].
    exists a5, c5; split_conj;
      [ eapply amap_extends_trans; [exact Ha14 | exact Ha5]
      | eapply cmap_extends_trans; [exact Hc12 | exact Hc5]
      | exact Hst5 | exact Hwres |].
    intros k g2 L2 sv us' params' indices' u_sort ty_p Hset.
    replace (S skip + index) with (skip + S index) by lia.
    exact (Hsem k g2 L2 sv us' params' indices' u_sort ty_p Hset).
Qed.

Lemma c_infer_projection_sound env venv ps lookup nat_r str_r bool_r chk rec fuel
    amap cmap st g owner idx val res st' :
  CMethodsSound env venv ps lookup nat_r str_r bool_r chk rec ->
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_ctx_wf env venv ps amap cmap g ->
  c_wf amap val ->
  (chk = true \/ ExprWT env venv ps (c_ctx_erase g) (c_erase val)) ->
  c_infer_projection lookup env nat_r str_r rec fuel g owner idx val st = (Accept res, st') ->
  exists amap' cmap',
    amap_extends amap amap' /\
    cmap_extends cmap cmap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
    c_wf amap' res /\
    (chk = true -> InferChkSound env venv ps (c_ctx_erase g) (EProj owner idx (c_erase val)) (c_erase res)) /\
    InferNoChkSound env venv ps (c_ctx_erase g) (EProj owner idx (c_erase val)) (c_erase res).
Proof.
  intros Hrec Hst Hcg Hwval Hmode Hip.
  unfold c_infer_projection, c_bind, c_pure, c_ret in Hip.
  destruct (cm_infer rec g val st) as [[st0| |] st1] eqn:Hinf; try discriminate.
  destruct (cms_infer Hrec Hst Hcg Hwval Hmode Hinf) as [a1 [c1 [Ha1 [Hc1 [Hst1 [Hwst0 [Hchk_v Hnochk_v]]]]]]].
  destruct (cm_whnf rec g st0 st1) as [[sv_ty| |] st2] eqn:Hwst; try discriminate.
  destruct (cms_whnf Hrec Hst1 (c_ctx_wf_mono Ha1 Hc1 Hcg) Hwst0 Hwst)
    as [a2 [c2 [Ha2 [Hc2 [Hst2 [Hwsvt Hws_st]]]]]].
  assert (Ha12 : amap_extends amap a2) by (eapply amap_extends_trans; eassumption).
  assert (Hc12 : cmap_extends cmap c2) by (eapply cmap_extends_trans; eassumption).
  pose proof (c_spine_erase sv_ty []) as Hsp_e.
  pose proof (c_spine_wf Hwsvt (Forall_nil _)) as Hsp_w.
  destruct (c_spine sv_ty []) as [head args]; simpl in Hsp_e.
  destruct head as [| | | |hm n us| | | | | | |]; try discriminate.
  rewrite (@c_core_inductive_eq lookup env owner (css_lookup Hst2)) in Hip.
  destruct (Checker.core_inductive env owner) as [info|] eqn:Hi; [|discriminate].
  destruct (name_eqb n owner &&
            Nat.eqb (List.length args) (ind_num_params info + ind_num_indices info) &&
            Nat.eqb (ind_num_indices info) 0 &&
            negb (ind_is_rec info)) eqn:Hreq; [|discriminate].
  apply andb_true_iff in Hreq as [Hreq1 _]; apply andb_true_iff in Hreq1 as [Hreq2 _].
  apply andb_true_iff in Hreq2 as [En Hlen_a]; apply name_eqb_eq in En; apply Nat.eqb_eq in Hlen_a; subst n.
  destruct (ind_ctors info) as [|ctor [|? ?]] eqn:Hctors; try discriminate.
  pose proof (c_get_compiled_sound ctor Hst2) as Hgc.
  destruct (c_get_compiled lookup env nat_r str_r ctor st2) as [r3 st3].
  destruct Hgc as [copt [a3 [Hr3 [Ha3 [Hst3 Hcopt]]]]]; subst r3.
  destruct copt as [cd|]; [|discriminate].
  destruct Hcopt as [Hd Hwcd].
  destruct (decl_kind_of (cd_decl cd)) as [| | | | | |c| | | | |] eqn:Hk; try discriminate.
  destruct (idx <? ctor_num_fields c) eqn:Hlt; [|discriminate].
  apply Nat.ltb_lt in Hlt.
  destruct Hwcd as [Hwt_cd [Het_cd _]].
  pose proof (c_subst_levels_cached_sound (decl_params (cd_decl cd)) us Hst3 Hwt_cd) as Hsl.
  destruct (c_subst_levels_cached (decl_params (cd_decl cd)) us (cd_type cd) st3) as [r4 st4].
  destruct Hsl as [ty0 [a4 [Hr4 [Ha4 [Hst4 [Hwty0 Heqty0]]]]]]; subst r4.
  rewrite Het_cd in Heqty0.
  assert (Ha14 : amap_extends amap a4)
    by (eapply amap_extends_trans; [exact Ha12 | eapply amap_extends_trans; eassumption]).
  destruct Hsp_w as [_ Hwargs].
  assert (Hwp_args : Forall (c_wf a4) (firstn (ind_num_params info) args)).
  { apply Forall_firstn. eapply Forall_impl; [|exact Hwargs].
    intros x Hx; exact (c_wf_mono (amap_extends_trans Ha3 Ha4) Hx). }
  destruct (c_apply_type rec g ty0 (firstn (ind_num_params info) args) st4) as [[ty_p_c| |] st5] eqn:Hcat;
    try discriminate.
  destruct (c_apply_type_sound Hrec Hst4 (c_ctx_wf_mono Ha14 Hc12 Hcg) Hwty0 Hwp_args Hcat)
    as [a5 [c5 [Ha5 [Hc5 [Hst5 [Hwtyp Hcat_s]]]]]].
  assert (Ha15 : amap_extends amap a5) by (eapply amap_extends_trans; eassumption).
  assert (Hc15 : cmap_extends cmap c5) by (eapply cmap_extends_trans; eassumption).
  assert (Hfg : free_context (c_ctx_erase g) = [])
    by (unfold c_ctx_erase; simpl; rewrite (proj1 Hcg); reflexivity).
  assert (Hwt_val : ExprWT env venv ps (c_ctx_erase g) (c_erase val)).
  { destruct Hmode as [Hct | Hwt]; [exact (proj1 (ExprWT_infer_chk Hfg (Hchk_v Hct))) | exact Hwt]. }
  assert (Hwt_svt : ExprWT env venv ps (c_ctx_erase g) (c_erase sv_ty))
    by (eapply ExprWT_whnf; [exact Hfg | exact Hws_st | eapply ExprWT_infer_nochk; [exact Hfg | exact Hnochk_v | exact Hwt_val]]).
  destruct (cm_sort_of rec g sv_ty st5) as [[u_s| |] st6] eqn:Hso; try discriminate.
  destruct (cm_sort_of_sound Hrec Hst5 (c_ctx_wf_mono Ha15 Hc15 Hcg)
              (c_wf_mono (amap_extends_trans Ha3 (amap_extends_trans Ha4 Ha5)) Hwsvt) (or_intror Hwt_svt) Hso)
    as [a6 [c6 [Ha6 [Hc6 [Hst6 [_ Hso_s]]]]]].
  assert (Ha16 : amap_extends amap a6) by (eapply amap_extends_trans; eassumption).
  assert (Hc16 : cmap_extends cmap c6) by (eapply cmap_extends_trans; eassumption).
  pose proof (css_env_sound Hst) as Hves.
  pose proof (ves_wf Hves) as Hwf.
  pose proof (ves_inj Hves) as Hinj.
  pose proof Hi as Hi_orig.
  unfold Checker.core_inductive in Hi.
  destruct (find_decl owner env) as [d_ind|] eqn:Hfind_ind; [|discriminate].
  destruct (decl_kind_of d_ind) as [| | | | |i_ind| | | | | |] eqn:Hk_ind; try discriminate.
  inversion Hi; subst i_ind; clear Hi.
  destruct (ves_ind_shape Hves Hfind_ind Hk_ind Hd Hk) as [_ Hsh].
  destruct (Hsh (ltac:(rewrite Hctors; left; reflexivity))) as [Hcnp Hclen_p].
  pose proof (ves_constants Hves Hfind_ind) as Hdc_ind. rewrite Hk_ind in Hdc_ind.
  destruct Hdc_ind as [ci_i [Hci_i [Huv_i _]]].
  pose proof (ves_constants Hves Hd) as Hdc_c. rewrite Hk in Hdc_c.
  destruct Hdc_c as [ci_c [Hci_c [Huv_c [Hcty_tr _]]]].
  assert (Hsc_dty : expr_scoped 0 (decl_type (cd_decl cd)))
    by (exact (expr_scoped_VTrExpr Hcty_tr eq_refl)).
  (* Per-(k, g2, L2, sv) setup derivation *)
  assert (Hmk_setup : forall k g2 L2 sv,
    ctx_top_closed k (c_ctx_erase g) ->
    expr_scoped k (c_erase val) ->
    VTrTopCtx env venv ps k (c_ctx_erase g) g2 L2 ->
    VTrExpr env venv ps L2 (c_erase val) sv ->
    exists us' params' indices' u_sort ty_p,
      ProjFieldSetup env venv ps owner info ctor c (cd_decl cd) ci_c (negb (core_level_positive u_s)) g val
        k g2 L2 sv us' params' indices' u_sort ty_p /\
      expr_scoped k (c_erase ty_p_c) /\
      VTrExpr env venv ps L2 (c_erase ty_p_c) ty_p).
  { intros k g2 L2 sv Htc Hsc_v Htop Hval_tr.
    destruct (Hnochk_v k g2 L2 sv Htc Hsc_v Htop Hval_tr) as [Hsc_st0 [st0' [Hst0_tr Hval_st_ty]]].
    destruct (Hws_st k g2 L2 st0' Htc Hsc_st0 Htop Hst0_tr) as [Hsc_svt Hsvt_tr].
    pose proof Hsvt_tr as Hsvt_tr_orig.
    rewrite <- Hsp_e in Hsc_svt, Hsvt_tr.
    destruct (expr_scoped_core_apps_inv Hsc_svt) as [_ Hsc_args].
    destruct (VTrExpr_core_apps_inv Hsvt_tr) as [h' [args' [Heq_st [Htr_h Htr_args]]]].
    inversion Htr_h as [| | | ? ? ci_ind ? us' Hci_ind Hus' Hlen_us | | | | | | | |]; subst.
    rewrite Hci_i in Hci_ind; inversion Hci_ind; subst ci_ind; clear Hci_ind.
    assert (Hwf_us' : Forall (vlevel_wf (List.length ps)) us') by (eapply TrLevels_wf; exact Hus').
    assert (Hlu_d : List.length us = List.length (decl_params (cd_decl cd))) by lia.
    assert (Hlu' : List.length us' = List.length (decl_params (cd_decl cd)))
      by (rewrite <- (TrLevels_length Hus'); exact Hlu_d).
    set (params' := firstn (ind_num_params info) args').
    set (indices' := skipn (ind_num_params info) args').
    assert (Hsplit : args' = params' ++ indices') by (symmetry; apply firstn_skipn).
    assert (Hla' : List.length args' = ind_num_params info + ind_num_indices info)
      by (rewrite <- (Forall2_length Htr_args), length_map; exact Hlen_a).
    assert (Hlp' : List.length params' = ind_num_params info)
      by (unfold params'; rewrite length_firstn, Hla'; lia).
    assert (Hli' : List.length indices' = ind_num_indices info)
      by (unfold indices'; rewrite length_skipn, Hla'; lia).
    destruct Htop as [Hfg' [Hkle' [Hfg2' [Hbase' Hctx2]]]].
    assert (Htop' : VTrTopCtx env venv ps k (c_ctx_erase g) g2 L2) by (unfold VTrTopCtx; split_conj; assumption).
    pose proof (VTrCtx_to_VLCtxWF Hctx2) as HwfL2.
    pose proof (VLCtxWF_to_VCtxWF HwfL2) as HG2.
    assert (Hval_ind : VHasType venv (List.length ps) (vl_ctx L2) sv
                         (vapps (VConst owner us') (params' ++ indices'))).
    { rewrite <- Hsplit. eapply VHasType_conv_U; [exact Hwf | exact Hinj | exact HG2 | exact Hval_st_ty | apply VIsDefEqU_symm; exact Heq_st]. }
    destruct (Hso_s k g2 L2 st0' Htc (ltac:(rewrite <- Hsp_e; exact Hsc_svt)) Htop' Hsvt_tr_orig)
      as [u_s' [Hus_tr [Hus_wf Hst_sort]]].
    assert (Hown_sort : VHasType venv (List.length ps) (vl_ctx L2)
                          (vapps (VConst owner us') (params' ++ indices')) (VSort u_s')).
    { rewrite <- Hsplit. eapply VIsDefEqU_hasType_r; [exact Hwf | exact Hinj | exact HG2 | exact Hst_sort | apply VIsDefEqU_symm; exact Heq_st]. }
    assert (Hmp_ok : negb (core_level_positive u_s) = false -> ~ vlevel_equiv u_s' VLZero)
      by (intro Hnb; apply negb_false_iff in Hnb; eapply core_level_positive_sound; eassumption).
    assert (Hctor_pwf : VExprWF venv (List.length ps) (vl_ctx L2) (vapps (VConst ctor us') params'))
      by (eapply ves_ctor_params_wf; [exact Hves | exact HG2 | exact Hi_orig | exact Hctors | exact Hd | exact Hk | exact Hlp' | exact Hli' | exact Hown_sort]).
    assert (Hctor_ty0 : VHasType venv (List.length ps) (vl_ctx L2) (VConst ctor us') (vinstL us' (vc_type ci_c)))
      by (eapply VHasType_const; [exact Hci_c | exact Hwf_us' | lia]).
    assert (Hsc_ty0 : expr_scoped k (c_erase ty0)).
    { eapply expr_scoped_expr_eqb; [apply expr_eqb_sym; exact Heqty0 |].
      apply expr_scoped_subst_levels; exact (expr_scoped_mono (Nat.le_0_l k) Hsc_dty). }
    assert (Hctor_ty_tr : VTrExpr env venv ps L2 (c_erase ty0) (vinstL us' (vc_type ci_c))).
    { eapply VTrExpr_expr_eqb_transfer; [apply expr_eqb_sym; exact Heqty0 |].
      apply VTrExpr_closed_to_any; [exact Hwf |].
      eapply VTrExpr_subst_levels; [exact Hlu_d | exact Hus' | exact Hcty_tr]. }
    assert (Hsc_pargs : Forall (expr_scoped k) (map c_erase (firstn (ind_num_params info) args)))
      by (rewrite <- firstn_map; apply Forall_firstn; exact Hsc_args).
    assert (Hparams_tr : Forall2 (VTrExpr env venv ps L2) (map c_erase (firstn (ind_num_params info) args)) params')
      by (rewrite <- firstn_map; apply Forall2_firstn; apply Forall2_VTrExprS_to_VTrExpr; exact Htr_args).
    destruct (Hcat_s k g2 L2 (VConst ctor us') (vinstL us' (vc_type ci_c)) params'
                Htc Hsc_ty0 Hsc_pargs Htop' Hctor_ty_tr Hparams_tr Hctor_ty0 Hctor_pwf)
      as [Hsc_typ [ty_p [Htyp_tr Hctor_typ]]].
    exists us', params', indices', u_s', ty_p.
    split; [unfold ProjFieldSetup; split_conj; assumption | split; assumption]. }
  assert (Hhas_setup : forall L, VTrCtx env venv ps (c_ctx_erase g) L ->
    exists sv us' params' indices' u_sort ty_p,
      ProjFieldSetup env venv ps owner info ctor c (cd_decl cd) ci_c (negb (core_level_positive u_s)) g val
        (List.length (bound_context (c_ctx_erase g))) (c_ctx_erase g) L
        sv us' params' indices' u_sort ty_p).
  { intros L Hctx. destruct (Hwt_val L Hctx) as [sv Hsv].
    assert (Hsc_v : expr_scoped (List.length (bound_context (c_ctx_erase g))) (c_erase val)).
    { destruct Hctx as [Htf Htb].
      assert (Hfr : vl_free L = []) by (rewrite Hfg in Htf; inversion Htf; reflexivity).
      pose proof (expr_scoped_VTrExpr Hsv Hfr) as Hs. rewrite <- (VTrBoundCtx_length Htb) in Hs. exact Hs. }
    destruct (Hmk_setup _ _ _ _ (ctx_top_closed_full Hfg Hctx) Hsc_v (VTrTopCtx_full Hfg Hctx) Hsv)
      as [us' [ps' [is' [us0 [typ [Hset _]]]]]].
    exists sv, us', ps', is', us0, typ; exact Hset. }
  assert (Hinv0 : forall k g2 L2 sv us' params' indices' u_sort ty_p,
    ProjFieldSetup env venv ps owner info ctor c (cd_decl cd) ci_c (negb (core_level_positive u_s)) g val
      k g2 L2 sv us' params' indices' u_sort ty_p ->
    expr_scoped k (c_erase ty_p_c) /\
    exists ty',
      VTrExpr env venv ps L2 (c_erase ty_p_c) ty' /\
      (forall m fty,
         VProjTelescope env venv (List.length ps) (vl_ctx L2) owner us' params' sv (negb (core_level_positive u_s)) m 0 ty' fty ->
         VProjTelescope env venv (List.length ps) (vl_ctx L2) owner us' params' sv (negb (core_level_positive u_s)) (m + 0) 0 ty_p fty)).
  { intros k g2 L2 sv us' params' indices' u_sort ty_p Hset.
    destruct Hset as [Htc [Hsc_v [Htop [Hlp [Hli [Hwus [Hlu [Hval_tr [Hsv_ty [Hown_s [Hmp Hctor_typ]]]]]]]]]]].
    destruct (Hmk_setup k g2 L2 sv Htc Hsc_v Htop Hval_tr) as [us2 [ps2 [is2 [u2 [typ2 [Hset2 [Hsc_typ Htyp2]]]]]]].
    split; [exact Hsc_typ |].
    destruct Hset2 as [_ [_ [_ [Hlp2 [Hli2 [Hwf_us2 [Hlu2 [_ [Hsv_ty2 [_ [_ Hctor_typ2]]]]]]]]]]].
    destruct Htop as [_ [_ [_ [_ Hctx2]]]].
    pose proof (VTrCtx_to_VLCtxWF Hctx2) as HwfL2.
    pose proof (VLCtxWF_to_VCtxWF HwfL2) as HG2.
    pose proof (VIsDefEq_uniqU Hwf Hinj HG2 Hsv_ty2 Hsv_ty) as Hhead_eq.
    destruct (ves_ind_inj Hves HG2 Hi_orig Hi_orig Hhead_eq) as [_ [Heq_us Heq_all]].
    assert (Heq_ps : Forall2 (VIsDefEqU venv (List.length ps) (vl_ctx L2)) ps2 params').
    { pose proof (Forall2_firstn Heq_all (ind_num_params info)) as Hf.
      rewrite firstn_app, Hlp2, Nat.sub_diag, firstn_O, app_nil_r in Hf.
      rewrite firstn_app, Hlp, Nat.sub_diag, firstn_O, app_nil_r in Hf.
      rewrite !firstn_all2 in Hf by lia; exact Hf. }
    assert (Hc_eq : VIsDefEqU venv (List.length ps) (vl_ctx L2) (VConst ctor us2) (VConst ctor us')).
    { exists (vinstL us2 (vc_type ci_c)).
      eapply VDF_constDF; [exact Hci_c | exact Hwf_us2 | exact Hwus | lia | exact Heq_us]. }
    destruct (vapps_defeq_congr_l Hwf Hinj HG2 (ex_intro _ typ2 Hctor_typ2) Hc_eq Heq_ps) as [_ Hcp_eq].
    assert (Hcp_ty : VHasType venv (List.length ps) (vl_ctx L2) (vapps (VConst ctor us2) ps2) ty_p)
      by (eapply VIsDefEqU_hasType_r; [exact Hwf | exact Hinj | exact HG2 | exact Hctor_typ | apply VIsDefEqU_symm; exact Hcp_eq]).
    pose proof (VIsDefEq_uniqU Hwf Hinj HG2 Hctor_typ2 Hcp_ty) as Htyp_eq.
    exists ty_p; split.
    - eapply VTrExpr_defeq_r; [exact Hves | exact HwfL2 | exact Htyp2 | exact Htyp_eq].
    - intros m fty Hpt. rewrite Nat.add_0_r. exact Hpt. }
  destruct (c_projection_field_sound Hrec Hi_orig Hctors Hd Hk Hci_c Hhas_setup
              (skip := idx) (index := 0) Hst6 (c_ctx_wf_mono Ha16 Hc16 Hcg)
              (c_wf_mono Ha16 Hwval) (c_wf_mono Ha6 Hwtyp) ltac:(lia) Hinv0 Hip)
    as [a7 [c7 [Ha7 [Hc7 [Hst7 [Hwres Hpf_s]]]]]].
  exists a7, c7; split_conj;
    [ eapply amap_extends_trans; [exact Ha16 | exact Ha7]
    | eapply cmap_extends_trans; [exact Hc16 | exact Hc7]
    | exact Hst7 | exact Hwres | |].
  - intro Hct.
    destruct (Hchk_v Hct) as [Hsc0_v Hchk_v'].
    split; [exact Hsc0_v |].
    intros k g2 L2 Htc Hsc_p Htop.
    destruct (Hchk_v' k g2 L2 Htc Hsc_p Htop) as [_ [sv [st0' [Hval_tr _]]]].
    destruct (Hmk_setup k g2 L2 sv Htc Hsc_p Htop Hval_tr) as [us' [ps' [is' [u_s' [ty_p [Hset _]]]]]].
    destruct (Hpf_s k g2 L2 sv us' ps' is' u_s' ty_p Hset) as [Hsc_r [fty [Hres_tr Hproj_ty]]].
    rewrite Nat.add_0_r in Hproj_ty.
    split; [exact Hsc_r |].
    destruct Hset as [_ [_ [_ [Hlp' [Hli' [Hwus' [Hlu' [_ [Hval_ind _]]]]]]]]].
    destruct Htop as [_ [_ [_ [_ Hctx2]]]].
    pose proof (VTrCtx_to_VCtxWF Hctx2) as HG2.
    assert (Hproj_tr : VTrExpr env venv ps L2 (EProj owner idx (c_erase val))
                         (vproj_expr owner idx us' ps' sv)).
    { destruct Hval_tr as [v0 [Hv0 [Tv Hveq]]].
      assert (Hsv0 : VHasType venv (List.length ps) (vl_ctx L2) v0
                       (vapps (VConst owner us') (ps' ++ is')))
        by (eapply VIsDefEqU_hasType_r; [exact Hwf | exact Hinj | exact HG2 | exact Hval_ind |
              apply VIsDefEqU_symm; exists Tv; exact Hveq]).
      assert (Hpv_eq : VIsDefEqU venv (List.length ps) (vl_ctx L2)
          (vproj_expr owner idx us' ps' v0) (vproj_expr owner idx us' ps' sv)).
      { unfold vproj_expr in *.
        destruct (VHasType_app_inv Hwf HG2 Hproj_ty) as [Ap [Bp [Hpf_a Hpe_a]]].
        destruct (VIsDefEq_uniq_same Hwf Hinj HG2 Hpe_a (VIsDefEq_refl_r Hveq)) as [up Hcp].
        exists (vinst0 Bp v0).
        eapply VDF_appDF; [exact Hpf_a | eapply VDF_defeqDF; [exact (VDF_symm Hcp) | exact Hveq]]. }
      destruct Hpv_eq as [Tpv Hpv_eq'].
      exists (vproj_expr owner idx us' ps' v0); split.
      - eapply VTrExprS_proj; [exact Hv0 |].
        eapply VTrProj_intro; try eassumption; [reflexivity | exact (VIsDefEq_refl_l Hpv_eq')].
      - exists Tpv; exact Hpv_eq'. }
    exists (vproj_expr owner idx us' ps' sv), fty; unfold VTrTyping; split_conj; assumption.
  - intros k g2 L2 e2' Htc Hsc_p Htop He2'.
    destruct (VTrExpr_inv_proj He2') as [sv [pv [fty0 [Hval_tr [Hproj0 Heq_pv]]]]].
    destruct (Hmk_setup k g2 L2 sv Htc Hsc_p Htop Hval_tr) as [us' [ps' [is' [u_s' [ty_p [Hset _]]]]]].
    destruct (Hpf_s k g2 L2 sv us' ps' is' u_s' ty_p Hset) as [Hsc_r [fty [Hres_tr Hproj_ty]]].
    rewrite Nat.add_0_r in Hproj_ty.
    split; [exact Hsc_r |].
    destruct Hset as [_ [_ [_ [Hlp' [Hli' [Hwus' [Hlu' [_ [Hval_ind _]]]]]]]]].
    destruct Htop as [_ [_ [_ [_ Hctx2]]]].
    pose proof (VTrCtx_to_VCtxWF Hctx2) as HG2.
    assert (Hproj1 : VTrProj env venv (List.length ps) (vl_ctx L2) owner idx sv
                       (vproj_expr owner idx us' ps' sv) fty)
      by (eapply VTrProj_intro; try eassumption; reflexivity).
    pose proof (VTrProj_congr Hves HG2 Hproj0 Hproj1 (VTrExpr_has_type Hval_tr)) as Hpv01.
    exists fty; split; [exact Hres_tr |].
    eapply VIsDefEqU_hasType_r; [exact Hwf | exact Hinj | exact HG2 | exact Hproj_ty |].
    eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 | apply VIsDefEqU_symm; exact Hpv01 | exact Heq_pv].
Qed.

Theorem c_infer_step_sound env venv ps lookup nat_r str_r bool_r rec fuel e :
  CMethodsSound env venv ps lookup nat_r str_r bool_r true rec ->
  forall checking g amap cmap st ty st',
    CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
    c_ctx_wf env venv ps amap cmap g ->
    c_wf amap e ->
    (checking = true \/ ExprWT env venv ps (c_ctx_erase g) (c_erase e)) ->
    c_infer_step lookup env nat_r str_r rec fuel ps checking g e st = (Accept ty, st') ->
    exists amap' cmap',
      amap_extends amap amap' /\
      cmap_extends cmap cmap' /\
      CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
      c_wf amap' ty /\
      (checking = true -> InferChkSound env venv ps (c_ctx_erase g) (c_erase e) (c_erase ty)) /\
      InferNoChkSound env venv ps (c_ctx_erase g) (c_erase e) (c_erase ty).
Proof.
  intro Hrec.
  induction e as [m i | m n | m n | m u | m n us | m f IHf a IHa
                 | m nm bi dom IHA body IHb | m nm bi dom IHA body IHB
                 | m nm tyA IHA val IHv body IHb nd
                 | m owner idx val _ | m body IHb | m lit];
    intros checking g amap cmap st ty st' Hst Hcg Hwe Hmode Hinf;
    cbn [c_infer_step] in Hinf;
    (eapply c_infer_cache_wrap_sound; [exact Hst | exact Hcg | exact Hwe | exact Hmode | | exact Hinf]);
    intros a0 c0 s0 ty0 s1 Ha0 Hc0 Hst0 Hcomp;
    pose proof (c_ctx_wf_mono Ha0 Hc0 Hcg) as Hcg0;
    pose proof (c_wf_mono Ha0 Hwe) as Hwe0;
    pose proof (css_env_sound Hst) as Hves;
    pose proof (ves_wf Hves) as Hwf;
    pose proof (VEnvWF_closed Hwf) as Hcl;
    pose proof (ves_inj Hves) as Hinj;
    assert (Hfg : free_context (c_ctx_erase g) = [])
      by (unfold c_ctx_erase; simpl; rewrite (proj1 Hcg); reflexivity);
    unfold c_bind, c_pure, c_ret in Hcomp.
  - (* CBVar *)
    destruct (nth_error (cc_bound g) i) as [cb|] eqn:Hnth; [|discriminate].
    pose proof Hcg0 as [_ [Hgbs _]].
    pose proof (proj1 (Forall_forall _ _) Hgbs cb (nth_error_In _ _ Hnth)) as [Hw_ty _].
    pose proof (c_id_op_sound Hst0
      (f := cm_lift_id (S i) 0 (cb_type cb))
      (P := fun a' r => c_wf a' r /\ expr_eqb (c_erase r) (lift (S i) 0 (c_erase (cb_type cb))) = true)
      (fun nid Hfr => cm_lift_id_sound (S i) 0 Hfr Hw_ty)) as Hl.
    destruct (c_id_op (cm_lift_id (S i) 0 (cb_type cb)) s0) as [r1 st1].
    destruct Hl as [r [a1 [Hr1 [Ha1 [Hst1 [Hwr Heqr]]]]]]; subst r1.
    inversion Hcomp; subst ty0 st1; clear Hcomp.
    exists a1, c0; split_conj; [exact Ha1 | apply cmap_extends_refl | exact Hst1 | exact Hwr | |].
    + intro Hchk. split.
      * split; [simpl; unfold c_ctx_erase; simpl; rewrite length_map; apply nth_error_Some; rewrite Hnth; discriminate | reflexivity].
      * intros k g2 L2 Htc Hsc Htop.
        destruct Hsc as [Hri _]; simpl in Hri. assert (Hi : i < k) by lia.
        assert (Hnth2 : nth_error (bound_context g2) i = Some (c_binding_erase cb))
          by (rewrite (VTrTopCtx_nth_bound Htop Hi); unfold c_ctx_erase; simpl; rewrite nth_error_map, Hnth; reflexivity).
        assert (Hsc_t : expr_scoped (k - 1 - i) (c_erase (cb_type cb))).
        { destruct Htc as [_ [_ Htc_i]].
          assert (Hnth_g : nth_error (bound_context (c_ctx_erase g)) i = Some (c_binding_erase cb))
            by (unfold c_ctx_erase; simpl; rewrite nth_error_map, Hnth; reflexivity).
          exact (proj1 (Htc_i i (c_binding_erase cb) Hi Hnth_g)). }
        assert (Hsc_r : expr_scoped k (c_erase r)).
        { eapply expr_scoped_expr_eqb; [apply expr_eqb_sym; exact Heqr |].
          replace k with ((k - 1 - i) + S i) by lia; apply expr_scoped_lift; [lia | exact Hsc_t]. }
        split; [exact Hsc_r |].
        destruct Htop as [_ [_ [_ [_ Hctx2]]]].
        destruct (VTrCtx_lookup_bound Hcl Hctx2 Hnth2) as [eb' [ty' [Hlk [Hty [Htr_ty _]]]]].
        exists eb', ty'; unfold VTrTyping; split_conj;
          [ apply VTrExprS_to_VTrExpr; eapply VTrExprS_bvar; eassumption
          | eapply VTrExpr_expr_eqb_transfer; [apply expr_eqb_sym; exact Heqr | exact Htr_ty]
          | exact Hty ].
    + apply (InferChkSound_to_NoChk Hves).
      split.
      * split; [simpl; unfold c_ctx_erase; simpl; rewrite length_map; apply nth_error_Some; rewrite Hnth; discriminate | reflexivity].
      * intros k g2 L2 Htc Hsc Htop.
        destruct Hsc as [Hri _]; simpl in Hri. assert (Hi : i < k) by lia.
        assert (Hnth2 : nth_error (bound_context g2) i = Some (c_binding_erase cb))
          by (rewrite (VTrTopCtx_nth_bound Htop Hi); unfold c_ctx_erase; simpl; rewrite nth_error_map, Hnth; reflexivity).
        assert (Hsc_t : expr_scoped (k - 1 - i) (c_erase (cb_type cb))).
        { destruct Htc as [_ [_ Htc_i]].
          assert (Hnth_g : nth_error (bound_context (c_ctx_erase g)) i = Some (c_binding_erase cb))
            by (unfold c_ctx_erase; simpl; rewrite nth_error_map, Hnth; reflexivity).
          exact (proj1 (Htc_i i (c_binding_erase cb) Hi Hnth_g)). }
        assert (Hsc_r : expr_scoped k (c_erase r)).
        { eapply expr_scoped_expr_eqb; [apply expr_eqb_sym; exact Heqr |].
          replace k with ((k - 1 - i) + S i) by lia; apply expr_scoped_lift; [lia | exact Hsc_t]. }
        split; [exact Hsc_r |].
        destruct Htop as [_ [_ [_ [_ Hctx2]]]].
        destruct (VTrCtx_lookup_bound Hcl Hctx2 Hnth2) as [eb' [ty' [Hlk [Hty [Htr_ty _]]]]].
        exists eb', ty'; unfold VTrTyping; split_conj;
          [ apply VTrExprS_to_VTrExpr; eapply VTrExprS_bvar; eassumption
          | eapply VTrExpr_expr_eqb_transfer; [apply expr_eqb_sym; exact Heqr | exact Htr_ty]
          | exact Hty ].
  - (* CFVar: impossible since cc_free g = [] *)
    rewrite (proj1 Hcg0) in Hcomp; simpl in Hcomp; discriminate.
  - (* CMVar *) discriminate.
  - (* CSort *)
    destruct (check_level ps u) as [[]| |] eqn:Hclv; try discriminate.
    inversion Hcomp; subst ty0 s1; clear Hcomp.
    destruct (check_level_sound_vlevel ps u Hclv) as [u' [Hu' Huwf]].
    assert (Hchk_s : InferChkSound env venv ps (c_ctx_erase g) (ESort u) (ESort (LSucc u))).
    { split; [split; [simpl; lia | reflexivity] |].
      intros k g2 L2 _ _ _; split; [split; [simpl; lia | reflexivity] |].
      exists (VSort u'), (VSort (VLSucc u')); unfold VTrTyping; split_conj;
        [ apply VTrExprS_to_VTrExpr; constructor; exact Hu'
        | apply VTrExprS_to_VTrExpr; constructor; unfold TrLevel; simpl; rewrite Hu'; reflexivity
        | apply VHasType_sort; exact Huwf ]. }
    exists a0, c0; split_conj;
      [apply amap_extends_refl | apply cmap_extends_refl | exact Hst0 | apply c_wf_mk_csort
      | intro; exact Hchk_s | exact (InferChkSound_to_NoChk Hves Hchk_s)].
  - (* CConst *)
    pose proof (c_get_constant_sound n us Hst0) as Hgc.
    destruct (c_get_constant lookup env nat_r str_r ps n us s0) as [r1 st1].
    destruct Hgc as [a1 [Ha1 [Hst1 Hcd]]].
    destruct r1 as [cd| |]; try discriminate.
    destruct (Hcd cd eq_refl) as [Hgc_eq [Hwt_cd [Het_cd _]]].
    pose proof (c_subst_levels_cached_sound (decl_params (cd_decl cd)) us Hst1 Hwt_cd) as Hsl.
    destruct (c_subst_levels_cached (decl_params (cd_decl cd)) us (cd_type cd) st1) as [r2 st2].
    destruct Hsl as [rt [a2 [Hr2 [Ha2 [Hst2 [Hwrt Heqrt]]]]]]; subst r2.
    rewrite Het_cd in Heqrt.
    inversion Hcomp; subst ty0 st2; clear Hcomp.
    assert (Hchk_s : InferChkSound env venv ps (c_ctx_erase g) (EConst n us) (c_erase rt)).
    { split; [split; [simpl; lia | reflexivity] |].
      intros k g2 L2 _ _ [_ [_ [_ [_ Hctx2]]]].
      destruct (get_constant_sound Hves (VTrCtx_to_VLCtxWF Hctx2) Hgc_eq)
        as [ci [us' [_ [_ [Hci [_ [Hlen [Hus' [_ [Hty_tr Hc_ty]]]]]]]]]].
      assert (Hsc_dty : expr_scoped 0 (decl_type (cd_decl cd))).
      { assert (Hfd : find_decl n env = Some (cd_decl cd)).
        { unfold Checker.get_constant in Hgc_eq.
          destruct (find_decl n env) as [d|]; [|discriminate].
          destruct (decl_kind_of d); try discriminate;
            destruct (require _ _); simpl in Hgc_eq; try discriminate;
            destruct (check_levels _ _); simpl in Hgc_eq; try discriminate;
            inversion Hgc_eq; reflexivity. }
        pose proof (ves_constants Hves Hfd) as Hdc.
        destruct (decl_kind_of (cd_decl cd)) eqn:Hk;
          try (unfold Checker.get_constant in Hgc_eq; rewrite Hfd, Hk in Hgc_eq; discriminate);
          destruct Hdc as [? [_ [_ [Htr _]]]]; exact (expr_scoped_VTrExpr Htr eq_refl). }
      assert (Hsc_rt : expr_scoped k (c_erase rt)).
      { eapply expr_scoped_expr_eqb; [apply expr_eqb_sym; exact Heqrt |].
        apply expr_scoped_subst_levels; exact (expr_scoped_mono (Nat.le_0_l k) Hsc_dty). }
      split; [exact Hsc_rt |].
      exists (VConst n us'), (vinstL us' (vc_type ci)); unfold VTrTyping; split_conj.
      - apply VTrExprS_to_VTrExpr; eapply VTrExprS_const; [exact Hci | exact Hus' | exact Hlen].
      - rewrite instantiate_levels_correct in Hty_tr.
        eapply VTrExpr_expr_eqb_transfer; [apply expr_eqb_sym; exact Heqrt | exact Hty_tr].
      - exact Hc_ty. }
    exists a2, c0; split_conj;
      [ eapply amap_extends_trans; eassumption | apply cmap_extends_refl | exact Hst2 | exact Hwrt
      | intro; exact Hchk_s | exact (InferChkSound_to_NoChk Hves Hchk_s) ].
  - (* CApp *)
    destruct Hwe0 as [[_ [Hlf Hla]] [[_ [Hff Hfa]] [[_ [Hpf Hpa]] [_ [Hdf Hda]]]]].
    assert (Hwf_f : c_wf a0 f) by (repeat split; assumption).
    assert (Hwf_a : c_wf a0 a) by (repeat split; assumption).
    assert (Hmode_f : checking = true \/ ExprWT env venv ps (c_ctx_erase g) (c_erase f)).
    { destruct Hmode as [Hct | Hwt]; [left; exact Hct | right; exact (proj1 (ExprWT_app_inv Hwt))]. }
    destruct (c_infer_step lookup env nat_r str_r rec fuel ps checking g f s0) as [[ft0| |] st1] eqn:Hft0;
      try discriminate.
    destruct (IHf checking g a0 c0 s0 ft0 st1 Hst0 Hcg0 Hwf_f Hmode_f Hft0)
      as [a1 [c1 [Ha1 [Hc1 [Hst1 [Hwft0 [Hchk_f Hnochk_f]]]]]]].
    destruct (cm_whnf rec g ft0 st1) as [[ft| |] st2] eqn:Hwft; try discriminate.
    destruct (cms_whnf Hrec Hst1 (c_ctx_wf_mono Ha1 Hc1 Hcg0) Hwft0 Hwft)
      as [a2 [c2 [Ha2 [Hc2 [Hst2 [Hwft_w Hws_ft]]]]]].
    destruct ft as [| | | | | | |? ? ? dom body| | | |]; try discriminate.
    destruct Hwft_w as [[_ [Hld Hlb]] [[_ [Hfd Hfb]] [[_ [Hpd Hpb]] [_ [Hdd Hdb]]]]].
    assert (Hwdom : c_wf a2 dom) by (repeat split; assumption).
    assert (Hwb : c_wf a2 body) by (repeat split; assumption).
    assert (Ha02 : amap_extends a0 a2) by (eapply amap_extends_trans; eassumption).
    assert (Hc02 : cmap_extends c0 c2) by (eapply cmap_extends_trans; eassumption).
    assert (Harg_step : exists a3 c3 st3,
      amap_extends a2 a3 /\ cmap_extends c2 c3 /\
      CStateSound env venv ps lookup nat_r str_r bool_r a3 c3 st3 /\
      (checking = true ->
         exists aty_e,
           InferChkSound env venv ps (c_ctx_erase g) (c_erase a) aty_e /\
           DefEqSound env venv ps (c_ctx_erase g) (c_erase dom) aty_e) /\
      c_id_op (cm_instantiate_id body a) st3 = (Accept ty0, s1)).
    { destruct checking.
      - destruct (c_infer_step lookup env nat_r str_r rec fuel ps true g a st2) as [[aty| |] st3] eqn:Haty;
          try discriminate.
        destruct (IHa true g a2 c2 st2 aty st3 Hst2 (c_ctx_wf_mono Ha02 Hc02 Hcg0) (c_wf_mono Ha02 Hwf_a)
                    (or_introl eq_refl) Haty)
          as [a3 [c3 [Ha3 [Hc3 [Hst3 [Hwaty [Hchk_a _]]]]]]].
        assert (Hwt_dom : ExprWT env venv ps (c_ctx_erase g) (c_erase dom)).
        { pose proof (proj2 (ExprWT_infer_chk Hfg (Hchk_f eq_refl))) as Hwt_ft0.
          exact (proj1 (ExprWT_pi_inv Hves Hfg (ExprWT_whnf Hfg Hws_ft Hwt_ft0))). }
        pose proof (proj2 (ExprWT_infer_chk Hfg (Hchk_a eq_refl))) as Hwt_aty.
        destruct (cm_app_type_defeq rec g a dom aty st3) as [[ok| |] st4] eqn:Hok; try discriminate.
        destruct (cm_app_type_defeq_sound Hrec Hst3
                    (c_ctx_wf_mono (amap_extends_trans Ha02 Ha3) (cmap_extends_trans Hc02 Hc3) Hcg0)
                    (c_wf_mono Ha3 Hwdom) Hwaty Hwt_dom Hwt_aty Hok)
          as [a4 [c4 [Ha4 [Hc4 [Hst4 Hdeq_a]]]]].
        destruct ok; [|discriminate].
        exists a4, c4, st4; split_conj;
          [ eapply amap_extends_trans; eassumption
          | eapply cmap_extends_trans; eassumption
          | exact Hst4 | intros _; exists (c_erase aty); split; [exact (Hchk_a eq_refl) | exact (Hdeq_a eq_refl)]
          | exact Hcomp ].
      - exists a2, c2, st2; split_conj;
          [apply amap_extends_refl | apply cmap_extends_refl | exact Hst2 | intro H; discriminate | exact Hcomp]. }
    destruct Harg_step as [a3 [c3 [st3 [Ha3 [Hc3 [Hst3 [Harg_chk Hid]]]]]]].
    pose proof (c_id_op_sound Hst3
      (f := cm_instantiate_id body a)
      (P := fun a' r => c_wf a' r /\ expr_eqb (c_erase r) (instantiate (c_erase body) (c_erase a)) = true)
      (fun nid Hfr => cm_instantiate_id_sound Hfr (c_wf_mono (amap_extends_trans Ha02 Ha3) Hwf_a) (c_wf_mono Ha3 Hwb))) as Hi.
    destruct (c_id_op (cm_instantiate_id body a) st3) as [r4 st4].
    destruct Hi as [res [a4 [Hr4 [Ha4 [Hst4 [Hwres Heqres]]]]]]; subst r4.
    inversion Hid; subst ty0 st4; clear Hid.
    exists a4, c3; split_conj;
      [ eapply amap_extends_trans; [exact Ha02 | eapply amap_extends_trans; eassumption]
      | eapply cmap_extends_trans; eassumption
      | exact Hst4 | exact Hwres | |].
    + intro Hct.
      destruct (Hchk_f Hct) as [Hsc0_f Hchk_f'].
      destruct (Harg_chk Hct) as [aty_e [[Hsc0_a Hchk_a'] Hdeq_a]].
      split.
      * destruct Hsc0_f as [Hrf Hff']; destruct Hsc0_a as [Hra Hfa']; split; cbn [c_erase required_depth expr_has_fvar]; [lia | rewrite Hff', Hfa'; reflexivity].
      * intros k g2 L2 Htc Hsc Htop.
        destruct (expr_scoped_app_inv Hsc) as [Hsc_f Hsc_a].
        destruct (Hchk_f' k g2 L2 Htc Hsc_f Htop) as [Hsc_ft0 [f' [ft0' [Hf_tr [Hft0_tr Hf_ty]]]]].
        destruct (Hws_ft k g2 L2 ft0' Htc Hsc_ft0 Htop Hft0_tr) as [Hsc_pi Hft_tr].
        destruct Hsc_pi as [Hr_pi Hf_pi]; simpl in Hr_pi, Hf_pi; apply orb_false_iff in Hf_pi as [Hf_d Hf_b].
        assert (Hsc_d : expr_scoped k (c_erase dom)) by (split; [lia | exact Hf_d]).
        assert (Hsc_b : expr_scoped (S k) (c_erase body)) by (split; [lia | exact Hf_b]).
        split; [eapply expr_scoped_expr_eqb; [apply expr_eqb_sym; exact Heqres | apply expr_scoped_instantiate; assumption] |].
        destruct (Hchk_a' k g2 L2 Htc Hsc_a Htop) as [Hsc_aty [a' [aty' [Ha_tr [Haty_tr Ha_ty]]]]].
        destruct (VTrExpr_inv_pi Hft_tr) as [dom' [body' [_ [_ [Hdom_tr [Hbody_tr Hpi_eq]]]]]].
        pose proof (Hdeq_a k g2 L2 dom' aty' Htc Hsc_d Hsc_aty Htop Hdom_tr Haty_tr) as Hdom_aty.
        destruct Htop as [_ [_ [_ [_ Hctx2]]]].
        pose proof (VTrCtx_to_VLCtxWF Hctx2) as HwfL2.
        pose proof (VLCtxWF_to_VCtxWF HwfL2) as HG2.
        assert (Hf_pi : VHasType venv (List.length ps) (vl_ctx L2) f' (VForallE dom' body'))
          by (eapply VHasType_conv_U; [exact Hwf | exact Hinj | exact HG2 | exact Hf_ty | apply VIsDefEqU_symm; exact Hpi_eq]).
        assert (Ha_dom : VHasType venv (List.length ps) (vl_ctx L2) a' dom')
          by (eapply VHasType_conv_U; [exact Hwf | exact Hinj | exact HG2 | exact Ha_ty | apply VIsDefEqU_symm; exact Hdom_aty]).
        assert (Hfa_ty : VHasType venv (List.length ps) (vl_ctx L2) (VApp f' a') (vinst0 body' a'))
          by (eapply VHasType_app; [exact Hf_pi | exact Ha_dom]).
        exists (VApp f' a'), (vinst0 body' a'); unfold VTrTyping; split_conj; [| | exact Hfa_ty].
        -- change (c_erase (CApp m f a)) with (core_apps (c_erase f) [c_erase a]).
           change (VApp f' a') with (vapps f' [a']).
           eapply VTrExpr_core_apps; [exact Hves | exact HwfL2 | exact Hf_tr | constructor; [exact Ha_tr | constructor] | exists (vinst0 body' a'); exact Hfa_ty].
        -- eapply VTrExpr_expr_eqb_transfer; [apply expr_eqb_sym; exact Heqres |].
           eapply VTrExpr_instantiate_lam; [exact Hves | exact HwfL2 | exact Ha_dom | exact Ha_tr | exact Hbody_tr].
    + intros k g2 L2 e2' Htc Hsc Htop He2'.
      destruct (expr_scoped_app_inv Hsc) as [Hsc_f Hsc_a].
      destruct (VTrExpr_inv_app He2') as [f' [a' [A [B [Hf_AB [Ha_A [Hf_tr [Ha_tr Heq_app]]]]]]]].
      destruct (Hnochk_f k g2 L2 f' Htc Hsc_f Htop Hf_tr) as [Hsc_ft0 [ft0' [Hft0_tr Hf_ft]]].
      destruct (Hws_ft k g2 L2 ft0' Htc Hsc_ft0 Htop Hft0_tr) as [Hsc_pi Hft_tr].
      destruct Hsc_pi as [Hr_pi Hf_pi]; simpl in Hr_pi, Hf_pi; apply orb_false_iff in Hf_pi as [_ Hf_b].
      assert (Hsc_b : expr_scoped (S k) (c_erase body)) by (split; [lia | exact Hf_b]).
      split; [eapply expr_scoped_expr_eqb; [apply expr_eqb_sym; exact Heqres | apply expr_scoped_instantiate; assumption] |].
      destruct (VTrExpr_inv_pi Hft_tr) as [dom' [body' [_ [_ [_ [Hbody_tr Hpi_eq]]]]]].
      destruct Htop as [_ [_ [_ [_ Hctx2]]]].
      pose proof (VTrCtx_to_VLCtxWF Hctx2) as HwfL2.
      pose proof (VLCtxWF_to_VCtxWF HwfL2) as HG2.
      assert (Hf_pi : VHasType venv (List.length ps) (vl_ctx L2) f' (VForallE dom' body'))
        by (eapply VHasType_conv_U; [exact Hwf | exact Hinj | exact HG2 | exact Hf_ft | apply VIsDefEqU_symm; exact Hpi_eq]).
      destruct (VIsDefEqU_forallE_inv Hwf Hinj HG2 (VIsDefEq_uniqU Hwf Hinj HG2 Hf_AB Hf_pi)) as [[uA HA_eq] _].
      assert (Ha_dom : VHasType venv (List.length ps) (vl_ctx L2) a' dom')
        by (eapply VDF_defeqDF; [exact HA_eq | exact Ha_A]).
      assert (Hfa_ty : VHasType venv (List.length ps) (vl_ctx L2) (VApp f' a') (vinst0 body' a'))
        by (eapply VHasType_app; [exact Hf_pi | exact Ha_dom]).
      exists (vinst0 body' a'); split.
      * eapply VTrExpr_expr_eqb_transfer; [apply expr_eqb_sym; exact Heqres |].
        eapply VTrExpr_instantiate_lam; [exact Hves | exact HwfL2 | exact Ha_dom | exact Ha_tr | exact Hbody_tr].
      * eapply VIsDefEqU_hasType_r; [exact Hwf | exact Hinj | exact HG2 | exact Hfa_ty | exact Heq_app].
  - (* CLam *)
    destruct Hwe0 as [[_ [Hld Hlb]] [[_ [Hfd Hfb]] [[_ [Hpd Hpb]] [_ [Hdd Hdb]]]]].
    assert (Hwdom : c_wf a0 dom) by (repeat split; assumption).
    assert (Hwb : c_wf a0 body) by (repeat split; assumption).
    assert (Hdom_step : exists a1 c1 st1,
      amap_extends a0 a1 /\ cmap_extends c0 c1 /\
      CStateSound env venv ps lookup nat_r str_r bool_r a1 c1 st1 /\
      (checking = true ->
         expr_scoped (List.length (bound_context (c_ctx_erase g))) (c_erase dom) /\
         forall k g2 L2,
           ctx_top_closed k (c_ctx_erase g) ->
           expr_scoped k (c_erase dom) ->
           VTrTopCtx env venv ps k (c_ctx_erase g) g2 L2 ->
           exists dom' u', VTrExpr env venv ps L2 (c_erase dom) dom' /\
                           VHasType venv (List.length ps) (vl_ctx L2) dom' (VSort u')) /\
      (gb <-- c_push_binding g dom None ;;
       bt <-- c_infer_step lookup env nat_r str_r rec fuel ps checking gb body ;;
       c_id_op (fun nid => (c_tag_dag nid (mk_cpi nm bi dom bt), Pos.succ nid))) st1 = (Accept ty0, s1)).
    { destruct checking.
      - destruct (c_infer_step lookup env nat_r str_r rec fuel ps true g dom s0) as [[dt0| |] st1] eqn:Hdt0;
          try discriminate.
        destruct (IHA true g a0 c0 s0 dt0 st1 Hst0 Hcg0 Hwdom (or_introl eq_refl) Hdt0)
          as [a1 [c1 [Ha1 [Hc1 [Hst1 [Hwdt0 [Hchk_d _]]]]]]].
        destruct (cm_whnf rec g dt0 st1) as [[dt| |] st2] eqn:Hwdt; try discriminate.
        destruct (cms_whnf Hrec Hst1 (c_ctx_wf_mono Ha1 Hc1 Hcg0) Hwdt0 Hwdt)
          as [a2 [c2 [Ha2 [Hc2 [Hst2 [_ Hws_dt]]]]]].
        destruct dt as [| | |? u0| | | | | | | |]; try discriminate.
        exists a2, c2, st2; split_conj;
          [ eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption | exact Hst2 | | exact Hcomp].
        intros _. destruct (Hchk_d eq_refl) as [Hsc0_d Hchk_d']. split; [exact Hsc0_d |].
        intros k g2 L2 Htc Hsc_d Htop.
        destruct (Hchk_d' k g2 L2 Htc Hsc_d Htop) as [Hsc_dt0 [dom' [dt' [Hdom_tr [Hdt0_tr Hdom_dt]]]]].
        destruct (Hws_dt k g2 L2 dt' Htc Hsc_dt0 Htop Hdt0_tr) as [_ Hdt_tr].
        destruct (VTrExpr_inv_sort Hdt_tr) as [u' [_ [_ Hu_eq]]].
        destruct Htop as [_ [_ [_ [_ Hctx2]]]].
        exists dom', u'; split; [exact Hdom_tr |].
        eapply VHasType_conv_U; [exact Hwf | exact Hinj | exact (VTrCtx_to_VCtxWF Hctx2) | exact Hdom_dt | apply VIsDefEqU_symm; exact Hu_eq].
      - exists a0, c0, s0; split_conj;
          [apply amap_extends_refl | apply cmap_extends_refl | exact Hst0 | intro H; discriminate | exact Hcomp]. }
    destruct Hdom_step as [a1 [c1 [st1 [Ha1 [Hc1 [Hst1 [Hdom_ok Hrest]]]]]]].
    unfold c_bind in Hrest.
    assert (Hlive_gb : exists L', VTrCtx env venv ps (push_binding (c_ctx_erase g) (c_erase dom) None) L').
    { destruct Hcg0 as [_ [_ [_ [L HL]]]].
      destruct Hmode as [Hct | Hwt].
      - destruct (Hdom_ok Hct) as [Hsc0_d Hdom_s].
        destruct (Hdom_s _ _ _ (ctx_top_closed_full Hfg HL) Hsc0_d (VTrTopCtx_full Hfg HL))
          as [dom' [u' [Hdom_tr Hdom_u]]].
        exists (vl_push_lam L dom'); eapply VTrCtx_push_lam; [exact HL | exact Hdom_tr | exists u'; exact Hdom_u].
      - destruct (ExprWT_lam_inv Hves Hfg Hwt) as [_ [Hpush _]]. exact (Hpush L HL). }
    pose proof (c_push_binding_sound Hst1 (c_ctx_wf_mono Ha1 Hc1 Hcg0) (c_wf_mono Ha1 Hwdom)
                  (val := None) I Hlive_gb) as Hpb_s.
    destruct (c_push_binding g dom None st1) as [rgb st2].
    destruct Hpb_s as [gb [a2 [c2 [Hrgb [Ha2 [Hc2 [Hst2 [Hcg2 Hgb_eq]]]]]]]]; subst rgb.
    assert (Hmode_b : checking = true \/ ExprWT env venv ps (c_ctx_erase gb) (c_erase body)).
    { destruct Hmode as [Hct | Hwt]; [left; exact Hct | right].
      destruct (ExprWT_lam_inv Hves Hfg Hwt) as [_ [_ Hwt_b]].
      eapply ExprWT_alpha; [apply ctx_alpha_eq_sym; exact Hgb_eq | apply expr_eqb_refl | exact Hwt_b]. }
    destruct (c_infer_step lookup env nat_r str_r rec fuel ps checking gb body st2) as [[bt| |] st3] eqn:Hbt;
      try discriminate.
    destruct (IHb checking gb a2 c2 st2 bt st3 Hst2 Hcg2 (c_wf_mono (amap_extends_trans Ha1 Ha2) Hwb) Hmode_b Hbt)
      as [a3 [c3 [Ha3 [Hc3 [Hst3 [Hwbt [Hchk_b Hnochk_b]]]]]]].
    assert (Ha03 : amap_extends a0 a3)
      by (eapply amap_extends_trans; [exact Ha1 | eapply amap_extends_trans; eassumption]).
    assert (Hc03 : cmap_extends c0 c3)
      by (eapply cmap_extends_trans; [exact Hc1 | eapply cmap_extends_trans; eassumption]).
    pose proof (c_id_op_tag_sound Hst3 (c_wf_mk_cpi nm bi (c_wf_mono Ha03 Hwdom) Hwbt)) as Htag.
    destruct (c_id_op (fun nid => (c_tag_dag nid (mk_cpi nm bi dom bt), Pos.succ nid)) st3) as [rt st4].
    destruct Htag as [res [a4 [Hrt [Ha4 [Hst4 [Hwres Heres]]]]]]; subst rt.
    inversion Hrest; subst ty0 st4; clear Hrest.
    exists a4, c3; split_conj;
      [ eapply amap_extends_trans; [exact Ha03 | exact Ha4]
      | exact Hc03 | exact Hst4 | exact Hwres | |].
    + intro Hct.
      destruct (Hdom_ok Hct) as [Hsc0_d Hdom_s].
      destruct (Hchk_b Hct) as [Hsc0_b Hchk_b'].
      assert (Hlen_gb : List.length (bound_context (c_ctx_erase gb)) = S (List.length (bound_context (c_ctx_erase g))))
        by (rewrite (Forall2_length (proj1 Hgb_eq)); reflexivity).
      split.
      * destruct Hsc0_d as [Hrd Hfd']; destruct Hsc0_b as [Hrb Hfb']; rewrite Hlen_gb in Hrb.
        split; cbn [c_erase required_depth expr_has_fvar]; [lia | rewrite Hfd', Hfb'; reflexivity].
      * intros k g2 L2 Htc Hsc Htop.
        destruct Hsc as [Hr_l Hf_l]; simpl in Hr_l, Hf_l; apply orb_false_iff in Hf_l as [Hf_d Hf_b].
        assert (Hsc_d : expr_scoped k (c_erase dom)) by (split; [lia | exact Hf_d]).
        assert (Hsc_b : expr_scoped (S k) (c_erase body)) by (split; [lia | exact Hf_b]).
        destruct (Hdom_s k g2 L2 Htc Hsc_d Htop) as [dom' [u' [Hdom_tr Hdom_u]]].
        assert (Htc_p : ctx_top_closed (S k) (c_ctx_erase gb))
          by (eapply ctx_top_closed_alpha; [apply ctx_alpha_eq_sym; exact Hgb_eq | apply ctx_top_closed_push; [exact Htc | exact Hsc_d | intros ? H; discriminate]]).
        assert (Htop_p : VTrTopCtx env venv ps (S k) (push_binding (c_ctx_erase g) (c_erase dom) None)
                           (push_binding g2 (c_erase dom) None) (vl_push_lam L2 dom'))
          by (eapply VTrTopCtx_push_lam; [exact Htop | exact Hdom_tr | exists u'; exact Hdom_u]).
        destruct (VTrTopCtx_alpha Hgb_eq Htop_p) as [ga' [_ Htop_gb]].
        destruct (Hchk_b' (S k) ga' (vl_push_lam L2 dom') Htc_p Hsc_b Htop_gb) as [Hsc_bt [body' [bt' [Hbody_tr [Hbt_tr Hbody_bt]]]]].
        split.
        { rewrite Heres; destruct Hsc_d as [Hrd' Hfd'']; destruct Hsc_bt as [Hrbt Hfbt];
          split; cbn [mk_cpi c_erase required_depth expr_has_fvar]; [lia | rewrite Hfd'', Hfbt; reflexivity]. }
        destruct Htop as [_ [_ [_ [_ Hctx2]]]].
        pose proof (VTrCtx_to_VLCtxWF Hctx2) as HwfL2.
        pose proof (VLCtxWF_to_VCtxWF HwfL2) as HG2.
        assert (HG' : VCtxWF venv (List.length ps) (dom' :: vl_ctx L2)) by (split; [exact HG2 | exists u'; exact Hdom_u]).
        destruct (VIsDefEq_isType Hwf HG' Hbody_bt) as [v Hv].
        destruct Hdom_tr as [dom0 [Hdom0 [Td Hdom_eq]]].
        destruct (VIsDefEq_uniq_same Hwf Hinj HG2 Hdom_u (VIsDefEq_refl_r Hdom_eq)) as [ud Hcd].
        assert (Hdom_eq' : VIsDefEq venv (List.length ps) (vl_ctx L2) dom0 dom' (VSort u'))
          by (eapply VDF_defeqDF; [exact (VDF_symm Hcd) | exact Hdom_eq]).
        assert (HwfL0 : VLCtxWF venv (List.length ps) (vl_push_lam L2 dom0))
          by (apply VLCtxWF_push_lam; [exact HwfL2 | exists u'; exact (VIsDefEq_refl_l Hdom_eq')]).
        assert (HwfL' : VLCtxWF venv (List.length ps) (vl_push_lam L2 dom'))
          by (apply VLCtxWF_push_lam; [exact HwfL2 | exists u'; exact Hdom_u]).
        pose proof (VLCtxDefEq_push_lam Hwf HwfL2 (VDF_symm Hdom_eq')) as Hceq.
        pose proof (VTrExpr_defeq_ctx Hves HwfL' HwfL0 Hceq Hbody_tr) as [b0 [Hb0 [Tb0 Hb0_eq]]].
        pose proof (VTrExpr_defeq_ctx Hves HwfL' HwfL0 Hceq Hbt_tr) as [bt0 [Hbt0 [Tbt0 Hbt0_eq]]].
        assert (Hv0 : VHasType venv (List.length ps) (dom0 :: vl_ctx L2) bt' (VSort v))
          by (eapply VIsDefEq_defeqDFC; [exact Hcl | exact (VLCtxDefEq_to_VIsDefEqCtx Hceq) | exact Hv]).
        assert (HG0' : VCtxWF venv (List.length ps) (dom0 :: vl_ctx L2))
          by (split; [exact HG2 | exists u'; exact (VIsDefEq_refl_l Hdom_eq')]).
        destruct (VIsDefEq_uniq_same Hwf Hinj HG0' Hv0 (VIsDefEq_refl_r Hbt0_eq)) as [v0 Hcv0].
        assert (Hbt0_eq' : VIsDefEq venv (List.length ps) (dom0 :: vl_ctx L2) bt0 bt' (VSort v))
          by (eapply VDF_defeqDF; [exact (VDF_symm Hcv0) | exact Hbt0_eq]).
        exists (VLam dom' body'), (VForallE dom' bt'); unfold VTrTyping; split_conj.
        -- exists (VLam dom0 b0); split;
             [ eapply VTrExprS_lam; [exists u'; exact (VIsDefEq_refl_l Hdom_eq') | exact Hdom0 | exact Hb0]
             | exists (VForallE dom0 Tb0); eapply VDF_lamDF; [exact Hdom_eq' | exact Hb0_eq] ].
        -- rewrite Heres; exists (VForallE dom0 bt0); split;
             [ eapply VTrExprS_pi; [exists u'; exact (VIsDefEq_refl_l Hdom_eq') | exists v; exact (VIsDefEq_refl_l Hbt0_eq') | exact Hdom0 | exact Hbt0]
             | exists (VSort (VLIMax u' v)); eapply VDF_forallEDF; [exact Hdom_eq' | exact Hbt0_eq'] ].
        -- eapply VHasType_lam; [exact Hdom_u | exact Hbody_bt].
    + intros k g2 L2 e2' Htc Hsc Htop He2'.
      destruct Hsc as [Hr_l Hf_l]; simpl in Hr_l, Hf_l; apply orb_false_iff in Hf_l as [Hf_d Hf_b].
      assert (Hsc_d : expr_scoped k (c_erase dom)) by (split; [lia | exact Hf_d]).
      assert (Hsc_b : expr_scoped (S k) (c_erase body)) by (split; [lia | exact Hf_b]).
      destruct (VTrExpr_inv_lam He2') as [dom' [body' [[u' Hdom_u] [Hdom_tr [Hbody_tr Heq_lam]]]]].
      assert (Htc_p : ctx_top_closed (S k) (c_ctx_erase gb))
        by (eapply ctx_top_closed_alpha; [apply ctx_alpha_eq_sym; exact Hgb_eq | apply ctx_top_closed_push; [exact Htc | exact Hsc_d | intros ? H; discriminate]]).
      assert (Htop_p : VTrTopCtx env venv ps (S k) (push_binding (c_ctx_erase g) (c_erase dom) None)
                         (push_binding g2 (c_erase dom) None) (vl_push_lam L2 dom'))
        by (eapply VTrTopCtx_push_lam; [exact Htop | exact Hdom_tr | exists u'; exact Hdom_u]).
      destruct (VTrTopCtx_alpha Hgb_eq Htop_p) as [ga' [_ Htop_gb]].
      destruct (Hnochk_b (S k) ga' (vl_push_lam L2 dom') body' Htc_p Hsc_b Htop_gb Hbody_tr)
        as [Hsc_bt [bt' [Hbt_tr Hbody_bt]]].
      split.
      { rewrite Heres; destruct Hsc_d as [Hrd' Hfd'']; destruct Hsc_bt as [Hrbt Hfbt];
        split; cbn [mk_cpi c_erase required_depth expr_has_fvar]; [lia | rewrite Hfd'', Hfbt; reflexivity]. }
      destruct Htop as [_ [_ [_ [_ Hctx2]]]].
      pose proof (VTrCtx_to_VLCtxWF Hctx2) as HwfL2.
      pose proof (VLCtxWF_to_VCtxWF HwfL2) as HG2.
      assert (HG' : VCtxWF venv (List.length ps) (dom' :: vl_ctx L2)) by (split; [exact HG2 | exists u'; exact Hdom_u]).
      destruct (VIsDefEq_isType Hwf HG' Hbody_bt) as [v Hv].
      destruct Hdom_tr as [dom0 [Hdom0 [Td Hdom_eq]]].
      destruct (VIsDefEq_uniq_same Hwf Hinj HG2 Hdom_u (VIsDefEq_refl_r Hdom_eq)) as [ud Hcd].
      assert (Hdom_eq' : VIsDefEq venv (List.length ps) (vl_ctx L2) dom0 dom' (VSort u'))
        by (eapply VDF_defeqDF; [exact (VDF_symm Hcd) | exact Hdom_eq]).
      assert (HwfL0 : VLCtxWF venv (List.length ps) (vl_push_lam L2 dom0))
        by (apply VLCtxWF_push_lam; [exact HwfL2 | exists u'; exact (VIsDefEq_refl_l Hdom_eq')]).
      assert (HwfL' : VLCtxWF venv (List.length ps) (vl_push_lam L2 dom'))
        by (apply VLCtxWF_push_lam; [exact HwfL2 | exists u'; exact Hdom_u]).
      pose proof (VLCtxDefEq_push_lam Hwf HwfL2 (VDF_symm Hdom_eq')) as Hceq.
      pose proof (VTrExpr_defeq_ctx Hves HwfL' HwfL0 Hceq Hbt_tr) as [bt0 [Hbt0 [Tbt0 Hbt0_eq]]].
      assert (Hv0 : VHasType venv (List.length ps) (dom0 :: vl_ctx L2) bt' (VSort v))
        by (eapply VIsDefEq_defeqDFC; [exact Hcl | exact (VLCtxDefEq_to_VIsDefEqCtx Hceq) | exact Hv]).
      assert (HG0' : VCtxWF venv (List.length ps) (dom0 :: vl_ctx L2))
        by (split; [exact HG2 | exists u'; exact (VIsDefEq_refl_l Hdom_eq')]).
      destruct (VIsDefEq_uniq_same Hwf Hinj HG0' Hv0 (VIsDefEq_refl_r Hbt0_eq)) as [v0 Hcv0].
      assert (Hbt0_eq' : VIsDefEq venv (List.length ps) (dom0 :: vl_ctx L2) bt0 bt' (VSort v))
        by (eapply VDF_defeqDF; [exact (VDF_symm Hcv0) | exact Hbt0_eq]).
      exists (VForallE dom' bt'); split.
      * rewrite Heres; exists (VForallE dom0 bt0); split;
          [ eapply VTrExprS_pi; [exists u'; exact (VIsDefEq_refl_l Hdom_eq') | exists v; exact (VIsDefEq_refl_l Hbt0_eq') | exact Hdom0 | exact Hbt0]
          | exists (VSort (VLIMax u' v)); eapply VDF_forallEDF; [exact Hdom_eq' | exact Hbt0_eq'] ].
      * eapply VIsDefEqU_hasType_r; [exact Hwf | exact Hinj | exact HG2 | eapply VHasType_lam; [exact Hdom_u | exact Hbody_bt] | exact Heq_lam].
  - (* CPi *)
    destruct Hwe0 as [[_ [Hld Hlb]] [[_ [Hfd Hfb]] [[_ [Hpd Hpb]] [_ [Hdd Hdb]]]]].
    assert (Hwdom : c_wf a0 dom) by (repeat split; assumption).
    assert (Hwb : c_wf a0 body) by (repeat split; assumption).
    assert (Hmode_d : checking = true \/ ExprWT env venv ps (c_ctx_erase g) (c_erase dom))
      by (destruct Hmode as [Hct | Hwt]; [left; exact Hct | right; exact (proj1 (ExprWT_pi_inv Hves Hfg Hwt))]).
    destruct (c_infer_step lookup env nat_r str_r rec fuel ps checking g dom s0) as [[dt0| |] st1] eqn:Hdt0;
      try discriminate.
    destruct (IHA checking g a0 c0 s0 dt0 st1 Hst0 Hcg0 Hwdom Hmode_d Hdt0)
      as [a1 [c1 [Ha1 [Hc1 [Hst1 [Hwdt0 [Hchk_d Hnochk_d]]]]]]].
    destruct (cm_whnf rec g dt0 st1) as [[dt| |] st2] eqn:Hwdt; try discriminate.
    destruct (cms_whnf Hrec Hst1 (c_ctx_wf_mono Ha1 Hc1 Hcg0) Hwdt0 Hwdt)
      as [a2 [c2 [Ha2 [Hc2 [Hst2 [_ Hws_dt]]]]]].
    destruct dt as [| | |? u0| | | | | | | |]; try discriminate.
    assert (Ha02 : amap_extends a0 a2) by (eapply amap_extends_trans; eassumption).
    assert (Hc02 : cmap_extends c0 c2) by (eapply cmap_extends_trans; eassumption).
    assert (Hlive_gb : exists L', VTrCtx env venv ps (push_binding (c_ctx_erase g) (c_erase dom) None) L').
    { destruct Hcg0 as [_ [_ [_ [L HL]]]].
      destruct Hmode as [Hct | Hwt].
      - destruct (Hchk_d Hct) as [Hsc0_d Hchk_d'].
        destruct (Hchk_d' _ _ _ (ctx_top_closed_full Hfg HL) Hsc0_d (VTrTopCtx_full Hfg HL))
          as [Hsc_dt0 [dom' [dt' [Hdom_tr [Hdt0_tr Hdom_dt]]]]].
        destruct (Hws_dt _ _ _ dt' (ctx_top_closed_full Hfg HL) Hsc_dt0 (VTrTopCtx_full Hfg HL) Hdt0_tr) as [_ Hdt_tr].
        destruct (VTrExpr_inv_sort Hdt_tr) as [u' [_ [_ Hu_eq]]].
        exists (vl_push_lam L dom'); eapply VTrCtx_push_lam; [exact HL | exact Hdom_tr | exists u'].
        eapply VHasType_conv_U; [exact Hwf | exact Hinj | exact (VTrCtx_to_VCtxWF HL) | exact Hdom_dt | apply VIsDefEqU_symm; exact Hu_eq].
      - destruct (ExprWT_pi_inv Hves Hfg Hwt) as [_ [Hpush _]]. exact (Hpush L HL). }
    pose proof (c_push_binding_sound Hst2 (c_ctx_wf_mono Ha02 Hc02 Hcg0) (c_wf_mono Ha02 Hwdom)
                  (val := None) I Hlive_gb) as Hpb_s.
    destruct (c_push_binding g dom None st2) as [rgb st3].
    destruct Hpb_s as [gb [a3 [c3 [Hrgb [Ha3 [Hc3 [Hst3 [Hcg3 Hgb_eq]]]]]]]]; subst rgb.
    assert (Ha03 : amap_extends a0 a3) by (eapply amap_extends_trans; eassumption).
    assert (Hc03 : cmap_extends c0 c3) by (eapply cmap_extends_trans; eassumption).
    assert (Hmode_b : checking = true \/ ExprWT env venv ps (c_ctx_erase gb) (c_erase body)).
    { destruct Hmode as [Hct | Hwt]; [left; exact Hct | right].
      destruct (ExprWT_pi_inv Hves Hfg Hwt) as [_ [_ Hwt_b]].
      eapply ExprWT_alpha; [apply ctx_alpha_eq_sym; exact Hgb_eq | apply expr_eqb_refl | exact Hwt_b]. }
    destruct (c_infer_step lookup env nat_r str_r rec fuel ps checking gb body st3) as [[bt0| |] st4] eqn:Hbt0;
      try discriminate.
    destruct (IHB checking gb a3 c3 st3 bt0 st4 Hst3 Hcg3 (c_wf_mono Ha03 Hwb) Hmode_b Hbt0)
      as [a4 [c4 [Ha4 [Hc4 [Hst4 [Hwbt0 [Hchk_b Hnochk_b]]]]]]].
    destruct (cm_whnf rec gb bt0 st4) as [[bt| |] st5] eqn:Hwbt; try discriminate.
    destruct (cms_whnf Hrec Hst4 (c_ctx_wf_mono Ha4 Hc4 Hcg3) Hwbt0 Hwbt)
      as [a5 [c5 [Ha5 [Hc5 [Hst5 [_ Hws_bt]]]]]].
    destruct bt as [| | |? v0| | | | | | | |]; try discriminate.
    inversion Hcomp; subst ty0 st5; clear Hcomp.
    exists a5, c5; split_conj;
      [ eapply amap_extends_trans; [exact Ha03 | eapply amap_extends_trans; eassumption]
      | eapply cmap_extends_trans; [exact Hc03 | eapply cmap_extends_trans; eassumption]
      | exact Hst5 | apply c_wf_mk_csort | |].
    + intro Hct.
      destruct (Hchk_d Hct) as [Hsc0_d Hchk_d'].
      destruct (Hchk_b Hct) as [Hsc0_b Hchk_b'].
      assert (Hlen_gb : List.length (bound_context (c_ctx_erase gb)) = S (List.length (bound_context (c_ctx_erase g))))
        by (rewrite (Forall2_length (proj1 Hgb_eq)); reflexivity).
      split.
      * destruct Hsc0_d as [Hrd Hfd']; destruct Hsc0_b as [Hrb Hfb']; rewrite Hlen_gb in Hrb;
        split; cbn [c_erase required_depth expr_has_fvar]; [lia | rewrite Hfd', Hfb'; reflexivity].
      * intros k g2 L2 Htc Hsc Htop.
        destruct Hsc as [Hr_p Hf_p]; simpl in Hr_p, Hf_p; apply orb_false_iff in Hf_p as [Hf_d Hf_b].
        assert (Hsc_d : expr_scoped k (c_erase dom)) by (split; [lia | exact Hf_d]).
        assert (Hsc_b : expr_scoped (S k) (c_erase body)) by (split; [lia | exact Hf_b]).
        split; [split; [simpl; lia | reflexivity] |].
        destruct (Hchk_d' k g2 L2 Htc Hsc_d Htop) as [Hsc_dt0 [dom' [dt' [Hdom_tr [Hdt0_tr Hdom_dt]]]]].
        destruct (Hws_dt k g2 L2 dt' Htc Hsc_dt0 Htop Hdt0_tr) as [_ Hdt_tr].
        destruct (VTrExpr_inv_sort Hdt_tr) as [u' [Hu0' [Hu0_wf Hu_eq]]].
        destruct Htop as [Hfg' [Hkle' [Hfg2' [Hbase' Hctx2]]]].
        assert (Htop' : VTrTopCtx env venv ps k (c_ctx_erase g) g2 L2) by (unfold VTrTopCtx; split_conj; assumption).
        pose proof (VTrCtx_to_VLCtxWF Hctx2) as HwfL2.
        pose proof (VLCtxWF_to_VCtxWF HwfL2) as HG2.
        assert (Hdom_u : VHasType venv (List.length ps) (vl_ctx L2) dom' (VSort u'))
          by (eapply VHasType_conv_U; [exact Hwf | exact Hinj | exact HG2 | exact Hdom_dt | apply VIsDefEqU_symm; exact Hu_eq]).
        assert (Htc_p : ctx_top_closed (S k) (c_ctx_erase gb))
          by (eapply ctx_top_closed_alpha; [apply ctx_alpha_eq_sym; exact Hgb_eq | apply ctx_top_closed_push; [exact Htc | exact Hsc_d | intros ? H; discriminate]]).
        assert (Htop_p : VTrTopCtx env venv ps (S k) (push_binding (c_ctx_erase g) (c_erase dom) None)
                           (push_binding g2 (c_erase dom) None) (vl_push_lam L2 dom'))
          by (eapply VTrTopCtx_push_lam; [exact Htop' | exact Hdom_tr | exists u'; exact Hdom_u]).
        destruct (VTrTopCtx_alpha Hgb_eq Htop_p) as [ga' [_ Htop_gb]].
        destruct (Hchk_b' (S k) ga' (vl_push_lam L2 dom') Htc_p Hsc_b Htop_gb) as [Hsc_bt0 [body' [bt' [Hbody_tr [Hbt0_tr Hbody_bt]]]]].
        destruct (Hws_bt (S k) ga' (vl_push_lam L2 dom') bt' Htc_p Hsc_bt0 Htop_gb Hbt0_tr) as [_ Hbt_tr].
        destruct (VTrExpr_inv_sort Hbt_tr) as [v' [Hv0' [Hv0_wf Hv_eq]]].
        assert (HG' : VCtxWF venv (List.length ps) (dom' :: vl_ctx L2)) by (split; [exact HG2 | exists u'; exact Hdom_u]).
        assert (Hbody_v : VHasType venv (List.length ps) (dom' :: vl_ctx L2) body' (VSort v'))
          by (eapply VHasType_conv_U; [exact Hwf | exact Hinj | exact HG' | exact Hbody_bt | apply VIsDefEqU_symm; exact Hv_eq]).
        destruct Hdom_tr as [dom0 [Hdom0 [Td Hdom_eq]]].
        destruct (VIsDefEq_uniq_same Hwf Hinj HG2 Hdom_u (VIsDefEq_refl_r Hdom_eq)) as [ud Hcd].
        assert (Hdom_eq' : VIsDefEq venv (List.length ps) (vl_ctx L2) dom0 dom' (VSort u'))
          by (eapply VDF_defeqDF; [exact (VDF_symm Hcd) | exact Hdom_eq]).
        assert (HwfL0 : VLCtxWF venv (List.length ps) (vl_push_lam L2 dom0))
          by (apply VLCtxWF_push_lam; [exact HwfL2 | exists u'; exact (VIsDefEq_refl_l Hdom_eq')]).
        assert (HwfL' : VLCtxWF venv (List.length ps) (vl_push_lam L2 dom'))
          by (apply VLCtxWF_push_lam; [exact HwfL2 | exists u'; exact Hdom_u]).
        pose proof (VLCtxDefEq_push_lam Hwf HwfL2 (VDF_symm Hdom_eq')) as Hceq.
        pose proof (VTrExpr_defeq_ctx Hves HwfL' HwfL0 Hceq Hbody_tr) as [b0 [Hb0 [Tb0 Hb0_eq]]].
        assert (Hbody_v0 : VHasType venv (List.length ps) (dom0 :: vl_ctx L2) body' (VSort v'))
          by (eapply VIsDefEq_defeqDFC; [exact Hcl | exact (VLCtxDefEq_to_VIsDefEqCtx Hceq) | exact Hbody_v]).
        assert (HG0' : VCtxWF venv (List.length ps) (dom0 :: vl_ctx L2))
          by (split; [exact HG2 | exists u'; exact (VIsDefEq_refl_l Hdom_eq')]).
        destruct (VIsDefEq_uniq_same Hwf Hinj HG0' Hbody_v0 (VIsDefEq_refl_r Hb0_eq)) as [vb0 Hcb0].
        assert (Hb0_eq' : VIsDefEq venv (List.length ps) (dom0 :: vl_ctx L2) b0 body' (VSort v'))
          by (eapply VDF_defeqDF; [exact (VDF_symm Hcb0) | exact Hb0_eq]).
        exists (VForallE dom' body'), (VSort (VLIMax u' v')); unfold VTrTyping; split_conj.
        -- exists (VForallE dom0 b0); split;
             [ eapply VTrExprS_pi; [exists u'; exact (VIsDefEq_refl_l Hdom_eq') | exists v'; exact (VIsDefEq_refl_l Hb0_eq') | exact Hdom0 | exact Hb0]
             | exists (VSort (VLIMax u' v')); eapply VDF_forallEDF; [exact Hdom_eq' | exact Hb0_eq'] ].
        -- apply VTrExprS_to_VTrExpr; constructor; unfold TrLevel; simpl; rewrite Hu0', Hv0'; reflexivity.
        -- eapply VHasType_forallE; [exact Hdom_u | exact Hbody_v].
    + intros k g2 L2 e2' Htc Hsc Htop He2'.
      destruct Hsc as [Hr_p Hf_p]; simpl in Hr_p, Hf_p; apply orb_false_iff in Hf_p as [Hf_d Hf_b].
      assert (Hsc_d : expr_scoped k (c_erase dom)) by (split; [lia | exact Hf_d]).
      assert (Hsc_b : expr_scoped (S k) (c_erase body)) by (split; [lia | exact Hf_b]).
      split; [split; [simpl; lia | reflexivity] |].
      destruct (VTrExpr_inv_pi He2') as [dom' [body' [_ [_ [Hdom_tr [Hbody_tr Heq_pi]]]]]].
      destruct (Hnochk_d k g2 L2 dom' Htc Hsc_d Htop Hdom_tr) as [Hsc_dt0 [dt' [Hdt0_tr Hdom_dt]]].
      destruct (Hws_dt k g2 L2 dt' Htc Hsc_dt0 Htop Hdt0_tr) as [_ Hdt_tr].
      destruct (VTrExpr_inv_sort Hdt_tr) as [u' [Hu0' [Hu0_wf Hu_eq]]].
      destruct Htop as [Hfg' [Hkle' [Hfg2' [Hbase' Hctx2]]]].
      assert (Htop' : VTrTopCtx env venv ps k (c_ctx_erase g) g2 L2) by (unfold VTrTopCtx; split_conj; assumption).
      pose proof (VLCtxWF_to_VCtxWF (VTrCtx_to_VLCtxWF Hctx2)) as HG2.
      assert (Hdom_u : VHasType venv (List.length ps) (vl_ctx L2) dom' (VSort u'))
        by (eapply VHasType_conv_U; [exact Hwf | exact Hinj | exact HG2 | exact Hdom_dt | apply VIsDefEqU_symm; exact Hu_eq]).
      assert (Htc_p : ctx_top_closed (S k) (c_ctx_erase gb))
        by (eapply ctx_top_closed_alpha; [apply ctx_alpha_eq_sym; exact Hgb_eq | apply ctx_top_closed_push; [exact Htc | exact Hsc_d | intros ? H; discriminate]]).
      assert (Htop_p : VTrTopCtx env venv ps (S k) (push_binding (c_ctx_erase g) (c_erase dom) None)
                         (push_binding g2 (c_erase dom) None) (vl_push_lam L2 dom'))
        by (eapply VTrTopCtx_push_lam; [exact Htop' | exact Hdom_tr | exists u'; exact Hdom_u]).
      destruct (VTrTopCtx_alpha Hgb_eq Htop_p) as [ga' [_ Htop_gb]].
      destruct (Hnochk_b (S k) ga' (vl_push_lam L2 dom') body' Htc_p Hsc_b Htop_gb Hbody_tr)
        as [Hsc_bt0 [bt' [Hbt0_tr Hbody_bt]]].
      destruct (Hws_bt (S k) ga' (vl_push_lam L2 dom') bt' Htc_p Hsc_bt0 Htop_gb Hbt0_tr) as [_ Hbt_tr].
      destruct (VTrExpr_inv_sort Hbt_tr) as [v' [Hv0' [Hv0_wf Hv_eq]]].
      assert (HG' : VCtxWF venv (List.length ps) (dom' :: vl_ctx L2)) by (split; [exact HG2 | exists u'; exact Hdom_u]).
      assert (Hbody_v : VHasType venv (List.length ps) (dom' :: vl_ctx L2) body' (VSort v'))
        by (eapply VHasType_conv_U; [exact Hwf | exact Hinj | exact HG' | exact Hbody_bt | apply VIsDefEqU_symm; exact Hv_eq]).
      exists (VSort (VLIMax u' v')); split.
      * apply VTrExprS_to_VTrExpr; constructor; unfold TrLevel; simpl; rewrite Hu0', Hv0'; reflexivity.
      * eapply VIsDefEqU_hasType_r; [exact Hwf | exact Hinj | exact HG2 | eapply VHasType_forallE; [exact Hdom_u | exact Hbody_v] | exact Heq_pi].
  - (* CLet *)
    destruct Hwe0 as [[_ [Hlt [Hlv Hlb]]] [[_ [Hft [Hfv Hfb]]] [[_ [Hpt [Hpv Hpb]]] [_ [Hdt [Hdv Hdb]]]]]].
    assert (HwtyA : c_wf a0 tyA) by (repeat split; assumption).
    assert (Hwval : c_wf a0 val) by (repeat split; assumption).
    assert (Hwb : c_wf a0 body) by (repeat split; assumption).
    assert (Hlet_step : exists a1 c1 st1,
      amap_extends a0 a1 /\ cmap_extends c0 c1 /\
      CStateSound env venv ps lookup nat_r str_r bool_r a1 c1 st1 /\
      (checking = true ->
         expr_scoped (List.length (bound_context (c_ctx_erase g))) (c_erase tyA) /\
         expr_scoped (List.length (bound_context (c_ctx_erase g))) (c_erase val) /\
         forall k g2 L2,
           ctx_top_closed k (c_ctx_erase g) ->
           expr_scoped k (c_erase tyA) ->
           expr_scoped k (c_erase val) ->
           VTrTopCtx env venv ps k (c_ctx_erase g) g2 L2 ->
           exists tyA' val' u',
             VTrExpr env venv ps L2 (c_erase tyA) tyA' /\
             VTrExpr env venv ps L2 (c_erase val) val' /\
             VHasType venv (List.length ps) (vl_ctx L2) tyA' (VSort u') /\
             VHasType venv (List.length ps) (vl_ctx L2) val' tyA') /\
      (gb <-- c_push_binding g tyA (Some val) ;;
       bt <-- c_infer_step lookup env nat_r str_r rec fuel ps checking gb body ;;
       c_id_op (cm_instantiate_id bt val)) st1 = (Accept ty0, s1)).
    { destruct checking.
      - destruct (c_infer_step lookup env nat_r str_r rec fuel ps true g tyA s0) as [[st_t| |] st1] eqn:Hst_t;
          try discriminate.
        destruct (IHA true g a0 c0 s0 st_t st1 Hst0 Hcg0 HwtyA (or_introl eq_refl) Hst_t)
          as [a1 [c1 [Ha1 [Hc1 [Hst1 [Hwst_t [Hchk_t _]]]]]]].
        destruct (cm_whnf rec g st_t st1) as [[sw| |] st2] eqn:Hsw; try discriminate.
        destruct (cms_whnf Hrec Hst1 (c_ctx_wf_mono Ha1 Hc1 Hcg0) Hwst_t Hsw)
          as [a2 [c2 [Ha2 [Hc2 [Hst2 [_ Hws_t]]]]]].
        destruct sw as [| | |? u0| | | | | | | |]; try discriminate.
        assert (Ha02 : amap_extends a0 a2) by (eapply amap_extends_trans; eassumption).
        assert (Hc02 : cmap_extends c0 c2) by (eapply cmap_extends_trans; eassumption).
        destruct (c_infer_step lookup env nat_r str_r rec fuel ps true g val st2) as [[vt| |] st3] eqn:Hvt;
          try discriminate.
        destruct (IHv true g a2 c2 st2 vt st3 Hst2 (c_ctx_wf_mono Ha02 Hc02 Hcg0) (c_wf_mono Ha02 Hwval)
                    (or_introl eq_refl) Hvt)
          as [a3 [c3 [Ha3 [Hc3 [Hst3 [Hwvt [Hchk_v _]]]]]]].
        assert (Ha03 : amap_extends a0 a3) by (eapply amap_extends_trans; eassumption).
        assert (Hc03 : cmap_extends c0 c3) by (eapply cmap_extends_trans; eassumption).
        destruct (cm_defeq rec g vt tyA st3) as [[ok| |] st4] eqn:Hok; try discriminate.
        pose proof (proj2 (ExprWT_infer_chk Hfg (Hchk_v eq_refl))) as Hwt_vt.
        pose proof (proj1 (ExprWT_infer_chk Hfg (Hchk_t eq_refl))) as Hwt_tyA.
        destruct (cms_defeq Hrec Hst3 (c_ctx_wf_mono Ha03 Hc03 Hcg0) Hwvt (c_wf_mono Ha03 HwtyA) Hwt_vt Hwt_tyA Hok)
          as [a4 [c4 [Ha4 [Hc4 [Hst4 Hdeq_vt]]]]].
        destruct ok; [|discriminate].
        exists a4, c4, st4; split_conj;
          [ eapply amap_extends_trans; [exact Ha03 | exact Ha4]
          | eapply cmap_extends_trans; [exact Hc03 | exact Hc4]
          | exact Hst4 | | exact Hcomp].
        intros _. destruct (Hchk_t eq_refl) as [Hsc0_t Hchk_t']; destruct (Hchk_v eq_refl) as [Hsc0_v Hchk_v'].
        split_conj; [exact Hsc0_t | exact Hsc0_v |].
        intros k g2 L2 Htc Hsc_t Hsc_v Htop.
        destruct (Hchk_t' k g2 L2 Htc Hsc_t Htop) as [Hsc_st [tyA' [stt' [HtyA_tr [Hstt_tr HtyA_st]]]]].
        destruct (Hws_t k g2 L2 stt' Htc Hsc_st Htop Hstt_tr) as [_ Hsw_tr].
        destruct (VTrExpr_inv_sort Hsw_tr) as [u' [_ [_ Hu_eq]]].
        destruct (Hchk_v' k g2 L2 Htc Hsc_v Htop) as [Hsc_vt [val' [vt' [Hval_tr [Hvt_tr Hval_vt]]]]].
        pose proof (Hdeq_vt eq_refl k g2 L2 vt' tyA' Htc Hsc_vt Hsc_t Htop Hvt_tr HtyA_tr) as Hvt_tyA.
        destruct Htop as [_ [_ [_ [_ Hctx2]]]].
        pose proof (VTrCtx_to_VCtxWF Hctx2) as HG2.
        exists tyA', val', u'; split_conj; [exact HtyA_tr | exact Hval_tr | |].
        -- eapply VHasType_conv_U; [exact Hwf | exact Hinj | exact HG2 | exact HtyA_st | apply VIsDefEqU_symm; exact Hu_eq].
        -- eapply VHasType_conv_U; [exact Hwf | exact Hinj | exact HG2 | exact Hval_vt | exact Hvt_tyA].
      - exists a0, c0, s0; split_conj;
          [apply amap_extends_refl | apply cmap_extends_refl | exact Hst0 | intro H; discriminate | exact Hcomp]. }
    destruct Hlet_step as [a1 [c1 [st1 [Ha1 [Hc1 [Hst1 [Hlet_ok Hrest]]]]]]].
    unfold c_bind in Hrest.
    assert (Hlive_gb : exists L', VTrCtx env venv ps (push_binding (c_ctx_erase g) (c_erase tyA) (Some (c_erase val))) L').
    { destruct Hcg0 as [_ [_ [_ [L HL]]]].
      destruct Hmode as [Hct | Hwt].
      - destruct (Hlet_ok Hct) as [Hsc0_t [Hsc0_v Hlet_s]].
        destruct (Hlet_s _ _ _ (ctx_top_closed_full Hfg HL) Hsc0_t Hsc0_v (VTrTopCtx_full Hfg HL))
          as [tyA' [val' [_ [HtyA_tr [Hval_tr [_ Hval_tyA]]]]]].
        exists (vl_push_let L tyA' val'); eapply VTrCtx_push_let; assumption.
      - destruct (ExprWT_let_inv Hves Hfg Hwt) as [_ [_ [Hpush _]]]. exact (Hpush L HL). }
    pose proof (c_push_binding_sound Hst1 (c_ctx_wf_mono Ha1 Hc1 Hcg0) (c_wf_mono Ha1 HwtyA)
                  (val := Some val) (c_wf_mono Ha1 Hwval) Hlive_gb) as Hpb_s.
    destruct (c_push_binding g tyA (Some val) st1) as [rgb st2].
    destruct Hpb_s as [gb [a2 [c2 [Hrgb [Ha2 [Hc2 [Hst2 [Hcg2 Hgb_eq]]]]]]]]; subst rgb.
    assert (Ha02 : amap_extends a0 a2) by (eapply amap_extends_trans; eassumption).
    assert (Hc02 : cmap_extends c0 c2) by (eapply cmap_extends_trans; eassumption).
    assert (Hmode_b : checking = true \/ ExprWT env venv ps (c_ctx_erase gb) (c_erase body)).
    { destruct Hmode as [Hct | Hwt]; [left; exact Hct | right].
      destruct (ExprWT_let_inv Hves Hfg Hwt) as [_ [_ [_ Hwt_b]]].
      eapply ExprWT_alpha; [apply ctx_alpha_eq_sym; exact Hgb_eq | apply expr_eqb_refl | exact Hwt_b]. }
    destruct (c_infer_step lookup env nat_r str_r rec fuel ps checking gb body st2) as [[bt| |] st3] eqn:Hbt;
      try discriminate.
    destruct (IHb checking gb a2 c2 st2 bt st3 Hst2 Hcg2 (c_wf_mono Ha02 Hwb) Hmode_b Hbt)
      as [a3 [c3 [Ha3 [Hc3 [Hst3 [Hwbt [Hchk_b Hnochk_b]]]]]]].
    assert (Ha03 : amap_extends a0 a3) by (eapply amap_extends_trans; eassumption).
    assert (Hc03 : cmap_extends c0 c3) by (eapply cmap_extends_trans; eassumption).
    pose proof (c_id_op_sound Hst3
      (f := cm_instantiate_id bt val)
      (P := fun a' r => c_wf a' r /\ expr_eqb (c_erase r) (instantiate (c_erase bt) (c_erase val)) = true)
      (fun nid Hfr => cm_instantiate_id_sound Hfr (c_wf_mono Ha03 Hwval) Hwbt)) as Hi.
    destruct (c_id_op (cm_instantiate_id bt val) st3) as [rt st4].
    destruct Hi as [res [a4 [Hrt [Ha4 [Hst4 [Hwres Heqres]]]]]]; subst rt.
    inversion Hrest; subst ty0 st4; clear Hrest.
    exists a4, c3; split_conj;
      [ eapply amap_extends_trans; [exact Ha03 | exact Ha4]
      | exact Hc03 | exact Hst4 | exact Hwres | |].
    + intro Hct.
      destruct (Hlet_ok Hct) as [Hsc0_t [Hsc0_v Hlet_s]].
      destruct (Hchk_b Hct) as [Hsc0_b Hchk_b'].
      assert (Hlen_gb : List.length (bound_context (c_ctx_erase gb)) = S (List.length (bound_context (c_ctx_erase g))))
        by (rewrite (Forall2_length (proj1 Hgb_eq)); reflexivity).
      split.
      * destruct Hsc0_t as [Hrt' Hft']; destruct Hsc0_v as [Hrv' Hfv']; destruct Hsc0_b as [Hrb' Hfb'];
        rewrite Hlen_gb in Hrb'; split; cbn [c_erase required_depth expr_has_fvar]; [lia | rewrite Hft', Hfv', Hfb'; reflexivity].
      * intros k g2 L2 Htc Hsc Htop.
        destruct Hsc as [Hr_l Hf_l]; simpl in Hr_l, Hf_l;
          apply orb_false_iff in Hf_l as [Hf1 Hf_b]; apply orb_false_iff in Hf1 as [Hf_t Hf_v].
        assert (Hsc_t : expr_scoped k (c_erase tyA)) by (split; [lia | exact Hf_t]).
        assert (Hsc_v : expr_scoped k (c_erase val)) by (split; [lia | exact Hf_v]).
        assert (Hsc_b : expr_scoped (S k) (c_erase body)) by (split; [lia | exact Hf_b]).
        destruct (Hlet_s k g2 L2 Htc Hsc_t Hsc_v Htop) as [tyA' [val' [u' [HtyA_tr [Hval_tr [HtyA_u Hval_tyA]]]]]].
        assert (Htc_p : ctx_top_closed (S k) (c_ctx_erase gb))
          by (eapply ctx_top_closed_alpha; [apply ctx_alpha_eq_sym; exact Hgb_eq | apply ctx_top_closed_push; [exact Htc | exact Hsc_t | intros ? Hv_e; inversion Hv_e; subst; exact Hsc_v]]).
        assert (Htop_p : VTrTopCtx env venv ps (S k) (push_binding (c_ctx_erase g) (c_erase tyA) (Some (c_erase val)))
                           (push_binding g2 (c_erase tyA) (Some (c_erase val))) (vl_push_let L2 tyA' val'))
          by (eapply VTrTopCtx_push_let; [exact Htop | exact HtyA_tr | exact Hval_tr | exact Hval_tyA]).
        destruct (VTrTopCtx_alpha Hgb_eq Htop_p) as [ga' [_ Htop_gb]].
        destruct (Hchk_b' (S k) ga' (vl_push_let L2 tyA' val') Htc_p Hsc_b Htop_gb) as [Hsc_bt [body' [bt' [Hbody_tr [Hbt_tr Hbody_bt]]]]].
        split; [eapply expr_scoped_expr_eqb; [apply expr_eqb_sym; exact Heqres | apply expr_scoped_instantiate; assumption] |].
        destruct Htop as [_ [_ [_ [_ Hctx2]]]].
        pose proof (VTrCtx_to_VLCtxWF Hctx2) as HwfL2.
        pose proof (VLCtxWF_to_VCtxWF HwfL2) as HG2.
        destruct HtyA_tr as [tyA0 [HtyA0 [TA0 HtyA_eq]]].
        destruct Hval_tr as [val0 [Hval0 [Tv0 Hval_eq]]].
        destruct (VIsDefEq_uniq_same Hwf Hinj HG2 HtyA_u (VIsDefEq_refl_r HtyA_eq)) as [uA0 HcA0].
        assert (HtyA_eq' : VIsDefEq venv (List.length ps) (vl_ctx L2) tyA0 tyA' (VSort u'))
          by (eapply VDF_defeqDF; [exact (VDF_symm HcA0) | exact HtyA_eq]).
        destruct (VIsDefEq_uniq_same Hwf Hinj HG2 Hval_tyA (VIsDefEq_refl_r Hval_eq)) as [uv0 Hcv0].
        assert (Hval_eq' : VIsDefEq venv (List.length ps) (vl_ctx L2) val0 val' tyA')
          by (eapply VDF_defeqDF; [exact (VDF_symm Hcv0) | exact Hval_eq]).
        assert (Hval0_tyA0 : VHasType venv (List.length ps) (vl_ctx L2) val0 tyA0)
          by (eapply VDF_defeqDF; [exact (VDF_symm HtyA_eq') | exact (VIsDefEq_refl_l Hval_eq')]).
        assert (HwfL' : VLCtxWF venv (List.length ps) (vl_push_let L2 tyA' val'))
          by (apply VLCtxWF_push_let; assumption).
        assert (HwfL0 : VLCtxWF venv (List.length ps) (vl_push_let L2 tyA0 val0))
          by (apply VLCtxWF_push_let; assumption).
        assert (Hceq : VLCtxDefEq venv (List.length ps) (vl_push_let L2 tyA' val') (vl_push_let L2 tyA0 val0)).
        { destruct (VLCtxDefEq_refl Hwf HwfL2) as [Hn [Hf Hb]].
          repeat split; simpl; auto.
          econstructor; [exact Hb | exact (VDF_symm HtyA_eq') | exact (VDF_symm Hval_eq')]. }
        pose proof (VTrExpr_defeq_ctx Hves HwfL' HwfL0 Hceq Hbody_tr) as [b0 [Hb0 Hb0_eq]].
        exists body', bt'; unfold VTrTyping; split_conj.
        -- exists b0; split; [eapply VTrExprS_let; eassumption | exact Hb0_eq].
        -- eapply VTrExpr_expr_eqb_transfer; [apply expr_eqb_sym; exact Heqres |].
           eapply VTrExpr_instantiate_let;
             [ exact Hves | exact HwfL2 | exact Hval_tyA
             | exists val0; split; [exact Hval0 | exists tyA'; exact Hval_eq']
             | exact Hbt_tr ].
        -- exact Hbody_bt.
    + intros k g2 L2 e2' Htc Hsc Htop He2'.
      destruct Hsc as [Hr_l Hf_l]; simpl in Hr_l, Hf_l;
        apply orb_false_iff in Hf_l as [Hf1 Hf_b]; apply orb_false_iff in Hf1 as [Hf_t Hf_v].
      assert (Hsc_t : expr_scoped k (c_erase tyA)) by (split; [lia | exact Hf_t]).
      assert (Hsc_v : expr_scoped k (c_erase val)) by (split; [lia | exact Hf_v]).
      assert (Hsc_b : expr_scoped (S k) (c_erase body)) by (split; [lia | exact Hf_b]).
      destruct (VTrExpr_inv_let He2') as [tyA' [val' [body' [Hvt_ty [HtyA_tr [Hval_tr [Hbody_tr Heq_b]]]]]]].
      assert (Htc_p : ctx_top_closed (S k) (c_ctx_erase gb))
        by (eapply ctx_top_closed_alpha; [apply ctx_alpha_eq_sym; exact Hgb_eq | apply ctx_top_closed_push; [exact Htc | exact Hsc_t | intros ? Hv_e; inversion Hv_e; subst; exact Hsc_v]]).
      assert (Htop_p : VTrTopCtx env venv ps (S k) (push_binding (c_ctx_erase g) (c_erase tyA) (Some (c_erase val)))
                         (push_binding g2 (c_erase tyA) (Some (c_erase val))) (vl_push_let L2 tyA' val'))
        by (eapply VTrTopCtx_push_let; [exact Htop | exact HtyA_tr | exact Hval_tr | exact Hvt_ty]).
      destruct (VTrTopCtx_alpha Hgb_eq Htop_p) as [ga' [_ Htop_gb]].
      destruct (Hnochk_b (S k) ga' (vl_push_let L2 tyA' val') body' Htc_p Hsc_b Htop_gb Hbody_tr)
        as [Hsc_bt [bt' [Hbt_tr Hbody_bt]]].
      split; [eapply expr_scoped_expr_eqb; [apply expr_eqb_sym; exact Heqres | apply expr_scoped_instantiate; assumption] |].
      destruct Htop as [_ [_ [_ [_ Hctx2]]]].
      pose proof (VTrCtx_to_VLCtxWF Hctx2) as HwfL2.
      exists bt'; split.
      * eapply VTrExpr_expr_eqb_transfer; [apply expr_eqb_sym; exact Heqres |].
        eapply VTrExpr_instantiate_let; [exact Hves | exact HwfL2 | exact Hvt_ty | exact Hval_tr | exact Hbt_tr].
      * eapply VIsDefEqU_hasType_r; [exact Hwf | exact Hinj | exact (VLCtxWF_to_VCtxWF HwfL2) | exact Hbody_bt | exact Heq_b].
  - (* CProj *)
    destruct Hwe0 as [[_ Hlv] [[_ Hfv] [[_ Hpv] [_ Hdv]]]].
    assert (Hwval : c_wf a0 val) by (repeat split; assumption).
    rewrite (@c_core_inductive_eq lookup env owner (css_lookup Hst0)) in Hcomp.
    destruct (Checker.core_inductive env owner) as [info|]; [|discriminate].
    destruct checking.
    + exact (c_infer_projection_sound Hrec Hst0 Hcg0 Hwval (or_introl eq_refl) Hcomp).
    + destruct Hmode as [Habs | Hwt]; [discriminate |].
      exact (c_infer_projection_sound (CMethodsSound_inference_only Hrec) Hst0 Hcg0 Hwval
               (or_intror (ExprWT_proj_inv Hwt)) Hcomp).
  - (* CMData *)
    destruct Hwe0 as [[_ Hlb] [[_ Hfb] [[_ Hpb] [_ Hdb]]]].
    assert (Hwb : c_wf a0 body) by (repeat split; assumption).
    assert (Hmode_b : checking = true \/ ExprWT env venv ps (c_ctx_erase g) (c_erase body))
      by (destruct Hmode as [Hct | Hwt]; [left; exact Hct | right; exact (ExprWT_mdata_inv Hwt)]).
    destruct (IHb checking g a0 c0 s0 ty0 s1 Hst0 Hcg0 Hwb Hmode_b Hcomp)
      as [a1 [c1 [Ha1 [Hc1 [Hst1 [Hwty0 [Hchk_b Hnochk_b]]]]]]].
    exists a1, c1; split_conj; [exact Ha1 | exact Hc1 | exact Hst1 | exact Hwty0 | |].
    + intro Hct. destruct (Hchk_b Hct) as [Hsc0 Hchk_b']. split; [exact Hsc0 |].
      intros k g2 L2 Htc Hsc Htop.
      destruct (Hchk_b' k g2 L2 Htc Hsc Htop) as [Hsc_t [e' [ty' [[e0 [He0 Heq]] [Hty_tr Hht]]]]].
      split; [exact Hsc_t | exists e', ty'; unfold VTrTyping; split_conj; [exists e0; split; [constructor; exact He0 | exact Heq] | exact Hty_tr | exact Hht]].
    + intros k g2 L2 e2' Htc Hsc Htop He2'.
      exact (Hnochk_b k g2 L2 e2' Htc Hsc Htop (VTrExpr_inv_mdata He2')).
  - (* CLit *)
    destruct lit as [n|s].
    + destruct nat_r eqn:Hnr; [|discriminate].
      inversion Hcomp; subst ty0 s1; clear Hcomp.
      assert (Hnr_env : Checker.core_nat_ready env = true) by (symmetry; exact (css_nat_r Hst)).
      assert (Hchk_s : InferChkSound env venv ps (c_ctx_erase g) (ELit (LitNat n)) (EConst core_nat_name [])).
      { split; [split; [simpl; lia | reflexivity] |].
        intros k g2 L2 _ _ [_ [_ [_ [_ Hctx2]]]].
        split; [split; [simpl; lia | reflexivity] |].
        pose proof (VLCtxWF_to_VCtxWF (VTrCtx_to_VLCtxWF Hctx2)) as HG2.
        destruct (hp_nat (ves_prims Hves) Hnr_env) as [Hnat_ty _].
        pose proof (VIsDefEq_weak0 (vl_ctx L2) Hcl
          (VIsDefEq_instL (U' := List.length ps) (ls := []) (Forall_nil _) Hnat_ty)) as Hnt'.
        simpl in Hnt'; destruct (VHasType_const_inv Hwf HG2 Hnt') as [ci [Hci [_ Hlen]]].
        assert (Hn_ty : VHasType venv (List.length ps) (vl_ctx L2) (natLit n) vnat_ty)
          by (eapply (@natLit_has_type env); [exact Hcl | exact (ves_prims Hves) | exact Hnr_env]).
        exists (natLit n), vnat_ty; unfold VTrTyping; split_conj;
          [ apply VTrExprS_to_VTrExpr; eapply VTrExprS_natlit; assumption
          | apply VTrExprS_to_VTrExpr; eapply VTrExprS_const; [exact Hci | constructor | simpl in *; lia]
          | exact Hn_ty ]. }
      exists a0, c0; split_conj;
        [apply amap_extends_refl | apply cmap_extends_refl | exact Hst0 | apply c_wf_mk_cconst
        | intro; exact Hchk_s | exact (InferChkSound_to_NoChk Hves Hchk_s)].
    + destruct str_r eqn:Hsr; [|discriminate].
      destruct (c_expand_string s) as [exp| |] eqn:Hexp; try discriminate.
      destruct (c_expand_string_wf a0 Hexp) as [_ Hexp_core].
      inversion Hcomp; subst ty0 s1; clear Hcomp.
      assert (Hsr_env : Checker.core_string_ready env = true) by (symmetry; exact (css_str_r Hst)).
      assert (Hchk_s : InferChkSound env venv ps (c_ctx_erase g) (ELit (LitString s)) (EConst core_string_name [])).
      { split; [split; [simpl; lia | reflexivity] |].
        intros k g2 L2 _ _ [_ [_ [_ [_ Hctx2]]]].
        split; [split; [simpl; lia | reflexivity] |].
        pose proof (VLCtxWF_to_VCtxWF (VTrCtx_to_VLCtxWF Hctx2)) as HG2.
        unfold Checker.core_expand_string in Hexp_core.
        destruct (core_utf8 s) as [cs|] eqn:Hu; [|discriminate].
        assert (Htrs : trStrLit s = Some (VApp (VConst core_string_of_list []) (trCharList cs)))
          by (unfold trStrLit; rewrite Hu; reflexivity).
        destruct (hp_string (ves_prims Hves) Hsr_env) as [_ [Hstr_ty _]].
        pose proof (VIsDefEq_weak0 (vl_ctx L2) Hcl
          (VIsDefEq_instL (U' := List.length ps) (ls := []) (Forall_nil _) Hstr_ty)) as Hst_c.
        simpl in Hst_c; destruct (VHasType_const_inv Hwf HG2 Hst_c) as [ci [Hci [_ Hlen]]].
        assert (Hs_ty : VHasType venv (List.length ps) (vl_ctx L2)
                          (VApp (VConst core_string_of_list []) (trCharList cs)) vstring_ty)
          by (eapply (@trStrLit_has_type env); [exact Hcl | exact (ves_prims Hves) | exact Hsr_env | exact Htrs]).
        exists (VApp (VConst core_string_of_list []) (trCharList cs)), vstring_ty; unfold VTrTyping; split_conj;
          [ apply VTrExprS_to_VTrExpr; eapply VTrExprS_strlit; eassumption
          | apply VTrExprS_to_VTrExpr; eapply VTrExprS_const; [exact Hci | constructor | simpl in *; lia]
          | exact Hs_ty ]. }
      exists a0, c0; split_conj;
        [apply amap_extends_refl | apply cmap_extends_refl | exact Hst0 | apply c_wf_mk_cconst
        | intro; exact Hchk_s | exact (InferChkSound_to_NoChk Hves Hchk_s)].
Qed.

(* ========================================================================= *)
(* 6.5 Cached DefEq & Master Checker Soundness                               *)
(* ========================================================================= *)

Lemma c_defeq_order_cases id1 id2 lo hi :
  c_defeq_order id1 id2 = (lo, hi) ->
  (lo = id1 /\ hi = id2) \/ (lo = id2 /\ hi = id1).
Proof.
  unfold c_defeq_order. destruct (Pos.leb id1 id2); intro H; inversion H; auto.
Qed.

Lemma c_defeq_find_resolve env venv ps lookup nat_r str_r bool_r amap cmap st
    g t s id1 id2 t0 s0 lo hi :
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_ctx_wf env venv ps amap cmap g ->
  c_wf amap t ->
  c_wf amap s ->
  amap id1 = Some t0 ->
  amap id2 = Some s0 ->
  expr_eqb (c_erase t) t0 = true ->
  expr_eqb (c_erase s) s0 = true ->
  c_defeq_order id1 id2 = (lo, hi) ->
  let cid := if c_is_closed_no_fvar t && c_is_closed_no_fvar s then 1%positive else cc_id g in
  c_defeq_find cid lo hi st = Some true ->
  DefEqSound env venv ps (c_ctx_erase g) (c_erase t) (c_erase s).
Proof.
  intros Hst Hcg Hwt Hws Hat0 Has0 Ht_eq Hs_eq Hord cid Hhit.
  destruct (c_defeq_find_sound Hst Hhit) as [g0 [t1 [s1 [Hcm0 [Hal [Hah Hdeq0]]]]]].
  assert (Hfg : free_context (c_ctx_erase g) = [])
    by (unfold c_ctx_erase; simpl; rewrite (proj1 Hcg); reflexivity).
  assert (Hdeq_ts : DefEqSound env venv ps g0 (c_erase t) (c_erase s)).
  { destruct (c_defeq_order_cases Hord) as [[Hlo Hhi] | [Hlo Hhi]]; subst lo hi.
    - rewrite Hat0 in Hal; inversion Hal; subst t1.
      rewrite Has0 in Hah; inversion Hah; subst s1.
      exact (DefEqSound_alpha (ctx_alpha_eq_refl (proj1 (css_cmap_valid Hst Hcm0)))
               (expr_eqb_sym Ht_eq) (expr_eqb_sym Hs_eq) Hdeq0).
    - rewrite Has0 in Hal; inversion Hal; subst t1.
      rewrite Hat0 in Hah; inversion Hah; subst s1.
      apply DefEqSound_sym.
      exact (DefEqSound_alpha (ctx_alpha_eq_refl (proj1 (css_cmap_valid Hst Hcm0)))
               (expr_eqb_sym Hs_eq) (expr_eqb_sym Ht_eq) Hdeq0). }
  unfold cid in Hcm0.
  destruct (c_is_closed_no_fvar t && c_is_closed_no_fvar s) eqn:Hcl.
  - apply andb_true_iff in Hcl as [Hclt Hcls].
    rewrite (css_cmap_empty Hst) in Hcm0; inversion Hcm0; subst g0.
    exact (DefEqSound_from_closed
             (expr_scoped_of_c_is_closed_no_fvar Hwt Hclt)
             (expr_scoped_of_c_is_closed_no_fvar Hws Hcls) Hdeq_ts).
  - destruct Hcg as [_ [_ [[g1 [Hcm1 Haeq1]] _]]].
    rewrite Hcm0 in Hcm1; inversion Hcm1; subst g1.
    exact (DefEqSound_alpha (ctx_alpha_eq_sym Haeq1) (expr_eqb_refl _) (expr_eqb_refl _) Hdeq_ts).
Qed.

Lemma c_defeq_put_resolve env venv ps lookup nat_r str_r bool_r a1 a2 c1 c2 st
    g t s id1 id2 t0 s0 lo hi v :
  CStateSound env venv ps lookup nat_r str_r bool_r a2 c2 st ->
  amap_extends a1 a2 ->
  cmap_extends c1 c2 ->
  c_ctx_wf env venv ps a1 c1 g ->
  c_wf a1 t ->
  c_wf a1 s ->
  ExprWT env venv ps (c_ctx_erase g) (c_erase t) ->
  ExprWT env venv ps (c_ctx_erase g) (c_erase s) ->
  a1 id1 = Some t0 ->
  a1 id2 = Some s0 ->
  expr_eqb (c_erase t) t0 = true ->
  expr_eqb (c_erase s) s0 = true ->
  c_defeq_order id1 id2 = (lo, hi) ->
  (v = true -> DefEqSound env venv ps (c_ctx_erase g) (c_erase t) (c_erase s)) ->
  let cid := if c_is_closed_no_fvar t && c_is_closed_no_fvar s then 1%positive else cc_id g in
  CStateSound env venv ps lookup nat_r str_r bool_r a2 c2 (c_defeq_put cid lo hi v st).
Proof.
  intros Hst Ha Hc Hcg Hwt Hws Hwt_t Hwt_s Hat0 Has0 Ht_eq Hs_eq Hord Hv cid.
  assert (Hfg : free_context (c_ctx_erase g) = [])
    by (unfold c_ctx_erase; simpl; rewrite (proj1 Hcg); reflexivity).
  pose proof (c_ctx_wf_mono Ha Hc Hcg) as Hcg2.
  assert (Hcl_case :
    exists g0,
      c2 cid = Some g0 /\
      (cid = 1%positive /\ expr_scoped 0 (c_erase t) /\ expr_scoped 0 (c_erase s) \/ cid = cc_id g) /\
      (v = true -> DefEqSound env venv ps g0 t0 s0)).
  { unfold cid. destruct (c_is_closed_no_fvar t && c_is_closed_no_fvar s) eqn:Hcl.
    - apply andb_true_iff in Hcl as [Hclt Hcls].
      pose proof (expr_scoped_of_c_is_closed_no_fvar Hwt Hclt) as Hsct.
      pose proof (expr_scoped_of_c_is_closed_no_fvar Hws Hcls) as Hscs.
      exists empty_context; split_conj;
        [ exact (css_cmap_empty Hst)
        | left; split_conj; [reflexivity | exact Hsct | exact Hscs]
        | intro Hvt;
          apply DefEqSound_to_closed with (g := c_ctx_erase g);
            [ exact Hfg
            | eapply expr_scoped_expr_eqb; [exact Ht_eq | exact Hsct]
            | eapply expr_scoped_expr_eqb; [exact Hs_eq | exact Hscs]
            | exact (DefEqSound_alpha (ctx_alpha_eq_refl Hfg) Ht_eq Hs_eq (Hv Hvt)) ] ].
    - destruct Hcg2 as [_ [_ [[g1 [Hcm1 Haeq1]] _]]].
      exists g1; split_conj;
        [ exact Hcm1 | right; reflexivity
        | intro Hvt; exact (DefEqSound_alpha Haeq1 Ht_eq Hs_eq (Hv Hvt)) ]. }
  destruct Hcl_case as [g0 [Hcm0 [Hcid Hdeq_g0]]].
  assert (Hwt_t0 : cem_node_witness env venv ps cid g0 t0).
  { eapply ExprWT_to_cem_witness; [exact Hcg2 | exact Hcm0 | | exact Ht_eq | exact Hwt_t].
    destruct Hcid as [[H1 [Hsct _]] | H2]; [left; split; assumption | right; exact H2]. }
  assert (Hwt_s0 : cem_node_witness env venv ps cid g0 s0).
  { eapply ExprWT_to_cem_witness; [exact Hcg2 | exact Hcm0 | | exact Hs_eq | exact Hwt_s].
    destruct Hcid as [[H1 [_ Hscs]] | H2]; [left; split; assumption | right; exact H2]. }
  destruct (c_defeq_order_cases Hord) as [[Hlo Hhi] | [Hlo Hhi]]; subst lo hi.
  - eapply c_defeq_put_sound;
      [ exact Hst | exact Hcm0 | apply Ha; exact Hat0 | apply Ha; exact Has0
      | intro Hvt; split_conj; [exact Hwt_t0 | exact Hwt_s0 | exact (Hdeq_g0 Hvt)] ].
  - eapply c_defeq_put_sound;
      [ exact Hst | exact Hcm0 | apply Ha; exact Has0 | apply Ha; exact Hat0
      | intro Hvt; split_conj; [exact Hwt_s0 | exact Hwt_t0 | apply DefEqSound_sym; exact (Hdeq_g0 Hvt)] ].
Qed.

Lemma ExprWT_core_apps_inv env venv ps g h args :
  ExprWT env venv ps g (core_apps h args) ->
  ExprWT env venv ps g h /\ Forall (ExprWT env venv ps g) args.
Proof.
  revert h. induction args as [|a args IH]; intros h H; simpl in H.
  - split; [exact H | constructor].
  - destruct (IH (EApp h a) H) as [Hha Hrest].
    destruct (ExprWT_app_inv Hha) as [Hh Ha].
    split; [exact Hh | constructor; assumption].
Qed.

Lemma c_is_true_erase e :
  c_is_true e = true -> c_erase e = EConst core_true_name [].
Proof.
  unfold c_is_true; destruct e as [| | | |m n us| | | | | | |]; try discriminate.
  destruct us; [|discriminate]. intro H; apply name_eqb_eq in H; subst n; reflexivity.
Qed.

Lemma c_alpha_eq_sound amap t s :
  c_wf amap t -> c_wf amap s ->
  c_alpha_eq t s = true ->
  expr_eqb (c_erase t) (c_erase s) = true.
Proof.
  intros [_ [_ [_ Hdt]]] [_ [_ [_ Hds]]] Hal.
  unfold c_alpha_eq in Hal.
  destruct (c_alpha 128 t s) as [ok rem] eqn:E; simpl in Hal; subst ok.
  exact (c_alpha_alpha_sound Hdt Hds E).
Qed.

Lemma c_scrutinee_ready_sound env venv ps lookup nat_r str_r bool_r amap cmap st
    oh scr b st' :
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_scrutinee_ready lookup env nat_r str_r oh scr st = (Accept b, st') ->
  exists amap',
    amap_extends amap amap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap st'.
Proof.
  intros Hst H. unfold c_scrutinee_ready, c_bind, c_ret in H.
  destruct scr; try (inversion H; subst; exists amap; split; [apply amap_extends_refl | exact Hst]).
  all: destruct (fst (c_spine _ [])) as [| | | |? cn us| | | | | | |];
         try (inversion H; subst; exists amap; split; [apply amap_extends_refl | exact Hst]);
       pose proof (c_get_compiled_sound cn Hst) as Hgc;
       destruct (c_get_compiled lookup env nat_r str_r cn st) as [r1 st1];
       destruct Hgc as [copt [a1 [Hr1 [Ha1 [Hst1 _]]]]]; subst r1;
       destruct copt as [cd|];
         try (inversion H; subst; exists a1; split; assumption);
       destruct (decl_kind_of (cd_decl cd));
         try (inversion H; subst; exists a1; split; assumption);
       destruct oh;
         try (inversion H; subst; exists a1; split; assumption);
       destruct (cd_elim_arg cd);
         inversion H; subst; exists a1; split; assumption.
Qed.

Lemma c_is_ready_branch_elim_sound env venv ps lookup nat_r str_r bool_r amap cmap st
    oh e b st' :
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_is_ready_branch_elim lookup env nat_r str_r oh e st = (Accept b, st') ->
  exists amap',
    amap_extends amap amap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap st'.
Proof.
  intros Hst H. unfold c_is_ready_branch_elim, c_bind, c_ret in H.
  destruct (c_spine e []) as [head args].
  destruct head as [| | | |? n us| | | | | | |];
    try (inversion H; subst; exists amap; split; [apply amap_extends_refl | exact Hst]).
  pose proof (c_get_compiled_sound n Hst) as Hgc.
  destruct (c_get_compiled lookup env nat_r str_r n st) as [r1 st1].
  destruct Hgc as [copt [a1 [Hr1 [Ha1 [Hst1 _]]]]]; subst r1.
  destruct copt as [cd|]; [| inversion H; subst; exists a1; split; assumption].
  destruct (cd_elim_arg cd) as [[arity idx]|];
    [| inversion H; subst; exists a1; split; assumption].
  destruct (Nat.eqb (List.length (decl_params (cd_decl cd))) (List.length us) &&
            (arity <=? List.length args));
    [| inversion H; subst; exists a1; split; assumption].
  destruct (nth_error args idx) as [scr|];
    [| inversion H; subst; exists a1; split; assumption].
  destruct (c_scrutinee_ready_sound Hst1 H) as [a2 [Ha2 Hst2]].
  exists a2; split; [eapply amap_extends_trans; eassumption | exact Hst2].
Qed.

Lemma c_same_head_sound env venv ps amap fuel g t s :
  VEnvSound env venv ->
  c_wf amap t ->
  c_wf amap s ->
  c_same_head fuel t s = Accept true ->
  DefEqSound env venv ps g (c_erase t) (c_erase s).
Proof.
  intros Hves Hwt Hws Hsh k g2 L2 t' s' _ _ _ [_ [_ [_ [_ Hctx2]]]] Ht Hs.
  pose proof (ves_wf Hves) as Hwf.
  pose proof (ves_inj Hves) as Hinj.
  pose proof (VTrCtx_to_VLCtxWF Hctx2) as HwfL2.
  pose proof (VLCtxWF_to_VCtxWF HwfL2) as HG2.
  unfold c_same_head in Hsh.
  destruct t as [? i|? n| | |? n us| | | | |? own1 i1 a1| |];
  destruct s as [? j|? m| | |? m vs| | | | |? own2 j1 b1| |]; try discriminate.
  - inversion Hsh as [Hij]; apply Nat.eqb_eq in Hij; subst j.
    eapply VTrExpr_uniq; [exact Hves | exact HwfL2 | exact Ht | exact Hs].
  - inversion Hsh as [Hnm]; apply name_eqb_eq in Hnm; subst m.
    eapply VTrExpr_uniq; [exact Hves | exact HwfL2 | exact Ht | exact Hs].
  - destruct (name_eqb n m) eqn:Enm; [|discriminate].
    apply name_eqb_eq in Enm; subst m.
    destruct (VTrExpr_inv_const Ht) as [ci1 [us' [Hci1 [Hus' [Hw_us [Hlu Heq_t]]]]]].
    destruct (VTrExpr_inv_const Hs) as [ci2 [vs' [Hci2 [Hvs' [Hw_vs [Hlv Heq_s]]]]]].
    rewrite Hci1 in Hci2; inversion Hci2; subst ci2; clear Hci2.
    pose proof (levels_equiv_sound_TrLevels fuel Hus' Hvs' Hsh) as Huv.
    assert (Hcdf : VIsDefEqU venv (List.length ps) (vl_ctx L2) (VConst n us') (VConst n vs')).
    { exists (vinstL us' (vc_type ci1)).
      eapply VDF_constDF; [exact Hci1 | exact Hw_us | exact Hw_vs |
        rewrite <- (TrLevels_length Hus'); exact Hlu | exact Huv]. }
    eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 | apply VIsDefEqU_symm; exact Heq_t |].
    eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 | exact Hcdf | exact Heq_s].
  - inversion Hsh as [Hp]; apply andb_true_iff in Hp as [Hij Hab].
    apply Nat.eqb_eq in Hij; subst j1.
    destruct Hwt as [_ [_ [_ [_ Hda]]]]. destruct Hws as [_ [_ [_ [_ Hdb]]]].
    pose proof (c_expr_eqb_alpha_sound Hda Hdb Hab) as Hab_eq.
    destruct (VTrExpr_inv_proj Ht) as [a1' [pv1 [fty1 [Ha1_tr [Hp1 Heq_t]]]]].
    destruct (VTrExpr_inv_proj Hs) as [b1' [pv2 [fty2 [Hb1_tr [Hp2 Heq_s]]]]].
    pose proof (VTrExpr_expr_eqb Hves HwfL2 Hab_eq Ha1_tr Hb1_tr) as Hab_defeq.
    pose proof (VTrProj_congr Hves HG2 Hp1 Hp2 Hab_defeq) as Hpv.
    eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 | apply VIsDefEqU_symm; exact Heq_t |].
    eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 | exact Hpv | exact Heq_s].
Qed.

Lemma c_compare_args_filtered_sound env venv ps lookup nat_r str_r bool_r chk rec want_cheap g :
  CMethodsSound env venv ps lookup nat_r str_r bool_r chk rec ->
  forall xs ys amap cmap st b st',
    CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
    c_ctx_wf env venv ps amap cmap g ->
    Forall (c_wf amap) xs ->
    Forall (c_wf amap) ys ->
    Forall (fun x => ExprWT env venv ps (c_ctx_erase g) (c_erase x)) xs ->
    Forall (fun y => ExprWT env venv ps (c_ctx_erase g) (c_erase y)) ys ->
    c_compare_args_filtered lookup want_cheap rec g xs ys st = (Accept b, st') ->
    exists amap' cmap',
      amap_extends amap amap' /\
      cmap_extends cmap cmap' /\
      CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
      (b = true ->
         Forall2 (fun x y =>
           Bool.eqb (c_is_cheap_arg lookup x && c_is_cheap_arg lookup y) want_cheap = true ->
           DefEqSound env venv ps (c_ctx_erase g) (c_erase x) (c_erase y)) xs ys).
Proof.
  intro Hrec.
  induction xs as [|x xs IH]; intros [|y ys] amap cmap st b st' Hst Hcg Hwxs Hwys Htxs Htys Hc;
    cbn [c_compare_args_filtered] in Hc; unfold c_bind, c_ret in Hc;
    try (inversion Hc; subst; exists amap, cmap; split_conj;
         [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | intro Hb; discriminate]).
  - inversion Hc; subst; exists amap, cmap; split_conj;
      [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | intro; constructor].
  - inversion Hwxs as [|? ? Hwx Hwxs']; subst.
    inversion Hwys as [|? ? Hwy Hwys']; subst.
    inversion Htxs as [|? ? Htx Htxs']; subst.
    inversion Htys as [|? ? Hty Htys']; subst.
    destruct (Bool.eqb (c_is_cheap_arg lookup x && c_is_cheap_arg lookup y) want_cheap) eqn:Ef.
    + destruct (cm_defeq rec g x y st) as [[ok| |] st1] eqn:Hxy; try discriminate.
      destruct (cms_defeq Hrec Hst Hcg Hwx Hwy Htx Hty Hxy) as [a1 [c1 [Ha1 [Hc1 [Hst1 Hdeq1]]]]].
      destruct ok.
      * destruct (IH ys a1 c1 st1 b st' Hst1 (c_ctx_wf_mono Ha1 Hc1 Hcg)
                    (Forall_impl _ (fun z Hz => c_wf_mono Ha1 Hz) Hwxs')
                    (Forall_impl _ (fun z Hz => c_wf_mono Ha1 Hz) Hwys')
                    Htxs' Htys' Hc) as [a2 [c2 [Ha2 [Hc2 [Hst2 Hrest]]]]].
        exists a2, c2; split_conj;
          [ eapply amap_extends_trans; eassumption
          | eapply cmap_extends_trans; eassumption
          | exact Hst2
          | intro Hb; constructor; [intro; exact (Hdeq1 eq_refl) | exact (Hrest Hb)] ].
      * inversion Hc; subst b st1.
        exists a1, c1; split_conj; [exact Ha1 | exact Hc1 | exact Hst1 | intro H; discriminate].
    + destruct (IH ys amap cmap st b st' Hst Hcg Hwxs' Hwys' Htxs' Htys' Hc)
        as [a1 [c1 [Ha1 [Hc1 [Hst1 Hrest]]]]].
      exists a1, c1; split_conj;
        [ exact Ha1 | exact Hc1 | exact Hst1
        | intro Hb; constructor; [intro H; rewrite Ef in H; discriminate | exact (Hrest Hb)] ].
Qed.

Lemma c_compare_args_cheap_first_sound env venv ps lookup nat_r str_r bool_r chk rec
    amap cmap st g xs ys b st' :
  CMethodsSound env venv ps lookup nat_r str_r bool_r chk rec ->
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_ctx_wf env venv ps amap cmap g ->
  Forall (c_wf amap) xs ->
  Forall (c_wf amap) ys ->
  Forall (fun x => ExprWT env venv ps (c_ctx_erase g) (c_erase x)) xs ->
  Forall (fun y => ExprWT env venv ps (c_ctx_erase g) (c_erase y)) ys ->
  c_compare_args_cheap_first lookup rec g xs ys st = (Accept b, st') ->
  exists amap' cmap',
    amap_extends amap amap' /\
    cmap_extends cmap cmap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
    (b = true -> Forall2 (fun x y => DefEqSound env venv ps (c_ctx_erase g) (c_erase x) (c_erase y)) xs ys).
Proof.
  intros Hrec Hst Hcg Hwxs Hwys Htxs Htys Hc.
  unfold c_compare_args_cheap_first, c_bind, c_ret in Hc.
  destruct (c_compare_args_filtered lookup true rec g xs ys st) as [[ok| |] st1] eqn:H1; try discriminate.
  destruct (c_compare_args_filtered_sound Hrec Hst Hcg Hwxs Hwys Htxs Htys H1)
    as [a1 [c1 [Ha1 [Hc1 [Hst1 Hfa1]]]]].
  destruct ok; [| inversion Hc; subst b st1; exists a1, c1; split_conj;
                  [exact Ha1 | exact Hc1 | exact Hst1 | intro H; discriminate]].
  destruct (c_compare_args_filtered_sound Hrec Hst1 (c_ctx_wf_mono Ha1 Hc1 Hcg)
              (Forall_impl _ (fun z Hz => c_wf_mono Ha1 Hz) Hwxs)
              (Forall_impl _ (fun z Hz => c_wf_mono Ha1 Hz) Hwys)
              Htxs Htys Hc) as [a2 [c2 [Ha2 [Hc2 [Hst2 Hfa2]]]]].
  exists a2, c2; split_conj;
    [ eapply amap_extends_trans; eassumption
    | eapply cmap_extends_trans; eassumption
    | exact Hst2 |].
  intro Hb.
  pose proof (Hfa1 eq_refl) as Hf1.
  pose proof (Hfa2 Hb) as Hf2.
  clear -Hf1 Hf2. induction Hf1 as [|x y xs ys H1 Hrest1 IH]; inversion Hf2 as [|? ? ? ? H2 Hrest2]; subst.
  - constructor.
  - constructor; [| exact (IH Hrest2)].
    destruct (c_is_cheap_arg lookup x && c_is_cheap_arg lookup y); [exact (H1 eq_refl) | exact (H2 eq_refl)].
Qed.

Lemma c_congruent_apps_sound env venv ps lookup nat_r str_r bool_r chk rec
    amap cmap st fuel g t s b st' :
  CMethodsSound env venv ps lookup nat_r str_r bool_r chk rec ->
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_ctx_wf env venv ps amap cmap g ->
  c_wf amap t ->
  c_wf amap s ->
  ExprWT env venv ps (c_ctx_erase g) (c_erase t) ->
  ExprWT env venv ps (c_ctx_erase g) (c_erase s) ->
  c_congruent_apps lookup rec fuel g t s st = (Accept b, st') ->
  exists amap' cmap',
    amap_extends amap amap' /\
    cmap_extends cmap cmap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
    (b = true -> DefEqSound env venv ps (c_ctx_erase g) (c_erase t) (c_erase s)).
Proof.
  intros Hrec Hst Hcg Hwt Hws Htt Hts Hc.
  unfold c_congruent_apps, c_bind, c_pure, c_ret in Hc.
  destruct t as [| | | | |mt tf0 ta0| | | | | |];
    try (inversion Hc; subst; exists amap, cmap; split_conj;
         [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | intro H; discriminate]).
  destruct s as [| | | | |ms sf0 sa0| | | | | |];
    try (inversion Hc; subst; exists amap, cmap; split_conj;
         [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | intro H; discriminate]).
  pose proof (c_spine_erase (CApp mt tf0 ta0) []) as Hspt.
  pose proof (c_spine_erase (CApp ms sf0 sa0) []) as Hsps.
  pose proof (c_spine_wf Hwt (Forall_nil _)) as Hwpt.
  pose proof (c_spine_wf Hws (Forall_nil _)) as Hwps.
  destruct (c_spine (CApp mt tf0 ta0) []) as [tf ta]; cbn [fst snd map] in Hspt;
    change (core_apps (c_erase (CApp mt tf0 ta0)) []) with (c_erase (CApp mt tf0 ta0)) in Hspt.
  destruct (c_spine (CApp ms sf0 sa0) []) as [sf sa]; cbn [fst snd map] in Hsps;
    change (core_apps (c_erase (CApp ms sf0 sa0)) []) with (c_erase (CApp ms sf0 sa0)) in Hsps.
  destruct Hwpt as [Hwtf Hwta]. destruct Hwps as [Hwsf Hwsa].
  destruct (c_same_head fuel tf sf) as [same| |] eqn:Hsh; try discriminate.
  destruct (same && Nat.eqb (List.length ta) (List.length sa)) eqn:Eok;
    [| inversion Hc; subst; exists amap, cmap; split_conj;
       [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | intro H; discriminate]].
  apply andb_true_iff in Eok as [-> _].
  rewrite <- Hspt in Htt. rewrite <- Hsps in Hts.
  destruct (ExprWT_core_apps_inv Htt) as [_ Htta_m].
  destruct (ExprWT_core_apps_inv Hts) as [_ Htsa_m].
  rewrite Forall_map in Htta_m, Htsa_m.
  destruct (c_compare_args_cheap_first_sound Hrec Hst Hcg Hwta Hwsa Htta_m Htsa_m Hc)
    as [a1 [c1 [Ha1 [Hc1 [Hst1 Hargs]]]]].
  exists a1, c1; split_conj; [exact Ha1 | exact Hc1 | exact Hst1 |].
  intro Hb; subst b.
  pose proof (Hargs eq_refl) as Hfa.
  pose proof (css_env_sound Hst) as Hves.
  pose proof (ves_wf Hves) as Hwf.
  pose proof (ves_inj Hves) as Hinj.
  pose proof (c_same_head_sound (ps := ps) (g := c_ctx_erase g) Hves Hwtf Hwsf Hsh) as Hhead.
  intros k g2 L2 t' s' Htc Hsct Hscs Htop Ht' Hs'.
  rewrite <- Hspt in Hsct, Ht'. rewrite <- Hsps in Hscs, Hs'.
  destruct (expr_scoped_core_apps_inv Hsct) as [Hsc_tf Hsc_ta].
  destruct (expr_scoped_core_apps_inv Hscs) as [Hsc_sf Hsc_sa].
  destruct (VTrExpr_core_apps_inv Ht') as [tf' [ta' [Heq_t [Htf Hta]]]].
  destruct (VTrExpr_core_apps_inv Hs') as [sf' [sa' [Heq_s [Hsf Hsa]]]].
  pose proof (Hhead k g2 L2 tf' sf' Htc Hsc_tf Hsc_sf Htop (VTrExprS_to_VTrExpr Htf) (VTrExprS_to_VTrExpr Hsf)) as Hhead_eq.
  assert (Hargs_eq : Forall2 (VIsDefEqU venv (List.length ps) (vl_ctx L2)) ta' sa').
  { clear -Htc Htop Hfa Hsc_ta Hsc_sa Hta Hsa.
    revert ta' sa' Hsc_ta Hsc_sa Hta Hsa.
    induction Hfa as [|x y rx ry Hxy Hrest IH]; intros ta' sa' Hsc_t Hsc_s Ht Hs;
      simpl in Hsc_t, Hsc_s, Ht, Hs.
    - inversion Ht; inversion Hs; subst; constructor.
    - inversion Hsc_t as [|? ? Hsc_x Hsc_rx]; subst.
      inversion Hsc_s as [|? ? Hsc_y Hsc_ry]; subst.
      inversion Ht as [|? x' ? rx' Hx Hrx]; subst.
      inversion Hs as [|? y' ? ry' Hy Hry]; subst.
      constructor;
        [ exact (Hxy k g2 L2 x' y' Htc Hsc_x Hsc_y Htop (VTrExprS_to_VTrExpr Hx) (VTrExprS_to_VTrExpr Hy))
        | exact (IH rx' ry' Hsc_rx Hsc_ry Hrx Hry) ]. }
  destruct Htop as [_ [_ [_ [_ Hctx2]]]].
  pose proof (VLCtxWF_to_VCtxWF (VTrCtx_to_VLCtxWF Hctx2)) as HG2.
  destruct (vapps_defeq_congr_l Hwf Hinj HG2 (VIsDefEqU_refl_l Heq_t) Hhead_eq Hargs_eq) as [_ Happs].
  eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 | apply VIsDefEqU_symm; exact Heq_t |].
  eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 | exact Happs | exact Heq_s].
Qed.

Lemma c_delta_congruent_sound env venv ps lookup nat_r str_r bool_r chk rec
    amap cmap st fuel g t s b st' :
  CMethodsSound env venv ps lookup nat_r str_r bool_r chk rec ->
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_ctx_wf env venv ps amap cmap g ->
  c_wf amap t ->
  c_wf amap s ->
  ExprWT env venv ps (c_ctx_erase g) (c_erase t) ->
  ExprWT env venv ps (c_ctx_erase g) (c_erase s) ->
  c_delta_congruent lookup rec fuel g t s st = (Accept b, st') ->
  exists amap' cmap',
    amap_extends amap amap' /\
    cmap_extends cmap cmap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
    (b = true -> DefEqSound env venv ps (c_ctx_erase g) (c_erase t) (c_erase s)).
Proof.
  intros Hrec Hst Hcg Hwt Hws Htt Hts Hdc.
  unfold c_delta_congruent in Hdc.
  destruct (c_delta_info lookup t) as [dt|];
    [| inversion Hdc; subst; exists amap, cmap; split_conj;
       [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | intro H; discriminate]].
  destruct (c_delta_info lookup s) as [ds|];
    [| inversion Hdc; subst; exists amap, cmap; split_conj;
       [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | intro H; discriminate]].
  destruct (effective_hints dt) as [| |ht];
    try (inversion Hdc; subst; exists amap, cmap; split_conj;
         [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | intro H; discriminate]).
  destruct (effective_hints ds) as [| |hs];
    try (inversion Hdc; subst; exists amap, cmap; split_conj;
         [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | intro H; discriminate]).
  destruct (N.eqb ht hs && negb (c_erasing_delta lookup t || c_erasing_delta lookup s));
    [| inversion Hdc; subst; exists amap, cmap; split_conj;
       [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | intro H; discriminate]].
  pose proof (hc_intern_sound (css_hc Hst) Hwt) as Hi1.
  destruct (hc_intern t (cs_hc st)) as [[t' id1] hc1].
  destruct Hi1 as [a1 [t0 [Ha1 [Hhc1 [Hat0 [_ [Ht_eq [Ht_t0 _]]]]]]]].
  pose proof (hc_intern_sound Hhc1 (c_wf_mono Ha1 Hws)) as Hi2.
  destruct (hc_intern s hc1) as [[s' id2] hc2].
  destruct Hi2 as [a2 [s0 [Ha2 [Hhc2 [Has0 [_ [Hs_eq [Hs_s0 _]]]]]]]].
  cbv zeta in Hdc.
  assert (Ha02 : amap_extends amap a2) by (eapply amap_extends_trans; eassumption).
  pose proof (CStateSound_set_hc Hst Ha02 Hhc2) as Hst1.
  set (st1 := st_set_hc hc2 st) in *.
  assert (Ht_to_t0 : expr_eqb (c_erase t) t0 = true)
    by (eapply expr_eqb_trans; [apply expr_eqb_sym; exact Ht_eq | exact Ht_t0]).
  assert (Hs_to_s0 : expr_eqb (c_erase s) s0 = true)
    by (eapply expr_eqb_trans; [apply expr_eqb_sym; exact Hs_eq | exact Hs_s0]).
  set (cid := if c_is_closed_no_fvar t && c_is_closed_no_fvar s then 1%positive else cc_id g) in *.
  destruct (c_defeq_order id1 id2) as [lo hi] eqn:Hord.
  destruct (c_fail_mem cid lo hi st1).
  { inversion Hdc; subst b st'; exists a2, cmap; split_conj;
      [exact Ha02 | apply cmap_extends_refl | exact Hst1 | intro H; discriminate]. }
  assert (Hrun :
    (let '(res, st0) := c_congruent_apps lookup rec fuel g t s st1 in
     match res with
     | Accept true => (Accept true, c_defeq_put cid lo hi true st0)
     | Accept false => (Accept false, c_fail_put cid lo hi st0)
     | other => (other, st0)
     end) = (Accept b, st') ->
    exists amap' cmap',
      amap_extends amap amap' /\ cmap_extends cmap cmap' /\
      CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
      (b = true -> DefEqSound env venv ps (c_ctx_erase g) (c_erase t) (c_erase s))).
  { intro Hk.
    destruct (c_congruent_apps lookup rec fuel g t s st1) as [[ok| |] st2] eqn:Hca; try discriminate.
    destruct (c_congruent_apps_sound Hrec Hst1 (c_ctx_wf_mono Ha02 (@cmap_extends_refl _) Hcg)
                (c_wf_mono Ha02 Hwt) (c_wf_mono Ha02 Hws) Htt Hts Hca)
      as [a3 [c3 [Ha3 [Hc3 [Hst2 Hdeq]]]]].
    destruct ok; inversion Hk; subst b st'; clear Hk.
    - exists a3, c3; split_conj; [eapply amap_extends_trans; eassumption | exact Hc3 | | exact Hdeq].
      eapply c_defeq_put_resolve;
        [ exact Hst2 | exact Ha3 | exact Hc3 | exact (c_ctx_wf_mono Ha02 (@cmap_extends_refl _) Hcg)
        | exact (c_wf_mono Ha02 Hwt) | exact (c_wf_mono Ha02 Hws)
        | exact Htt | exact Hts | apply Ha2; exact Hat0 | exact Has0
        | exact Ht_to_t0 | exact Hs_to_s0 | exact Hord | exact Hdeq ].
    - exists a3, c3; split_conj;
        [ eapply amap_extends_trans; eassumption | exact Hc3
        | apply c_fail_put_sound; exact Hst2 | intro H; discriminate ]. }
  destruct (c_defeq_find cid lo hi st1) as [[|]|] eqn:Hhit; [| exact (Hrun Hdc) | exact (Hrun Hdc)].
  inversion Hdc; subst b st'; clear Hdc.
  exists a2, cmap; split_conj; [exact Ha02 | apply cmap_extends_refl | exact Hst1 |].
  intros _.
  eapply c_defeq_find_resolve;
    [ exact Hst1 | exact (c_ctx_wf_mono Ha02 (@cmap_extends_refl _) Hcg)
    | exact (c_wf_mono Ha02 Hwt) | exact (c_wf_mono Ha02 Hws)
    | apply Ha2; exact Hat0 | exact Has0 | exact Ht_to_t0 | exact Hs_to_s0 | exact Hord | exact Hhit ].
Qed.

Lemma VTrCtx_push_lam_inv env venv ps g ty L' :
  VTrCtx env venv ps (push_binding g ty None) L' ->
  exists L A',
    L' = vl_push_lam L A' /\
    VTrCtx env venv ps g L /\
    VTrExpr env venv ps L ty A' /\
    VIsType venv (List.length ps) (vl_ctx L) A'.
Proof.
  intros [Htf Htb]. destruct L' as [fs' bs']. simpl in Htf, Htb.
  inversion Htb as [| ty0 bs0 ty' bs0' Htb0 Hty' His |]; subst.
  exists {| vl_free := fs'; vl_bound := bs0' |}, ty'.
  split; [reflexivity | split; [split; assumption | split; assumption]].
Qed.

Lemma c_quick_sound env venv ps lookup nat_r str_r bool_r chk rec
    amap cmap st fuel g t s opt st' :
  CMethodsSound env venv ps lookup nat_r str_r bool_r chk rec ->
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_ctx_wf env venv ps amap cmap g ->
  c_wf amap t ->
  c_wf amap s ->
  ExprWT env venv ps (c_ctx_erase g) (c_erase t) ->
  ExprWT env venv ps (c_ctx_erase g) (c_erase s) ->
  c_quick rec fuel g t s st = (Accept opt, st') ->
  exists amap' cmap',
    amap_extends amap amap' /\
    cmap_extends cmap cmap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
    (opt = Some true -> DefEqSound env venv ps (c_ctx_erase g) (c_erase t) (c_erase s)).
Proof.
  intros Hrec Hst Hcg Hwt Hws Htt Hts Hq.
  pose proof (css_env_sound Hst) as Hves.
  pose proof (ves_wf Hves) as Hwf.
  pose proof (ves_inj Hves) as Hinj.
  assert (Hfg : free_context (c_ctx_erase g) = [])
    by (unfold c_ctx_erase; simpl; rewrite (proj1 Hcg); reflexivity).
  unfold c_quick in Hq.
  destruct (c_alpha_eq t s) eqn:Hal.
  { inversion Hq; subst opt st'.
    exists amap, cmap; split_conj; [apply amap_extends_refl | apply cmap_extends_refl | exact Hst |].
    intros _; apply DefEqSound_refl_eqb; [exact Hves | exact (c_alpha_eq_sound Hwt Hws Hal)]. }
  unfold c_bind, c_pure, c_ret in Hq.
  destruct t as [mt ?|mt ?|mt ?|mt u|mt ? ?|mt ? ?|mt nm1 bi1 a b|mt nm1 bi1 a b|mt ? ? ? ? ?|mt ? ? ?|mt m1|mt l1];
  destruct s as [ms ?|ms ?|ms ?|ms v|ms ? ?|ms ? ?|ms nm2 bi2 c d|ms nm2 bi2 c d|ms ? ? ? ? ?|ms ? ? ?|ms m2|ms l2];
    try (inversion Hq; subst; exists amap, cmap; split_conj;
         [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | intro H; discriminate]).
  - (* CSort, CSort *)
    destruct (level_equiv fuel u v) as [ok| |] eqn:Heq; try discriminate.
    inversion Hq; subst opt st'.
    exists amap, cmap; split_conj; [apply amap_extends_refl | apply cmap_extends_refl | exact Hst |].
    intro Hok; inversion Hok; subst ok; clear Hok.
    intros k g2 L2 t' s' _ _ _ [_ [_ [_ [_ Hctx2]]]] Ht Hs.
    pose proof (VLCtxWF_to_VCtxWF (VTrCtx_to_VLCtxWF Hctx2)) as HG2.
    destruct (VTrExpr_inv_sort Ht) as [u' [Hu [Hu_wf Heq_t]]].
    destruct (VTrExpr_inv_sort Hs) as [v' [Hv [Hv_wf Heq_s]]].
    assert (Huv : vlevel_equiv u' v') by (eapply level_equiv_sound_vlevel; eassumption).
    eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 | apply VIsDefEqU_symm; exact Heq_t |].
    eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 |
      exists (VSort (VLSucc u')); eapply VDF_sortDF; eassumption | exact Heq_s].
  - (* CLam, CLam *)
    destruct Hwt as [[_ [Hla Hlb]] [[_ [Hfa Hfb]] [[_ [Hpa Hpb]] [_ [Hda Hdb]]]]].
    destruct Hws as [[_ [Hlc Hld]] [[_ [Hfc Hfd]] [[_ [Hpc Hpd]] [_ [Hdc Hdd]]]]].
    assert (Hwa : c_wf amap a) by (repeat split; assumption).
    assert (Hwb : c_wf amap b) by (repeat split; assumption).
    assert (Hwc : c_wf amap c) by (repeat split; assumption).
    assert (Hwd : c_wf amap d) by (repeat split; assumption).
    destruct (ExprWT_lam_inv Hves Hfg Htt) as [Hta [Hlive_a Htb]].
    destruct (ExprWT_lam_inv Hves Hfg Hts) as [Htc_s [_ Htd]].
    destruct (cm_defeq rec g a c st) as [[ok1| |] st1] eqn:H1; try discriminate.
    destruct (cms_defeq Hrec Hst Hcg Hwa Hwc Hta Htc_s H1) as [a1 [c1 [Ha1 [Hc1 [Hst1 Hac]]]]].
    destruct ok1; [| inversion Hq; subst; exists a1, c1; split_conj; [exact Ha1 | exact Hc1 | exact Hst1 | intro H; discriminate]].
    pose proof (Hac eq_refl) as Hac_eq.
    destruct (proj2 (proj2 (proj2 Hcg))) as [L0 HL0].
    pose proof (c_push_binding_sound (val := None) Hst1 (c_ctx_wf_mono Ha1 Hc1 Hcg) (c_wf_mono Ha1 Hwa) I (Hlive_a L0 HL0)) as Hpb_s.
    destruct (c_push_binding g a None st1) as [r2 st2].
    destruct Hpb_s as [gb [a2 [c2 [Hr2 [Ha2 [Hc2 [Hst2 [Hcg2 Hgb_eq]]]]]]]]; subst r2.
    assert (Htb_gb : ExprWT env venv ps (c_ctx_erase gb) (c_erase b))
      by (eapply ExprWT_alpha; [apply ctx_alpha_eq_sym; exact Hgb_eq | apply expr_eqb_refl | exact Htb]).
    assert (Htd_gb : ExprWT env venv ps (c_ctx_erase gb) (c_erase d)).
    { intros L' Hctx'.
      destruct (VTrCtx_push_lam_inv (VTrCtx_alpha_eq Hgb_eq Hctx')) as [L [A' [HL' [HctxL [Ha_tr [uA HuA]]]]]]; subst L'.
      destruct (Hts L HctxL) as [s' Hs'].
      destruct (VTrExpr_inv_lam Hs') as [c' [d' [[uC HuC] [Hc_tr [Hd_tr _]]]]].
      pose proof (VTrCtx_to_VLCtxWF HctxL) as HwfL.
      pose proof (VLCtxWF_to_VCtxWF HwfL) as HG.
      destruct HctxL as [Htf Htb_L].
      assert (HfrL : vl_free L = []) by (rewrite Hfg in Htf; inversion Htf; reflexivity).
      assert (Hsc_a : expr_scoped (List.length (bound_context (c_ctx_erase g))) (c_erase a)).
      { pose proof (expr_scoped_VTrExpr Ha_tr HfrL) as Hs0. rewrite <- (VTrBoundCtx_length Htb_L) in Hs0. exact Hs0. }
      assert (Hsc_c : expr_scoped (List.length (bound_context (c_ctx_erase g))) (c_erase c)).
      { pose proof (expr_scoped_VTrExpr Hc_tr HfrL) as Hs0. rewrite <- (VTrBoundCtx_length Htb_L) in Hs0. exact Hs0. }
      pose proof (Hac_eq _ _ L A' c' (ctx_top_closed_full Hfg (conj Htf Htb_L)) Hsc_a Hsc_c (VTrTopCtx_full Hfg (conj Htf Htb_L)) Ha_tr Hc_tr) as [Tac Hdf_ac].
      destruct (VIsDefEq_uniq_same Hwf Hinj HG HuA Hdf_ac) as [u1 Hcu1].
      assert (Hac_s : VIsDefEq venv (List.length ps) (vl_ctx L) A' c' (VSort uA))
        by (eapply VDF_defeqDF; [exact (VDF_symm Hcu1) | exact Hdf_ac]).
      exists d'.
      eapply VTrExpr_defeq_ctx;
        [ exact Hves
        | apply VLCtxWF_push_lam; [exact HwfL | exists uC; exact HuC]
        | apply VLCtxWF_push_lam; [exact HwfL | exists uA; exact HuA]
        | eapply VLCtxDefEq_push_lam; [exact Hwf | exact HwfL | exact (VDF_symm Hac_s)]
        | exact Hd_tr ]. }
    destruct (cm_defeq rec gb b d st2) as [[ok2| |] st3] eqn:H2; try discriminate.
    destruct (cms_defeq Hrec Hst2 Hcg2 (c_wf_mono (amap_extends_trans Ha1 Ha2) Hwb)
                (c_wf_mono (amap_extends_trans Ha1 Ha2) Hwd) Htb_gb Htd_gb H2)
      as [a3 [c3 [Ha3 [Hc3 [Hst3 Hbd]]]]].
    inversion Hq; subst opt st3; clear Hq.
    exists a3, c3; split_conj;
      [ eapply amap_extends_trans; [exact Ha1 | eapply amap_extends_trans; eassumption]
      | eapply cmap_extends_trans; [exact Hc1 | eapply cmap_extends_trans; eassumption]
      | exact Hst3 |].
    intro Hok; inversion Hok; subst ok2; clear Hok.
    pose proof (Hbd eq_refl) as Hbd_eq.
    intros k g2 L2 t' s' Htc Hsct Hscs Htop Ht' Hs'.
    destruct Hsct as [Hrt Hft']; simpl in Hrt, Hft'; apply orb_false_iff in Hft' as [Hfa' Hfb'].
    destruct Hscs as [Hrs Hfs']; simpl in Hrs, Hfs'; apply orb_false_iff in Hfs' as [Hfc' Hfd'].
    assert (Hsc_a : expr_scoped k (c_erase a)) by (split; [lia | exact Hfa']).
    assert (Hsc_b : expr_scoped (S k) (c_erase b)) by (split; [lia | exact Hfb']).
    assert (Hsc_c : expr_scoped k (c_erase c)) by (split; [lia | exact Hfc']).
    assert (Hsc_d : expr_scoped (S k) (c_erase d)) by (split; [lia | exact Hfd']).
    destruct (VTrExpr_inv_lam Ht') as [a' [b' [[uA HuA] [Ha_tr [Hb_tr Heq_t]]]]].
    destruct (VTrExpr_inv_lam Hs') as [c' [d' [[uC HuC] [Hc_tr [Hd_tr Heq_s]]]]].
    pose proof (Hac_eq k g2 L2 a' c' Htc Hsc_a Hsc_c Htop Ha_tr Hc_tr) as [Tac Hdf_ac].
    destruct Htop as [Hfg' [Hkle' [Hfg2' [Hbase' Hctx2]]]].
    assert (Htop' : VTrTopCtx env venv ps k (c_ctx_erase g) g2 L2) by (unfold VTrTopCtx; split_conj; assumption).
    pose proof (VTrCtx_to_VLCtxWF Hctx2) as HwfL2.
    pose proof (VLCtxWF_to_VCtxWF HwfL2) as HG2.
    destruct (VIsDefEq_uniq_same Hwf Hinj HG2 HuA Hdf_ac) as [u1 Hc1'].
    assert (Hac_s : VIsDefEq venv (List.length ps) (vl_ctx L2) a' c' (VSort uA))
      by (eapply VDF_defeqDF; [exact (VDF_symm Hc1') | exact Hdf_ac]).
    assert (HwfL_a : VLCtxWF venv (List.length ps) (vl_push_lam L2 a'))
      by (apply VLCtxWF_push_lam; [exact HwfL2 | exists uA; exact HuA]).
    assert (HwfL_c : VLCtxWF venv (List.length ps) (vl_push_lam L2 c'))
      by (apply VLCtxWF_push_lam; [exact HwfL2 | exists uC; exact HuC]).
    pose proof (VTrExpr_defeq_ctx Hves HwfL_c HwfL_a (VLCtxDefEq_push_lam Hwf HwfL2 (VDF_symm Hac_s)) Hd_tr) as Hd_tr_a.
    assert (Htc_p : ctx_top_closed (S k) (c_ctx_erase gb))
      by (eapply ctx_top_closed_alpha; [apply ctx_alpha_eq_sym; exact Hgb_eq | apply ctx_top_closed_push; [exact Htc | exact Hsc_a | intros ? H; discriminate]]).
    assert (Htop_p : VTrTopCtx env venv ps (S k) (push_binding (c_ctx_erase g) (c_erase a) None)
                       (push_binding g2 (c_erase a) None) (vl_push_lam L2 a'))
      by (eapply VTrTopCtx_push_lam; [exact Htop' | exact Ha_tr | exists uA; exact HuA]).
    destruct (VTrTopCtx_alpha Hgb_eq Htop_p) as [ga' [_ Htop_gb]].
    pose proof (Hbd_eq (S k) ga' (vl_push_lam L2 a') b' d' Htc_p Hsc_b Hsc_d Htop_gb Hb_tr Hd_tr_a) as [Tbd Hdf_bd].
    eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 | apply VIsDefEqU_symm; exact Heq_t |].
    eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 |
      exists (VForallE a' Tbd); eapply VDF_lamDF; [exact Hac_s | exact Hdf_bd] | exact Heq_s].
  - (* CPi, CPi *)
    destruct Hwt as [[_ [Hla Hlb]] [[_ [Hfa Hfb]] [[_ [Hpa Hpb]] [_ [Hda Hdb]]]]].
    destruct Hws as [[_ [Hlc Hld]] [[_ [Hfc Hfd]] [[_ [Hpc Hpd]] [_ [Hdc Hdd]]]]].
    assert (Hwa : c_wf amap a) by (repeat split; assumption).
    assert (Hwb : c_wf amap b) by (repeat split; assumption).
    assert (Hwc : c_wf amap c) by (repeat split; assumption).
    assert (Hwd : c_wf amap d) by (repeat split; assumption).
    destruct (ExprWT_pi_inv Hves Hfg Htt) as [Hta [Hlive_a Htb]].
    destruct (ExprWT_pi_inv Hves Hfg Hts) as [Htc_s [_ Htd]].
    destruct (cm_defeq rec g a c st) as [[ok1| |] st1] eqn:H1; try discriminate.
    destruct (cms_defeq Hrec Hst Hcg Hwa Hwc Hta Htc_s H1) as [a1 [c1 [Ha1 [Hc1 [Hst1 Hac]]]]].
    destruct ok1; [| inversion Hq; subst; exists a1, c1; split_conj; [exact Ha1 | exact Hc1 | exact Hst1 | intro H; discriminate]].
    pose proof (Hac eq_refl) as Hac_eq.
    destruct (proj2 (proj2 (proj2 Hcg))) as [L0 HL0].
    pose proof (c_push_binding_sound (val := None) Hst1 (c_ctx_wf_mono Ha1 Hc1 Hcg) (c_wf_mono Ha1 Hwa) I (Hlive_a L0 HL0)) as Hpb_s.
    destruct (c_push_binding g a None st1) as [r2 st2].
    destruct Hpb_s as [gb [a2 [c2 [Hr2 [Ha2 [Hc2 [Hst2 [Hcg2 Hgb_eq]]]]]]]]; subst r2.
    assert (Htb_gb : ExprWT env venv ps (c_ctx_erase gb) (c_erase b))
      by (eapply ExprWT_alpha; [apply ctx_alpha_eq_sym; exact Hgb_eq | apply expr_eqb_refl | exact Htb]).
    assert (Htd_gb : ExprWT env venv ps (c_ctx_erase gb) (c_erase d)).
    { intros L' Hctx'.
      destruct (VTrCtx_push_lam_inv (VTrCtx_alpha_eq Hgb_eq Hctx')) as [L [A' [HL' [HctxL [Ha_tr [uA HuA]]]]]]; subst L'.
      destruct (Hts L HctxL) as [s' Hs'].
      destruct (VTrExpr_inv_pi Hs') as [c' [d' [[uC HuC] [_ [Hc_tr [Hd_tr _]]]]]].
      pose proof (VTrCtx_to_VLCtxWF HctxL) as HwfL.
      pose proof (VLCtxWF_to_VCtxWF HwfL) as HG.
      destruct HctxL as [Htf Htb_L].
      assert (HfrL : vl_free L = []) by (rewrite Hfg in Htf; inversion Htf; reflexivity).
      assert (Hsc_a : expr_scoped (List.length (bound_context (c_ctx_erase g))) (c_erase a)).
      { pose proof (expr_scoped_VTrExpr Ha_tr HfrL) as Hs0. rewrite <- (VTrBoundCtx_length Htb_L) in Hs0. exact Hs0. }
      assert (Hsc_c : expr_scoped (List.length (bound_context (c_ctx_erase g))) (c_erase c)).
      { pose proof (expr_scoped_VTrExpr Hc_tr HfrL) as Hs0. rewrite <- (VTrBoundCtx_length Htb_L) in Hs0. exact Hs0. }
      pose proof (Hac_eq _ _ L A' c' (ctx_top_closed_full Hfg (conj Htf Htb_L)) Hsc_a Hsc_c (VTrTopCtx_full Hfg (conj Htf Htb_L)) Ha_tr Hc_tr) as [Tac Hdf_ac].
      destruct (VIsDefEq_uniq_same Hwf Hinj HG HuA Hdf_ac) as [u1 Hcu1].
      assert (Hac_s : VIsDefEq venv (List.length ps) (vl_ctx L) A' c' (VSort uA))
        by (eapply VDF_defeqDF; [exact (VDF_symm Hcu1) | exact Hdf_ac]).
      exists d'.
      eapply VTrExpr_defeq_ctx;
        [ exact Hves
        | apply VLCtxWF_push_lam; [exact HwfL | exists uC; exact HuC]
        | apply VLCtxWF_push_lam; [exact HwfL | exists uA; exact HuA]
        | eapply VLCtxDefEq_push_lam; [exact Hwf | exact HwfL | exact (VDF_symm Hac_s)]
        | exact Hd_tr ]. }
    destruct (cm_defeq rec gb b d st2) as [[ok2| |] st3] eqn:H2; try discriminate.
    destruct (cms_defeq Hrec Hst2 Hcg2 (c_wf_mono (amap_extends_trans Ha1 Ha2) Hwb)
                (c_wf_mono (amap_extends_trans Ha1 Ha2) Hwd) Htb_gb Htd_gb H2)
      as [a3 [c3 [Ha3 [Hc3 [Hst3 Hbd]]]]].
    inversion Hq; subst opt st3; clear Hq.
    exists a3, c3; split_conj;
      [ eapply amap_extends_trans; [exact Ha1 | eapply amap_extends_trans; eassumption]
      | eapply cmap_extends_trans; [exact Hc1 | eapply cmap_extends_trans; eassumption]
      | exact Hst3 |].
    intro Hok; inversion Hok; subst ok2; clear Hok.
    pose proof (Hbd eq_refl) as Hbd_eq.
    intros k g2 L2 t' s' Htc Hsct Hscs Htop Ht' Hs'.
    destruct Hsct as [Hrt Hft']; simpl in Hrt, Hft'; apply orb_false_iff in Hft' as [Hfa' Hfb'].
    destruct Hscs as [Hrs Hfs']; simpl in Hrs, Hfs'; apply orb_false_iff in Hfs' as [Hfc' Hfd'].
    assert (Hsc_a : expr_scoped k (c_erase a)) by (split; [lia | exact Hfa']).
    assert (Hsc_b : expr_scoped (S k) (c_erase b)) by (split; [lia | exact Hfb']).
    assert (Hsc_c : expr_scoped k (c_erase c)) by (split; [lia | exact Hfc']).
    assert (Hsc_d : expr_scoped (S k) (c_erase d)) by (split; [lia | exact Hfd']).
    destruct (VTrExpr_inv_pi Ht') as [a' [b' [[uA HuA] [[vB HvB] [Ha_tr [Hb_tr Heq_t]]]]]].
    destruct (VTrExpr_inv_pi Hs') as [c' [d' [[uC HuC] [_ [Hc_tr [Hd_tr Heq_s]]]]]].
    pose proof (Hac_eq k g2 L2 a' c' Htc Hsc_a Hsc_c Htop Ha_tr Hc_tr) as [Tac Hdf_ac].
    destruct Htop as [Hfg' [Hkle' [Hfg2' [Hbase' Hctx2]]]].
    assert (Htop' : VTrTopCtx env venv ps k (c_ctx_erase g) g2 L2) by (unfold VTrTopCtx; split_conj; assumption).
    pose proof (VTrCtx_to_VLCtxWF Hctx2) as HwfL2.
    pose proof (VLCtxWF_to_VCtxWF HwfL2) as HG2.
    destruct (VIsDefEq_uniq_same Hwf Hinj HG2 HuA Hdf_ac) as [u1 Hc1'].
    assert (Hac_s : VIsDefEq venv (List.length ps) (vl_ctx L2) a' c' (VSort uA))
      by (eapply VDF_defeqDF; [exact (VDF_symm Hc1') | exact Hdf_ac]).
    assert (HwfL_a : VLCtxWF venv (List.length ps) (vl_push_lam L2 a'))
      by (apply VLCtxWF_push_lam; [exact HwfL2 | exists uA; exact HuA]).
    assert (HwfL_c : VLCtxWF venv (List.length ps) (vl_push_lam L2 c'))
      by (apply VLCtxWF_push_lam; [exact HwfL2 | exists uC; exact HuC]).
    pose proof (VTrExpr_defeq_ctx Hves HwfL_c HwfL_a (VLCtxDefEq_push_lam Hwf HwfL2 (VDF_symm Hac_s)) Hd_tr) as Hd_tr_a.
    assert (Htc_p : ctx_top_closed (S k) (c_ctx_erase gb))
      by (eapply ctx_top_closed_alpha; [apply ctx_alpha_eq_sym; exact Hgb_eq | apply ctx_top_closed_push; [exact Htc | exact Hsc_a | intros ? H; discriminate]]).
    assert (Htop_p : VTrTopCtx env venv ps (S k) (push_binding (c_ctx_erase g) (c_erase a) None)
                       (push_binding g2 (c_erase a) None) (vl_push_lam L2 a'))
      by (eapply VTrTopCtx_push_lam; [exact Htop' | exact Ha_tr | exists uA; exact HuA]).
    destruct (VTrTopCtx_alpha Hgb_eq Htop_p) as [ga' [_ Htop_gb]].
    pose proof (Hbd_eq (S k) ga' (vl_push_lam L2 a') b' d' Htc_p Hsc_b Hsc_d Htop_gb Hb_tr Hd_tr_a) as [Tbd Hdf_bd].
    assert (HG_a : VCtxWF venv (List.length ps) (a' :: vl_ctx L2)) by (split; [exact HG2 | exists uA; exact HuA]).
    destruct (VIsDefEq_uniq_same Hwf Hinj HG_a HvB Hdf_bd) as [u2 Hc2'].
    assert (Hbd_s : VIsDefEq venv (List.length ps) (a' :: vl_ctx L2) b' d' (VSort vB))
      by (eapply VDF_defeqDF; [exact (VDF_symm Hc2') | exact Hdf_bd]).
    eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 | apply VIsDefEqU_symm; exact Heq_t |].
    eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 |
      exists (VSort (VLIMax uA vB)); eapply VDF_forallEDF; [exact Hac_s | exact Hbd_s] | exact Heq_s].
  - (* CMData, CMData *)
    destruct Hwt as [[_ Hl1] [[_ Hf1] [[_ Hp1] [_ Hd1]]]].
    destruct Hws as [[_ Hl2] [[_ Hf2] [[_ Hp2] [_ Hd2]]]].
    assert (Hw1 : c_wf amap m1) by (repeat split; assumption).
    assert (Hw2 : c_wf amap m2) by (repeat split; assumption).
    destruct (cm_defeq rec g m1 m2 st) as [[ok| |] st1] eqn:H1; try discriminate.
    destruct (cms_defeq Hrec Hst Hcg Hw1 Hw2 (ExprWT_mdata_inv Htt) (ExprWT_mdata_inv Hts) H1)
      as [a1 [c1 [Ha1 [Hc1 [Hst1 Hdeq]]]]].
    inversion Hq; subst opt st1; clear Hq.
    exists a1, c1; split_conj; [exact Ha1 | exact Hc1 | exact Hst1 |].
    intro Hok; inversion Hok; subst ok; clear Hok.
    intros k g2 L2 t' s' Htc Hsct Hscs Htop Ht' Hs'.
    exact (Hdeq eq_refl k g2 L2 t' s' Htc Hsct Hscs Htop (VTrExpr_inv_mdata Ht') (VTrExpr_inv_mdata Hs')).
  - (* CLit, CLit *)
    inversion Hq; subst opt st'.
    exists amap, cmap; split_conj; [apply amap_extends_refl | apply cmap_extends_refl | exact Hst |].
    intro Hok; inversion Hok as [El]. apply literal_eqb_true in El; subst l2.
    intros k g2 L2 t' s' _ _ _ [_ [_ [_ [_ Hctx2]]]] Ht Hs.
    eapply VTrExpr_uniq; [exact Hves | exact (VTrCtx_to_VLCtxWF Hctx2) | exact Ht | exact Hs].
Qed.

Lemma c_true_shortcut_sound env venv ps lookup nat_r str_r bool_r chk rec
    amap cmap st g t s opt st' :
  CMethodsSound env venv ps lookup nat_r str_r bool_r chk rec ->
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_ctx_wf env venv ps amap cmap g ->
  c_wf amap t ->
  c_wf amap s ->
  c_true_shortcut bool_r rec g t s st = (Accept opt, st') ->
  exists amap' cmap',
    amap_extends amap amap' /\
    cmap_extends cmap cmap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
    (opt = Some true -> DefEqSound env venv ps (c_ctx_erase g) (c_erase t) (c_erase s)).
Proof.
  intros Hrec Hst Hcg Hwt Hws Hsc.
  unfold c_true_shortcut, c_bind, c_ret in Hsc.
  destruct (c_is_true s && c_true_probe_allowed (cm_mode rec) t && bool_r) eqn:E;
    [| inversion Hsc; subst; exists amap, cmap; split_conj;
       [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | intro H; discriminate]].
  apply andb_true_iff in E as [E1 _]; apply andb_true_iff in E1 as [Hs_t _].
  destruct (cm_whnf rec g t st) as [[tn| |] st1] eqn:Hw; try discriminate.
  destruct (cms_whnf Hrec Hst Hcg Hwt Hw) as [a1 [c1 [Ha1 [Hc1 [Hst1 [_ Hws_t]]]]]].
  destruct (c_is_true tn) eqn:Htn_t.
  - inversion Hsc; subst opt st1.
    exists a1, c1; split_conj; [exact Ha1 | exact Hc1 | exact Hst1 |].
    intros _. pose proof (c_is_true_erase Hs_t) as Es. pose proof (c_is_true_erase Htn_t) as Etn.
    intros k g2 L2 t' s' Htc Hsct _ Htop Ht' Hs'.
    destruct (Hws_t k g2 L2 t' Htc Hsct Htop Ht') as [_ Htn_tr].
    rewrite Etn in Htn_tr; rewrite Es in Hs'.
    destruct Htop as [_ [_ [_ [_ Hctx2]]]].
    eapply VTrExpr_uniq; [exact (css_env_sound Hst) | exact (VTrCtx_to_VLCtxWF Hctx2) | exact Htn_tr | exact Hs'].
  - destruct (c_is_false tn); inversion Hsc; subst;
      (exists a1, c1; split_conj; [exact Ha1 | exact Hc1 | exact Hst1 | intro H; discriminate]).
Qed.

Lemma c_proof_irrel_sound env venv ps lookup nat_r str_r bool_r chk rec
    amap cmap st fuel g t s opt st' :
  CMethodsSound env venv ps lookup nat_r str_r bool_r chk rec ->
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_ctx_wf env venv ps amap cmap g ->
  c_wf amap t ->
  c_wf amap s ->
  ExprWT env venv ps (c_ctx_erase g) (c_erase t) ->
  ExprWT env venv ps (c_ctx_erase g) (c_erase s) ->
  c_proof_irrel lookup env nat_r str_r rec fuel g t s st = (Accept opt, st') ->
  exists amap' cmap',
    amap_extends amap amap' /\
    cmap_extends cmap cmap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
    (opt = Some true -> DefEqSound env venv ps (c_ctx_erase g) (c_erase t) (c_erase s)).
Proof.
  intros Hrec Hst Hcg Hwt Hws Htt Hts Hpi.
  pose proof (css_env_sound Hst) as Hves.
  pose proof (ves_wf Hves) as Hwf.
  pose proof (ves_inj Hves) as Hinj.
  assert (Hfg : free_context (c_ctx_erase g) = [])
    by (unfold c_ctx_erase; simpl; rewrite (proj1 Hcg); reflexivity).
  unfold c_proof_irrel, c_bind, c_pure, c_ret in Hpi.
  destruct (cm_infer rec g t st) as [[ty| |] st1] eqn:Hit; try discriminate.
  destruct (cms_infer Hrec Hst Hcg Hwt (or_intror Htt) Hit)
    as [a1 [c1 [Ha1 [Hc1 [Hst1 [Hwty [_ Hin_t]]]]]]].
  assert (Hnp : exists a2 (non_prop : bool) st2,
    amap_extends a1 a2 /\
    CStateSound env venv ps lookup nat_r str_r bool_r a2 c1 st2 /\
    (if non_prop then c_ret None
     else sort <-- cm_sort_of rec g ty ;;
          is_prop <-- c_pure (c_is_prop_level fuel sort) ;;
          if is_prop then
            sty <-- cm_infer rec g s ;;
            ok <-- cm_defeq rec g ty sty ;; c_ret (Some ok)
          else c_ret None) st2 = (Accept opt, st')).
  { destruct (fst (c_spine ty [])) as [| | |? _|? n _| | | | | | |];
      try (exists a1, false, st1; split_conj; [apply amap_extends_refl | exact Hst1 | exact Hpi]).
    - exists a1, true, st1; split_conj; [apply amap_extends_refl | exact Hst1 | exact Hpi].
    - pose proof (c_get_compiled_sound n Hst1) as Hgc.
      destruct (c_get_compiled lookup env nat_r str_r n st1) as [r2 st2].
      destruct Hgc as [copt [a2 [Hr2 [Ha2 [Hst2 _]]]]]; subst r2.
      destruct copt as [cd|].
      + exists a2, (cd_is_non_prop_type cd), st2; split_conj; [exact Ha2 | exact Hst2 | exact Hpi].
      + exists a2, false, st2; split_conj; [exact Ha2 | exact Hst2 | exact Hpi]. }
  destruct Hnp as [a2 [non_prop [st2 [Ha2 [Hst2 Hrest]]]]].
  unfold c_bind, c_pure, c_ret in Hrest.
  assert (Ha02 : amap_extends amap a2) by (eapply amap_extends_trans; eassumption).
  destruct non_prop.
  { inversion Hrest; subst opt st'; exists a2, c1; split_conj; [exact Ha02 | exact Hc1 | exact Hst2 | intro H; discriminate]. }
  assert (Hwt_ty : ExprWT env venv ps (c_ctx_erase g) (c_erase ty))
    by (eapply ExprWT_infer_nochk; [exact Hfg | exact Hin_t | exact Htt]).
  destruct (cm_sort_of rec g ty st2) as [[sort| |] st3] eqn:Hso; try discriminate.
  destruct (cm_sort_of_sound Hrec Hst2 (c_ctx_wf_mono Ha02 Hc1 Hcg) (c_wf_mono Ha2 Hwty) (or_intror Hwt_ty) Hso)
    as [a3 [c3 [Ha3 [Hc3 [Hst3 [_ Hso_s]]]]]].
  assert (Ha03 : amap_extends amap a3) by (eapply amap_extends_trans; eassumption).
  assert (Hc03 : cmap_extends cmap c3) by (eapply cmap_extends_trans; eassumption).
  destruct (c_is_prop_level fuel sort) as [[|]| |] eqn:Hp; try discriminate;
    [| inversion Hrest; subst opt st'; exists a3, c3; split_conj; [exact Ha03 | exact Hc03 | exact Hst3 | intro H; discriminate]].
  destruct (cm_infer rec g s st3) as [[sty| |] st4] eqn:His; try discriminate.
  destruct (cms_infer Hrec Hst3 (c_ctx_wf_mono Ha03 Hc03 Hcg) (c_wf_mono Ha03 Hws) (or_intror Hts) His)
    as [a4 [c4 [Ha4 [Hc4 [Hst4 [Hwsty [_ Hin_s]]]]]]].
  assert (Ha04 : amap_extends amap a4) by (eapply amap_extends_trans; eassumption).
  assert (Hc04 : cmap_extends cmap c4) by (eapply cmap_extends_trans; eassumption).
  assert (Hwt_sty : ExprWT env venv ps (c_ctx_erase g) (c_erase sty))
    by (eapply ExprWT_infer_nochk; [exact Hfg | exact Hin_s | exact Hts]).
  destruct (cm_defeq rec g ty sty st4) as [[ok| |] st5] eqn:Hok; try discriminate.
  destruct (cms_defeq Hrec Hst4 (c_ctx_wf_mono Ha04 Hc04 Hcg)
              (c_wf_mono (amap_extends_trans Ha2 (amap_extends_trans Ha3 Ha4)) Hwty)
              Hwsty Hwt_ty Hwt_sty Hok)
    as [a5 [c5 [Ha5 [Hc5 [Hst5 Hdeq]]]]].
  inversion Hrest; subst opt st5; clear Hrest.
  exists a5, c5; split_conj;
    [ eapply amap_extends_trans; eassumption
    | eapply cmap_extends_trans; eassumption
    | exact Hst5 |].
  intro Hb; inversion Hb; subst ok; clear Hb.
  pose proof (Hdeq eq_refl) as Hty_sty.
  intros k g2 L2 t' s' Htc Hsct Hscs Htop Ht' Hs'.
  destruct (Hin_t k g2 L2 t' Htc Hsct Htop Ht') as [Hsc_ty [ty' [Hty_tr Ht_ty]]].
  destruct (Hso_s k g2 L2 ty' Htc Hsc_ty Htop Hty_tr) as [su' [Hsu' [Hsu_wf Hty_su]]].
  assert (Hty_prop : VHasType venv (List.length ps) (vl_ctx L2) ty' (VSort VLZero)).
  { eapply VDF_defeqDF;
      [ eapply VDF_sortDF; [exact Hsu_wf | exact I | exact (c_is_prop_level_sound Hsu' Hp)]
      | exact Hty_su ]. }
  destruct (Hin_s k g2 L2 s' Htc Hscs Htop Hs') as [Hsc_sty [sty' [Hsty_tr Hs_sty]]].
  pose proof (Hty_sty k g2 L2 ty' sty' Htc Hsc_ty Hsc_sty Htop Hty_tr Hsty_tr) as Hty_sty'.
  destruct Htop as [_ [_ [_ [_ Hctx2]]]].
  pose proof (VLCtxWF_to_VCtxWF (VTrCtx_to_VLCtxWF Hctx2)) as HG2.
  assert (Hs_ty : VHasType venv (List.length ps) (vl_ctx L2) s' ty')
    by (eapply VHasType_conv_U; [exact Hwf | exact Hinj | exact HG2 | exact Hs_sty | apply VIsDefEqU_symm; exact Hty_sty']).
  exists ty'. eapply VDF_proofIrrel; [exact Hty_prop | exact Ht_ty | exact Hs_ty].
Qed.

Lemma c_offset_sound env venv ps lookup nat_r str_r bool_r chk rec
    amap cmap st g t s opt st' :
  CMethodsSound env venv ps lookup nat_r str_r bool_r chk rec ->
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_ctx_wf env venv ps amap cmap g ->
  c_wf amap t ->
  c_wf amap s ->
  ExprWT env venv ps (c_ctx_erase g) (c_erase t) ->
  ExprWT env venv ps (c_ctx_erase g) (c_erase s) ->
  c_offset nat_r rec g t s st = (Accept opt, st') ->
  exists amap' cmap',
    amap_extends amap amap' /\
    cmap_extends cmap cmap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
    (opt = Some true -> DefEqSound env venv ps (c_ctx_erase g) (c_erase t) (c_erase s)).
Proof.
  intros Hrec Hst Hcg Hwt Hws Htt Hts Hoff.
  pose proof (css_env_sound Hst) as Hves.
  pose proof (ves_wf Hves) as Hwf.
  pose proof (VEnvWF_closed Hwf) as Hcl.
  pose proof (ves_inj Hves) as Hinj.
  unfold c_offset in Hoff.
  destruct nat_r eqn:Hnr;
    [| inversion Hoff; subst; exists amap, cmap; split_conj;
       [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | intro H; discriminate]].
  assert (Hnat : Checker.core_nat_ready env = true) by (symmetry; exact (css_nat_r Hst)).
  set (pred_of := fun e => match e with
    | CLit _ (LitNat n) => if N.eqb n 0 then None else Some (mk_cnat (N.pred n))
    | CApp _ (CConst _ n []) a => if name_eqb n core_succ_name then Some a else None
    | _ => None end) in *.
  set (zero := fun e => match e with
    | CLit _ (LitNat n) => N.eqb n 0
    | CConst _ n [] => name_eqb n core_zero_name
    | _ => false end) in *.
  change ((if zero t && zero s then c_ret (Some true)
           else match pred_of t, pred_of s with
                | Some a, Some b => ok <-- cm_defeq rec g a b ;; c_ret (Some ok)
                | _, _ => c_ret None
                end) st = (Accept opt, st')) in Hoff.
  assert (Hzero_s : forall L2 e e', VTrExpr env venv ps L2 (c_erase e) e' -> zero e = true ->
      VIsDefEqU venv (List.length ps) (vl_ctx L2) (natLit 0%N) e').
  { intros L2 e e' He Hz. unfold zero in Hz.
    destruct e as [| | | |? n us| | | | | | |? lit]; try discriminate.
    - destruct us; [|discriminate]. apply name_eqb_eq in Hz; subst n.
      destruct (VTrExpr_inv_const He) as [_ [us' [_ [Hus' [_ [_ Heq]]]]]].
      inversion Hus'; subst us'. rewrite natLit_0. exact Heq.
    - destruct lit as [n|s0]; [|discriminate]. apply N.eqb_eq in Hz; subst n.
      destruct (VTrExpr_inv_natlit He) as [_ [_ Heq]]. exact Heq. }
  destruct (hp_nat (ves_prims Hves) Hnat) as [_ [_ Hsucc0]].
  assert (Hpred_wf : forall e p, c_wf amap e -> ExprWT env venv ps (c_ctx_erase g) (c_erase e) ->
    pred_of e = Some p ->
    c_wf amap p /\ ExprWT env venv ps (c_ctx_erase g) (c_erase p)).
  { intros e p Hwe Hte Hp. unfold pred_of in Hp.
    destruct e as [| | | | |? f a| | | | | |? lit]; try discriminate.
    - destruct f as [| | | |? n us| | | | | | |]; try discriminate.
      destruct us; [|discriminate].
      destruct (name_eqb n core_succ_name); [|discriminate].
      inversion Hp; subst p.
      destruct Hwe as [[_ [_ Hla]] [[_ [_ Hfa]] [[_ [_ Hpa]] [_ [_ Hda]]]]].
      split; [repeat split; assumption | exact (proj2 (ExprWT_app_inv Hte))].
    - destruct lit as [n|s0]; [|discriminate].
      destruct (N.eqb n 0); [discriminate |].
      inversion Hp; subst p. split; [apply c_wf_mk_cnat |].
      intros L Hctx. exists (natLit (N.pred n)).
      apply VTrExprS_to_VTrExpr. eapply VTrExprS_natlit; [exact Hnat |].
      eapply (@natLit_has_type env); [exact Hcl | exact (ves_prims Hves) | exact Hnat]. }
  assert (Hpred_s : forall k L2 e e' p,
      VLCtxWF venv (List.length ps) L2 ->
      expr_scoped k (c_erase e) ->
      VTrExpr env venv ps L2 (c_erase e) e' ->
      pred_of e = Some p ->
      expr_scoped k (c_erase p) /\
      exists p',
        VTrExpr env venv ps L2 (c_erase p) p' /\
        VHasType venv (List.length ps) (vl_ctx L2) p' vnat_ty /\
        VIsDefEqU venv (List.length ps) (vl_ctx L2) (VApp (VConst core_succ_name []) p') e').
  { intros k L2 e e' p HwfL2 Hsce He Hp.
    pose proof (VLCtxWF_to_VCtxWF HwfL2) as HG2.
    pose proof (VIsDefEq_weak0 (vl_ctx L2) Hcl
      (VIsDefEq_instL (U' := List.length ps) (ls := []) (Forall_nil _) Hsucc0)) as Hsucc.
    simpl in Hsucc.
    unfold pred_of in Hp.
    destruct e as [| | | | |? f a| | | | | |? lit]; try discriminate.
    - destruct f as [| | | |? n us| | | | | | |]; try discriminate.
      destruct us; [|discriminate].
      destruct (name_eqb n core_succ_name) eqn:En; [|discriminate].
      apply name_eqb_eq in En; subst n; inversion Hp; subst p; clear Hp.
      split; [exact (proj2 (expr_scoped_app_inv Hsce)) |].
      destruct (VTrExpr_inv_app He) as [f' [a' [A [B [Hf_ty [Ha_ty [Htr_f [Htr_a Heq]]]]]]]].
      destruct (VTrExpr_inv_const Htr_f) as [_ [us' [_ [Hus' [_ [_ Hf_eq]]]]]].
      inversion Hus'; subst us'.
      assert (Hwf_app : VExprWF venv (List.length ps) (vl_ctx L2) (vapps f' [a']))
        by (simpl; exact (VIsDefEqU_refl_l Heq)).
      destruct (vapps_defeq_congr_l Hwf Hinj HG2 Hwf_app (VIsDefEqU_symm Hf_eq)
                  (@Forall2_cons _ _ _ _ _ _ _ (ex_intro _ A Ha_ty) (Forall2_nil _))) as [Hwf_sa Hsa_eq].
      simpl in Hwf_sa, Hsa_eq.
      destruct Hwf_sa as [Ts Hsa_ty].
      destruct (VHasType_app_inv Hwf HG2 Hsa_ty) as [A1 [B1 [Hs_f Ha1]]].
      destruct (VIsDefEqU_forallE_inv Hwf Hinj HG2 (VIsDefEq_uniqU Hwf Hinj HG2 Hs_f Hsucc))
        as [[u1 HA1] _].
      exists a'; split_conj; [exact Htr_a | eapply VDF_defeqDF; [exact HA1 | exact Ha1] |].
      eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 | apply VIsDefEqU_symm; exact Hsa_eq | exact Heq].
    - destruct lit as [n|s0]; [|discriminate].
      destruct (N.eqb n 0) eqn:Ez; [discriminate |].
      inversion Hp; subst p; clear Hp.
      split; [split; [simpl; lia | reflexivity] |].
      destruct (VTrExpr_inv_natlit He) as [_ [_ Heq]].
      assert (Hpn : VHasType venv (List.length ps) (vl_ctx L2) (natLit (N.pred n)) vnat_ty)
        by (eapply (@natLit_has_type env); [exact Hcl | exact (ves_prims Hves) | exact Hnat]).
      exists (natLit (N.pred n)); split_conj; [| exact Hpn |].
      + apply VTrExprS_to_VTrExpr; eapply VTrExprS_natlit; [exact Hnat | exact Hpn].
      + rewrite <- natLit_pred_succ by (apply N.eqb_neq; exact Ez); exact Heq. }
  unfold c_bind, c_ret in Hoff.
  destruct (zero t && zero s) eqn:Ezz.
  - apply andb_true_iff in Ezz as [Hzt Hzs].
    inversion Hoff; subst opt st'.
    exists amap, cmap; split_conj; [apply amap_extends_refl | apply cmap_extends_refl | exact Hst |].
    intros _. intros k g2 L2 t' s' _ _ _ [_ [_ [_ [_ Hctx2]]]] Ht' Hs'.
    pose proof (VLCtxWF_to_VCtxWF (VTrCtx_to_VLCtxWF Hctx2)) as HG2.
    eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 |
      apply VIsDefEqU_symm; exact (Hzero_s L2 t t' Ht' Hzt) | exact (Hzero_s L2 s s' Hs' Hzs)].
  - destruct (pred_of t) as [a|] eqn:Hpt;
      [| inversion Hoff; subst; exists amap, cmap; split_conj;
         [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | intro H; discriminate]].
    destruct (pred_of s) as [b|] eqn:Hps;
      [| inversion Hoff; subst; exists amap, cmap; split_conj;
         [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | intro H; discriminate]].
    destruct (Hpred_wf t a Hwt Htt Hpt) as [Hwa Hta].
    destruct (Hpred_wf s b Hws Hts Hps) as [Hwb Htb].
    destruct (cm_defeq rec g a b st) as [[ok| |] st1] eqn:Hab; try discriminate.
    destruct (cms_defeq Hrec Hst Hcg Hwa Hwb Hta Htb Hab) as [a1 [c1 [Ha1 [Hc1 [Hst1 Hdeq]]]]].
    inversion Hoff; subst opt st1; clear Hoff.
    exists a1, c1; split_conj; [exact Ha1 | exact Hc1 | exact Hst1 |].
    intro Hok; inversion Hok; subst ok; clear Hok.
    pose proof (Hdeq eq_refl) as Hab_eq.
    intros k g2 L2 t' s' Htc Hsct Hscs Htop Ht' Hs'.
    destruct Htop as [Hfg' [Hkle' [Hfg2' [Hbase' Hctx2]]]].
    assert (Htop' : VTrTopCtx env venv ps k (c_ctx_erase g) g2 L2) by (unfold VTrTopCtx; split_conj; assumption).
    pose proof (VTrCtx_to_VLCtxWF Hctx2) as HwfL2.
    pose proof (VLCtxWF_to_VCtxWF HwfL2) as HG2.
    destruct (Hpred_s k L2 t t' a HwfL2 Hsct Ht' Hpt) as [Hsc_a [a' [Ha_tr [Ha_nat Ha_eq]]]].
    destruct (Hpred_s k L2 s s' b HwfL2 Hscs Hs' Hps) as [Hsc_b [b' [Hb_tr [Hb_nat Hb_eq]]]].
    pose proof (Hab_eq k g2 L2 a' b' Htc Hsc_a Hsc_b Htop' Ha_tr Hb_tr) as [Tab Hab_df].
    destruct (VIsDefEq_uniq_same Hwf Hinj HG2 Ha_nat Hab_df) as [u Hcu].
    assert (Hab_nat : VIsDefEq venv (List.length ps) (vl_ctx L2) a' b' vnat_ty)
      by (eapply VDF_defeqDF; [exact (VDF_symm Hcu) | exact Hab_df]).
    pose proof (VIsDefEq_weak0 (vl_ctx L2) Hcl
      (VIsDefEq_instL (U' := List.length ps) (ls := []) (Forall_nil _) Hsucc0)) as Hsucc.
    simpl in Hsucc.
    assert (Hsa_sb : VIsDefEqU venv (List.length ps) (vl_ctx L2)
        (VApp (VConst core_succ_name []) a') (VApp (VConst core_succ_name []) b'))
      by (eexists; eapply VDF_appDF; [exact Hsucc | exact Hab_nat]).
    eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 | apply VIsDefEqU_symm; exact Ha_eq |].
    eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 | exact Hsa_sb | exact Hb_eq].
Qed.

Lemma c_try_unfold_proj_app_sound env venv ps lookup nat_r str_r bool_r chk rec
    amap cmap st g e opt st' :
  CMethodsSound env venv ps lookup nat_r str_r bool_r chk rec ->
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_ctx_wf env venv ps amap cmap g ->
  c_wf amap e ->
  c_try_unfold_proj_app rec g e st = (Accept opt, st') ->
  exists amap' cmap',
    amap_extends amap amap' /\
    cmap_extends cmap cmap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
    match opt with
    | None => True
    | Some e1 => c_wf amap' e1 /\ WhnfSound env venv ps (c_ctx_erase g) (c_erase e) (c_erase e1)
    end.
Proof.
  intros Hrec Hst Hcg Hwe Hu.
  unfold c_try_unfold_proj_app, c_bind, c_ret in Hu.
  destruct (fst (c_spine e []));
    try (inversion Hu; subst; exists amap, cmap; split_conj;
         [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | exact I]).
  destruct (cm_whnf_core rec false g e st) as [[red| |] st1] eqn:Hw; try discriminate.
  destruct (cms_whnf_core Hrec Hst Hcg Hwe Hw) as [a1 [c1 [Ha1 [Hc1 [Hst1 [Hwred Hws]]]]]].
  destruct (c_expr_eqb red e); inversion Hu; subst opt st1.
  - exists a1, c1; split_conj; [exact Ha1 | exact Hc1 | exact Hst1 | exact I].
  - exists a1, c1; split_conj; [exact Ha1 | exact Hc1 | exact Hst1 | exact Hwred | exact Hws].
Qed.

Lemma c_opposite_projection_sound env venv ps lookup nat_r str_r bool_r chk rec
    amap cmap st g t s opt st' :
  CMethodsSound env venv ps lookup nat_r str_r bool_r chk rec ->
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_ctx_wf env venv ps amap cmap g ->
  c_wf amap t ->
  c_wf amap s ->
  c_opposite_projection lookup rec g t s st = (Accept opt, st') ->
  exists amap' cmap',
    amap_extends amap amap' /\
    cmap_extends cmap cmap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
    match opt with
    | None => True
    | Some (tn, sn) =>
        c_wf amap' tn /\ c_wf amap' sn /\
        WhnfSound env venv ps (c_ctx_erase g) (c_erase t) (c_erase tn) /\
        WhnfSound env venv ps (c_ctx_erase g) (c_erase s) (c_erase sn)
    end.
Proof.
  intros Hrec Hst Hcg Hwt Hws Hop.
  unfold c_opposite_projection, c_bind, c_ret in Hop.
  destruct (c_delta_info lookup t); destruct (c_delta_info lookup s);
    try (inversion Hop; subst; exists amap, cmap; split_conj;
         [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | exact I]).
  - destruct (c_try_unfold_proj_app rec g s st) as [[[s1|]| |] st1] eqn:Hu; try discriminate;
      destruct (c_try_unfold_proj_app_sound Hrec Hst Hcg Hws Hu) as [a1 [c1 [Ha1 [Hc1 [Hst1 Hopt]]]]];
      inversion Hop; subst opt st1.
    + destruct Hopt as [Hws1 Hw_s].
      exists a1, c1; split_conj;
        [exact Ha1 | exact Hc1 | exact Hst1 | exact (c_wf_mono Ha1 Hwt) | exact Hws1 | apply WhnfSound_refl | exact Hw_s].
    + exists a1, c1; split_conj; [exact Ha1 | exact Hc1 | exact Hst1 | exact I].
  - destruct (c_try_unfold_proj_app rec g t st) as [[[t1|]| |] st1] eqn:Hu; try discriminate;
      destruct (c_try_unfold_proj_app_sound Hrec Hst Hcg Hwt Hu) as [a1 [c1 [Ha1 [Hc1 [Hst1 Hopt]]]]];
      inversion Hop; subst opt st1.
    + destruct Hopt as [Hwt1 Hw_t].
      exists a1, c1; split_conj;
        [exact Ha1 | exact Hc1 | exact Hst1 | exact Hwt1 | exact (c_wf_mono Ha1 Hws) | exact Hw_t | apply WhnfSound_refl].
    + exists a1, c1; split_conj; [exact Ha1 | exact Hc1 | exact Hst1 | exact I].
Qed.

Lemma DefEqSound_of_whnf env venv ps g t t1 s s1 :
  WhnfSound env venv ps g t t1 ->
  WhnfSound env venv ps g s s1 ->
  DefEqSound env venv ps g t1 s1 ->
  DefEqSound env venv ps g t s.
Proof.
  intros Hwt Hws Hd k g2 L2 t' s' Htc Hsct Hscs Htop Ht' Hs'.
  destruct (Hwt k g2 L2 t' Htc Hsct Htop Ht') as [Hsc1 Ht1'].
  destruct (Hws k g2 L2 s' Htc Hscs Htop Hs') as [Hsc2 Hs1'].
  exact (Hd k g2 L2 t' s' Htc Hsc1 Hsc2 Htop Ht1' Hs1').
Qed.

Lemma c_eta_compare_sound env venv ps lookup nat_r str_r bool_r chk rec
    amap cmap st g nm bi dom body other b st' :
  CMethodsSound env venv ps lookup nat_r str_r bool_r chk rec ->
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_ctx_wf env venv ps amap cmap g ->
  c_wf amap dom ->
  c_wf amap body ->
  c_wf amap other ->
  ExprWT env venv ps (c_ctx_erase g) (ELam nm bi (c_erase dom) (c_erase body)) ->
  ExprWT env venv ps (c_ctx_erase g) (c_erase other) ->
  c_eta_compare rec g dom body other st = (Accept b, st') ->
  exists amap' cmap',
    amap_extends amap amap' /\
    cmap_extends cmap cmap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
    (b = true -> DefEqSound env venv ps (c_ctx_erase g) (ELam nm bi (c_erase dom) (c_erase body)) (c_erase other)).
Proof.
  intros Hrec Hst Hcg Hwd Hwb Hwo Hwt_lam Hwt_oth Heta.
  pose proof (css_env_sound Hst) as Hves.
  pose proof (ves_wf Hves) as Hwf.
  pose proof (VEnvWF_closed Hwf) as Hcl.
  pose proof (ves_inj Hves) as Hinj.
  assert (Hfg : free_context (c_ctx_erase g) = [])
    by (unfold c_ctx_erase; simpl; rewrite (proj1 Hcg); reflexivity).
  unfold c_eta_compare, c_bind, c_ret in Heta.
  destruct (cm_infer rec g other st) as [[ty0| |] st1] eqn:Hinf; try discriminate.
  destruct (cms_infer Hrec Hst Hcg Hwo (or_intror Hwt_oth) Hinf)
    as [a1 [c1 [Ha1 [Hc1 [Hst1 [Hwty0 [_ Hin_oth]]]]]]].
  destruct (cm_whnf rec g ty0 st1) as [[ty| |] st2] eqn:Hw; try discriminate.
  destruct (cms_whnf Hrec Hst1 (c_ctx_wf_mono Ha1 Hc1 Hcg) Hwty0 Hw)
    as [a2 [c2 [Ha2 [Hc2 [Hst2 [Hwty Hws_ty]]]]]].
  assert (Ha02 : amap_extends amap a2) by (eapply amap_extends_trans; eassumption).
  assert (Hc02 : cmap_extends cmap c2) by (eapply cmap_extends_trans; eassumption).
  destruct ty as [| | | | | | |mt nm2 bi2 dom2 cod2| | | |];
    try (inversion Heta; subst b st'; exists a2, c2; split_conj;
         [exact Ha02 | exact Hc02 | exact Hst2 | intro H; discriminate]).
  destruct Hwty as [[_ [Hld2 _]] [[_ [Hfd2 _]] [[_ [Hpd2 _]] [_ [Hdd2 _]]]]].
  assert (Hwd2 : c_wf a2 dom2) by (repeat split; assumption).
  destruct (ExprWT_lam_inv Hves Hfg Hwt_lam) as [Htd [Hlive_d Htb]].
  assert (Hwt_ty : ExprWT env venv ps (c_ctx_erase g) (c_erase (CPi mt nm2 bi2 dom2 cod2)))
    by (eapply ExprWT_whnf; [exact Hfg | exact Hws_ty | eapply ExprWT_infer_nochk; [exact Hfg | exact Hin_oth | exact Hwt_oth]]).
  destruct (ExprWT_pi_inv Hves Hfg Hwt_ty) as [Htd2 _].
  destruct (cm_defeq rec g dom dom2 st2) as [[ok1| |] st3] eqn:Hdeq1; try discriminate.
  destruct (cms_defeq Hrec Hst2 (c_ctx_wf_mono Ha02 Hc02 Hcg) (c_wf_mono Ha02 Hwd) Hwd2 Htd Htd2 Hdeq1)
    as [a3 [c3 [Ha3 [Hc3 [Hst3 Hdom_eq]]]]].
  assert (Ha03 : amap_extends amap a3) by (eapply amap_extends_trans; eassumption).
  assert (Hc03 : cmap_extends cmap c3) by (eapply cmap_extends_trans; eassumption).
  destruct ok1;
    [| inversion Heta; subst b st'; exists a3, c3; split_conj;
       [exact Ha03 | exact Hc03 | exact Hst3 | intro H; discriminate]].
  pose proof (Hdom_eq eq_refl) as Hd12_s.
  destruct (proj2 (proj2 (proj2 Hcg))) as [L0 HL0].
  pose proof (c_push_binding_sound (val := None) Hst3 (c_ctx_wf_mono Ha03 Hc03 Hcg) (c_wf_mono Ha03 Hwd) I (Hlive_d L0 HL0)) as Hpb.
  destruct (c_push_binding g dom None st3) as [r4 st4].
  destruct Hpb as [gb [a4 [c4 [Hr4 [Ha4 [Hc4 [Hst4 [Hcg4 Hgb_eq]]]]]]]]; subst r4.
  assert (Ha04 : amap_extends amap a4) by (eapply amap_extends_trans; eassumption).
  assert (Hc04 : cmap_extends cmap c4) by (eapply cmap_extends_trans; eassumption).
  pose proof (c_id_op_sound Hst4
    (f := cm_lift_id 1 0 other)
    (P := fun a' r => c_wf a' r /\ expr_eqb (c_erase r) (lift 1 0 (c_erase other)) = true)
    (fun nid Hfr => cm_lift_id_sound 1 0 Hfr (c_wf_mono Ha04 Hwo))) as Hl1.
  destruct (c_id_op (cm_lift_id 1 0 other) st4) as [r5 st5].
  destruct Hl1 as [o1 [a5 [Hr5 [Ha5 [Hst5 [Hwo1 Heqo1]]]]]]; subst r5.
  pose proof (c_id_op_tag_sound Hst5 (c_wf_mk_capp Hwo1 (c_wf_mk_cbvar a5 0))) as Ha0.
  destruct (c_id_op (fun nid => (c_tag_dag nid (mk_capp o1 (mk_cbvar 0)), Pos.succ nid)) st5) as [r6 st6].
  destruct Ha0 as [app0 [a6 [Hr6 [Ha6 [Hst6 [Hwapp0 Heqapp0]]]]]]; subst r6.
  assert (Ha06 : amap_extends amap a6)
    by (eapply amap_extends_trans; [exact Ha04 | eapply amap_extends_trans; eassumption]).
  assert (Htb_gb : ExprWT env venv ps (c_ctx_erase gb) (c_erase body))
    by (eapply ExprWT_alpha; [apply ctx_alpha_eq_sym; exact Hgb_eq | apply expr_eqb_refl | exact Htb]).
  assert (Happ0_eq : expr_eqb (c_erase app0) (EApp (lift 1 0 (c_erase other)) (EBVar 0)) = true)
    by (rewrite Heqapp0; simpl; rewrite Heqo1; apply andb_true_iff; split; [reflexivity | reflexivity]).
  assert (Hwt_app0 : ExprWT env venv ps (c_ctx_erase gb) (c_erase app0)).
  { intros L' Hctx'.
    destruct (VTrCtx_push_lam_inv (VTrCtx_alpha_eq Hgb_eq Hctx')) as [L [dom' [HL' [HctxL [Hdom_tr [u1 Hu1]]]]]]; subst L'.
    destruct (Hwt_oth L HctxL) as [s' Hs'].
    pose proof (VTrCtx_to_VLCtxWF HctxL) as HwfL.
    pose proof (VLCtxWF_to_VCtxWF HwfL) as HG.
    destruct HctxL as [Htf Htb_L].
    assert (HfrL : vl_free L = []) by (rewrite Hfg in Htf; inversion Htf; reflexivity).
    assert (Hsc_d : expr_scoped (List.length (bound_context (c_ctx_erase g))) (c_erase dom)).
    { pose proof (expr_scoped_VTrExpr Hdom_tr HfrL) as Hs0; rewrite <- (VTrBoundCtx_length Htb_L) in Hs0; exact Hs0. }
    assert (Hsc_o : expr_scoped (List.length (bound_context (c_ctx_erase g))) (c_erase other)).
    { pose proof (expr_scoped_VTrExpr Hs' HfrL) as Hs0; rewrite <- (VTrBoundCtx_length Htb_L) in Hs0; exact Hs0. }
    destruct (Hin_oth _ _ L s' (ctx_top_closed_full Hfg (conj Htf Htb_L)) Hsc_o (VTrTopCtx_full Hfg (conj Htf Htb_L)) Hs')
      as [Hsc_ty0 [ty0' [Hty0_tr Hs_ty]]].
    destruct (Hws_ty _ _ L ty0' (ctx_top_closed_full Hfg (conj Htf Htb_L)) Hsc_ty0 (VTrTopCtx_full Hfg (conj Htf Htb_L)) Hty0_tr)
      as [Hsc_pi Hty_tr].
    destruct Hsc_pi as [Hr_pi Hf_pi]; cbn [c_erase required_depth expr_has_fvar] in Hr_pi, Hf_pi; apply orb_false_iff in Hf_pi as [Hfd2' _].
    assert (Hsc_d2 : expr_scoped (List.length (bound_context (c_ctx_erase g))) (c_erase dom2)) by (split; [lia | exact Hfd2']).
    destruct (VTrExpr_inv_pi Hty_tr) as [dom2' [cod2' [[u2 Hu2] [[v2 Hv2] [Hdom2_tr [_ Hpi_eq]]]]]].
    pose proof (Hd12_s _ _ L dom' dom2' (ctx_top_closed_full Hfg (conj Htf Htb_L)) Hsc_d Hsc_d2
                  (VTrTopCtx_full Hfg (conj Htf Htb_L)) Hdom_tr Hdom2_tr) as [Td Hd12].
    destruct (VIsDefEq_uniq_same Hwf Hinj HG Hu1 Hd12) as [u_eq Hcu].
    assert (Hdom12 : VIsDefEq venv (List.length ps) (vl_ctx L) dom' dom2' (VSort u1))
      by (eapply VDF_defeqDF; [exact (VDF_symm Hcu) | exact Hd12]).
    assert (Hs_pi : VHasType venv (List.length ps) (vl_ctx L) s' (VForallE dom' cod2')).
    { eapply VDF_defeqDF; [eapply VDF_forallEDF; [exact (VDF_symm Hdom12) | exact Hv2] |].
      eapply VHasType_conv_U; [exact Hwf | exact Hinj | exact HG | exact Hs_ty | apply VIsDefEqU_symm; exact Hpi_eq]. }
    assert (HwfL_d : VLCtxWF venv (List.length ps) (vl_push_lam L dom'))
      by (apply VLCtxWF_push_lam; [exact HwfL | exists u1; exact Hu1]).
    assert (Hs_lift_ty : VHasType venv (List.length ps) (dom' :: vl_ctx L)
        (vlift s') (VForallE (vlift dom') (vliftN 1 1 cod2'))).
    { pose proof (VIsDefEq_weakN Hcl Hs_pi (VCtxLiftN_one dom' (vl_ctx L))) as Hw1; exact Hw1. }
    assert (Happ_wf : VExprWF venv (List.length ps) (dom' :: vl_ctx L) (VApp (vlift s') (VBVar 0)))
      by (exists (vinst0 (vliftN 1 1 cod2') (VBVar 0)); eapply VDF_appDF; [exact Hs_lift_ty | apply VDF_bvar; constructor]).
    exists (VApp (vlift s') (VBVar 0)).
    eapply VTrExpr_expr_eqb_transfer; [apply expr_eqb_sym; exact Happ0_eq |].
    change (EApp (lift 1 0 (c_erase other)) (EBVar 0)) with (core_apps (lift 1 0 (c_erase other)) [EBVar 0]).
    change (VApp (vlift s') (VBVar 0)) with (vapps (vlift s') [VBVar 0]).
    eapply VTrExpr_core_apps;
      [ exact Hves | exact HwfL_d | exact (VTrExpr_lift_lam dom' Hcl Hs')
      | constructor; [apply VTrExprS_to_VTrExpr; eapply VTrExprS_bvar; [unfold vl_bvar; simpl; reflexivity | apply VDF_bvar; constructor] | constructor]
      | exact Happ_wf ]. }
  destruct (cms_defeq Hrec Hst6 (c_ctx_wf_mono (amap_extends_trans Ha5 Ha6) (@cmap_extends_refl _) Hcg4)
              (c_wf_mono Ha06 Hwb) Hwapp0 Htb_gb Hwt_app0 Heta)
    as [a7 [c7 [Ha7 [Hc7 [Hst7 Hbody_eq]]]]].
  exists a7, c7; split_conj;
    [ eapply amap_extends_trans; eassumption
    | eapply cmap_extends_trans; eassumption
    | exact Hst7 |].
  intro Hb; subst b.
  pose proof (Hbody_eq eq_refl) as Hbd_s.
  intros k g2 L2 t' s' Htc Hscl Hsco Htop Hlam Hoth.
  destruct Hscl as [Hrl Hfl]; simpl in Hrl, Hfl; apply orb_false_iff in Hfl as [Hfd' Hfb'].
  assert (Hsc_d : expr_scoped k (c_erase dom)) by (split; [lia | exact Hfd']).
  assert (Hsc_b : expr_scoped (S k) (c_erase body)) by (split; [lia | exact Hfb']).
  destruct (VTrExpr_inv_lam Hlam) as [dom' [body' [[u1 Hu1] [Hdom_tr [Hbody_tr Heq_lam]]]]].
  destruct (Hin_oth k g2 L2 s' Htc Hsco Htop Hoth) as [Hsc_ty0 [ty0' [Hty0_tr Hs_ty]]].
  destruct (Hws_ty k g2 L2 ty0' Htc Hsc_ty0 Htop Hty0_tr) as [Hsc_pi Hty_tr].
  destruct Hsc_pi as [Hr_pi Hf_pi]; simpl in Hr_pi, Hf_pi; apply orb_false_iff in Hf_pi as [Hfd2' _].
  assert (Hsc_d2 : expr_scoped k (c_erase dom2)) by (split; [lia | exact Hfd2']).
  destruct (VTrExpr_inv_pi Hty_tr) as [dom2' [cod2' [[u2 Hu2] [[v2 Hv2] [Hdom2_tr [_ Hpi_eq]]]]]].
  pose proof (Hd12_s k g2 L2 dom' dom2' Htc Hsc_d Hsc_d2 Htop Hdom_tr Hdom2_tr) as [Td Hd12].
  destruct Htop as [Hfg' [Hkle' [Hfg2' [Hbase' Hctx2]]]].
  assert (Htop' : VTrTopCtx env venv ps k (c_ctx_erase g) g2 L2) by (unfold VTrTopCtx; split_conj; assumption).
  pose proof (VTrCtx_to_VLCtxWF Hctx2) as HwfL2.
  pose proof (VLCtxWF_to_VCtxWF HwfL2) as HG2.
  destruct (VIsDefEq_uniq_same Hwf Hinj HG2 Hu1 Hd12) as [u_eq Hcu].
  assert (Hdom12 : VIsDefEq venv (List.length ps) (vl_ctx L2) dom' dom2' (VSort u1))
    by (eapply VDF_defeqDF; [exact (VDF_symm Hcu) | exact Hd12]).
  assert (Hs_pi : VHasType venv (List.length ps) (vl_ctx L2) s' (VForallE dom' cod2')).
  { eapply VDF_defeqDF; [eapply VDF_forallEDF; [exact (VDF_symm Hdom12) | exact Hv2] |].
    eapply VHasType_conv_U; [exact Hwf | exact Hinj | exact HG2 | exact Hs_ty | apply VIsDefEqU_symm; exact Hpi_eq]. }
  assert (Htc_p : ctx_top_closed (S k) (c_ctx_erase gb))
    by (eapply ctx_top_closed_alpha; [apply ctx_alpha_eq_sym; exact Hgb_eq | apply ctx_top_closed_push; [exact Htc | exact Hsc_d | intros ? H; discriminate]]).
  assert (Htop_p : VTrTopCtx env venv ps (S k) (push_binding (c_ctx_erase g) (c_erase dom) None)
                     (push_binding g2 (c_erase dom) None) (vl_push_lam L2 dom'))
    by (eapply VTrTopCtx_push_lam; [exact Htop' | exact Hdom_tr | exists u1; exact Hu1]).
  destruct (VTrTopCtx_alpha Hgb_eq Htop_p) as [ga' [_ Htop_gb]].
  assert (HwfL_d : VLCtxWF venv (List.length ps) (vl_push_lam L2 dom'))
    by (apply VLCtxWF_push_lam; [exact HwfL2 | exists u1; exact Hu1]).
  assert (Hs_lift_ty : VHasType venv (List.length ps) (dom' :: vl_ctx L2)
      (vlift s') (VForallE (vlift dom') (vliftN 1 1 cod2'))).
  { pose proof (VIsDefEq_weakN Hcl Hs_pi (VCtxLiftN_one dom' (vl_ctx L2))) as Hw1; exact Hw1. }
  assert (Happ_wf : VExprWF venv (List.length ps) (dom' :: vl_ctx L2) (VApp (vlift s') (VBVar 0)))
    by (exists (vinst0 (vliftN 1 1 cod2') (VBVar 0)); eapply VDF_appDF; [exact Hs_lift_ty | apply VDF_bvar; constructor]).
  assert (Happ_tr : VTrExpr env venv ps (vl_push_lam L2 dom') (c_erase app0) (VApp (vlift s') (VBVar 0))).
  { eapply VTrExpr_expr_eqb_transfer; [apply expr_eqb_sym; exact Happ0_eq |].
    change (EApp (lift 1 0 (c_erase other)) (EBVar 0)) with (core_apps (lift 1 0 (c_erase other)) [EBVar 0]).
    change (VApp (vlift s') (VBVar 0)) with (vapps (vlift s') [VBVar 0]).
    eapply VTrExpr_core_apps;
      [ exact Hves | exact HwfL_d | exact (VTrExpr_lift_lam dom' Hcl Hoth)
      | constructor; [apply VTrExprS_to_VTrExpr; eapply VTrExprS_bvar; [unfold vl_bvar; simpl; reflexivity | apply VDF_bvar; constructor] | constructor]
      | exact Happ_wf ]. }
  assert (Hsc_app0 : expr_scoped (S k) (c_erase app0)).
  { eapply expr_scoped_expr_eqb; [apply expr_eqb_sym; exact Happ0_eq |].
    pose proof (expr_scoped_lift 1 (cutoff := 0) (Nat.le_0_l k) Hsco) as [Hrl1 Hfl1].
    split; simpl; [lia | rewrite Hfl1; reflexivity]. }
  pose proof (Hbd_s (S k) ga' (vl_push_lam L2 dom') body' (VApp (vlift s') (VBVar 0))
                Htc_p Hsc_b Hsc_app0 Htop_gb Hbody_tr Happ_tr) as [Tb Hbd].
  assert (Hlam_eq : VIsDefEqU venv (List.length ps) (vl_ctx L2)
      (VLam dom' body') (VLam dom' (VApp (vlift s') (VBVar 0))))
    by (exists (VForallE dom' Tb); eapply VDF_lamDF; [exact Hu1 | exact Hbd]).
  assert (Heta_s : VIsDefEqU venv (List.length ps) (vl_ctx L2)
      (VLam dom' (VApp (vlift s') (VBVar 0))) s')
    by (exists (VForallE dom' cod2'); exact (VDF_eta Hs_pi)).
  eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 | apply VIsDefEqU_symm; exact Heq_lam |].
  eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 | exact Hlam_eq | exact Heta_s].
Qed.

Lemma c_compare_heads_sound env venv ps lookup nat_r str_r bool_r chk rec
    amap cmap st fuel g t s b st' :
  CMethodsSound env venv ps lookup nat_r str_r bool_r chk rec ->
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_ctx_wf env venv ps amap cmap g ->
  c_wf amap t ->
  c_wf amap s ->
  ExprWT env venv ps (c_ctx_erase g) (c_erase t) ->
  ExprWT env venv ps (c_ctx_erase g) (c_erase s) ->
  c_compare_heads lookup rec fuel g t s st = (Accept b, st') ->
  exists amap' cmap',
    amap_extends amap amap' /\
    cmap_extends cmap cmap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
    (b = true -> DefEqSound env venv ps (c_ctx_erase g) (c_erase t) (c_erase s)).
Proof.
  intros Hrec Hst Hcg Hwt Hws Htt Hts Hch.
  pose proof (css_env_sound Hst) as Hves.
  pose proof (ves_wf Hves) as Hwf.
  pose proof (ves_inj Hves) as Hinj.
  unfold c_compare_heads, c_bind, c_pure, c_ret in Hch.
  destruct t as [mt i|mt n|mt ?|mt ?|mt n us|mt tf0 ta0|mt nm1 bi1 d1 b1|mt ? ? ? ?|mt ? ? ? ? ?|mt own1 i1 a1|mt ?|mt ?];
  destruct s as [ms j|ms m|ms ?|ms ?|ms m vs|ms sf0 sa0|ms nm2 bi2 d2 b2|ms ? ? ? ?|ms ? ? ? ? ?|ms own2 j1 b1'|ms ?|ms ?];
    try (inversion Hch; subst; exists amap, cmap; split_conj;
         [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | intro H; discriminate]);
    try (destruct Hwt as [[_ [Hld Hlb]] [[_ [Hfd Hfb]] [[_ [Hpd Hpb]] [_ [Hdd Hdb]]]]];
         change (c_erase (CLam mt nm1 bi1 d1 b1)) with (ELam nm1 bi1 (c_erase d1) (c_erase b1)) in Htt |- *;
         exact (c_eta_compare_sound Hrec Hst Hcg (conj Hld (conj Hfd (conj Hpd Hdd))) (conj Hlb (conj Hfb (conj Hpb Hdb))) Hws Htt Hts Hch));
    try (destruct Hws as [[_ [Hld Hlb]] [[_ [Hfd Hfb]] [[_ [Hpd Hpb]] [_ [Hdd Hdb]]]]];
         change (c_erase (CLam ms nm2 bi2 d2 b2)) with (ELam nm2 bi2 (c_erase d2) (c_erase b2)) in Hts |- *;
         destruct (c_eta_compare_sound Hrec Hst Hcg (conj Hld (conj Hfd (conj Hpd Hdd))) (conj Hlb (conj Hfb (conj Hpb Hdb))) Hwt Hts Htt Hch)
           as [a_eta [c_eta [Ha1 [Hc1 [Hst1 Hdeq]]]]];
         exists a_eta, c_eta; split_conj; [exact Ha1 | exact Hc1 | exact Hst1 | intro Hb; apply DefEqSound_sym; exact (Hdeq Hb)]).
  - (* CBVar, CBVar *)
    inversion Hch; subst b st'.
    exists amap, cmap; split_conj; [apply amap_extends_refl | apply cmap_extends_refl | exact Hst |].
    intro Hij; apply Nat.eqb_eq in Hij; subst j.
    apply DefEqSound_refl_eqb; [exact Hves | apply expr_eqb_refl].
  - (* CFVar, CFVar *)
    inversion Hch; subst b st'.
    exists amap, cmap; split_conj; [apply amap_extends_refl | apply cmap_extends_refl | exact Hst |].
    intro Hnm; apply name_eqb_eq in Hnm; subst m.
    apply DefEqSound_refl_eqb; [exact Hves | apply expr_eqb_refl].
  - (* CConst, CConst *)
    destruct (name_eqb n m) eqn:Enm;
      [| inversion Hch; subst; exists amap, cmap; split_conj;
         [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | intro H; discriminate]].
    apply name_eqb_eq in Enm; subst m.
    destruct (levels_equiv fuel us vs) as [ok| |] eqn:Hlv; try discriminate.
    inversion Hch; subst b st'.
    exists amap, cmap; split_conj; [apply amap_extends_refl | apply cmap_extends_refl | exact Hst |].
    intro Hb; subst ok.
    intros k g2 L2 t' s' _ _ _ [_ [_ [_ [_ Hctx2]]]] Ht Hs.
    pose proof (VLCtxWF_to_VCtxWF (VTrCtx_to_VLCtxWF Hctx2)) as HG2.
    destruct (VTrExpr_inv_const Ht) as [ci1 [us' [Hci1 [Hus' [Hw_us [Hlu Heq_t]]]]]].
    destruct (VTrExpr_inv_const Hs) as [ci2 [vs' [Hci2 [Hvs' [Hw_vs [Hlv2 Heq_s]]]]]].
    rewrite Hci1 in Hci2; inversion Hci2; subst ci2; clear Hci2.
    pose proof (levels_equiv_sound_TrLevels fuel Hus' Hvs' Hlv) as Huv.
    eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 | apply VIsDefEqU_symm; exact Heq_t |].
    eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 |
      exists (vinstL us' (vc_type ci1)); eapply VDF_constDF; [exact Hci1 | exact Hw_us | exact Hw_vs |
        rewrite <- (TrLevels_length Hus'); exact Hlu | exact Huv] | exact Heq_s].
  - (* CApp, CApp *)
    pose proof (c_spine_erase (CApp mt tf0 ta0) []) as Hspt.
    pose proof (c_spine_erase (CApp ms sf0 sa0) []) as Hsps.
    pose proof (c_spine_wf Hwt (Forall_nil _)) as Hwpt.
    pose proof (c_spine_wf Hws (Forall_nil _)) as Hwps.
    destruct (c_spine (CApp mt tf0 ta0) []) as [tf ta]; cbn [fst snd map] in Hspt;
      change (core_apps (c_erase (CApp mt tf0 ta0)) []) with (c_erase (CApp mt tf0 ta0)) in Hspt.
    destruct (c_spine (CApp ms sf0 sa0) []) as [sf sa]; cbn [fst snd map] in Hsps;
      change (core_apps (c_erase (CApp ms sf0 sa0)) []) with (c_erase (CApp ms sf0 sa0)) in Hsps.
    destruct Hwpt as [Hwtf Hwta]. destruct Hwps as [Hwsf Hwsa].
    destruct (Nat.eqb (List.length ta) (List.length sa)) eqn:Elen;
      [| inversion Hch; subst; exists amap, cmap; split_conj;
         [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | intro H; discriminate]].
    rewrite <- Hspt in Htt. rewrite <- Hsps in Hts.
    destruct (ExprWT_core_apps_inv Htt) as [Httf Htta_m].
    destruct (ExprWT_core_apps_inv Hts) as [Htsf Htsa_m].
    rewrite Forall_map in Htta_m, Htsa_m.
    destruct (cm_defeq rec g tf sf st) as [[ok| |] st1] eqn:Hhd; try discriminate.
    destruct (cms_defeq Hrec Hst Hcg Hwtf Hwsf Httf Htsf Hhd) as [a1 [c1 [Ha1 [Hc1 [Hst1 Hh_deq]]]]].
    destruct ok;
      [| inversion Hch; subst b st'; exists a1, c1; split_conj; [exact Ha1 | exact Hc1 | exact Hst1 | intro H; discriminate]].
    destruct (c_compare_args_cheap_first_sound Hrec Hst1 (c_ctx_wf_mono Ha1 Hc1 Hcg)
                (Forall_impl _ (fun x Hx => c_wf_mono Ha1 Hx) Hwta)
                (Forall_impl _ (fun y Hy => c_wf_mono Ha1 Hy) Hwsa)
                Htta_m Htsa_m Hch) as [a2 [c2 [Ha2 [Hc2 [Hst2 Hargs]]]]].
    exists a2, c2; split_conj;
      [ eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption | exact Hst2 |].
    intro Hb; subst b.
    pose proof (Hh_deq eq_refl) as Hhead. pose proof (Hargs eq_refl) as Hfa.
    intros k g2 L2 t' s' Htc Hsct Hscs Htop Ht' Hs'.
    rewrite <- Hspt in Hsct, Ht'. rewrite <- Hsps in Hscs, Hs'.
    destruct (expr_scoped_core_apps_inv Hsct) as [Hsc_tf Hsc_ta].
    destruct (expr_scoped_core_apps_inv Hscs) as [Hsc_sf Hsc_sa].
    destruct (VTrExpr_core_apps_inv Ht') as [tf' [ta' [Heq_t [Htf Hta]]]].
    destruct (VTrExpr_core_apps_inv Hs') as [sf' [sa' [Heq_s [Hsf Hsa]]]].
    pose proof (Hhead k g2 L2 tf' sf' Htc Hsc_tf Hsc_sf Htop (VTrExprS_to_VTrExpr Htf) (VTrExprS_to_VTrExpr Hsf)) as Hhead_eq.
    assert (Hargs_eq : Forall2 (VIsDefEqU venv (List.length ps) (vl_ctx L2)) ta' sa').
    { clear -Htc Htop Hfa Hsc_ta Hsc_sa Hta Hsa.
      revert ta' sa' Hsc_ta Hsc_sa Hta Hsa.
      induction Hfa as [|x y rx ry Hxy Hrest IH]; intros ta' sa' Hsc_t Hsc_s Ht Hs; simpl in Hsc_t, Hsc_s, Ht, Hs.
      - inversion Ht; inversion Hs; subst; constructor.
      - inversion Hsc_t as [|? ? Hsc_x Hsc_rx]; subst.
        inversion Hsc_s as [|? ? Hsc_y Hsc_ry]; subst.
        inversion Ht as [|? x' ? rx' Hx Hrx]; subst.
        inversion Hs as [|? y' ? ry' Hy Hry]; subst.
        constructor;
          [ exact (Hxy k g2 L2 x' y' Htc Hsc_x Hsc_y Htop (VTrExprS_to_VTrExpr Hx) (VTrExprS_to_VTrExpr Hy))
          | exact (IH rx' ry' Hsc_rx Hsc_ry Hrx Hry) ]. }
    destruct Htop as [_ [_ [_ [_ Hctx2]]]].
    pose proof (VLCtxWF_to_VCtxWF (VTrCtx_to_VLCtxWF Hctx2)) as HG2.
    destruct (vapps_defeq_congr_l Hwf Hinj HG2 (VIsDefEqU_refl_l Heq_t) Hhead_eq Hargs_eq) as [_ Happs].
    eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 | apply VIsDefEqU_symm; exact Heq_t |].
    eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 | exact Happs | exact Heq_s].
  - (* CProj, CProj *)
    destruct (Nat.eqb i1 j1) eqn:Eij;
      [| inversion Hch; subst; exists amap, cmap; split_conj;
         [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | intro H; discriminate]].
    apply Nat.eqb_eq in Eij; subst j1.
    destruct Hwt as [[_ Hla] [[_ Hfa] [[_ Hpa] [_ Hda]]]].
    destruct Hws as [[_ Hlb] [[_ Hfb] [[_ Hpb] [_ Hdb]]]].
    destruct (cms_defeq Hrec Hst Hcg (conj Hla (conj Hfa (conj Hpa Hda))) (conj Hlb (conj Hfb (conj Hpb Hdb)))
                (ExprWT_proj_inv Htt) (ExprWT_proj_inv Hts) Hch)
      as [ap [cp [Ha1 [Hc1 [Hst1 Hab]]]]].
    exists ap, cp; split_conj; [exact Ha1 | exact Hc1 | exact Hst1 |].
    intro Hb; pose proof (Hab Hb) as Hab_s.
    intros k g2 L2 t' s' Htc Hsct Hscs Htop Ht' Hs'.
    destruct (VTrExpr_inv_proj Ht') as [a1' [pv1 [fty1 [Ha1_tr [Hp1 Heq_t]]]]].
    destruct (VTrExpr_inv_proj Hs') as [b1'' [pv2 [fty2 [Hb1_tr [Hp2 Heq_s]]]]].
    pose proof (Hab_s k g2 L2 a1' b1'' Htc Hsct Hscs Htop Ha1_tr Hb1_tr) as Hab_df.
    destruct Htop as [_ [_ [_ [_ Hctx2]]]].
    pose proof (VLCtxWF_to_VCtxWF (VTrCtx_to_VLCtxWF Hctx2)) as HG2.
    pose proof (VTrProj_congr Hves HG2 Hp1 Hp2 Hab_df) as Hpv.
    eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 | apply VIsDefEqU_symm; exact Heq_t |].
    eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 | exact Hpv | exact Heq_s].
Qed.

Lemma c_compare_fields_sound env venv ps lookup nat_r str_r bool_r chk rec g owner val :
  CMethodsSound env venv ps lookup nat_r str_r bool_r chk rec ->
  forall fields start amap cmap st b st',
    CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
    c_ctx_wf env venv ps amap cmap g ->
    c_wf amap val ->
    Forall (c_wf amap) fields ->
    Forall (fun f => ExprWT env venv ps (c_ctx_erase g) (c_erase f)) fields ->
    (forall i, start <= i -> i < start + List.length fields ->
       ExprWT env venv ps (c_ctx_erase g) (EProj owner i (c_erase val))) ->
    c_compare_fields rec g owner val start fields st = (Accept b, st') ->
    exists amap' cmap',
      amap_extends amap amap' /\
      cmap_extends cmap cmap' /\
      CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
      (b = true ->
         Forall2 (fun idx f => DefEqSound env venv ps (c_ctx_erase g) (EProj owner idx (c_erase val)) (c_erase f))
           (seq start (List.length fields)) fields).
Proof.
  intro Hrec.
  induction fields as [|f rest IH]; intros start amap cmap st b st' Hst Hcg Hwval Hwf_f Hwt_f Hprojs Hcf;
    cbn [c_compare_fields] in Hcf; unfold c_bind, c_ret in Hcf.
  - inversion Hcf; subst b st'; exists amap, cmap; split_conj;
      [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | intro; constructor].
  - inversion Hwf_f as [|? ? Hw1 Hwr]; subst.
    inversion Hwt_f as [|? ? Ht1 Htr]; subst.
    destruct (cm_defeq rec g (mk_cproj owner start val) f st) as [[ok| |] st1] eqn:Hpf; try discriminate.
    destruct (cms_defeq Hrec Hst Hcg (c_wf_mk_cproj owner start Hwval) Hw1
                (Hprojs start (Nat.le_refl _) (ltac:(simpl; lia))) Ht1 Hpf)
      as [a1 [c1 [Ha1 [Hc1 [Hst1 Hdeq1]]]]].
    destruct ok;
      [| inversion Hcf; subst b st'; exists a1, c1; split_conj; [exact Ha1 | exact Hc1 | exact Hst1 | intro H; discriminate]].
    destruct (IH (S start) a1 c1 st1 b st' Hst1 (c_ctx_wf_mono Ha1 Hc1 Hcg)
                (c_wf_mono Ha1 Hwval) (Forall_impl _ (fun z Hz => c_wf_mono Ha1 Hz) Hwr)
                Htr (fun i Hi1 Hi2 => Hprojs i (ltac:(lia)) (ltac:(simpl; lia))) Hcf)
      as [a2 [c2 [Ha2 [Hc2 [Hst2 Hrest]]]]].
    exists a2, c2; split_conj;
      [ eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption | exact Hst2 |].
    intro Hb; simpl; constructor; [exact (Hdeq1 eq_refl) | exact (Hrest Hb)].
Qed.

Lemma c_structure_eta_sound env venv ps lookup nat_r str_r bool_r chk rec
    amap cmap st g val constructed b st' :
  CMethodsSound env venv ps lookup nat_r str_r bool_r chk rec ->
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_ctx_wf env venv ps amap cmap g ->
  c_wf amap val ->
  c_wf amap constructed ->
  ExprWT env venv ps (c_ctx_erase g) (c_erase val) ->
  ExprWT env venv ps (c_ctx_erase g) (c_erase constructed) ->
  c_structure_eta lookup env rec g val constructed st = (Accept b, st') ->
  exists amap' cmap',
    amap_extends amap amap' /\
    cmap_extends cmap cmap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
    (b = true -> DefEqSound env venv ps (c_ctx_erase g) (c_erase val) (c_erase constructed)).
Proof.
  intros Hrec Hst Hcg Hwv Hwc Htv Htc_e Hse.
  pose proof (css_env_sound Hst) as Hves.
  pose proof (ves_wf Hves) as Hwf.
  pose proof (ves_inj Hves) as Hinj.
  assert (Hfg : free_context (c_ctx_erase g) = [])
    by (unfold c_ctx_erase; simpl; rewrite (proj1 Hcg); reflexivity).
  unfold c_structure_eta, c_bind, c_ret in Hse.
  pose proof (c_spine_erase constructed []) as Hsp.
  pose proof (c_spine_wf Hwc (Forall_nil _)) as Hwsp.
  destruct (c_spine constructed []) as [head args]; cbn [fst snd map] in Hsp.
  change (core_apps (c_erase constructed) []) with (c_erase constructed) in Hsp.
  destruct head as [| | | |mh ctor us| | | | | | |];
    try (inversion Hse; subst; exists amap, cmap; split_conj;
         [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | intro H; discriminate]).
  destruct (c_spine val []) as [vhead vargs].
  destruct (match vhead with
            | CConst _ vctor _ => name_eqb vctor ctor && Nat.eqb (List.length vargs) (List.length args)
            | _ => false end);
    [inversion Hse; subst; exists amap, cmap; split_conj;
     [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | intro H; discriminate] |].
  rewrite (@c_core_constructor_eq lookup env ctor (css_lookup Hst)) in Hse.
  destruct (Checker.core_constructor env ctor) as [cdat|] eqn:Hctor;
    [| inversion Hse; subst; exists amap, cmap; split_conj;
       [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | intro H; discriminate]].
  rewrite (@c_core_structure_eq lookup env (ctor_induct cdat) (css_lookup Hst)) in Hse.
  destruct (Checker.core_structure env (ctor_induct cdat) &&
            Nat.eqb (List.length args) (ctor_num_params cdat + ctor_num_fields cdat)) eqn:Echk;
    [| inversion Hse; subst; exists amap, cmap; split_conj;
       [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | intro H; discriminate]].
  apply andb_true_iff in Echk as [Hstruct Hlen_args]; apply Nat.eqb_eq in Hlen_args.
  destruct (cm_infer rec g val st) as [[vt| |] st1] eqn:Hivt; try discriminate.
  destruct (cms_infer Hrec Hst Hcg Hwv (or_intror Htv) Hivt)
    as [a1 [c1 [Ha1 [Hc1 [Hst1 [Hwvt [_ Hin_v]]]]]]].
  destruct (cm_infer rec g constructed st1) as [[ct| |] st2] eqn:Hict; try discriminate.
  destruct (cms_infer Hrec Hst1 (c_ctx_wf_mono Ha1 Hc1 Hcg) (c_wf_mono Ha1 Hwc) (or_intror Htc_e) Hict)
    as [a2 [c2 [Ha2 [Hc2 [Hst2 [Hwct [_ Hin_c]]]]]]].
  assert (Ha02 : amap_extends amap a2) by (eapply amap_extends_trans; eassumption).
  assert (Hc02 : cmap_extends cmap c2) by (eapply cmap_extends_trans; eassumption).
  assert (Hwt_vt : ExprWT env venv ps (c_ctx_erase g) (c_erase vt))
    by (eapply ExprWT_infer_nochk; [exact Hfg | exact Hin_v | exact Htv]).
  assert (Hwt_ct : ExprWT env venv ps (c_ctx_erase g) (c_erase ct))
    by (eapply ExprWT_infer_nochk; [exact Hfg | exact Hin_c | exact Htc_e]).
  destruct (cm_defeq rec g vt ct st2) as [[ok| |] st3] eqn:Hvt_ct; try discriminate.
  destruct (cms_defeq Hrec Hst2 (c_ctx_wf_mono Ha02 Hc02 Hcg) (c_wf_mono Ha2 Hwvt) Hwct Hwt_vt Hwt_ct Hvt_ct)
    as [a3 [c3 [Ha3 [Hc3 [Hst3 Hvt_ct_s]]]]].
  assert (Ha03 : amap_extends amap a3) by (eapply amap_extends_trans; eassumption).
  assert (Hc03 : cmap_extends cmap c3) by (eapply cmap_extends_trans; eassumption).
  destruct ok;
    [| inversion Hse; subst b st'; exists a3, c3; split_conj;
       [exact Ha03 | exact Hc03 | exact Hst3 | intro H; discriminate]].
  pose proof (Hvt_ct_s eq_refl) as Hvt_ct_eq.
  (* Extract ves_struct_eta data for any (k, g2, L2, v', c') *)
  assert (Heta_ctx : forall k g2 L2 v' c',
    ctx_top_closed k (c_ctx_erase g) ->
    expr_scoped k (c_erase val) ->
    expr_scoped k (c_erase constructed) ->
    VTrTopCtx env venv ps k (c_ctx_erase g) g2 L2 ->
    VTrExpr env venv ps L2 (c_erase val) v' ->
    VTrExpr env venv ps L2 (c_erase constructed) c' ->
    exists us' args',
      VTrExprS env venv ps L2 (EConst ctor us) (VConst ctor us') /\
      Forall2 (VTrExprS env venv ps L2) (map c_erase args) args' /\
      VIsDefEqU venv (List.length ps) (vl_ctx L2) (vapps (VConst ctor us') args') c' /\
      (forall i, i < ctor_num_fields cdat ->
         exists fty, VTrProj env venv (List.length ps) (vl_ctx L2) (ctor_induct cdat) i v'
                       (vproj_expr (ctor_induct cdat) i us' (firstn (ctor_num_params cdat) args') v') fty) /\
      VIsDefEq venv (List.length ps) (vl_ctx L2) v'
        (vapps (VConst ctor us')
           (firstn (ctor_num_params cdat) args' ++
            map (fun i => vproj_expr (ctor_induct cdat) i us' (firstn (ctor_num_params cdat) args') v')
                (seq 0 (ctor_num_fields cdat))))
        (vapps (VConst (ctor_induct cdat) us') (firstn (ctor_num_params cdat) args'))).
  { intros k g2 L2 v' c' Htc Hsc_v Hsc_c Htop Hv Hc.
    destruct (Hin_v k g2 L2 v' Htc Hsc_v Htop Hv) as [Hsc_vt [vt' [Hvt_tr Hv_vt]]].
    destruct (Hin_c k g2 L2 c' Htc Hsc_c Htop Hc) as [Hsc_ct [ct' [Hct_tr Hc_ct]]].
    pose proof (Hvt_ct_eq k g2 L2 vt' ct' Htc Hsc_vt Hsc_ct Htop Hvt_tr Hct_tr) as Hvt_ct'.
    destruct Htop as [_ [_ [_ [_ Hctx2]]]].
    pose proof (VLCtxWF_to_VCtxWF (VTrCtx_to_VLCtxWF Hctx2)) as HG2.
    rewrite <- Hsp in Hc.
    destruct (VTrExpr_core_apps_inv Hc) as [h' [args' [Heq_c [Htr_h Htr_args]]]].
    inversion Htr_h as [| | | ? ? cic ? us' Hcic Hus' Hlen_us | | | | | | | |]; subst.
    assert (Hlen_args' : List.length args' = ctor_num_params cdat + ctor_num_fields cdat)
      by (rewrite <- (Forall2_length Htr_args), length_map; exact Hlen_args).
    assert (Hc_apps_ty : VHasType venv (List.length ps) (vl_ctx L2) (vapps (VConst ctor us') args') ct')
      by (eapply VIsDefEqU_hasType_r; [exact Hwf | exact Hinj | exact HG2 | exact Hc_ct | apply VIsDefEqU_symm; exact Heq_c]).
    destruct (ves_ctor_type_head Hves HG2 Hctor Hlen_args' Hc_apps_ty) as [info [idxs [Hi [Hcnp [Hli Hct_head]]]]].
    pose proof Hstruct as Hstruct_orig.
    unfold Checker.core_structure in Hstruct; rewrite Hi in Hstruct.
    apply andb_true_iff in Hstruct as [Hs1 Hctors_len]; apply andb_true_iff in Hs1 as [_ Hidx0]; apply Nat.eqb_eq in Hidx0.
    destruct idxs; simpl in Hli; try lia; rewrite app_nil_r in Hct_head.
    pose proof Hctor as Hctor_orig.
    unfold Checker.core_constructor in Hctor.
    destruct (find_decl ctor env) as [d_ctor|] eqn:Hfind_ctor; [|discriminate].
    destruct (decl_kind_of d_ctor) as [| | | | | |c0| | | | |] eqn:Hk_ctor; try discriminate.
    inversion Hctor; subst c0; clear Hctor.
    assert (Hctors : ind_ctors info = [ctor]).
    { pose proof Hi as Hi'. unfold Checker.core_inductive in Hi'.
      destruct (find_decl (ctor_induct cdat) env) as [d_ind|] eqn:Hfi; [|discriminate].
      destruct (decl_kind_of d_ind) as [| | | | |i0| | | | | |] eqn:Hki; try discriminate.
      inversion Hi'; subst i0; clear Hi'.
      destruct (ves_ind_shape Hves Hfi Hki Hfind_ctor Hk_ctor) as [[_ Hin] _].
      specialize (Hin eq_refl).
      destruct (ind_ctors info) as [|c1' [|c2' rest']]; simpl in Hctors_len, Hin; try discriminate.
      destruct Hin as [-> | []]; reflexivity. }
    pose proof (ves_constants Hves Hfind_ctor) as Hdc; rewrite Hk_ctor in Hdc.
    destruct Hdc as [ci2 [Hci2 [Huv2 _]]]; rewrite Hcic in Hci2; inversion Hci2; subst ci2; clear Hci2.
    assert (Hv_head : VHasType venv (List.length ps) (vl_ctx L2) v'
        (vapps (VConst (ctor_induct cdat) us') (firstn (ctor_num_params cdat) args'))).
    { eapply VHasType_conv_U; [exact Hwf | exact Hinj | exact HG2 | exact Hv_vt |].
      eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 | exact Hvt_ct' | exact Hct_head]. }
    assert (Hlen_p : List.length (firstn (ctor_num_params cdat) args') = ind_num_params info)
      by (rewrite length_firstn; lia).
    assert (Hwf_us' : Forall (vlevel_wf (List.length ps)) us') by (eapply TrLevels_wf; exact Hus').
    assert (Hlen_us' : List.length us' = List.length (decl_params d_ctor))
      by (rewrite <- (TrLevels_length Hus'); lia).
    destruct (ves_struct_eta Hves HG2 Hstruct_orig Hi Hctors Hfind_ctor Hk_ctor
                Hlen_p Hcnp Hwf_us' Hlen_us' Hv_head) as [Hprojs Heta_v].
    exists us', args'; split_conj; assumption. }
  assert (Hproj_tr : forall L2 us' params' v' i fty,
    VLCtxWF venv (List.length ps) L2 ->
    VTrExpr env venv ps L2 (c_erase val) v' ->
    VTrProj env venv (List.length ps) (vl_ctx L2) (ctor_induct cdat) i v'
      (vproj_expr (ctor_induct cdat) i us' params' v') fty ->
    VTrExpr env venv ps L2 (EProj (ctor_induct cdat) i (c_erase val))
      (vproj_expr (ctor_induct cdat) i us' params' v')).
  { intros L2 us' params' v' i fty HwfL2 Hv Hp.
    pose proof (VLCtxWF_to_VCtxWF HwfL2) as HG2.
    destruct Hv as [v0 [Hv0 [Tv Hveq]]].
    inversion Hp as [info0 ctor0 c0 d0 us0 ps0 idxs0 Hi0 Hc0 Hd0 Hk0 Hlt0 Hlp0 Hli0 Hw0 Hlu0 Hst0 Hpv0 Hty0].
    inversion Hpv0 as [Hpf_eq].
    assert (Hty0' : VHasType venv (List.length ps) (vl_ctx L2)
        (VApp (vapps (VConst (proj_const_name (ctor_induct cdat) i) us0) ps0) v') fty)
      by (rewrite <- Hpf_eq; exact Hty0).
    assert (Hpv_eq : VIsDefEqU venv (List.length ps) (vl_ctx L2)
        (vproj_expr (ctor_induct cdat) i us0 ps0 v0) (vproj_expr (ctor_induct cdat) i us0 ps0 v')).
    { unfold vproj_expr in *.
      destruct (VHasType_app_inv Hwf HG2 Hty0') as [Ap [Bp [Hpf_a Hpe_a]]].
      destruct (VIsDefEq_uniq_same Hwf Hinj HG2 Hpe_a (VIsDefEq_refl_r Hveq)) as [up Hcp].
      exists (vinst0 Bp v0); eapply VDF_appDF; [exact Hpf_a | eapply VDF_defeqDF; [exact (VDF_symm Hcp) | exact Hveq]]. }
    destruct Hpv_eq as [Tpv Hpv_eq'].
    exists (vproj_expr (ctor_induct cdat) i us0 ps0 v0); split.
    - eapply VTrExprS_proj; [exact Hv0 |].
      eapply VTrProj_intro; try eassumption; [| reflexivity | exact (VIsDefEq_refl_l Hpv_eq')].
      eapply VIsDefEqU_hasType_r; [exact Hwf | exact Hinj | exact HG2 | exact Hst0 | apply VIsDefEqU_symm; exists Tv; exact Hveq].
    - unfold vproj_expr in *; rewrite Hpf_eq; exists Tpv; exact Hpv_eq'. }
  assert (Hwt_projs : forall i, 0 <= i -> i < 0 + List.length (skipn (ctor_num_params cdat) args) ->
    ExprWT env venv ps (c_ctx_erase g) (EProj (ctor_induct cdat) i (c_erase val))).
  { intros i _ Hi_lt L Hctx.
    rewrite length_skipn, Hlen_args in Hi_lt.
    destruct (Htv L Hctx) as [v' Hv']. destruct (Htc_e L Hctx) as [c' Hc'].
    pose proof (VTrCtx_to_VLCtxWF Hctx) as HwfL.
    destruct Hctx as [Htf Htb].
    assert (HfrL : vl_free L = []) by (rewrite Hfg in Htf; inversion Htf; reflexivity).
    assert (Hsc_v : expr_scoped (List.length (bound_context (c_ctx_erase g))) (c_erase val)).
    { pose proof (expr_scoped_VTrExpr Hv' HfrL) as Hs0; rewrite <- (VTrBoundCtx_length Htb) in Hs0; exact Hs0. }
    assert (Hsc_c : expr_scoped (List.length (bound_context (c_ctx_erase g))) (c_erase constructed)).
    { pose proof (expr_scoped_VTrExpr Hc' HfrL) as Hs0; rewrite <- (VTrBoundCtx_length Htb) in Hs0; exact Hs0. }
    destruct (Heta_ctx _ _ L v' c' (ctx_top_closed_full Hfg (conj Htf Htb)) Hsc_v Hsc_c
                (VTrTopCtx_full Hfg (conj Htf Htb)) Hv' Hc') as [us' [args' [_ [_ [_ [Hprojs _]]]]]].
    destruct (Hprojs i (ltac:(lia))) as [fty Hp].
    exists (vproj_expr (ctor_induct cdat) i us' (firstn (ctor_num_params cdat) args') v').
    exact (Hproj_tr L us' (firstn (ctor_num_params cdat) args') v' i fty HwfL Hv' Hp). }
  destruct Hwsp as [_ Hwargs].
  rewrite <- Hsp in Htc_e; destruct (ExprWT_core_apps_inv Htc_e) as [_ Hwt_args_m]; rewrite Forall_map in Hwt_args_m.
  assert (Hw_skip : Forall (c_wf a3) (skipn (ctor_num_params cdat) args)).
  { apply Forall_skipn; eapply Forall_impl; [| exact Hwargs]; intros x Hx; exact (c_wf_mono Ha03 Hx). }
  destruct (c_compare_fields_sound Hrec Hst3 (c_ctx_wf_mono Ha03 Hc03 Hcg) (c_wf_mono Ha03 Hwv)
              Hw_skip (Forall_skipn (ctor_num_params cdat) Hwt_args_m) Hwt_projs Hse)
    as [a4 [c4 [Ha4 [Hc4 [Hst4 Hfields]]]]].
  exists a4, c4; split_conj;
    [ eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption | exact Hst4 |].
  intro Hb; pose proof (Hfields Hb) as Hfs.
  intros k g2 L2 v' c' Htc Hsc_v Hsc_c Htop Hv Hc.
  destruct (Heta_ctx k g2 L2 v' c' Htc Hsc_v Hsc_c Htop Hv Hc) as [us' [args' [Htr_h [Htr_args [Heq_c [Hprojs Heta_v]]]]]].
  rewrite <- Hsp in Hsc_c; destruct (expr_scoped_core_apps_inv Hsc_c) as [_ Hsc_args].
  destruct Htop as [Hfg' [Hkle' [Hfg2' [Hbase' Hctx2]]]].
  assert (Htop' : VTrTopCtx env venv ps k (c_ctx_erase g) g2 L2) by (unfold VTrTopCtx; split_conj; assumption).
  pose proof (VTrCtx_to_VLCtxWF Hctx2) as HwfL2.
  pose proof (VLCtxWF_to_VCtxWF HwfL2) as HG2.
  rewrite length_skipn, Hlen_args in Hfs.
  replace (ctor_num_params cdat + ctor_num_fields cdat - ctor_num_params cdat) with (ctor_num_fields cdat) in Hfs by lia.
  assert (Hfields_eq : Forall2 (VIsDefEqU venv (List.length ps) (vl_ctx L2))
      (map (fun i => vproj_expr (ctor_induct cdat) i us' (firstn (ctor_num_params cdat) args') v')
           (seq 0 (ctor_num_fields cdat)))
      (skipn (ctor_num_params cdat) args')).
  { pose proof (Forall_skipn (ctor_num_params cdat) Hsc_args) as Hsc_sk.
    rewrite skipn_map in Hsc_sk.
    pose proof (Forall2_skipn (Forall2_VTrExprS_to_VTrExpr Htr_args) (ctor_num_params cdat)) as Htr_sk.
    rewrite skipn_map in Htr_sk.
    set (sk := skipn (ctor_num_params cdat) args) in *.
    set (sk' := skipn (ctor_num_params cdat) args') in *.
    clearbody sk'.
    assert (Hprojs_in : Forall (fun i => exists fty,
      VTrProj env venv (List.length ps) (vl_ctx L2) (ctor_induct cdat) i v'
        (vproj_expr (ctor_induct cdat) i us' (firstn (ctor_num_params cdat) args') v') fty)
      (seq 0 (ctor_num_fields cdat))).
    { apply Forall_forall; intros i Hi; apply in_seq in Hi; apply Hprojs; lia. }
    clear -Htc Hsc_v Htop' Hv HwfL2 Hproj_tr Hfs Hsc_sk Htr_sk Hprojs_in.
    revert sk' Hsc_sk Htr_sk Hprojs_in.
    induction Hfs as [|idx f ridx rf Hdf Hrest IH]; intros sk' Hsc_sk Htr_sk Hpin; simpl in *.
    - inversion Htr_sk; constructor.
    - inversion Hsc_sk as [|? ? Hsc_f Hsc_rf]; subst.
      inversion Htr_sk as [|? f' ? rf' Hf Hrf]; subst.
      inversion Hpin as [|? ? [fty Hp] Hpr]; subst.
      constructor;
        [ exact (Hdf k g2 L2 _ f' Htc Hsc_v Hsc_f Htop' (Hproj_tr L2 us' (firstn (ctor_num_params cdat) args') v' idx fty HwfL2 Hv Hp) Hf)
        | exact (IH rf' Hsc_rf Hrf Hpr) ]. }
  assert (Hp_refl : Forall2 (VIsDefEqU venv (List.length ps) (vl_ctx L2))
      (firstn (ctor_num_params cdat) args') (firstn (ctor_num_params cdat) args')).
  { apply Forall2_firstn; clear -Htr_args; induction Htr_args as [|x y r1 r2 Hxy Hr IH]; constructor;
      [destruct (VTrExprS_has_type Hxy) as [T HT]; exists T; exact HT | exact IH]. }
  assert (Hall_eq : Forall2 (VIsDefEqU venv (List.length ps) (vl_ctx L2))
      (firstn (ctor_num_params cdat) args' ++
       map (fun i => vproj_expr (ctor_induct cdat) i us' (firstn (ctor_num_params cdat) args') v')
           (seq 0 (ctor_num_fields cdat))) args').
  { pose proof (Forall2_app Hp_refl Hfields_eq) as Happ; rewrite firstn_skipn in Happ; exact Happ. }
  assert (Hh_refl : VIsDefEqU venv (List.length ps) (vl_ctx L2) (VConst ctor us') (VConst ctor us'))
    by (destruct (VTrExprS_has_type Htr_h) as [T HT]; exists T; exact HT).
  assert (Hwf_eta : VExprWF venv (List.length ps) (vl_ctx L2)
      (vapps (VConst ctor us')
         (firstn (ctor_num_params cdat) args' ++
          map (fun i => vproj_expr (ctor_induct cdat) i us' (firstn (ctor_num_params cdat) args') v')
              (seq 0 (ctor_num_fields cdat)))))
    by (exists (vapps (VConst (ctor_induct cdat) us') (firstn (ctor_num_params cdat) args')); exact (VIsDefEq_refl_r Heta_v)).
  destruct (vapps_defeq_congr_l Hwf Hinj HG2 Hwf_eta Hh_refl Hall_eq) as [_ Hcongr].
  eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 |
    exists (vapps (VConst (ctor_induct cdat) us') (firstn (ctor_num_params cdat) args')); exact Heta_v |].
  eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 | exact Hcongr | exact Heq_c].
Qed.

Lemma c_unit_like_sound env venv ps lookup nat_r str_r bool_r chk rec
    amap cmap st g t s b st' :
  CMethodsSound env venv ps lookup nat_r str_r bool_r chk rec ->
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_ctx_wf env venv ps amap cmap g ->
  c_wf amap t ->
  c_wf amap s ->
  ExprWT env venv ps (c_ctx_erase g) (c_erase t) ->
  ExprWT env venv ps (c_ctx_erase g) (c_erase s) ->
  c_unit_like lookup env rec g t s st = (Accept b, st') ->
  exists amap' cmap',
    amap_extends amap amap' /\
    cmap_extends cmap cmap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
    (b = true -> DefEqSound env venv ps (c_ctx_erase g) (c_erase t) (c_erase s)).
Proof.
  intros Hrec Hst Hcg Hwt Hws Htt Hts Hul.
  pose proof (css_env_sound Hst) as Hves.
  pose proof (ves_wf Hves) as Hwf.
  pose proof (ves_inj Hves) as Hinj.
  assert (Hfg : free_context (c_ctx_erase g) = [])
    by (unfold c_ctx_erase; simpl; rewrite (proj1 Hcg); reflexivity).
  unfold c_unit_like, c_bind, c_ret in Hul.
  destruct (cm_infer rec g t st) as [[ty0| |] st1] eqn:Hit; try discriminate.
  destruct (cms_infer Hrec Hst Hcg Hwt (or_intror Htt) Hit)
    as [a1 [c1 [Ha1 [Hc1 [Hst1 [Hwty0 [_ Hin_t]]]]]]].
  destruct (cm_whnf rec g ty0 st1) as [[ty| |] st2] eqn:Hwt1; try discriminate.
  destruct (cms_whnf Hrec Hst1 (c_ctx_wf_mono Ha1 Hc1 Hcg) Hwty0 Hwt1)
    as [a2 [c2 [Ha2 [Hc2 [Hst2 [Hwty Hws_ty]]]]]].
  assert (Ha02 : amap_extends amap a2) by (eapply amap_extends_trans; eassumption).
  assert (Hc02 : cmap_extends cmap c2) by (eapply cmap_extends_trans; eassumption).
  pose proof (c_spine_erase ty []) as Hsp.
  destruct (c_spine ty []) as [head args]; cbn [fst snd map] in Hsp, Hul.
  change (core_apps (c_erase ty) []) with (c_erase ty) in Hsp.
  destruct head as [| | | |mh owner us| | | | | | |];
    try (inversion Hul; subst; exists a2, c2; split_conj;
         [exact Ha02 | exact Hc02 | exact Hst2 | intro H; discriminate]).
  rewrite (@c_core_structure_eq lookup env owner (css_lookup Hst2)) in Hul.
  destruct (Checker.core_structure env owner) eqn:Hstruct;
    [| inversion Hul; subst; exists a2, c2; split_conj;
       [exact Ha02 | exact Hc02 | exact Hst2 | intro H; discriminate]].
  rewrite (@c_core_inductive_eq lookup env owner (css_lookup Hst2)) in Hul.
  destruct (Checker.core_inductive env owner) as [info|] eqn:Hi;
    [| inversion Hul; subst; exists a2, c2; split_conj;
       [exact Ha02 | exact Hc02 | exact Hst2 | intro H; discriminate]].
  destruct (ind_ctors info) as [|ctor [|? ?]] eqn:Hctors;
    try (inversion Hul; subst; exists a2, c2; split_conj;
         [exact Ha02 | exact Hc02 | exact Hst2 | intro H; discriminate]).
  rewrite (@c_core_constructor_eq lookup env ctor (css_lookup Hst2)) in Hul.
  destruct (Checker.core_constructor env ctor) as [cdat|] eqn:Hctor;
    [| inversion Hul; subst; exists a2, c2; split_conj;
       [exact Ha02 | exact Hc02 | exact Hst2 | intro H; discriminate]].
  destruct (Nat.eqb (ctor_num_fields cdat) 0) eqn:Hnf0;
    [| inversion Hul; subst; exists a2, c2; split_conj;
       [exact Ha02 | exact Hc02 | exact Hst2 | intro H; discriminate]].
  apply Nat.eqb_eq in Hnf0.
  destruct (cm_infer rec g s st2) as [[sty| |] st3] eqn:His; try discriminate.
  destruct (cms_infer Hrec Hst2 (c_ctx_wf_mono Ha02 Hc02 Hcg) (c_wf_mono Ha02 Hws) (or_intror Hts) His)
    as [a3 [c3 [Ha3 [Hc3 [Hst3 [Hwsty [_ Hin_s]]]]]]].
  assert (Ha03 : amap_extends amap a3) by (eapply amap_extends_trans; eassumption).
  assert (Hc03 : cmap_extends cmap c3) by (eapply cmap_extends_trans; eassumption).
  assert (Hwt_ty : ExprWT env venv ps (c_ctx_erase g) (c_erase ty))
    by (eapply ExprWT_whnf; [exact Hfg | exact Hws_ty | eapply ExprWT_infer_nochk; [exact Hfg | exact Hin_t | exact Htt]]).
  assert (Hwt_sty : ExprWT env venv ps (c_ctx_erase g) (c_erase sty))
    by (eapply ExprWT_infer_nochk; [exact Hfg | exact Hin_s | exact Hts]).
  destruct (cms_defeq Hrec Hst3 (c_ctx_wf_mono Ha03 Hc03 Hcg) (c_wf_mono Ha3 Hwty) Hwsty Hwt_ty Hwt_sty Hul)
    as [a4 [c4 [Ha4 [Hc4 [Hst4 Hty_sty]]]]].
  exists a4, c4; split_conj;
    [ eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption | exact Hst4 |].
  intro Hb; pose proof (Hty_sty Hb) as Hts_eq.
  intros k g2 L2 t' s' Htc Hsct Hscs Htop Ht' Hs'.
  destruct (Hin_t k g2 L2 t' Htc Hsct Htop Ht') as [Hsc_ty0 [ty0' [Hty0_tr Ht_ty]]].
  destruct (Hws_ty k g2 L2 ty0' Htc Hsc_ty0 Htop Hty0_tr) as [Hsc_ty Hty_tr].
  destruct (Hin_s k g2 L2 s' Htc Hscs Htop Hs') as [Hsc_sty [sty' [Hsty_tr Hs_sty]]].
  pose proof (Hts_eq k g2 L2 ty0' sty' Htc Hsc_ty Hsc_sty Htop Hty_tr Hsty_tr) as Hty_sty'.
  destruct Htop as [_ [_ [_ [_ Hctx2]]]].
  pose proof (VLCtxWF_to_VCtxWF (VTrCtx_to_VLCtxWF Hctx2)) as HG2.
  rewrite <- Hsp in Hty_tr.
  destruct (VTrExpr_core_apps_inv Hty_tr) as [h' [args' [Heq_ty [Htr_h Htr_args]]]].
  inversion Htr_h as [| | | ? ? ci_ind ? us' Hci_ind Hus' Hlen_us | | | | | | | |]; subst.
  assert (Ht_v : VHasType venv (List.length ps) (vl_ctx L2) t' (vapps (VConst owner us') args'))
    by (eapply VHasType_conv_U; [exact Hwf | exact Hinj | exact HG2 | exact Ht_ty | apply VIsDefEqU_symm; exact Heq_ty]).
  assert (Hs_v : VHasType venv (List.length ps) (vl_ctx L2) s' (vapps (VConst owner us') args')).
  { eapply VHasType_conv_U; [exact Hwf | exact Hinj | exact HG2 | exact Hs_sty |].
    eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 | apply VIsDefEqU_symm; exact Hty_sty' | apply VIsDefEqU_symm; exact Heq_ty]. }
  pose proof Hstruct as Hstruct_orig.
  unfold Checker.core_structure in Hstruct; rewrite Hi in Hstruct.
  apply andb_true_iff in Hstruct as [Hs1 _]; apply andb_true_iff in Hs1 as [_ Hidx0]; apply Nat.eqb_eq in Hidx0.
  destruct (VIsDefEq_isType Hwf HG2 Ht_v) as [usort Husort].
  pose proof (ves_ind_type_arity Hves HG2 Hi Husort) as Hlen_args'; rewrite Hidx0, Nat.add_0_r in Hlen_args'.
  pose proof Hi as Hi_orig. unfold Checker.core_inductive in Hi.
  destruct (find_decl owner env) as [d_ind|] eqn:Hfind_ind; [|discriminate].
  destruct (decl_kind_of d_ind) as [| | | | |i0| | | | | |] eqn:Hk_ind; try discriminate.
  inversion Hi; subst i0; clear Hi.
  unfold Checker.core_constructor in Hctor.
  destruct (find_decl ctor env) as [d_ctor|] eqn:Hfind_ctor; [|discriminate].
  destruct (decl_kind_of d_ctor) as [| | | | | |c0| | | | |] eqn:Hk_ctor; try discriminate.
  inversion Hctor; subst c0; clear Hctor.
  destruct (ves_ind_shape Hves Hfind_ind Hk_ind Hfind_ctor Hk_ctor) as [_ Hsh].
  rewrite Hctors in Hsh; destruct (Hsh (or_introl eq_refl)) as [Hcnp Hclen_p].
  pose proof (ves_constants Hves Hfind_ind) as Hdc_ind; rewrite Hk_ind in Hdc_ind.
  destruct Hdc_ind as [ci2 [Hci2 [Huv2 _]]]; rewrite Hci_ind in Hci2; inversion Hci2; subst ci2; clear Hci2.
  assert (Hwf_us' : Forall (vlevel_wf (List.length ps)) us') by (eapply TrLevels_wf; exact Hus').
  assert (Hlen_us' : List.length us' = List.length (decl_params d_ctor)) by (rewrite <- (TrLevels_length Hus'); lia).
  destruct (ves_struct_eta Hves HG2 Hstruct_orig Hi_orig Hctors Hfind_ctor Hk_ctor Hlen_args' Hcnp Hwf_us' Hlen_us' Ht_v) as [_ Heta_t].
  destruct (ves_struct_eta Hves HG2 Hstruct_orig Hi_orig Hctors Hfind_ctor Hk_ctor Hlen_args' Hcnp Hwf_us' Hlen_us' Hs_v) as [_ Heta_s].
  rewrite Hnf0 in Heta_t, Heta_s; simpl in Heta_t, Heta_s; rewrite app_nil_r in Heta_t, Heta_s.
  exists (vapps (VConst owner us') args'); exact (VDF_trans Heta_t (VDF_symm Heta_s)).
Qed.

Lemma expr_scoped_c_char_list codes : expr_scoped 0 (c_erase (c_char_list codes)).
Proof.
  induction codes as [|c cs IH]; [split; [simpl; lia | reflexivity] |].
  destruct IH as [Hr Hf]; split; simpl; [lia | rewrite Hf; reflexivity].
Qed.

Lemma expr_scoped_c_expand_string s ce :
  c_expand_string s = Accept ce -> expr_scoped 0 (c_erase ce).
Proof.
  unfold c_expand_string; destruct (core_utf8 s) as [codes|]; intro H; [|discriminate].
  inversion H; subst ce.
  destruct (expr_scoped_c_char_list codes) as [Hr Hf]; split; simpl; [lia | rewrite Hf; reflexivity].
Qed.

Lemma c_try_string_expansion_sound env venv ps lookup nat_r str_r bool_r chk rec
    amap cmap st g t s opt st' :
  CMethodsSound env venv ps lookup nat_r str_r bool_r chk rec ->
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_ctx_wf env venv ps amap cmap g ->
  c_wf amap t ->
  c_wf amap s ->
  ExprWT env venv ps (c_ctx_erase g) (c_erase t) ->
  ExprWT env venv ps (c_ctx_erase g) (c_erase s) ->
  c_try_string_expansion rec g t s st = (Accept opt, st') ->
  exists amap' cmap',
    amap_extends amap amap' /\
    cmap_extends cmap cmap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
    (opt = Some true -> DefEqSound env venv ps (c_ctx_erase g) (c_erase t) (c_erase s)).
Proof.
  intros Hrec Hst Hcg Hwt Hws Htt Hts Hse.
  pose proof (css_env_sound Hst) as Hves.
  assert (Hfg : free_context (c_ctx_erase g) = [])
    by (unfold c_ctx_erase; simpl; rewrite (proj1 Hcg); reflexivity).
  unfold c_try_string_expansion, c_bind, c_pure, c_ret in Hse; cbv zeta beta in Hse.
  assert (Hexp_wt : forall text ce,
    c_expand_string text = Accept ce ->
    ExprWT env venv ps (c_ctx_erase g) (ELit (LitString text)) ->
    c_wf amap ce /\
    ExprWT env venv ps (c_ctx_erase g) (c_erase ce) /\
    WhnfSound env venv ps (c_ctx_erase g) (ELit (LitString text)) (c_erase ce)).
  { intros text ce Hexp Hwt_lit.
    destruct (c_expand_string_wf amap Hexp) as [Hwce Hcore].
    pose proof (expr_scoped_c_expand_string Hexp) as Hsc0.
    assert (Hws_lit : WhnfSound env venv ps (c_ctx_erase g) (ELit (LitString text)) (c_erase ce)).
    { intros k g2 L2 e' _ _ [_ [_ [_ [_ Hctx2]]]] He'.
      pose proof (VTrCtx_to_VLCtxWF Hctx2) as HwfL2.
      destruct (VTrExpr_inv_strlit He') as [sv [Hstr [Htrs [_ Heq]]]].
      split; [exact (expr_scoped_mono (Nat.le_0_l k) Hsc0) |].
      exists sv; split; [eapply VTrExprS_core_expand_string; eassumption | exact Heq]. }
    split_conj; [exact Hwce | eapply ExprWT_whnf; [exact Hfg | exact Hws_lit | exact Hwt_lit] | exact Hws_lit]. }
  destruct t as [mt ?|mt ?|mt ?|mt ?|mt ? ?|mt f1 a1|mt ? ? ? ?|mt ? ? ? ?|mt ? ? ? ? ?|mt ? ? ?|mt ?|mt l1];
    try (inversion Hse; subst; exists amap, cmap; split_conj;
         [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | intro H; discriminate]).
  - (* t = CApp *)
    destruct f1 as [| | | |? cn us| | | | | | |];
      try (inversion Hse; subst; exists amap, cmap; split_conj;
           [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | intro H; discriminate]).
    destruct us;
      try (inversion Hse; subst; exists amap, cmap; split_conj;
           [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | intro H; discriminate]).
    destruct s as [| | | | | | | | | | |? l2];
      try (inversion Hse; subst; exists amap, cmap; split_conj;
           [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | intro H; discriminate]).
    destruct l2 as [|text];
      [inversion Hse; subst; exists amap, cmap; split_conj;
       [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | intro H; discriminate] |].
    destruct (name_eqb cn core_string_of_list);
      [| inversion Hse; subst; exists amap, cmap; split_conj;
         [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | intro H; discriminate]].
    destruct (c_expand_string text) as [ce| |] eqn:Hexp; try discriminate.
    destruct (Hexp_wt text ce Hexp Hts) as [Hwce [Hwt_ce Hws_ce]].
    destruct (cm_defeq rec g ce (CApp mt (CConst c cn []) a1) st) as [[ok| |] st1] eqn:Hd; try discriminate.
    destruct (cms_defeq Hrec Hst Hcg Hwce Hwt Hwt_ce Htt Hd) as [a1' [c1' [Ha1 [Hc1 [Hst1 Hdeq]]]]].
    inversion Hse; subst opt st1; clear Hse.
    exists a1', c1'; split_conj; [exact Ha1 | exact Hc1 | exact Hst1 |].
    intro Hok; inversion Hok; subst ok; clear Hok.
    apply DefEqSound_sym; eapply DefEqSound_of_whnf; [exact Hws_ce | apply WhnfSound_refl | exact (Hdeq eq_refl)].
  - (* t = CLit *)
    destruct l1 as [|text];
      [inversion Hse; subst; exists amap, cmap; split_conj;
       [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | intro H; discriminate] |].
    destruct s as [| | | | |ms f2 a2| | | | | |];
      try (inversion Hse; subst; exists amap, cmap; split_conj;
           [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | intro H; discriminate]).
    destruct f2 as [| | | |? cn us| | | | | | |];
      try (inversion Hse; subst; exists amap, cmap; split_conj;
           [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | intro H; discriminate]).
    destruct us;
      try (inversion Hse; subst; exists amap, cmap; split_conj;
           [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | intro H; discriminate]).
    destruct (name_eqb cn core_string_of_list);
      [| inversion Hse; subst; exists amap, cmap; split_conj;
         [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | intro H; discriminate]].
    destruct (c_expand_string text) as [ce| |] eqn:Hexp; try discriminate.
    destruct (Hexp_wt text ce Hexp Htt) as [Hwce [Hwt_ce Hws_ce]].
    destruct (cm_defeq rec g ce (CApp ms (CConst c cn []) a2) st) as [[ok| |] st1] eqn:Hd; try discriminate.
    destruct (cms_defeq Hrec Hst Hcg Hwce Hws Hwt_ce Hts Hd) as [a1' [c1' [Ha1 [Hc1 [Hst1 Hdeq]]]]].
    inversion Hse; subst opt st1; clear Hse.
    exists a1', c1'; split_conj; [exact Ha1 | exact Hc1 | exact Hst1 |].
    intro Hok; inversion Hok; subst ok; clear Hok.
    eapply DefEqSound_of_whnf; [exact Hws_ce | apply WhnfSound_refl | exact (Hdeq eq_refl)].
Qed.

Lemma c_compare_fallback_sound env venv ps lookup nat_r str_r bool_r chk rec
    amap cmap st fuel g t s b st' :
  CMethodsSound env venv ps lookup nat_r str_r bool_r chk rec ->
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_ctx_wf env venv ps amap cmap g ->
  c_wf amap t ->
  c_wf amap s ->
  ExprWT env venv ps (c_ctx_erase g) (c_erase t) ->
  ExprWT env venv ps (c_ctx_erase g) (c_erase s) ->
  c_compare_fallback lookup env rec fuel g t s st = (Accept b, st') ->
  exists amap' cmap',
    amap_extends amap amap' /\
    cmap_extends cmap cmap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
    (b = true -> DefEqSound env venv ps (c_ctx_erase g) (c_erase t) (c_erase s)).
Proof.
  intros Hrec Hst Hcg Hwt Hws Htt Hts Hfb.
  unfold c_compare_fallback, c_bind, c_ret in Hfb.
  destruct (c_compare_heads lookup rec fuel g t s st) as [[ok1| |] st1] eqn:H1; try discriminate.
  destruct (c_compare_heads_sound Hrec Hst Hcg Hwt Hws Htt Hts H1) as [a1 [c1 [Ha1 [Hc1 [Hst1 Hd1]]]]].
  destruct ok1; [inversion Hfb; subst b st'; exists a1, c1; split_conj; assumption |].
  destruct (c_structure_eta lookup env rec g t s st1) as [[ok2| |] st2] eqn:H2; try discriminate.
  destruct (c_structure_eta_sound Hrec Hst1 (c_ctx_wf_mono Ha1 Hc1 Hcg) (c_wf_mono Ha1 Hwt) (c_wf_mono Ha1 Hws) Htt Hts H2)
    as [a2 [c2 [Ha2 [Hc2 [Hst2 Hd2]]]]].
  assert (Ha02 : amap_extends amap a2) by (eapply amap_extends_trans; eassumption).
  assert (Hc02 : cmap_extends cmap c2) by (eapply cmap_extends_trans; eassumption).
  destruct ok2; [inversion Hfb; subst b st'; exists a2, c2; split_conj; assumption |].
  destruct (c_structure_eta lookup env rec g s t st2) as [[ok3| |] st3] eqn:H3; try discriminate.
  destruct (c_structure_eta_sound Hrec Hst2 (c_ctx_wf_mono Ha02 Hc02 Hcg) (c_wf_mono Ha02 Hws) (c_wf_mono Ha02 Hwt) Hts Htt H3)
    as [a3 [c3 [Ha3 [Hc3 [Hst3 Hd3]]]]].
  assert (Ha03 : amap_extends amap a3) by (eapply amap_extends_trans; eassumption).
  assert (Hc03 : cmap_extends cmap c3) by (eapply cmap_extends_trans; eassumption).
  destruct ok3;
    [inversion Hfb; subst b st'; exists a3, c3; split_conj;
     [exact Ha03 | exact Hc03 | exact Hst3 | intro Hb; apply DefEqSound_sym; exact (Hd3 Hb)] |].
  destruct (c_try_string_expansion rec g t s st3) as [[[ok4|]| |] st4] eqn:H4; try discriminate.
  - destruct (c_try_string_expansion_sound Hrec Hst3 (c_ctx_wf_mono Ha03 Hc03 Hcg) (c_wf_mono Ha03 Hwt) (c_wf_mono Ha03 Hws) Htt Hts H4)
      as [a4 [c4 [Ha4 [Hc4 [Hst4 Hd4]]]]].
    inversion Hfb; subst b st'; exists a4, c4; split_conj;
      [eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption | exact Hst4 | intro Hb; subst ok4; exact (Hd4 eq_refl)].
  - destruct (c_try_string_expansion_sound Hrec Hst3 (c_ctx_wf_mono Ha03 Hc03 Hcg) (c_wf_mono Ha03 Hwt) (c_wf_mono Ha03 Hws) Htt Hts H4)
      as [a4 [c4 [Ha4 [Hc4 [Hst4 _]]]]].
    assert (Ha04 : amap_extends amap a4) by (eapply amap_extends_trans; eassumption).
    assert (Hc04 : cmap_extends cmap c4) by (eapply cmap_extends_trans; eassumption).
    destruct (c_unit_like_sound Hrec Hst4 (c_ctx_wf_mono Ha04 Hc04 Hcg) (c_wf_mono Ha04 Hwt) (c_wf_mono Ha04 Hws) Htt Hts Hfb)
      as [a5 [c5 [Ha5 [Hc5 [Hst5 Hd5]]]]].
    exists a5, c5; split_conj;
      [eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption | exact Hst5 | exact Hd5].
Qed.

Lemma c_compare_after_whnf_sound env venv ps lookup nat_r str_r bool_r chk rec
    amap cmap st fuel g t s b st' :
  CMethodsSound env venv ps lookup nat_r str_r bool_r chk rec ->
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_ctx_wf env venv ps amap cmap g ->
  c_wf amap t ->
  c_wf amap s ->
  ExprWT env venv ps (c_ctx_erase g) (c_erase t) ->
  ExprWT env venv ps (c_ctx_erase g) (c_erase s) ->
  c_compare_after_whnf lookup env rec fuel g t s st = (Accept b, st') ->
  exists amap' cmap',
    amap_extends amap amap' /\
    cmap_extends cmap cmap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
    (b = true -> DefEqSound env venv ps (c_ctx_erase g) (c_erase t) (c_erase s)).
Proof.
  intros Hrec Hst Hcg Hwt Hws Htt Hts Hc.
  pose proof (css_env_sound Hst) as Hves.
  pose proof (ves_wf Hves) as Hwf.
  pose proof (ves_inj Hves) as Hinj.
  assert (Hfg : free_context (c_ctx_erase g) = [])
    by (unfold c_ctx_erase; simpl; rewrite (proj1 Hcg); reflexivity).
  unfold c_compare_after_whnf in Hc.
  destruct (c_alpha_eq t s) eqn:Hal.
  { inversion Hc; subst b st'; exists amap, cmap; split_conj;
      [apply amap_extends_refl | apply cmap_extends_refl | exact Hst |].
    intros _; apply DefEqSound_refl_eqb; [exact Hves | exact (c_alpha_eq_sound Hwt Hws Hal)]. }
  assert (Hfb : c_compare_fallback lookup env rec fuel g t s st = (Accept b, st') ->
    exists amap' cmap',
      amap_extends amap amap' /\ cmap_extends cmap cmap' /\
      CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
      (b = true -> DefEqSound env venv ps (c_ctx_erase g) (c_erase t) (c_erase s)))
    by (exact (c_compare_fallback_sound Hrec Hst Hcg Hwt Hws Htt Hts)).
  destruct t as [mt ?|mt ?|mt ?|mt u|mt ? ?|mt ? ?|mt nm1 bi1 a b0|mt nm1 bi1 a b0|mt ? ? ? ? ?|mt ? ? ?|mt ?|mt l1];
    try exact (Hfb Hc);
  destruct s as [ms ?|ms ?|ms ?|ms v|ms ? ?|ms ? ?|ms nm2 bi2 c d|ms nm2 bi2 c d|ms ? ? ? ? ?|ms ? ? ?|ms ?|ms l2];
    try exact (Hfb Hc); try (destruct l1; exact (Hfb Hc)).
  - (* CSort, CSort *)
    unfold c_pure in Hc; destruct (level_equiv fuel u v) as [ok| |] eqn:Heq; try discriminate.
    inversion Hc; subst b st'; exists amap, cmap; split_conj;
      [apply amap_extends_refl | apply cmap_extends_refl | exact Hst |].
    intro Hok; subst ok.
    intros k g2 L2 t' s' _ _ _ [_ [_ [_ [_ Hctx2]]]] Ht Hs.
    pose proof (VLCtxWF_to_VCtxWF (VTrCtx_to_VLCtxWF Hctx2)) as HG2.
    destruct (VTrExpr_inv_sort Ht) as [u' [Hu [Hu_wf Heq_t]]].
    destruct (VTrExpr_inv_sort Hs) as [v' [Hv [Hv_wf Heq_s]]].
    assert (Huv : vlevel_equiv u' v') by (eapply level_equiv_sound_vlevel; eassumption).
    eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 | apply VIsDefEqU_symm; exact Heq_t |].
    eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 |
      exists (VSort (VLSucc u')); eapply VDF_sortDF; eassumption | exact Heq_s].
  - (* CLam, CLam *)
    assert (Hq_eq : c_quick rec fuel g (CLam mt nm1 bi1 a b0) (CLam ms nm2 bi2 c d) st = (Accept (Some b), st')).
    { unfold c_quick; rewrite Hal. unfold c_bind, c_ret in Hc |- *.
      destruct (cm_defeq rec g a c st) as [[ok1| |] st1]; try discriminate.
      destruct ok1; [| inversion Hc; subst b st'; reflexivity].
      destruct (c_push_binding g a None st1) as [[gb| |] st2]; try discriminate.
      destruct (cm_defeq rec gb b0 d st2) as [[ok2| |] st3]; try discriminate.
      inversion Hc; subst; reflexivity. }
    destruct (c_quick_sound Hrec Hst Hcg Hwt Hws Htt Hts Hq_eq) as [a1 [c1 [Ha1 [Hc1 [Hst1 Hd]]]]].
    exists a1, c1; split_conj; [exact Ha1 | exact Hc1 | exact Hst1 | intro Hb; subst b; exact (Hd eq_refl)].
  - (* CPi, CPi *)
    assert (Hq_eq : c_quick rec fuel g (CPi mt nm1 bi1 a b0) (CPi ms nm2 bi2 c d) st = (Accept (Some b), st')).
    { unfold c_quick; rewrite Hal. unfold c_bind, c_ret in Hc |- *.
      destruct (cm_defeq rec g a c st) as [[ok1| |] st1]; try discriminate.
      destruct ok1; [| inversion Hc; subst b st'; reflexivity].
      destruct (c_push_binding g a None st1) as [[gb| |] st2]; try discriminate.
      destruct (cm_defeq rec gb b0 d st2) as [[ok2| |] st3]; try discriminate.
      inversion Hc; subst; reflexivity. }
    destruct (c_quick_sound Hrec Hst Hcg Hwt Hws Htt Hts Hq_eq) as [a1 [c1 [Ha1 [Hc1 [Hst1 Hd]]]]].
    exists a1, c1; split_conj; [exact Ha1 | exact Hc1 | exact Hst1 | intro Hb; subst b; exact (Hd eq_refl)].
  - (* CLit, CLit *)
    destruct l1 as [n1|s1]; destruct l2 as [n2|s2]; try exact (Hfb Hc).
    + unfold c_ret in Hc; inversion Hc; subst b st'.
      exists amap, cmap; split_conj; [apply amap_extends_refl | apply cmap_extends_refl | exact Hst |].
      intro Hn; apply N.eqb_eq in Hn; subst n2.
      apply DefEqSound_refl_eqb; [exact Hves | apply expr_eqb_refl].
    + unfold c_ret in Hc; inversion Hc; subst b st'.
      exists amap, cmap; split_conj; [apply amap_extends_refl | apply cmap_extends_refl | exact Hst |].
      intro Hs; apply String.eqb_eq in Hs; subst s2.
      apply DefEqSound_refl_eqb; [exact Hves | apply expr_eqb_refl].
Qed.

Lemma c_reduce_native_no_some e r :
  c_reduce_native e = Accept (Some r) -> False.
Proof.
  unfold c_reduce_native; destruct (fst (c_spine e [])); try discriminate.
  destruct (name_eqb n core_reduce_bool_name || name_eqb n core_reduce_nat_name); discriminate.
Qed.

Lemma c_lazy_delta_sound rounds env venv ps lookup nat_r str_r bool_r chk rec fuel g :
  CMethodsSound env venv ps lookup nat_r str_r bool_r chk rec ->
  forall amap cmap st t s prog st',
    CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
    c_ctx_wf env venv ps amap cmap g ->
    c_wf amap t ->
    c_wf amap s ->
    ExprWT env venv ps (c_ctx_erase g) (c_erase t) ->
    ExprWT env venv ps (c_ctx_erase g) (c_erase s) ->
    c_lazy_delta lookup env nat_r str_r bool_r rounds rec fuel ps g t s st = (Accept prog, st') ->
    exists amap' cmap',
      amap_extends amap amap' /\
      cmap_extends cmap cmap' /\
      CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
      match prog with
      | CConversionDone ok => ok = true -> DefEqSound env venv ps (c_ctx_erase g) (c_erase t) (c_erase s)
      | CConversionStuck tn sn =>
          c_wf amap' tn /\ c_wf amap' sn /\
          WhnfSound env venv ps (c_ctx_erase g) (c_erase t) (c_erase tn) /\
          WhnfSound env venv ps (c_ctx_erase g) (c_erase s) (c_erase sn)
      end.
Proof.
  intro Hrec.
  induction rounds as [|rounds IH]; intros amap cmap st t s prog st' Hst Hcg Hwt Hws Htt Hts Hld;
    cbn [c_lazy_delta] in Hld; [discriminate |].
  assert (Hfg : free_context (c_ctx_erase g) = [])
    by (unfold c_ctx_erase; simpl; rewrite (proj1 Hcg); reflexivity).
  cbv zeta in Hld; unfold c_bind, c_pure in Hld.
  (* 1. c_quick *)
  destruct (c_quick rec fuel g t s st) as [[[ok|]| |] st1] eqn:Hq; try discriminate.
  { destruct (c_quick_sound Hrec Hst Hcg Hwt Hws Htt Hts Hq) as [a1 [c1 [Ha1 [Hc1 [Hst1 Hd]]]]].
    unfold c_ret in Hld; inversion Hld; subst prog st1; exists a1, c1; split_conj;
      [exact Ha1 | exact Hc1 | exact Hst1 | intro Hok; subst ok; exact (Hd eq_refl)]. }
  destruct (c_quick_sound Hrec Hst Hcg Hwt Hws Htt Hts Hq) as [a1 [c1 [Ha1 [Hc1 [Hst1 _]]]]].
  (* 2. c_offset *)
  destruct (c_offset nat_r rec g t s st1) as [[[ok|]| |] st2] eqn:Ho; try discriminate.
  { destruct (c_offset_sound Hrec Hst1 (c_ctx_wf_mono Ha1 Hc1 Hcg) (c_wf_mono Ha1 Hwt) (c_wf_mono Ha1 Hws) Htt Hts Ho)
      as [a2 [c2 [Ha2 [Hc2 [Hst2 Hd]]]]].
    unfold c_ret in Hld; inversion Hld; subst prog st2; exists a2, c2; split_conj;
      [eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption | exact Hst2 | intro Hok; subst ok; exact (Hd eq_refl)]. }
  destruct (c_offset_sound Hrec Hst1 (c_ctx_wf_mono Ha1 Hc1 Hcg) (c_wf_mono Ha1 Hwt) (c_wf_mono Ha1 Hws) Htt Hts Ho)
    as [a2 [c2 [Ha2 [Hc2 [Hst2 _]]]]].
  assert (Ha02 : amap_extends amap a2) by (eapply amap_extends_trans; eassumption).
  assert (Hc02 : cmap_extends cmap c2) by (eapply cmap_extends_trans; eassumption).
  (* Factored left-unfold and right-unfold step lemmas *)
  assert (Hunf_L : forall a0 c0 s0,
    amap_extends amap a0 -> cmap_extends cmap c0 ->
    CStateSound env venv ps lookup nat_r str_r bool_r a0 c0 s0 ->
    (td <-- c_unfold lookup env nat_r str_r ps t ;;
     match td with
     | Some e => tn <-- cm_whnf_core rec true g e ;; c_lazy_delta lookup env nat_r str_r bool_r rounds rec fuel ps g tn s
     | None => c_ret (CConversionStuck t s)
     end) s0 = (Accept prog, st') ->
    exists amap' cmap',
      amap_extends amap amap' /\ cmap_extends cmap cmap' /\
      CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
      match prog with
      | CConversionDone ok => ok = true -> DefEqSound env venv ps (c_ctx_erase g) (c_erase t) (c_erase s)
      | CConversionStuck tn sn =>
          c_wf amap' tn /\ c_wf amap' sn /\
          WhnfSound env venv ps (c_ctx_erase g) (c_erase t) (c_erase tn) /\
          WhnfSound env venv ps (c_ctx_erase g) (c_erase s) (c_erase sn)
      end).
  { intros a0 c0 s0 Ha0 Hc0 Hst0 Hact. unfold c_bind, c_ret in Hact.
    destruct (c_unfold lookup env nat_r str_r ps t s0) as [[[e|]| |] s1] eqn:Hu; try discriminate;
      destruct (c_unfold_sound (g := c_ctx_erase g) Hst0 (c_wf_mono Ha0 Hwt) Hu) as [au [Hau [Hstu Hopt]]].
    - destruct Hopt as [Hwe Hws_u].
      destruct (cm_whnf_core rec true g e s1) as [[tn| |] s2] eqn:Hwc; try discriminate.
      destruct (cms_whnf_core Hrec Hstu (c_ctx_wf_mono (amap_extends_trans Ha0 Hau) Hc0 Hcg) Hwe Hwc)
        as [aw [cw [Haw [Hcw [Hstw [Hwtn Hws_w]]]]]].
      assert (Hws_tn : WhnfSound env venv ps (c_ctx_erase g) (c_erase t) (c_erase tn))
        by (eapply WhnfSound_trans; [exact Hws_u | exact Hws_w]).
      assert (Ha_w : amap_extends amap aw)
        by (eapply amap_extends_trans; [exact Ha0 | eapply amap_extends_trans; eassumption]).
      assert (Hc_w : cmap_extends cmap cw) by (eapply cmap_extends_trans; eassumption).
      destruct (IH aw cw s2 tn s prog st' Hstw (c_ctx_wf_mono Ha_w Hc_w Hcg) Hwtn (c_wf_mono Ha_w Hws)
                  (ExprWT_whnf Hfg Hws_tn Htt) Hts Hact) as [af [cf [Haf [Hcf [Hstf Hres]]]]].
      exists af, cf; split_conj;
        [eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption | exact Hstf |].
      destruct prog as [ok | tn' sn'].
      + intro Hok; eapply DefEqSound_of_whnf; [exact Hws_tn | apply WhnfSound_refl | exact (Hres Hok)].
      + destruct Hres as [H1 [H2 [H3 H4]]]; split_conj;
          [exact H1 | exact H2 | eapply WhnfSound_trans; [exact Hws_tn | exact H3] | exact H4].
    - inversion Hact; subst prog s1; exists au, c0; split_conj;
        [eapply amap_extends_trans; eassumption | exact Hc0 | exact Hstu
        | exact (c_wf_mono (amap_extends_trans Ha0 Hau) Hwt) | exact (c_wf_mono (amap_extends_trans Ha0 Hau) Hws) | apply WhnfSound_refl | apply WhnfSound_refl]. }
  assert (Hunf_R : forall a0 c0 s0,
    amap_extends amap a0 -> cmap_extends cmap c0 ->
    CStateSound env venv ps lookup nat_r str_r bool_r a0 c0 s0 ->
    (sd <-- c_unfold lookup env nat_r str_r ps s ;;
     match sd with
     | Some e => sn <-- cm_whnf_core rec true g e ;; c_lazy_delta lookup env nat_r str_r bool_r rounds rec fuel ps g t sn
     | None => c_ret (CConversionStuck t s)
     end) s0 = (Accept prog, st') ->
    exists amap' cmap',
      amap_extends amap amap' /\ cmap_extends cmap cmap' /\
      CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
      match prog with
      | CConversionDone ok => ok = true -> DefEqSound env venv ps (c_ctx_erase g) (c_erase t) (c_erase s)
      | CConversionStuck tn sn =>
          c_wf amap' tn /\ c_wf amap' sn /\
          WhnfSound env venv ps (c_ctx_erase g) (c_erase t) (c_erase tn) /\
          WhnfSound env venv ps (c_ctx_erase g) (c_erase s) (c_erase sn)
      end).
  { intros a0 c0 s0 Ha0 Hc0 Hst0 Hact. unfold c_bind, c_ret in Hact.
    destruct (c_unfold lookup env nat_r str_r ps s s0) as [[[e|]| |] s1] eqn:Hu; try discriminate;
      destruct (c_unfold_sound (g := c_ctx_erase g) Hst0 (c_wf_mono Ha0 Hws) Hu) as [au [Hau [Hstu Hopt]]].
    - destruct Hopt as [Hwe Hws_u].
      destruct (cm_whnf_core rec true g e s1) as [[sn| |] s2] eqn:Hwc; try discriminate.
      destruct (cms_whnf_core Hrec Hstu (c_ctx_wf_mono (amap_extends_trans Ha0 Hau) Hc0 Hcg) Hwe Hwc)
        as [aw [cw [Haw [Hcw [Hstw [Hwsn Hws_w]]]]]].
      assert (Hws_sn : WhnfSound env venv ps (c_ctx_erase g) (c_erase s) (c_erase sn))
        by (eapply WhnfSound_trans; [exact Hws_u | exact Hws_w]).
      assert (Ha_w : amap_extends amap aw)
        by (eapply amap_extends_trans; [exact Ha0 | eapply amap_extends_trans; eassumption]).
      assert (Hc_w : cmap_extends cmap cw) by (eapply cmap_extends_trans; eassumption).
      destruct (IH aw cw s2 t sn prog st' Hstw (c_ctx_wf_mono Ha_w Hc_w Hcg) (c_wf_mono Ha_w Hwt) Hwsn
                  Htt (ExprWT_whnf Hfg Hws_sn Hts) Hact) as [af [cf [Haf [Hcf [Hstf Hres]]]]].
      exists af, cf; split_conj;
        [eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption | exact Hstf |].
      destruct prog as [ok | tn' sn'].
      + intro Hok; eapply DefEqSound_of_whnf; [apply WhnfSound_refl | exact Hws_sn | exact (Hres Hok)].
      + destruct Hres as [H1 [H2 [H3 H4]]]; split_conj;
          [exact H1 | exact H2 | exact H3 | eapply WhnfSound_trans; [exact Hws_sn | exact H4]].
    - inversion Hact; subst prog s1; exists au, c0; split_conj;
        [eapply amap_extends_trans; eassumption | exact Hc0 | exact Hstu
        | exact (c_wf_mono (amap_extends_trans Ha0 Hau) Hwt) | exact (c_wf_mono (amap_extends_trans Ha0 Hau) Hws) | apply WhnfSound_refl | apply WhnfSound_refl]. }
  (* 3. br_t *)
  destruct (c_is_ready_branch_elim lookup env nat_r str_r None t st2) as [[br_t| |] st3] eqn:Hbt; try discriminate.
  destruct (c_is_ready_branch_elim_sound Hst2 Hbt) as [a3 [Ha3 Hst3]].
  assert (Ha03 : amap_extends amap a3) by (eapply amap_extends_trans; eassumption).
  destruct br_t; [exact (Hunf_L a3 c2 st3 Ha03 Hc02 Hst3 Hld) |].
  (* 4. br_s *)
  destruct (c_is_ready_branch_elim lookup env nat_r str_r None s st3) as [[br_s| |] st4] eqn:Hbs; try discriminate.
  destruct (c_is_ready_branch_elim_sound Hst3 Hbs) as [a4 [Ha4 Hst4]].
  assert (Ha04 : amap_extends amap a4) by (eapply amap_extends_trans; eassumption).
  destruct br_s; [exact (Hunf_R a4 c2 st4 Ha04 Hc02 Hst4 Hld) |].
  (* 5. delta congruent *)
  set (try_congr := if c_nat_probe_head lookup t && c_nat_probe_head lookup s &&
                       c_is_closed_no_fvar t && c_is_closed_no_fvar s
                    then c_nat_congr_worth_trying lookup t s else true) in *.
  destruct ((if try_congr then c_delta_congruent lookup rec fuel g t s else c_ret false) st4)
    as [[same| |] st5] eqn:Hdc; try discriminate.
  assert (Hdc_s : exists a5 c5, amap_extends a4 a5 /\ cmap_extends c2 c5 /\
    CStateSound env venv ps lookup nat_r str_r bool_r a5 c5 st5 /\
    (same = true -> DefEqSound env venv ps (c_ctx_erase g) (c_erase t) (c_erase s))).
  { destruct try_congr.
    - exact (c_delta_congruent_sound Hrec Hst4 (c_ctx_wf_mono Ha04 Hc02 Hcg)
               (c_wf_mono Ha04 Hwt) (c_wf_mono Ha04 Hws) Htt Hts Hdc).
    - unfold c_ret in Hdc; inversion Hdc; subst same st5.
      exists a4, c2; split_conj; [apply amap_extends_refl | apply cmap_extends_refl | exact Hst4 | intro H; discriminate]. }
  destruct Hdc_s as [a5 [c5 [Ha5 [Hc5 [Hst5 Hsame]]]]].
  assert (Ha05 : amap_extends amap a5) by (eapply amap_extends_trans; eassumption).
  assert (Hc05 : cmap_extends cmap c5) by (eapply cmap_extends_trans; eassumption).
  destruct same; [unfold c_ret in Hld; inversion Hld; subst prog st5; exists a5, c5; split_conj; [exact Ha05 | exact Hc05 | exact Hst5 | intro; exact (Hsame eq_refl)] |].
  (* 6. opposite projection *)
  destruct (c_opposite_projection lookup rec g t s st5) as [[[ [tn sn] |]| |] st6] eqn:Hop; try discriminate;
    destruct (c_opposite_projection_sound Hrec Hst5 (c_ctx_wf_mono Ha05 Hc05 Hcg)
                (c_wf_mono Ha05 Hwt) (c_wf_mono Ha05 Hws) Hop) as [a6 [c6 [Ha6 [Hc6 [Hst6 Hopt6]]]]];
    assert (Ha06 : amap_extends amap a6) by (eapply amap_extends_trans; eassumption);
    assert (Hc06 : cmap_extends cmap c6) by (eapply cmap_extends_trans; eassumption).
  { destruct Hopt6 as [Hwtn [Hwsn [Hwt_tn Hws_sn]]].
    destruct (IH a6 c6 st6 tn sn prog st' Hst6 (c_ctx_wf_mono Ha06 Hc06 Hcg) Hwtn Hwsn
                (ExprWT_whnf Hfg Hwt_tn Htt) (ExprWT_whnf Hfg Hws_sn Hts) Hld)
      as [af [cf [Haf [Hcf [Hstf Hres]]]]].
    exists af, cf; split_conj;
      [eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption | exact Hstf |].
    destruct prog as [ok | tn' sn'].
    - intro Hok; eapply DefEqSound_of_whnf; [exact Hwt_tn | exact Hws_sn | exact (Hres Hok)].
    - destruct Hres as [H1 [H2 [H3 H4]]]; split_conj;
        [exact H1 | exact H2 | eapply WhnfSound_trans; [exact Hwt_tn | exact H3] | eapply WhnfSound_trans; [exact Hws_sn | exact H4]]. }
  (* 7. br_lt *)
  destruct (c_delta_sides lookup t s) as [ul ur].
  set (br_lt_act :=
    match c_delta_info lookup t, c_delta_info lookup s with
    | Some dt, Some ds =>
        if hints_lt (effective_hints dt) (effective_hints ds)
        then c_is_ready_branch_elim lookup env nat_r str_r (Some (effective_hints ds)) t
        else c_ret false
    | _, _ => c_ret false
    end) in *.
  destruct (br_lt_act st6) as [[br_lt| |] st7] eqn:Hblt; try discriminate.
  assert (Hblt_s : exists a7, amap_extends a6 a7 /\ CStateSound env venv ps lookup nat_r str_r bool_r a7 c6 st7).
  { unfold br_lt_act in Hblt.
    destruct (c_delta_info lookup t) as [dt|]; destruct (c_delta_info lookup s) as [ds|];
      try (unfold c_ret in Hblt; inversion Hblt; subst; exists a6; split; [apply amap_extends_refl | exact Hst6]).
    destruct (hints_lt (effective_hints dt) (effective_hints ds));
      [ exact (c_is_ready_branch_elim_sound Hst6 Hblt)
      | unfold c_ret in Hblt; inversion Hblt; subst; exists a6; split; [apply amap_extends_refl | exact Hst6] ]. }
  destruct Hblt_s as [a7 [Ha7 Hst7]].
  assert (Ha07 : amap_extends amap a7) by (eapply amap_extends_trans; eassumption).
  destruct br_lt; [exact (Hunf_L a7 c6 st7 Ha07 Hc06 Hst7 Hld) |].
  (* 8. br_rt *)
  set (br_rt_act :=
    match c_delta_info lookup t, c_delta_info lookup s with
    | Some dt, Some ds =>
        if hints_lt (effective_hints ds) (effective_hints dt)
        then c_is_ready_branch_elim lookup env nat_r str_r (Some (effective_hints dt)) s
        else c_ret false
    | _, _ => c_ret false
    end) in *.
  destruct (br_rt_act st7) as [[br_rt| |] st8] eqn:Hbrt; try discriminate.
  assert (Hbrt_s : exists a8, amap_extends a7 a8 /\ CStateSound env venv ps lookup nat_r str_r bool_r a8 c6 st8).
  { unfold br_rt_act in Hbrt.
    destruct (c_delta_info lookup t) as [dt|]; destruct (c_delta_info lookup s) as [ds|];
      try (unfold c_ret in Hbrt; inversion Hbrt; subst; exists a7; split; [apply amap_extends_refl | exact Hst7]).
    destruct (hints_lt (effective_hints ds) (effective_hints dt));
      [ exact (c_is_ready_branch_elim_sound Hst7 Hbrt)
      | unfold c_ret in Hbrt; inversion Hbrt; subst; exists a7; split; [apply amap_extends_refl | exact Hst7] ]. }
  destruct Hbrt_s as [a8 [Ha8 Hst8]].
  assert (Ha08 : amap_extends amap a8) by (eapply amap_extends_trans; eassumption).
  destruct br_rt; [exact (Hunf_R a8 c6 st8 Ha08 Hc06 Hst8 Hld) |].
  (* 9. nat-skew left/right unfolds *)
  set (both_delta := match c_delta_info lookup t, c_delta_info lookup s with Some _, Some _ => true | _, _ => false end) in *.
  destruct (both_delta && ul && ur && (negb (c_nat_probe_head lookup t) && c_nat_probe_head lookup s));
    [exact (Hunf_L a8 c6 st8 Ha08 Hc06 Hst8 Hld) |].
  destruct (both_delta && ul && ur && (c_nat_probe_head lookup t && negb (c_nat_probe_head lookup s)));
    [exact (Hunf_R a8 c6 st8 Ha08 Hc06 Hst8 Hld) |].
  (* 10. c_reduce_nat left & right *)
  set (elig := pair_probe_guard (c_nat_probe_head lookup t) (c_nat_probe_head lookup s)
                 (fun _ => c_nat_probe_allowed (cm_mode rec) t s)) in *.
  destruct ((if ul && elig then c_reduce_nat lookup nat_r bool_r rec fuel g t else c_ret None) st8)
    as [[tn_opt| |] st9] eqn:Hnt; try discriminate.
  assert (Hnt_s : exists a9 c9, amap_extends a8 a9 /\ cmap_extends c6 c9 /\
    CStateSound env venv ps lookup nat_r str_r bool_r a9 c9 st9 /\
    match tn_opt with Some r => c_wf a9 r /\ WhnfSound env venv ps (c_ctx_erase g) (c_erase t) (c_erase r) | None => True end).
  { destruct (ul && elig).
    - exact (c_reduce_nat_sound Hrec Hst8 (c_ctx_wf_mono Ha08 Hc06 Hcg) (c_wf_mono Ha08 Hwt) Hnt).
    - unfold c_ret in Hnt; inversion Hnt; subst; exists a8, c6; split_conj;
        [apply amap_extends_refl | apply cmap_extends_refl | exact Hst8 | exact I]. }
  destruct Hnt_s as [a9 [c9 [Ha9 [Hc9 [Hst9 Hnt_opt]]]]].
  assert (Ha09 : amap_extends amap a9) by (eapply amap_extends_trans; eassumption).
  assert (Hc09 : cmap_extends cmap c9) by (eapply cmap_extends_trans; eassumption).
  destruct tn_opt as [tn|].
  { destruct Hnt_opt as [Hwtn Hws_tn].
    destruct (cm_defeq rec g tn s st9) as [[ok| |] st10] eqn:Hd; try discriminate.
    destruct (cms_defeq Hrec Hst9 (c_ctx_wf_mono Ha09 Hc09 Hcg) Hwtn (c_wf_mono Ha09 Hws)
                (ExprWT_whnf Hfg Hws_tn Htt) Hts Hd) as [a10 [c10 [Ha10 [Hc10 [Hst10 Hdeq]]]]].
    unfold c_ret in Hld; inversion Hld; subst prog st10; exists a10, c10; split_conj;
      [eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption | exact Hst10 |].
    intro Hok; eapply DefEqSound_of_whnf; [exact Hws_tn | apply WhnfSound_refl | exact (Hdeq Hok)]. }
  destruct ((if ur && elig then c_reduce_nat lookup nat_r bool_r rec fuel g s else c_ret None) st9)
    as [[sn_opt| |] st10] eqn:Hns; try discriminate.
  assert (Hns_s : exists a10 c10, amap_extends a9 a10 /\ cmap_extends c9 c10 /\
    CStateSound env venv ps lookup nat_r str_r bool_r a10 c10 st10 /\
    match sn_opt with Some r => c_wf a10 r /\ WhnfSound env venv ps (c_ctx_erase g) (c_erase s) (c_erase r) | None => True end).
  { destruct (ur && elig).
    - exact (c_reduce_nat_sound Hrec Hst9 (c_ctx_wf_mono Ha09 Hc09 Hcg) (c_wf_mono Ha09 Hws) Hns).
    - unfold c_ret in Hns; inversion Hns; subst; exists a9, c9; split_conj;
        [apply amap_extends_refl | apply cmap_extends_refl | exact Hst9 | exact I]. }
  destruct Hns_s as [a10 [c10 [Ha10 [Hc10 [Hst10 Hns_opt]]]]].
  assert (Ha010 : amap_extends amap a10) by (eapply amap_extends_trans; eassumption).
  assert (Hc010 : cmap_extends cmap c10) by (eapply cmap_extends_trans; eassumption).
  destruct sn_opt as [sn|].
  { destruct Hns_opt as [Hwsn Hws_sn].
    destruct (cm_defeq rec g t sn st10) as [[ok| |] st11] eqn:Hd; try discriminate.
    destruct (cms_defeq Hrec Hst10 (c_ctx_wf_mono Ha010 Hc010 Hcg) (c_wf_mono Ha010 Hwt) Hwsn
                Htt (ExprWT_whnf Hfg Hws_sn Hts) Hd) as [a11 [c11 [Ha11 [Hc11 [Hst11 Hdeq]]]]].
    unfold c_ret in Hld; inversion Hld; subst prog st11; exists a11, c11; split_conj;
      [eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption | exact Hst11 |].
    intro Hok; eapply DefEqSound_of_whnf; [apply WhnfSound_refl | exact Hws_sn | exact (Hdeq Hok)]. }
  (* 11. c_reduce_native (never Accept Some) *)
  destruct (c_reduce_native t) as [[tn|]| |] eqn:Hnat_t; try discriminate;
    [exfalso; exact (c_reduce_native_no_some Hnat_t) |].
  destruct (c_reduce_native s) as [[sn|]| |] eqn:Hnat_s; try discriminate;
    [exfalso; exact (c_reduce_native_no_some Hnat_s) |].
  (* 12. final unfold of ul / ur *)
  destruct ((if ul then c_unfold lookup env nat_r str_r ps t else c_ret None) st10)
    as [[td| |] st11] eqn:Htd; try discriminate.
  assert (Htd_s : exists a11, amap_extends a10 a11 /\ CStateSound env venv ps lookup nat_r str_r bool_r a11 c10 st11 /\
    match td with Some e => c_wf a11 e /\ WhnfSound env venv ps (c_ctx_erase g) (c_erase t) (c_erase e) | None => True end).
  { destruct ul.
    - exact (c_unfold_sound (g := c_ctx_erase g) Hst10 (c_wf_mono Ha010 Hwt) Htd).
    - unfold c_ret in Htd; inversion Htd; subst; exists a10; split_conj; [apply amap_extends_refl | exact Hst10 | exact I]. }
  destruct Htd_s as [a11 [Ha11 [Hst11 Htd_opt]]].
  assert (Ha011 : amap_extends amap a11) by (eapply amap_extends_trans; eassumption).
  destruct ((if ur then c_unfold lookup env nat_r str_r ps s else c_ret None) st11)
    as [[sd| |] st12] eqn:Hsd; try discriminate.
  assert (Hsd_s : exists a12, amap_extends a11 a12 /\ CStateSound env venv ps lookup nat_r str_r bool_r a12 c10 st12 /\
    match sd with Some e => c_wf a12 e /\ WhnfSound env venv ps (c_ctx_erase g) (c_erase s) (c_erase e) | None => True end).
  { destruct ur.
    - exact (c_unfold_sound (g := c_ctx_erase g) Hst11 (c_wf_mono Ha011 Hws) Hsd).
    - unfold c_ret in Hsd; inversion Hsd; subst; exists a11; split_conj; [apply amap_extends_refl | exact Hst11 | exact I]. }
  destruct Hsd_s as [a12 [Ha12 [Hst12 Hsd_opt]]].
  assert (Ha012 : amap_extends amap a12) by (eapply amap_extends_trans; eassumption).
  assert (Hstep_both :
    (tn <-- match td with Some e => cm_whnf_core rec true g e | None => c_ret t end ;;
     sn <-- match sd with Some e => cm_whnf_core rec true g e | None => c_ret s end ;;
     c_lazy_delta lookup env nat_r str_r bool_r rounds rec fuel ps g tn sn) st12 = (Accept prog, st') ->
    exists amap' cmap',
      amap_extends amap amap' /\ cmap_extends cmap cmap' /\
      CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
      match prog with
      | CConversionDone ok => ok = true -> DefEqSound env venv ps (c_ctx_erase g) (c_erase t) (c_erase s)
      | CConversionStuck tn sn =>
          c_wf amap' tn /\ c_wf amap' sn /\
          WhnfSound env venv ps (c_ctx_erase g) (c_erase t) (c_erase tn) /\
          WhnfSound env venv ps (c_ctx_erase g) (c_erase s) (c_erase sn)
      end).
  { intro Hact. unfold c_bind, c_ret in Hact.
    destruct ((match td with Some e => cm_whnf_core rec true g e | None => fun s0 => (Accept t, s0) end) st12)
      as [[tn| |] st13] eqn:Hwt13; try discriminate.
    assert (Htn_s : exists a13 c13, amap_extends a12 a13 /\ cmap_extends c10 c13 /\
      CStateSound env venv ps lookup nat_r str_r bool_r a13 c13 st13 /\
      c_wf a13 tn /\ WhnfSound env venv ps (c_ctx_erase g) (c_erase t) (c_erase tn)).
    { destruct td as [e|].
      - destruct Htd_opt as [Hwe Hws_u].
        destruct (cms_whnf_core Hrec Hst12 (c_ctx_wf_mono Ha012 Hc010 Hcg) (c_wf_mono Ha12 Hwe) Hwt13)
          as [a13 [c13 [Ha13 [Hc13 [Hst13 [Hwtn Hws_w]]]]]].
        exists a13, c13; split_conj; [exact Ha13 | exact Hc13 | exact Hst13 | exact Hwtn | eapply WhnfSound_trans; [exact Hws_u | exact Hws_w]].
      - inversion Hwt13; subst tn st13; exists a12, c10; split_conj;
          [apply amap_extends_refl | apply cmap_extends_refl | exact Hst12 | exact (c_wf_mono Ha012 Hwt) | apply WhnfSound_refl]. }
    destruct Htn_s as [a13 [c13 [Ha13 [Hc13 [Hst13 [Hwtn Hws_tn]]]]]].
    assert (Ha013 : amap_extends amap a13) by (eapply amap_extends_trans; eassumption).
    assert (Hc013 : cmap_extends cmap c13) by (eapply cmap_extends_trans; eassumption).
    destruct ((match sd with Some e => cm_whnf_core rec true g e | None => fun s0 => (Accept s, s0) end) st13)
      as [[sn| |] st14] eqn:Hws14; try discriminate.
    assert (Hsn_s : exists a14 c14, amap_extends a13 a14 /\ cmap_extends c13 c14 /\
      CStateSound env venv ps lookup nat_r str_r bool_r a14 c14 st14 /\
      c_wf a14 sn /\ WhnfSound env venv ps (c_ctx_erase g) (c_erase s) (c_erase sn)).
    { destruct sd as [e|].
      - destruct Hsd_opt as [Hwe Hws_u].
        destruct (cms_whnf_core Hrec Hst13 (c_ctx_wf_mono Ha013 Hc013 Hcg) (c_wf_mono Ha13 Hwe) Hws14)
          as [a14 [c14 [Ha14 [Hc14 [Hst14 [Hwsn Hws_w]]]]]].
        exists a14, c14; split_conj; [exact Ha14 | exact Hc14 | exact Hst14 | exact Hwsn | eapply WhnfSound_trans; [exact Hws_u | exact Hws_w]].
      - inversion Hws14; subst sn st14; exists a13, c13; split_conj;
          [apply amap_extends_refl | apply cmap_extends_refl | exact Hst13 | exact (c_wf_mono Ha013 Hws) | apply WhnfSound_refl]. }
    destruct Hsn_s as [a14 [c14 [Ha14 [Hc14 [Hst14 [Hwsn Hws_sn]]]]]].
    assert (Ha014 : amap_extends amap a14) by (eapply amap_extends_trans; eassumption).
    assert (Hc014 : cmap_extends cmap c14) by (eapply cmap_extends_trans; eassumption).
    destruct (IH a14 c14 st14 tn sn prog st' Hst14 (c_ctx_wf_mono Ha014 Hc014 Hcg)
                (c_wf_mono Ha14 Hwtn) Hwsn (ExprWT_whnf Hfg Hws_tn Htt) (ExprWT_whnf Hfg Hws_sn Hts) Hact)
      as [af [cf [Haf [Hcf [Hstf Hres]]]]].
    exists af, cf; split_conj;
      [eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption | exact Hstf |].
    destruct prog as [ok | tn' sn'].
    - intro Hok; eapply DefEqSound_of_whnf; [exact Hws_tn | exact Hws_sn | exact (Hres Hok)].
    - destruct Hres as [H1 [H2 [H3 H4]]]; split_conj;
        [exact H1 | exact H2 | eapply WhnfSound_trans; [exact Hws_tn | exact H3] | eapply WhnfSound_trans; [exact Hws_sn | exact H4]]. }
  destruct td as [t1|]; destruct sd as [s1|]; try exact (Hstep_both Hld).
  unfold c_ret in Hld; inversion Hld; subst prog st12; exists a12, c10; split_conj;
    [exact Ha012 | exact Hc010 | exact Hst12
    | exact (c_wf_mono Ha012 Hwt) | exact (c_wf_mono Ha012 Hws) | apply WhnfSound_refl | apply WhnfSound_refl].
Qed.

Lemma c_lazy_delta_proj_sound rounds env venv ps lookup nat_r str_r bool_r chk rec fuel g
    owner1 owner2 idx te se :
  CMethodsSound env venv ps lookup nat_r str_r bool_r chk rec ->
  ExprWT env venv ps (c_ctx_erase g) (EProj owner1 idx (c_erase te)) ->
  ExprWT env venv ps (c_ctx_erase g) (EProj owner2 idx (c_erase se)) ->
  forall amap cmap st t s b st',
    CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
    c_ctx_wf env venv ps amap cmap g ->
    c_wf amap t ->
    c_wf amap s ->
    WhnfSound env venv ps (c_ctx_erase g) (c_erase te) (c_erase t) ->
    WhnfSound env venv ps (c_ctx_erase g) (c_erase se) (c_erase s) ->
    c_lazy_delta_proj lookup env nat_r str_r rounds rec fuel ps g idx t s st = (Accept b, st') ->
    exists amap' cmap',
      amap_extends amap amap' /\
      cmap_extends cmap cmap' /\
      CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
      (b = true -> DefEqSound env venv ps (c_ctx_erase g) (EProj owner1 idx (c_erase te)) (EProj owner2 idx (c_erase se))).
Proof.
  intros Hrec Hwt_p1 Hwt_p2.
  pose proof (ExprWT_proj_inv Hwt_p1) as Hwt_te.
  pose proof (ExprWT_proj_inv Hwt_p2) as Hwt_se.
  induction rounds as [|rounds IH]; intros amap cmap st t s b st' Hst Hcg Hwt Hws Hws_t Hws_s Hlp;
    cbn [c_lazy_delta_proj] in Hlp; [discriminate |].
  pose proof (css_env_sound Hst) as Hves.
  pose proof (ves_wf Hves) as Hwf.
  pose proof (ves_inj Hves) as Hinj.
  assert (Hfg : free_context (c_ctx_erase g) = [])
    by (unfold c_ctx_erase; simpl; rewrite (proj1 Hcg); reflexivity).
  pose proof (ExprWT_whnf Hfg Hws_t Hwt_te) as Htt.
  pose proof (ExprWT_whnf Hfg Hws_s Hwt_se) as Hts.
  assert (Hcongr : DefEqSound env venv ps (c_ctx_erase g) (c_erase t) (c_erase s) ->
    DefEqSound env venv ps (c_ctx_erase g) (EProj owner1 idx (c_erase te)) (EProj owner2 idx (c_erase se))).
  { intros Hd k g2 L2 p1' p2' Htc Hsc1 Hsc2 Htop Hp1' Hp2'.
    destruct (VTrExpr_inv_proj Hp1') as [te' [pv1 [fty1 [Hte [Hp1 Heq1]]]]].
    destruct (VTrExpr_inv_proj Hp2') as [se' [pv2 [fty2 [Hse [Hp2 Heq2]]]]].
    destruct (Hws_t k g2 L2 te' Htc Hsc1 Htop Hte) as [Hsct Ht'].
    destruct (Hws_s k g2 L2 se' Htc Hsc2 Htop Hse) as [Hscs Hs'].
    pose proof (Hd k g2 L2 te' se' Htc Hsct Hscs Htop Ht' Hs') as Hts_df.
    destruct Htop as [_ [_ [_ [_ Hctx2]]]].
    pose proof (VLCtxWF_to_VCtxWF (VTrCtx_to_VLCtxWF Hctx2)) as HG2.
    pose proof (VTrProj_congr Hves HG2 Hp1 Hp2 Hts_df) as Hpv.
    eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 | apply VIsDefEqU_symm; exact Heq1 |].
    eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 | exact Hpv | exact Heq2]. }
  cbv zeta in Hlp; unfold c_bind in Hlp.
  (* 1. c_quick *)
  destruct (c_quick rec fuel g t s st) as [[[ok|]| |] st1] eqn:Hq; try discriminate.
  { destruct (c_quick_sound Hrec Hst Hcg Hwt Hws Htt Hts Hq) as [a1 [c1 [Ha1 [Hc1 [Hst1 Hd]]]]].
    unfold c_ret in Hlp; inversion Hlp; subst b st1; exists a1, c1; split_conj;
      [exact Ha1 | exact Hc1 | exact Hst1 | intro Hb; subst ok; exact (Hcongr (Hd eq_refl))]. }
  destruct (c_quick_sound Hrec Hst Hcg Hwt Hws Htt Hts Hq) as [a1 [c1 [Ha1 [Hc1 [Hst1 _]]]]].
  (* 2. c_delta_congruent *)
  destruct (c_delta_congruent lookup rec fuel g t s st1) as [[same| |] st2] eqn:Hdc; try discriminate.
  destruct (c_delta_congruent_sound Hrec Hst1 (c_ctx_wf_mono Ha1 Hc1 Hcg) (c_wf_mono Ha1 Hwt) (c_wf_mono Ha1 Hws) Htt Hts Hdc)
    as [a2 [c2 [Ha2 [Hc2 [Hst2 Hsame]]]]].
  assert (Ha02 : amap_extends amap a2) by (eapply amap_extends_trans; eassumption).
  assert (Hc02 : cmap_extends cmap c2) by (eapply cmap_extends_trans; eassumption).
  destruct same;
    [unfold c_ret in Hlp; inversion Hlp; subst b st2; exists a2, c2; split_conj;
     [exact Ha02 | exact Hc02 | exact Hst2 | intros _; exact (Hcongr (Hsame eq_refl))] |].
  (* 3. c_opposite_projection *)
  destruct (c_opposite_projection lookup rec g t s st2) as [[[[tn sn]|]| |] st3] eqn:Hop; try discriminate;
    destruct (c_opposite_projection_sound Hrec Hst2 (c_ctx_wf_mono Ha02 Hc02 Hcg)
                (c_wf_mono Ha02 Hwt) (c_wf_mono Ha02 Hws) Hop) as [a3 [c3 [Ha3 [Hc3 [Hst3 Hopt3]]]]];
    assert (Ha03 : amap_extends amap a3) by (eapply amap_extends_trans; eassumption);
    assert (Hc03 : cmap_extends cmap c3) by (eapply cmap_extends_trans; eassumption).
  { destruct Hopt3 as [Hwtn [Hwsn [Hwt_tn Hws_sn]]].
    destruct (IH a3 c3 st3 tn sn b st' Hst3 (c_ctx_wf_mono Ha03 Hc03 Hcg) Hwtn Hwsn
                (WhnfSound_trans Hws_t Hwt_tn) (WhnfSound_trans Hws_s Hws_sn) Hlp)
      as [af [cf [Haf [Hcf [Hstf Hres]]]]].
    exists af, cf; split_conj; [eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption | exact Hstf | exact Hres]. }
  (* 4. unfold *)
  destruct (c_delta_sides lookup t s) as [ul ur].
  destruct ((if ul then c_unfold lookup env nat_r str_r ps t else c_ret None) st3) as [[td| |] st4] eqn:Htd; try discriminate.
  assert (Htd_s : exists a4, amap_extends a3 a4 /\ CStateSound env venv ps lookup nat_r str_r bool_r a4 c3 st4 /\
    match td with Some e => c_wf a4 e /\ WhnfSound env venv ps (c_ctx_erase g) (c_erase t) (c_erase e) | None => True end).
  { destruct ul; [exact (c_unfold_sound (g := c_ctx_erase g) Hst3 (c_wf_mono Ha03 Hwt) Htd)
    | unfold c_ret in Htd; inversion Htd; subst; exists a3; split_conj; [apply amap_extends_refl | exact Hst3 | exact I]]. }
  destruct Htd_s as [a4 [Ha4 [Hst4 Htd_opt]]].
  assert (Ha04 : amap_extends amap a4) by (eapply amap_extends_trans; eassumption).
  destruct ((if ur then c_unfold lookup env nat_r str_r ps s else c_ret None) st4) as [[sd| |] st5] eqn:Hsd; try discriminate.
  assert (Hsd_s : exists a5, amap_extends a4 a5 /\ CStateSound env venv ps lookup nat_r str_r bool_r a5 c3 st5 /\
    match sd with Some e => c_wf a5 e /\ WhnfSound env venv ps (c_ctx_erase g) (c_erase s) (c_erase e) | None => True end).
  { destruct ur; [exact (c_unfold_sound (g := c_ctx_erase g) Hst4 (c_wf_mono Ha04 Hws) Hsd)
    | unfold c_ret in Hsd; inversion Hsd; subst; exists a4; split_conj; [apply amap_extends_refl | exact Hst4 | exact I]]. }
  destruct Hsd_s as [a5 [Ha5 [Hst5 Hsd_opt]]].
  assert (Ha05 : amap_extends amap a5) by (eapply amap_extends_trans; eassumption).
  assert (Hstep_both :
    (tn <-- match td with Some e => cm_whnf_core rec true g e | None => c_ret t end ;;
     sn <-- match sd with Some e => cm_whnf_core rec true g e | None => c_ret s end ;;
     c_lazy_delta_proj lookup env nat_r str_r rounds rec fuel ps g idx tn sn) st5 = (Accept b, st') ->
    exists amap' cmap',
      amap_extends amap amap' /\ cmap_extends cmap cmap' /\
      CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
      (b = true -> DefEqSound env venv ps (c_ctx_erase g) (EProj owner1 idx (c_erase te)) (EProj owner2 idx (c_erase se)))).
  { intro Hact. unfold c_bind, c_ret in Hact.
    destruct ((match td with Some e => cm_whnf_core rec true g e | None => fun s0 => (Accept t, s0) end) st5)
      as [[tn| |] st6] eqn:Hwt6; try discriminate.
    assert (Htn_s : exists a6 c6, amap_extends a5 a6 /\ cmap_extends c3 c6 /\
      CStateSound env venv ps lookup nat_r str_r bool_r a6 c6 st6 /\
      c_wf a6 tn /\ WhnfSound env venv ps (c_ctx_erase g) (c_erase t) (c_erase tn)).
    { destruct td as [e|].
      - destruct Htd_opt as [Hwe Hws_u].
        destruct (cms_whnf_core Hrec Hst5 (c_ctx_wf_mono Ha05 Hc03 Hcg) (c_wf_mono Ha5 Hwe) Hwt6)
          as [a6 [c6 [Ha6 [Hc6 [Hst6 [Hwtn Hws_w]]]]]].
        exists a6, c6; split_conj; [exact Ha6 | exact Hc6 | exact Hst6 | exact Hwtn | eapply WhnfSound_trans; [exact Hws_u | exact Hws_w]].
      - inversion Hwt6; subst tn st6; exists a5, c3; split_conj;
          [apply amap_extends_refl | apply cmap_extends_refl | exact Hst5 | exact (c_wf_mono Ha05 Hwt) | apply WhnfSound_refl]. }
    destruct Htn_s as [a6 [c6 [Ha6 [Hc6 [Hst6 [Hwtn Hws_tn]]]]]].
    assert (Ha06 : amap_extends amap a6) by (eapply amap_extends_trans; eassumption).
    assert (Hc06 : cmap_extends cmap c6) by (eapply cmap_extends_trans; eassumption).
    destruct ((match sd with Some e => cm_whnf_core rec true g e | None => fun s0 => (Accept s, s0) end) st6)
      as [[sn| |] st7] eqn:Hws7; try discriminate.
    assert (Hsn_s : exists a7 c7, amap_extends a6 a7 /\ cmap_extends c6 c7 /\
      CStateSound env venv ps lookup nat_r str_r bool_r a7 c7 st7 /\
      c_wf a7 sn /\ WhnfSound env venv ps (c_ctx_erase g) (c_erase s) (c_erase sn)).
    { destruct sd as [e|].
      - destruct Hsd_opt as [Hwe Hws_u].
        destruct (cms_whnf_core Hrec Hst6 (c_ctx_wf_mono Ha06 Hc06 Hcg) (c_wf_mono Ha6 Hwe) Hws7)
          as [a7 [c7 [Ha7 [Hc7 [Hst7 [Hwsn Hws_w]]]]]].
        exists a7, c7; split_conj; [exact Ha7 | exact Hc7 | exact Hst7 | exact Hwsn | eapply WhnfSound_trans; [exact Hws_u | exact Hws_w]].
      - inversion Hws7; subst sn st7; exists a6, c6; split_conj;
          [apply amap_extends_refl | apply cmap_extends_refl | exact Hst6 | exact (c_wf_mono Ha06 Hws) | apply WhnfSound_refl]. }
    destruct Hsn_s as [a7 [c7 [Ha7 [Hc7 [Hst7 [Hwsn Hws_sn]]]]]].
    assert (Ha07 : amap_extends amap a7) by (eapply amap_extends_trans; eassumption).
    assert (Hc07 : cmap_extends cmap c7) by (eapply cmap_extends_trans; eassumption).
    destruct (IH a7 c7 st7 tn sn b st' Hst7 (c_ctx_wf_mono Ha07 Hc07 Hcg)
                (c_wf_mono Ha7 Hwtn) Hwsn (WhnfSound_trans Hws_t Hws_tn) (WhnfSound_trans Hws_s Hws_sn) Hact)
      as [af [cf [Haf [Hcf [Hstf Hres]]]]].
    exists af, cf; split_conj; [eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption | exact Hstf | exact Hres]. }
  destruct td as [t1|]; destruct sd as [s1|]; try exact (Hstep_both Hlp).
  (* Base case: both stuck, try c_reduce_proj_core *)
  assert (Hfb_ts : cm_defeq rec g t s st5 = (Accept b, st') ->
    exists amap' cmap',
      amap_extends amap amap' /\ cmap_extends cmap cmap' /\
      CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
      (b = true -> DefEqSound env venv ps (c_ctx_erase g) (EProj owner1 idx (c_erase te)) (EProj owner2 idx (c_erase se)))).
  { intro Hd.
    destruct (cms_defeq Hrec Hst5 (c_ctx_wf_mono Ha05 Hc03 Hcg) (c_wf_mono Ha05 Hwt) (c_wf_mono Ha05 Hws) Htt Hts Hd)
      as [af [cf [Haf [Hcf [Hstf Hres]]]]].
    exists af, cf; split_conj;
      [eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption | exact Hstf | intro Hb; exact (Hcongr (Hres Hb))]. }
  destruct (c_reduce_proj_core lookup env idx t) as [tf|] eqn:Htf; [| exact (Hfb_ts Hlp)].
  destruct (c_reduce_proj_core lookup env idx s) as [sf|] eqn:Hsf; [| exact (Hfb_ts Hlp)].
  destruct (c_reduce_proj_core_wf (css_lookup Hst5) (c_wf_mono Ha05 Hwt) Htf) as [Hwtf Htf_core].
  destruct (c_reduce_proj_core_wf (css_lookup Hst5) (c_wf_mono Ha05 Hws) Hsf) as [Hwsf Hsf_core].
  assert (Hcore_tr : forall owner xe x xf,
    ExprWT env venv ps (c_ctx_erase g) (EProj owner idx (c_erase xe)) ->
    WhnfSound env venv ps (c_ctx_erase g) (c_erase xe) (c_erase x) ->
    Checker.core_reduce_proj_core env idx (c_erase x) = Some (c_erase xf) ->
    ExprWT env venv ps (c_ctx_erase g) (c_erase xf) /\
    (forall k g2 L2 p',
       ctx_top_closed k (c_ctx_erase g) ->
       expr_scoped k (c_erase xe) ->
       VTrTopCtx env venv ps k (c_ctx_erase g) g2 L2 ->
       VTrExpr env venv ps L2 (EProj owner idx (c_erase xe)) p' ->
       expr_scoped k (c_erase xf) /\
       exists xf', VTrExpr env venv ps L2 (c_erase xf) xf' /\ VIsDefEqU venv (List.length ps) (vl_ctx L2) p' xf')).
  { intros owner xe x xf Hwp Hwx Hcore.
    assert (Hsem : forall k g2 L2 p',
      ctx_top_closed k (c_ctx_erase g) ->
      expr_scoped k (c_erase xe) ->
      VTrTopCtx env venv ps k (c_ctx_erase g) g2 L2 ->
      VTrExpr env venv ps L2 (EProj owner idx (c_erase xe)) p' ->
      expr_scoped k (c_erase xf) /\
      exists xf', VTrExpr env venv ps L2 (c_erase xf) xf' /\ VIsDefEqU venv (List.length ps) (vl_ctx L2) p' xf').
    { intros k g2 L2 p' Htc Hsc Htop Hp'.
      destruct (VTrExpr_inv_proj Hp') as [xe' [pv [fty [Hxe [Hp Heq]]]]].
      destruct (Hwx k g2 L2 xe' Htc Hsc Htop Hxe) as [Hscx Hx'].
      destruct Htop as [_ [_ [_ [_ Hctx2]]]].
      pose proof (VTrCtx_to_VLCtxWF Hctx2) as HwfL2.
      pose proof (VLCtxWF_to_VCtxWF HwfL2) as HG2.
      destruct (core_reduce_proj_core_sound Hves HwfL2 Hx' Hp Hcore) as [xf' [Hxf' Hpv_xf]].
      split.
      - unfold Checker.core_reduce_proj_core in Hcore.
        pose proof (core_spine_core_apps (c_erase x) []) as Hxsp.
        destruct (core_spine (c_erase x) []) as [xh xa]; simpl in Hxsp.
        destruct xh; try discriminate.
        destruct (Checker.core_constructor env n) as [ci|]; try discriminate.
        destruct ((idx <? ctor_num_fields ci) && Nat.eqb (List.length xa) (ctor_num_params ci + ctor_num_fields ci)); try discriminate.
        rewrite <- Hxsp in Hscx; destruct (expr_scoped_core_apps_inv Hscx) as [_ Hsca].
        exact (proj1 (Forall_forall _ _) Hsca (c_erase xf) (nth_error_In _ _ Hcore)).
      - exists xf'; split; [exact Hxf' |].
        eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 | apply VIsDefEqU_symm; exact Heq | exact Hpv_xf]. }
    split; [| exact Hsem].
    intros L Hctx. destruct (Hwp L Hctx) as [p' Hp'].
    destruct Hctx as [HtfL HtbL].
    assert (HfrL : vl_free L = []) by (rewrite Hfg in HtfL; inversion HtfL; reflexivity).
    assert (Hsc_xe : expr_scoped (List.length (bound_context (c_ctx_erase g))) (c_erase xe)).
    { pose proof (expr_scoped_VTrExpr Hp' HfrL) as Hs0; rewrite <- (VTrBoundCtx_length HtbL) in Hs0; exact Hs0. }
    destruct (Hsem _ _ L p' (ctx_top_closed_full Hfg (conj HtfL HtbL)) Hsc_xe (VTrTopCtx_full Hfg (conj HtfL HtbL)) Hp')
      as [_ [xf' [Hxf' _]]]; exists xf'; exact Hxf'. }
  destruct (Hcore_tr owner1 te t tf Hwt_p1 Hws_t Htf_core) as [Hwt_tf Hsem_tf].
  destruct (Hcore_tr owner2 se s sf Hwt_p2 Hws_s Hsf_core) as [Hwt_sf Hsem_sf].
  destruct (cms_defeq Hrec Hst5 (c_ctx_wf_mono Ha05 Hc03 Hcg) Hwtf Hwsf Hwt_tf Hwt_sf Hlp)
    as [af [cf [Haf [Hcf [Hstf Hres]]]]].
  exists af, cf; split_conj;
    [eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption | exact Hstf |].
  intro Hb; pose proof (Hres Hb) as Htf_sf.
  intros k g2 L2 p1' p2' Htc Hsc1 Hsc2 Htop Hp1' Hp2'.
  destruct (Hsem_tf k g2 L2 p1' Htc Hsc1 Htop Hp1') as [Hsc_tf [tf' [Htf' Hp1_tf]]].
  destruct (Hsem_sf k g2 L2 p2' Htc Hsc2 Htop Hp2') as [Hsc_sf [sf' [Hsf' Hp2_sf]]].
  pose proof (Htf_sf k g2 L2 tf' sf' Htc Hsc_tf Hsc_sf Htop Htf' Hsf') as Hdf_ts.
  destruct Htop as [_ [_ [_ [_ Hctx2]]]].
  pose proof (VLCtxWF_to_VCtxWF (VTrCtx_to_VLCtxWF Hctx2)) as HG2.
  eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 | exact Hp1_tf |].
  eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 | exact Hdf_ts | apply VIsDefEqU_symm; exact Hp2_sf].
Qed.

Lemma c_finish_conversion_sound env venv ps lookup cfg nat_r str_r bool_r chk rec
    amap cmap st fuel g t s b st' :
  CMethodsSound env venv ps lookup nat_r str_r bool_r chk rec ->
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_ctx_wf env venv ps amap cmap g ->
  c_wf amap t ->
  c_wf amap s ->
  ExprWT env venv ps (c_ctx_erase g) (c_erase t) ->
  ExprWT env venv ps (c_ctx_erase g) (c_erase s) ->
  c_finish_conversion lookup cfg env nat_r str_r rec fuel ps g t s st = (Accept b, st') ->
  exists amap' cmap',
    amap_extends amap amap' /\
    cmap_extends cmap cmap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
    (b = true -> DefEqSound env venv ps (c_ctx_erase g) (c_erase t) (c_erase s)).
Proof.
  intros Hrec Hst Hcg Hwt Hws Htt Hts Hfc.
  pose proof (css_env_sound Hst) as Hves.
  pose proof (ves_wf Hves) as Hwf.
  pose proof (ves_inj Hves) as Hinj.
  assert (Hfg : free_context (c_ctx_erase g) = [])
    by (unfold c_ctx_erase; simpl; rewrite (proj1 Hcg); reflexivity).
  unfold c_finish_conversion in Hfc.
  pose proof (c_spine_erase t []) as Hspt; pose proof (c_spine_wf Hwt (Forall_nil _)) as Hwpt.
  pose proof (c_spine_erase s []) as Hsps; pose proof (c_spine_wf Hws (Forall_nil _)) as Hwps.
  destruct (c_spine t []) as [th ta] eqn:Et; cbn [fst snd map] in Hspt;
    change (core_apps (c_erase t) []) with (c_erase t) in Hspt.
  destruct (c_spine s []) as [sh sa] eqn:Es; cbn [fst snd map] in Hsps;
    change (core_apps (c_erase s) []) with (c_erase s) in Hsps.
  destruct Hwpt as [Hwth Hwta]; destruct Hwps as [Hwsh Hwsa].
  set (lp_act :=
    match th, sh with
    | CProj _ _ ti te, CProj _ _ si se =>
        if Nat.eqb ti si && Nat.eqb (List.length ta) (List.length sa) then
          ok <-- c_lazy_delta_proj lookup env nat_r str_r (fc_lazy_delta cfg) rec fuel ps g ti te se ;;
          if ok then match ta with [] => c_ret true | _ => c_compare_args_cheap_first lookup rec g ta sa end
          else c_ret false
        else c_ret false
    | _, _ => c_ret false
    end) in *.
  unfold c_bind in Hfc.
  destruct (lp_act st) as [[lpok| |] st1] eqn:Hlp; try discriminate.
  assert (Hlp_s : exists a1 c1, amap_extends amap a1 /\ cmap_extends cmap c1 /\
    CStateSound env venv ps lookup nat_r str_r bool_r a1 c1 st1 /\
    (lpok = true -> DefEqSound env venv ps (c_ctx_erase g) (c_erase t) (c_erase s))).
  { unfold lp_act in Hlp; unfold c_bind, c_ret in Hlp.
    destruct th as [| | | | | | | | |mt own1 ti te| |];
      try (inversion Hlp; subst; exists amap, cmap; split_conj;
           [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | intro H; discriminate]).
    destruct sh as [| | | | | | | | |ms own2 si se| |];
      try (inversion Hlp; subst; exists amap, cmap; split_conj;
           [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | intro H; discriminate]).
    destruct (Nat.eqb ti si && Nat.eqb (List.length ta) (List.length sa)) eqn:Echk;
      [| inversion Hlp; subst; exists amap, cmap; split_conj;
         [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | intro H; discriminate]].
    apply andb_true_iff in Echk as [Eidx Elen]; apply Nat.eqb_eq in Eidx; apply Nat.eqb_eq in Elen; subst si.
    pose proof Htt as Htt'; rewrite <- Hspt in Htt'; destruct (ExprWT_core_apps_inv Htt') as [Hwt_th Hwt_ta]; rewrite Forall_map in Hwt_ta.
    pose proof Hts as Hts'; rewrite <- Hsps in Hts'; destruct (ExprWT_core_apps_inv Hts') as [Hwt_sh Hwt_sa]; rewrite Forall_map in Hwt_sa.
    destruct Hwth as [[_ Hlte] [[_ Hfte] [[_ Hpte] [_ Hdte]]]].
    destruct Hwsh as [[_ Hlse] [[_ Hfse] [[_ Hpse] [_ Hdse]]]].
    destruct (c_lazy_delta_proj lookup env nat_r str_r (fc_lazy_delta cfg) rec fuel ps g ti te se st)
      as [[ok| |] stp] eqn:Hldp; try discriminate.
    destruct (c_lazy_delta_proj_sound Hrec Hwt_th Hwt_sh Hst Hcg
                (conj Hlte (conj Hfte (conj Hpte Hdte))) (conj Hlse (conj Hfse (conj Hpse Hdse)))
                (@WhnfSound_refl _ _ _ _ _) (@WhnfSound_refl _ _ _ _ _) Hldp)
      as [ap [cp [Hap [Hcp [Hstp Hhd]]]]].
    destruct ok;
      [| inversion Hlp; subst; exists ap, cp; split_conj; [exact Hap | exact Hcp | exact Hstp | intro H; discriminate]].
    assert (Hargs_res : exists a1 c1, amap_extends ap a1 /\ cmap_extends cp c1 /\
      CStateSound env venv ps lookup nat_r str_r bool_r a1 c1 st1 /\
      (lpok = true -> Forall2 (fun x y => DefEqSound env venv ps (c_ctx_erase g) (c_erase x) (c_erase y)) ta sa)).
    { destruct ta as [|a0 ta_r].
      - destruct sa; simpl in Elen; try lia.
        inversion Hlp; subst lpok st1; exists ap, cp; split_conj;
          [apply amap_extends_refl | apply cmap_extends_refl | exact Hstp | intro; constructor].
      - exact (c_compare_args_cheap_first_sound Hrec Hstp (c_ctx_wf_mono Hap Hcp Hcg)
                 (Forall_impl _ (fun x Hx => c_wf_mono Hap Hx) Hwta)
                 (Forall_impl _ (fun y Hy => c_wf_mono Hap Hy) Hwsa) Hwt_ta Hwt_sa Hlp). }
    destruct Hargs_res as [a1 [c1 [Ha1 [Hc1 [Hst1 Hfa]]]]].
    exists a1, c1; split_conj;
      [eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption | exact Hst1 |].
    intro Hlpok; pose proof (Hhd eq_refl) as Hhead; pose proof (Hfa Hlpok) as Hargs.
    intros k g2 L2 t' s' Htc Hsct Hscs Htop Ht' Hs'.
    rewrite <- Hspt in Hsct, Ht'; rewrite <- Hsps in Hscs, Hs'.
    destruct (expr_scoped_core_apps_inv Hsct) as [Hsc_th Hsc_ta].
    destruct (expr_scoped_core_apps_inv Hscs) as [Hsc_sh Hsc_sa].
    destruct (VTrExpr_core_apps_inv Ht') as [th' [ta' [Heq_t [Hth Hta]]]].
    destruct (VTrExpr_core_apps_inv Hs') as [sh' [sa' [Heq_s [Hsh Hsa]]]].
    pose proof (Hhead k g2 L2 th' sh' Htc Hsc_th Hsc_sh Htop (VTrExprS_to_VTrExpr Hth) (VTrExprS_to_VTrExpr Hsh)) as Hhead_eq.
    assert (Hargs_eq : Forall2 (VIsDefEqU venv (List.length ps) (vl_ctx L2)) ta' sa').
    { clear -Htc Htop Hargs Hsc_ta Hsc_sa Hta Hsa.
      revert ta' sa' Hsc_ta Hsc_sa Hta Hsa.
      induction Hargs as [|x y rx ry Hxy Hrest IH]; intros ta' sa' Hsc_t Hsc_s Ht Hs; simpl in Hsc_t, Hsc_s, Ht, Hs.
      - inversion Ht; inversion Hs; subst; constructor.
      - inversion Hsc_t as [|? ? Hsc_x Hsc_rx]; subst; inversion Hsc_s as [|? ? Hsc_y Hsc_ry]; subst.
        inversion Ht as [|? x' ? rx' Hx Hrx]; subst; inversion Hs as [|? y' ? ry' Hy Hry]; subst.
        constructor;
          [ exact (Hxy k g2 L2 x' y' Htc Hsc_x Hsc_y Htop (VTrExprS_to_VTrExpr Hx) (VTrExprS_to_VTrExpr Hy))
          | exact (IH rx' ry' Hsc_rx Hsc_ry Hrx Hry) ]. }
    destruct Htop as [_ [_ [_ [_ Hctx2]]]].
    pose proof (VLCtxWF_to_VCtxWF (VTrCtx_to_VLCtxWF Hctx2)) as HG2.
    destruct (vapps_defeq_congr_l Hwf Hinj HG2 (VIsDefEqU_refl_l Heq_t) Hhead_eq Hargs_eq) as [_ Happs].
    eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 | apply VIsDefEqU_symm; exact Heq_t |].
    eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 | exact Happs | exact Heq_s]. }
  destruct Hlp_s as [a1 [c1 [Ha1 [Hc1 [Hst1 Hlp_deq]]]]].
  destruct lpok; [unfold c_ret in Hfc; inversion Hfc; subst b st1; exists a1, c1; split_conj; [exact Ha1 | exact Hc1 | exact Hst1 | intros _; exact (Hlp_deq eq_refl)] |].
  (* Full projection reduction *)
  set (project := fun e => let '(head, args) := c_spine e [] in match head with
    | CProj _ owner index value =>
        field <-- c_reduce_projection_with lookup env rec (cm_whnf rec) g owner index value ;;
        c_ret (option_map (fun f => c_apps f args) field)
    | _ => c_ret None end) in *.
  assert (Hproj_s : forall a0 c0 s0 e opt s1,
    amap_extends amap a0 -> cmap_extends cmap c0 ->
    CStateSound env venv ps lookup nat_r str_r bool_r a0 c0 s0 ->
    c_wf a0 e ->
    project e s0 = (Accept opt, s1) ->
    exists a' c', amap_extends a0 a' /\ cmap_extends c0 c' /\
      CStateSound env venv ps lookup nat_r str_r bool_r a' c' s1 /\
      match opt with
      | None => True
      | Some e1 => c_wf a' e1 /\ WhnfSound env venv ps (c_ctx_erase g) (c_erase e) (c_erase e1)
      end).
  { intros a0 c0 s0 e opt s1 Ha0 Hc0 Hst0 Hwe Hp.
    unfold project, c_bind, c_ret in Hp.
    pose proof (c_spine_erase e []) as Hspe; pose proof (c_spine_wf Hwe (Forall_nil _)) as Hwpe.
    destruct (c_spine e []) as [eh ea]; cbn [fst snd map] in Hspe;
      change (core_apps (c_erase e) []) with (c_erase e) in Hspe.
    destruct Hwpe as [Hweh Hwea].
    destruct eh as [| | | | | | | | |me own idx val| |];
      try (inversion Hp; subst; exists a0, c0; split_conj; [apply amap_extends_refl | apply cmap_extends_refl | exact Hst0 | exact I]).
    destruct Hweh as [[_ Hlv] [[_ Hfv] [[_ Hpv] [_ Hdv]]]].
    destruct (c_reduce_projection_with lookup env rec (cm_whnf rec) g own idx val s0) as [[[fv|]| |] s2] eqn:Hrp; try discriminate;
      destruct (c_reduce_projection_with_sound Hrec (cms_whnf Hrec) Hst0 (c_ctx_wf_mono Ha0 Hc0 Hcg)
                  (conj Hlv (conj Hfv (conj Hpv Hdv))) Hrp) as [a2 [c2 [Ha2 [Hc2 [Hst2 Hopt2]]]]];
      inversion Hp; subst opt s2; clear Hp; exists a2, c2;
      (split; [exact Ha2 | split; [exact Hc2 | split; [exact Hst2 |]]]); try exact I.
    destruct Hopt2 as [Hwfv Hws_fv].
    split; [apply c_apps_wf; [exact Hwfv | eapply Forall_impl; [| exact Hwea]; intros x Hx; exact (c_wf_mono Ha2 Hx)] |].
    intros k g2 L2 e' Htc Hsce Htop He'.
    rewrite <- Hspe in Hsce, He'.
    destruct (expr_scoped_core_apps_inv Hsce) as [Hsc_h Hsc_a].
    destruct (VTrExpr_core_apps_inv He') as [eh' [ea' [Heq_e [Heh Hea]]]].
    destruct (Hws_fv k g2 L2 eh' Htc Hsc_h Htop (VTrExprS_to_VTrExpr Heh)) as [Hsc_fv Hfv_tr].
    rewrite c_apps_erase.
    split; [apply expr_scoped_core_apps; assumption |].
    destruct Htop as [_ [_ [_ [_ Hctx2]]]].
    pose proof (VTrCtx_to_VLCtxWF Hctx2) as HwfL2.
    eapply VTrExpr_defeq_r; [exact Hves | exact HwfL2 | | exact Heq_e].
    eapply VTrExpr_core_apps; [exact Hves | exact HwfL2 | exact Hfv_tr | apply Forall2_VTrExprS_to_VTrExpr; exact Hea | exact (VIsDefEqU_refl_l Heq_e)]. }
  assert (Hfc' : (tp <-- project t ;; sp <-- project s ;;
    match tp, sp with
    | Some t0, Some s0 => cm_defeq rec g t0 s0
    | Some t0, None => cm_defeq rec g t0 s
    | None, Some s0 => cm_defeq rec g t s0
    | None, None => c_compare_after_whnf lookup env rec fuel g t s
    end) st1 = (Accept b, st'))
    by (unfold project, c_bind in *; rewrite Et, Es; exact Hfc).
  clear Hfc; unfold c_bind in Hfc'.
  destruct (project t st1) as [[tp| |] st2] eqn:Hpt; try discriminate.
  destruct (Hproj_s a1 c1 st1 t tp st2 Ha1 Hc1 Hst1 (c_wf_mono Ha1 Hwt) Hpt) as [a2 [c2 [Ha2 [Hc2 [Hst2 Htp]]]]].
  assert (Ha02 : amap_extends amap a2) by (eapply amap_extends_trans; eassumption).
  assert (Hc02 : cmap_extends cmap c2) by (eapply cmap_extends_trans; eassumption).
  destruct (project s st2) as [[sp| |] st3] eqn:Hps; try discriminate.
  destruct (Hproj_s a2 c2 st2 s sp st3 Ha02 Hc02 Hst2 (c_wf_mono Ha02 Hws) Hps) as [a3 [c3 [Ha3 [Hc3 [Hst3 Hsp']]]]].
  assert (Ha03 : amap_extends amap a3) by (eapply amap_extends_trans; eassumption).
  assert (Hc03 : cmap_extends cmap c3) by (eapply cmap_extends_trans; eassumption).
  destruct tp as [t0|]; destruct sp as [s0|].
  - destruct Htp as [Hwt0 Hws0]; destruct Hsp' as [Hws0' Hws1].
    destruct (cms_defeq Hrec Hst3 (c_ctx_wf_mono Ha03 Hc03 Hcg) (c_wf_mono Ha3 Hwt0) Hws0'
                (ExprWT_whnf Hfg Hws0 Htt) (ExprWT_whnf Hfg Hws1 Hts) Hfc') as [a4 [c4 [Ha4 [Hc4 [Hst4 Hd]]]]].
    exists a4, c4; split_conj; [eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption | exact Hst4 |].
    intro Hb; eapply DefEqSound_of_whnf; [exact Hws0 | exact Hws1 | exact (Hd Hb)].
  - destruct Htp as [Hwt0 Hws0].
    destruct (cms_defeq Hrec Hst3 (c_ctx_wf_mono Ha03 Hc03 Hcg) (c_wf_mono Ha3 Hwt0) (c_wf_mono Ha03 Hws)
                (ExprWT_whnf Hfg Hws0 Htt) Hts Hfc') as [a4 [c4 [Ha4 [Hc4 [Hst4 Hd]]]]].
    exists a4, c4; split_conj; [eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption | exact Hst4 |].
    intro Hb; eapply DefEqSound_of_whnf; [exact Hws0 | apply WhnfSound_refl | exact (Hd Hb)].
  - destruct Hsp' as [Hws0' Hws1].
    destruct (cms_defeq Hrec Hst3 (c_ctx_wf_mono Ha03 Hc03 Hcg) (c_wf_mono Ha03 Hwt) Hws0'
                Htt (ExprWT_whnf Hfg Hws1 Hts) Hfc') as [a4 [c4 [Ha4 [Hc4 [Hst4 Hd]]]]].
    exists a4, c4; split_conj; [eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption | exact Hst4 |].
    intro Hb; eapply DefEqSound_of_whnf; [apply WhnfSound_refl | exact Hws1 | exact (Hd Hb)].
  - destruct (c_compare_after_whnf_sound Hrec Hst3 (c_ctx_wf_mono Ha03 Hc03 Hcg)
                (c_wf_mono Ha03 Hwt) (c_wf_mono Ha03 Hws) Htt Hts Hfc') as [a4 [c4 [Ha4 [Hc4 [Hst4 Hd]]]]].
    exists a4, c4; split_conj; [eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption | exact Hst4 | exact Hd].
Qed.

Theorem c_defeq_step_sound env venv ps lookup cfg nat_r str_r bool_r rec
    amap cmap st fuel g t s b st' :
  CMethodsSound env venv ps lookup nat_r str_r bool_r true rec ->
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_ctx_wf env venv ps amap cmap g ->
  c_wf amap t ->
  c_wf amap s ->
  ExprWT env venv ps (c_ctx_erase g) (c_erase t) ->
  ExprWT env venv ps (c_ctx_erase g) (c_erase s) ->
  c_defeq_step lookup cfg env nat_r str_r bool_r rec fuel ps g t s st = (Accept b, st') ->
  exists amap' cmap',
    amap_extends amap amap' /\
    cmap_extends cmap cmap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
    (b = true -> DefEqSound env venv ps (c_ctx_erase g) (c_erase t) (c_erase s)).
Proof.
  intros Hrec Hst Hcg Hwt Hws Htt Hts Hd.
  pose proof (css_env_sound Hst) as Hves.
  assert (Hfg : free_context (c_ctx_erase g) = [])
    by (unfold c_ctx_erase; simpl; rewrite (proj1 Hcg); reflexivity).
  unfold c_defeq_step in Hd.
  pose proof (hc_intern_sound (css_hc Hst) Hwt) as Hi1.
  destruct (hc_intern t (cs_hc st)) as [[t1 id1] hc1].
  destruct Hi1 as [a1 [t0 [Ha1 [Hhc1 [Hat0 [_ [Ht1_eq [Ht1_t0 Hwt1]]]]]]]].
  pose proof (hc_intern_sound Hhc1 (c_wf_mono Ha1 Hws)) as Hi2.
  destruct (hc_intern s hc1) as [[s1 id2] hc2].
  destruct Hi2 as [a2 [s0 [Ha2 [Hhc2 [Has0 [_ [Hs1_eq [Hs1_s0 Hws1]]]]]]]].
  cbv zeta in Hd.
  assert (Ha02 : amap_extends amap a2) by (eapply amap_extends_trans; eassumption).
  pose proof (CStateSound_set_hc Hst Ha02 Hhc2) as Hst1.
  set (st1 := st_set_hc hc2 st) in *.
  destruct (Pos.eqb id1 id2) eqn:Eid.
  - apply Pos.eqb_eq in Eid; subst id2.
    inversion Hd; subst b st'; clear Hd.
    exists a2, cmap; split_conj; [exact Ha02 | apply cmap_extends_refl | exact Hst1 |].
    intros _.
    pose proof (Ha2 _ _ Hat0) as Hat02; rewrite Hat02 in Has0; inversion Has0; subst s0.
    apply DefEqSound_refl_eqb; [exact Hves |].
    eapply expr_eqb_trans; [apply expr_eqb_sym; exact Ht1_eq |].
    eapply expr_eqb_trans; [exact Ht1_t0 |].
    eapply expr_eqb_trans; [apply expr_eqb_sym; exact Hs1_s0 | exact Hs1_eq].
  - pose proof (CMethodsSound_inference_only Hrec) as Hrec0.
    set (rec0 := cm_inference_only rec) in *.
    assert (Htt1 : ExprWT env venv ps (c_ctx_erase g) (c_erase t1))
      by (eapply ExprWT_alpha; [exact (ctx_alpha_eq_refl Hfg) | apply expr_eqb_sym; exact Ht1_eq | exact Htt]).
    assert (Hts1 : ExprWT env venv ps (c_ctx_erase g) (c_erase s1))
      by (eapply ExprWT_alpha; [exact (ctx_alpha_eq_refl Hfg) | apply expr_eqb_sym; exact Hs1_eq | exact Hts]).
    assert (Hcg1 : c_ctx_wf env venv ps a2 cmap g) by (exact (c_ctx_wf_mono Ha02 (@cmap_extends_refl _) Hcg)).
    set (work :=
      quick <-- c_quick rec0 fuel g t1 s1 ;;
      match quick with
      | Some ok => c_ret ok
      | None =>
        shortcut <-- c_true_shortcut bool_r rec0 g t1 s1 ;;
        match shortcut with
        | Some ok => c_ret ok
        | None =>
          irrelevant <-- c_proof_irrel lookup env nat_r str_r rec0 fuel g t1 s1 ;;
          match irrelevant with
          | Some ok => c_ret ok
          | None =>
            tn <-- cm_whnf_core rec0 true g t1 ;;
            sn <-- cm_whnf_core rec0 true g s1 ;;
            progress <-- c_lazy_delta lookup env nat_r str_r bool_r (fc_lazy_delta cfg) rec0 fuel ps g tn sn ;;
            match progress with
            | CConversionDone ok => c_ret ok
            | CConversionStuck tn sn => c_finish_conversion lookup cfg env nat_r str_r rec0 fuel ps g tn sn
            end
          end
        end
      end) in *.
    assert (Hwork : forall v stw, work st1 = (Accept v, stw) ->
      exists aw cw,
        amap_extends a2 aw /\ cmap_extends cmap cw /\
        CStateSound env venv ps lookup nat_r str_r bool_r aw cw stw /\
        (v = true -> DefEqSound env venv ps (c_ctx_erase g) (c_erase t1) (c_erase s1))).
    { intros v stw Hw. unfold work, c_bind, c_ret in Hw.
      destruct (c_quick rec0 fuel g t1 s1 st1) as [[[ok|]| |] s2] eqn:Hq; try discriminate;
        destruct (c_quick_sound Hrec0 Hst1 Hcg1 (c_wf_mono Ha2 Hwt1) Hws1 Htt1 Hts1 Hq) as [aq [cq [Haq [Hcq [Hstq Hdq]]]]].
      { inversion Hw; subst v s2; exists aq, cq; split_conj; [exact Haq | exact Hcq | exact Hstq | intro Hv; subst ok; exact (Hdq eq_refl)]. }
      destruct (c_true_shortcut bool_r rec0 g t1 s1 s2) as [[[ok|]| |] s3] eqn:Hts_c; try discriminate;
        destruct (c_true_shortcut_sound Hrec0 Hstq (c_ctx_wf_mono Haq Hcq Hcg1) (c_wf_mono (amap_extends_trans Ha2 Haq) Hwt1) (c_wf_mono Haq Hws1) Hts_c)
          as [at1 [ct1 [Hat1 [Hct1 [Hstt Hdt]]]]];
        assert (Ha_t : amap_extends a2 at1) by (eapply amap_extends_trans; eassumption);
        assert (Hc_t : cmap_extends cmap ct1) by (eapply cmap_extends_trans; eassumption).
      { inversion Hw; subst v s3; exists at1, ct1; split_conj; [exact Ha_t | exact Hc_t | exact Hstt | intro Hv; subst ok; exact (Hdt eq_refl)]. }
      destruct (c_proof_irrel lookup env nat_r str_r rec0 fuel g t1 s1 s3) as [[[ok|]| |] s4] eqn:Hpi; try discriminate;
        destruct (c_proof_irrel_sound Hrec0 Hstt (c_ctx_wf_mono Ha_t Hc_t Hcg1) (c_wf_mono (amap_extends_trans Ha2 Ha_t) Hwt1) (c_wf_mono Ha_t Hws1) Htt1 Hts1 Hpi)
          as [ap [cp [Hap [Hcp [Hstp Hdp]]]]];
        assert (Ha_p : amap_extends a2 ap) by (eapply amap_extends_trans; eassumption);
        assert (Hc_p : cmap_extends cmap cp) by (eapply cmap_extends_trans; eassumption).
      { inversion Hw; subst v s4; exists ap, cp; split_conj; [exact Ha_p | exact Hc_p | exact Hstp | intro Hv; subst ok; exact (Hdp eq_refl)]. }
      destruct (cm_whnf_core rec0 true g t1 s4) as [[tn| |] s5] eqn:Hwtc; try discriminate.
      destruct (cms_whnf_core Hrec0 Hstp (c_ctx_wf_mono Ha_p Hc_p Hcg1) (c_wf_mono (amap_extends_trans Ha2 Ha_p) Hwt1) Hwtc)
        as [a5 [c5 [Ha5 [Hc5 [Hst5 [Hwtn Hws_tn]]]]]].
      assert (Ha_5 : amap_extends a2 a5) by (eapply amap_extends_trans; eassumption).
      assert (Hc_5 : cmap_extends cmap c5) by (eapply cmap_extends_trans; eassumption).
      destruct (cm_whnf_core rec0 true g s1 s5) as [[sn| |] s6] eqn:Hwsc; try discriminate.
      destruct (cms_whnf_core Hrec0 Hst5 (c_ctx_wf_mono Ha_5 Hc_5 Hcg1) (c_wf_mono Ha_5 Hws1) Hwsc)
        as [a6 [c6 [Ha6 [Hc6 [Hst6 [Hwsn Hws_sn]]]]]].
      assert (Ha_6 : amap_extends a2 a6) by (eapply amap_extends_trans; eassumption).
      assert (Hc_6 : cmap_extends cmap c6) by (eapply cmap_extends_trans; eassumption).
      destruct (c_lazy_delta lookup env nat_r str_r bool_r (fc_lazy_delta cfg) rec0 fuel ps g tn sn s6)
        as [[prog| |] s7] eqn:Hld; try discriminate.
      destruct (c_lazy_delta_sound Hrec0 Hst6 (c_ctx_wf_mono Ha_6 Hc_6 Hcg1) (c_wf_mono Ha6 Hwtn) Hwsn
                  (ExprWT_whnf Hfg Hws_tn Htt1) (ExprWT_whnf Hfg Hws_sn Hts1) Hld)
        as [a7 [c7 [Ha7 [Hc7 [Hst7 Hprog]]]]].
      assert (Ha_7 : amap_extends a2 a7) by (eapply amap_extends_trans; eassumption).
      assert (Hc_7 : cmap_extends cmap c7) by (eapply cmap_extends_trans; eassumption).
      destruct prog as [ok | tn1 sn1].
      - inversion Hw; subst v s7; exists a7, c7; split_conj; [exact Ha_7 | exact Hc_7 | exact Hst7 |].
        intro Hv; eapply DefEqSound_of_whnf; [exact Hws_tn | exact Hws_sn | exact (Hprog Hv)].
      - destruct Hprog as [Hwtn1 [Hwsn1 [Hws_tn1 Hws_sn1]]].
        assert (Hwt_tot : WhnfSound env venv ps (c_ctx_erase g) (c_erase t1) (c_erase tn1))
          by (eapply WhnfSound_trans; [exact Hws_tn | exact Hws_tn1]).
        assert (Hws_tot : WhnfSound env venv ps (c_ctx_erase g) (c_erase s1) (c_erase sn1))
          by (eapply WhnfSound_trans; [exact Hws_sn | exact Hws_sn1]).
        destruct (c_finish_conversion_sound Hrec0 Hst7 (c_ctx_wf_mono Ha_7 Hc_7 Hcg1) Hwtn1 Hwsn1
                    (ExprWT_whnf Hfg Hwt_tot Htt1) (ExprWT_whnf Hfg Hws_tot Hts1) Hw)
          as [a8 [c8 [Ha8 [Hc8 [Hst8 Hfc]]]]].
        exists a8, c8; split_conj;
          [eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption | exact Hst8 |].
        intro Hv; eapply DefEqSound_of_whnf; [exact Hwt_tot | exact Hws_tot | exact (Hfc Hv)]. }
    assert (Hlift_deq : DefEqSound env venv ps (c_ctx_erase g) (c_erase t1) (c_erase s1) ->
                        DefEqSound env venv ps (c_ctx_erase g) (c_erase t) (c_erase s))
      by (intro H; exact (DefEqSound_alpha (ctx_alpha_eq_refl Hfg) Ht1_eq Hs1_eq H)).
    destruct (c_is_trivial_defeq_expr t1 && c_is_trivial_defeq_expr s1).
    + destruct (Hwork b st' Hd) as [aw [cw [Haw [Hcw [Hstw Hdw]]]]].
      exists aw, cw; split_conj; [eapply amap_extends_trans; eassumption | exact Hcw | exact Hstw | intro Hb; exact (Hlift_deq (Hdw Hb))].
    + set (cid := if c_is_closed_no_fvar t1 && c_is_closed_no_fvar s1 then 1%positive else cc_id g) in *.
      destruct (c_defeq_order id1 id2) as [lo hi] eqn:Hord.
      destruct (c_defeq_find cid lo hi st1) as [v|] eqn:Hhit.
      * inversion Hd; subst b st'; clear Hd.
        exists a2, cmap; split_conj; [exact Ha02 | apply cmap_extends_refl | exact Hst1 |].
        intro Hv; subst v.
        apply Hlift_deq; eapply c_defeq_find_resolve;
          [ exact Hst1 | exact Hcg1 | exact (c_wf_mono Ha2 Hwt1) | exact Hws1
          | apply Ha2; exact Hat0 | exact Has0 | exact Ht1_t0 | exact Hs1_s0 | exact Hord | exact Hhit ].
      * destruct (work st1) as [[v| |] st2] eqn:Hw; try discriminate.
        inversion Hd; subst v st'; clear Hd.
        destruct (Hwork b st2 eq_refl) as [aw [cw [Haw [Hcw [Hstw Hdw]]]]].
        exists aw, cw; split_conj;
          [eapply amap_extends_trans; eassumption | exact Hcw | | intro Hb; exact (Hlift_deq (Hdw Hb))].
        eapply c_defeq_put_resolve;
          [ exact Hstw | exact Haw | exact Hcw | exact Hcg1 | exact (c_wf_mono Ha2 Hwt1) | exact Hws1
          | exact Htt1 | exact Hts1 | apply Ha2; exact Hat0 | exact Has0
          | exact Ht1_t0 | exact Hs1_s0 | exact Hord | exact Hdw ].
Qed.

Theorem c_checker_mode_sound fuel env venv ps lookup cfg nat_r str_r bool_r :
  forall mode,
    CMethodsSound env venv ps lookup nat_r str_r bool_r true
      (c_checker_mode lookup cfg env nat_r str_r bool_r mode fuel ps).
Proof.
  induction fuel as [|n IH]; intro mode.
  - constructor; simpl; intros; unfold c_pure in *; discriminate.
  - pose proof (IH mode) as Hrec.
    pose proof (IH EagerReduction) as Heager.
    constructor; simpl.
    + intros amap cmap st g e ty st' Hst Hcg Hwe Hmode Hinf.
      exact (c_infer_step_sound Hrec Hst Hcg Hwe Hmode Hinf).
    + intros amap cmap st g e ty st' Hst Hcg Hwe Hwt Hinf.
      destruct (c_infer_step_sound Hrec Hst Hcg Hwe (or_intror Hwt) Hinf)
        as [a' [c' [Ha [Hc [Hst' [Hwty [_ Hin]]]]]]].
      exists a', c'; split_conj; assumption.
    + intros amap cmap st g e r st' Hst Hcg Hwe Hw.
      exact (c_whnf_loop_sound Hrec Hst Hcg Hwe Hw).
    + intros amap cmap st cheap g e r st' Hst Hcg Hwe Hw.
      exact (c_whnf_core_step_sound Hrec Hst Hcg Hwe Hw).
    + intros amap cmap st g t s b st' Hst Hcg Hwt Hws Htt Hts Hd.
      exact (c_defeq_step_sound Hrec Hst Hcg Hwt Hws Htt Hts Hd).
    + intros amap cmap st g t s b st' Hst Hcg Hwt Hws Htt Hts Hd.
      exact (c_defeq_step_sound Heager Hst Hcg Hwt Hws Htt Hts Hd).
Qed.

(* ========================================================================= *)
(* 7. Canonical Path-Trie DAG Inference & Whole-Runtime Admission Soundness  *)
(* ========================================================================= *)

(* --- 7.1 Arena, Scope, and Compositional Checking Helpers --- *)

Lemma carena_matches_empty :
  carena_matches (fun _ => None) empty_arena (PositiveMap.empty cexpr).
Proof.
  intros id ce Hf. rewrite PositiveMap.gempty in Hf. discriminate.
Qed.

Lemma carena_ref_matches amap arena carena id ce :
  carena_matches amap arena carena ->
  c_arena_ref carena id = Accept ce ->
  c_wf amap ce /\
  exists se,
    scope_ref (arena_scope arena) id = Accept se /\
    expr_eqb (c_erase ce) (scope_expr se) = true.
Proof.
  intros Hm Href. unfold c_arena_ref in Href.
  destruct (PositiveMap.find id carena) as [ce0|] eqn:Hf; [|discriminate].
  inversion Href; subst ce0. exact (Hm id ce Hf).
Qed.

Lemma scope_ref_det tbl id e1 e2 :
  scope_ref tbl id = Accept e1 ->
  scope_ref tbl id = Accept e2 ->
  e1 = e2.
Proof. congruence. Qed.

Lemma c_arena_ref_det tbl id e1 e2 :
  c_arena_ref tbl id = Accept e1 ->
  c_arena_ref tbl id = Accept e2 ->
  e1 = e2.
Proof. congruence. Qed.

Lemma scope_need_zero_scoped arena id se :
  arena_ok arena ->
  scope_ref (arena_scope arena) id = Accept se ->
  N.leb (scope_need se) 0%N = true ->
  required_depth (scope_expr se) = 0 /\ scoped 0 (scope_expr se) = true.
Proof.
  intros [Htok _] Href Hleb.
  pose proof (@scope_ref_ok _ id _ Htok Href) as Hok.
  unfold scope_entry_ok in Hok.
  apply N.leb_le in Hleb.
  assert (Hrd : required_depth (scope_expr se) = 0) by lia.
  split; [exact Hrd |].
  rewrite scoped_required_depth, Hrd. reflexivity.
Qed.

Lemma InferChkSound_mdata env venv ps g a ty :
  InferChkSound env venv ps g a ty ->
  InferChkSound env venv ps g (EMData a) ty.
Proof.
  intros [Hsc0 Hi].
  split; [exact Hsc0 |].
  intros k g2 L2 Htc Hsc Htop.
  destruct (Hi k g2 L2 Htc Hsc Htop) as [Hst [a' [ty' [[a0 [Ha0 Ha_eq]] [Hty_tr Ha_ty]]]]].
  split; [exact Hst |].
  exists a', ty'; unfold VTrTyping; split_and; [| exact Hty_tr | exact Ha_ty].
  exists a0; split; [apply VTrExprS_mdata; exact Ha0 | exact Ha_eq].
Qed.

(* Compositional typing rules for `c_dag_infer` (checking = true) *)

Lemma InferChkSound_app_compose env venv ps g fe ae ft dom body aty res :
  VEnvSound env venv ->
  InferChkSound env venv ps g fe ft ->
  WhnfSound env venv ps g ft (EPi NameAnon BDefault dom body) \/
    (exists nm bi, WhnfSound env venv ps g ft (EPi nm bi dom body)) ->
  InferChkSound env venv ps g ae aty ->
  DefEqSound env venv ps g dom aty ->
  expr_eqb res (instantiate body ae) = true ->
  InferChkSound env venv ps g (EApp fe ae) res.
Proof.
  intros Hves [Hsc0_f Hchk_f] Hws_or [Hsc0_a Hchk_a] Hdeq Heqres.
  pose proof (ves_wf Hves) as Hwf.
  pose proof (ves_inj Hves) as Hinj.
  assert (Hws_pi : exists nm bi, WhnfSound env venv ps g ft (EPi nm bi dom body)).
  { destruct Hws_or as [H|H]; [exists NameAnon, BDefault; exact H | exact H]. }
  destruct Hws_pi as [nm [bi Hws_ft]].
  split.
  - destruct Hsc0_f as [Hrf Hff]; destruct Hsc0_a as [Hra Hfa]; split; simpl; [lia | rewrite Hff, Hfa; reflexivity].
  - intros k g2 L2 Htc Hsc Htop.
    destruct (expr_scoped_app_inv Hsc) as [Hsc_f Hsc_a].
    destruct (Hchk_f k g2 L2 Htc Hsc_f Htop) as [Hsc_ft0 [f' [ft0' [Hf_tr [Hft0_tr Hf_ty]]]]].
    destruct (Hws_ft k g2 L2 ft0' Htc Hsc_ft0 Htop Hft0_tr) as [Hsc_pi Hft_tr].
    destruct Hsc_pi as [Hr_pi Hf_pi]; simpl in Hr_pi, Hf_pi; apply orb_false_iff in Hf_pi as [Hf_d Hf_b].
    assert (Hsc_d : expr_scoped k dom) by (split; [lia | exact Hf_d]).
    assert (Hsc_b : expr_scoped (S k) body) by (split; [lia | exact Hf_b]).
    split; [eapply expr_scoped_expr_eqb; [apply expr_eqb_sym; exact Heqres | apply expr_scoped_instantiate; assumption] |].
    destruct (Hchk_a k g2 L2 Htc Hsc_a Htop) as [Hsc_aty [a' [aty' [Ha_tr [Haty_tr Ha_ty]]]]].
    destruct (VTrExpr_inv_pi Hft_tr) as [dom' [body' [_ [_ [Hdom_tr [Hbody_tr Hpi_eq]]]]]].
    pose proof (Hdeq k g2 L2 dom' aty' Htc Hsc_d Hsc_aty Htop Hdom_tr Haty_tr) as Hdom_aty.
    destruct Htop as [_ [_ [_ [_ Hctx2]]]].
    pose proof (VTrCtx_to_VLCtxWF Hctx2) as HwfL2.
    pose proof (VLCtxWF_to_VCtxWF HwfL2) as HG2.
    assert (Hf_pi : VHasType venv (List.length ps) (vl_ctx L2) f' (VForallE dom' body'))
      by (eapply VHasType_conv_U; [exact Hwf | exact Hinj | exact HG2 | exact Hf_ty | apply VIsDefEqU_symm; exact Hpi_eq]).
    assert (Ha_dom : VHasType venv (List.length ps) (vl_ctx L2) a' dom')
      by (eapply VHasType_conv_U; [exact Hwf | exact Hinj | exact HG2 | exact Ha_ty | apply VIsDefEqU_symm; exact Hdom_aty]).
    assert (Hfa_ty : VHasType venv (List.length ps) (vl_ctx L2) (VApp f' a') (vinst0 body' a'))
      by (eapply VHasType_app; [exact Hf_pi | exact Ha_dom]).
    exists (VApp f' a'), (vinst0 body' a'); unfold VTrTyping; split_and; [| | exact Hfa_ty].
    + change (EApp fe ae) with (core_apps fe [ae]).
      change (VApp f' a') with (vapps f' [a']).
      eapply VTrExpr_core_apps; [exact Hves | exact HwfL2 | exact Hf_tr | constructor; [exact Ha_tr | constructor] | exists (vinst0 body' a'); exact Hfa_ty].
    + eapply VTrExpr_expr_eqb_transfer; [apply expr_eqb_sym; exact Heqres |].
      eapply VTrExpr_instantiate_lam; [exact Hves | exact HwfL2 | exact Ha_dom | exact Ha_tr | exact Hbody_tr].
Qed.

Lemma InferChkSound_lam_compose env venv ps g gb nm bi dom body dt bt u0 :
  VEnvSound env venv ->
  ctx_alpha_eq gb (push_binding g dom None) ->
  InferChkSound env venv ps g dom dt ->
  WhnfSound env venv ps g dt (ESort u0) ->
  InferChkSound env venv ps gb body bt ->
  InferChkSound env venv ps g (ELam nm bi dom body) (EPi nm bi dom bt).
Proof.
  intros Hves Hgb_eq [Hsc0_d Hchk_d] Hws_dt [Hsc0_b Hchk_b].
  pose proof (ves_wf Hves) as Hwf.
  pose proof (VEnvWF_closed Hwf) as Hcl.
  pose proof (ves_inj Hves) as Hinj.
  assert (Hlen_gb : List.length (bound_context gb) = S (List.length (bound_context g)))
    by (rewrite (Forall2_length (proj1 Hgb_eq)); reflexivity).
  split.
  - destruct Hsc0_d as [Hrd Hfd]; destruct Hsc0_b as [Hrb Hfb]; rewrite Hlen_gb in Hrb.
    split; simpl; [lia | rewrite Hfd, Hfb; reflexivity].
  - intros k g2 L2 Htc Hsc Htop.
    destruct Hsc as [Hr_l Hf_l]; simpl in Hr_l, Hf_l; apply orb_false_iff in Hf_l as [Hf_d Hf_b].
    assert (Hsc_d : expr_scoped k dom) by (split; [lia | exact Hf_d]).
    assert (Hsc_b : expr_scoped (S k) body) by (split; [lia | exact Hf_b]).
    destruct (Hchk_d k g2 L2 Htc Hsc_d Htop) as [Hsc_dt0 [dom' [dt' [Hdom_tr [Hdt0_tr Hdom_dt]]]]].
    destruct (Hws_dt k g2 L2 dt' Htc Hsc_dt0 Htop Hdt0_tr) as [_ Hdt_tr].
    destruct (VTrExpr_inv_sort Hdt_tr) as [u' [_ [_ Hu_eq]]].
    destruct Htop as [Hfg' [Hkle' [Hfg2' [Hbase' Hctx2]]]].
    assert (Htop' : VTrTopCtx env venv ps k g g2 L2) by (unfold VTrTopCtx; split_and; assumption).
    pose proof (VTrCtx_to_VLCtxWF Hctx2) as HwfL2.
    pose proof (VLCtxWF_to_VCtxWF HwfL2) as HG2.
    assert (Hdom_u : VHasType venv (List.length ps) (vl_ctx L2) dom' (VSort u'))
      by (eapply VHasType_conv_U; [exact Hwf | exact Hinj | exact HG2 | exact Hdom_dt | apply VIsDefEqU_symm; exact Hu_eq]).
    assert (Htc_p : ctx_top_closed (S k) gb)
      by (eapply ctx_top_closed_alpha; [apply ctx_alpha_eq_sym; exact Hgb_eq | apply ctx_top_closed_push; [exact Htc | exact Hsc_d | intros ? H; discriminate]]).
    assert (Htop_p : VTrTopCtx env venv ps (S k) (push_binding g dom None)
                       (push_binding g2 dom None) (vl_push_lam L2 dom'))
      by (eapply VTrTopCtx_push_lam; [exact Htop' | exact Hdom_tr | exists u'; exact Hdom_u]).
    destruct (VTrTopCtx_alpha Hgb_eq Htop_p) as [ga' [_ Htop_gb]].
    destruct (Hchk_b (S k) ga' (vl_push_lam L2 dom') Htc_p Hsc_b Htop_gb) as [Hsc_bt [body' [bt' [Hbody_tr [Hbt_tr Hbody_bt]]]]].
    split.
    { destruct Hsc_d as [Hrd' Hfd']; destruct Hsc_bt as [Hrbt Hfbt]; split; simpl; [lia | rewrite Hfd', Hfbt; reflexivity]. }
    assert (HG' : VCtxWF venv (List.length ps) (dom' :: vl_ctx L2)) by (split; [exact HG2 | exists u'; exact Hdom_u]).
    destruct (VIsDefEq_isType Hwf HG' Hbody_bt) as [v Hv].
    destruct Hdom_tr as [dom0 [Hdom0 [Td Hdom_eq]]].
    destruct (VIsDefEq_uniq_same Hwf Hinj HG2 Hdom_u (VIsDefEq_refl_r Hdom_eq)) as [ud Hcd].
    assert (Hdom_eq' : VIsDefEq venv (List.length ps) (vl_ctx L2) dom0 dom' (VSort u'))
      by (eapply VDF_defeqDF; [exact (VDF_symm Hcd) | exact Hdom_eq]).
    assert (HwfL0 : VLCtxWF venv (List.length ps) (vl_push_lam L2 dom0))
      by (apply VLCtxWF_push_lam; [exact HwfL2 | exists u'; exact (VIsDefEq_refl_l Hdom_eq')]).
    assert (HwfL' : VLCtxWF venv (List.length ps) (vl_push_lam L2 dom'))
      by (apply VLCtxWF_push_lam; [exact HwfL2 | exists u'; exact Hdom_u]).
    pose proof (VLCtxDefEq_push_lam Hwf HwfL2 (VDF_symm Hdom_eq')) as Hceq.
    pose proof (VTrExpr_defeq_ctx Hves HwfL' HwfL0 Hceq Hbody_tr) as [b0 [Hb0 [Tb0 Hb0_eq]]].
    pose proof (VTrExpr_defeq_ctx Hves HwfL' HwfL0 Hceq Hbt_tr) as [bt0 [Hbt0 [Tbt0 Hbt0_eq]]].
    assert (Hv0 : VHasType venv (List.length ps) (dom0 :: vl_ctx L2) bt' (VSort v))
      by (eapply VIsDefEq_defeqDFC; [exact Hcl | exact (VLCtxDefEq_to_VIsDefEqCtx Hceq) | exact Hv]).
    assert (HG0' : VCtxWF venv (List.length ps) (dom0 :: vl_ctx L2))
      by (split; [exact HG2 | exists u'; exact (VIsDefEq_refl_l Hdom_eq')]).
    destruct (VIsDefEq_uniq_same Hwf Hinj HG0' Hv0 (VIsDefEq_refl_r Hbt0_eq)) as [v0 Hcv0].
    assert (Hbt0_eq' : VIsDefEq venv (List.length ps) (dom0 :: vl_ctx L2) bt0 bt' (VSort v))
      by (eapply VDF_defeqDF; [exact (VDF_symm Hcv0) | exact Hbt0_eq]).
    exists (VLam dom' body'), (VForallE dom' bt'); unfold VTrTyping; split_and.
    + exists (VLam dom0 b0); split;
        [ eapply VTrExprS_lam; [exists u'; exact (VIsDefEq_refl_l Hdom_eq') | exact Hdom0 | exact Hb0]
        | exists (VForallE dom0 Tb0); eapply VDF_lamDF; [exact Hdom_eq' | exact Hb0_eq] ].
    + exists (VForallE dom0 bt0); split;
        [ eapply VTrExprS_pi; [exists u'; exact (VIsDefEq_refl_l Hdom_eq') | exists v; exact (VIsDefEq_refl_l Hbt0_eq') | exact Hdom0 | exact Hbt0]
        | exists (VSort (VLIMax u' v)); eapply VDF_forallEDF; [exact Hdom_eq' | exact Hbt0_eq'] ].
    + eapply VHasType_lam; [exact Hdom_u | exact Hbody_bt].
Qed.

Lemma InferChkSound_pi_compose env venv ps g gb nm bi dom body dt bt u0 v0 :
  VEnvSound env venv ->
  ctx_alpha_eq gb (push_binding g dom None) ->
  InferChkSound env venv ps g dom dt ->
  WhnfSound env venv ps g dt (ESort u0) ->
  InferChkSound env venv ps gb body bt ->
  WhnfSound env venv ps gb bt (ESort v0) ->
  InferChkSound env venv ps g (EPi nm bi dom body) (ESort (LIMax u0 v0)).
Proof.
  intros Hves Hgb_eq [Hsc0_d Hchk_d] Hws_dt [Hsc0_b Hchk_b] Hws_bt.
  pose proof (ves_wf Hves) as Hwf.
  pose proof (VEnvWF_closed Hwf) as Hcl.
  pose proof (ves_inj Hves) as Hinj.
  assert (Hlen_gb : List.length (bound_context gb) = S (List.length (bound_context g)))
    by (rewrite (Forall2_length (proj1 Hgb_eq)); reflexivity).
  split.
  - destruct Hsc0_d as [Hrd Hfd]; destruct Hsc0_b as [Hrb Hfb]; rewrite Hlen_gb in Hrb.
    split; simpl; [lia | rewrite Hfd, Hfb; reflexivity].
  - intros k g2 L2 Htc Hsc Htop.
    destruct Hsc as [Hr_p Hf_p]; simpl in Hr_p, Hf_p; apply orb_false_iff in Hf_p as [Hf_d Hf_b].
    assert (Hsc_d : expr_scoped k dom) by (split; [lia | exact Hf_d]).
    assert (Hsc_b : expr_scoped (S k) body) by (split; [lia | exact Hf_b]).
    split; [split; [simpl; lia | reflexivity] |].
    destruct (Hchk_d k g2 L2 Htc Hsc_d Htop) as [Hsc_dt0 [dom' [dt' [Hdom_tr [Hdt0_tr Hdom_dt]]]]].
    destruct (Hws_dt k g2 L2 dt' Htc Hsc_dt0 Htop Hdt0_tr) as [_ Hdt_tr].
    destruct (VTrExpr_inv_sort Hdt_tr) as [u' [Hu0' [Hu0_wf Hu_eq]]].
    destruct Htop as [Hfg' [Hkle' [Hfg2' [Hbase' Hctx2]]]].
    assert (Htop' : VTrTopCtx env venv ps k g g2 L2) by (unfold VTrTopCtx; split_and; assumption).
    pose proof (VTrCtx_to_VLCtxWF Hctx2) as HwfL2.
    pose proof (VLCtxWF_to_VCtxWF HwfL2) as HG2.
    assert (Hdom_u : VHasType venv (List.length ps) (vl_ctx L2) dom' (VSort u'))
      by (eapply VHasType_conv_U; [exact Hwf | exact Hinj | exact HG2 | exact Hdom_dt | apply VIsDefEqU_symm; exact Hu_eq]).
    assert (Htc_p : ctx_top_closed (S k) gb)
      by (eapply ctx_top_closed_alpha; [apply ctx_alpha_eq_sym; exact Hgb_eq | apply ctx_top_closed_push; [exact Htc | exact Hsc_d | intros ? H; discriminate]]).
    assert (Htop_p : VTrTopCtx env venv ps (S k) (push_binding g dom None)
                       (push_binding g2 dom None) (vl_push_lam L2 dom'))
      by (eapply VTrTopCtx_push_lam; [exact Htop' | exact Hdom_tr | exists u'; exact Hdom_u]).
    destruct (VTrTopCtx_alpha Hgb_eq Htop_p) as [ga' [_ Htop_gb]].
    destruct (Hchk_b (S k) ga' (vl_push_lam L2 dom') Htc_p Hsc_b Htop_gb) as [Hsc_bt0 [body' [bt' [Hbody_tr [Hbt0_tr Hbody_bt]]]]].
    destruct (Hws_bt (S k) ga' (vl_push_lam L2 dom') bt' Htc_p Hsc_bt0 Htop_gb Hbt0_tr) as [_ Hbt_tr].
    destruct (VTrExpr_inv_sort Hbt_tr) as [v' [Hv0' [Hv0_wf Hv_eq]]].
    assert (HG' : VCtxWF venv (List.length ps) (dom' :: vl_ctx L2)) by (split; [exact HG2 | exists u'; exact Hdom_u]).
    assert (Hbody_v : VHasType venv (List.length ps) (dom' :: vl_ctx L2) body' (VSort v'))
      by (eapply VHasType_conv_U; [exact Hwf | exact Hinj | exact HG' | exact Hbody_bt | apply VIsDefEqU_symm; exact Hv_eq]).
    destruct Hdom_tr as [dom0 [Hdom0 [Td Hdom_eq]]].
    destruct (VIsDefEq_uniq_same Hwf Hinj HG2 Hdom_u (VIsDefEq_refl_r Hdom_eq)) as [ud Hcd].
    assert (Hdom_eq' : VIsDefEq venv (List.length ps) (vl_ctx L2) dom0 dom' (VSort u'))
      by (eapply VDF_defeqDF; [exact (VDF_symm Hcd) | exact Hdom_eq]).
    assert (HwfL0 : VLCtxWF venv (List.length ps) (vl_push_lam L2 dom0))
      by (apply VLCtxWF_push_lam; [exact HwfL2 | exists u'; exact (VIsDefEq_refl_l Hdom_eq')]).
    assert (HwfL' : VLCtxWF venv (List.length ps) (vl_push_lam L2 dom'))
      by (apply VLCtxWF_push_lam; [exact HwfL2 | exists u'; exact Hdom_u]).
    pose proof (VLCtxDefEq_push_lam Hwf HwfL2 (VDF_symm Hdom_eq')) as Hceq.
    pose proof (VTrExpr_defeq_ctx Hves HwfL' HwfL0 Hceq Hbody_tr) as [b0 [Hb0 [Tb0 Hb0_eq]]].
    assert (Hbody_v0 : VHasType venv (List.length ps) (dom0 :: vl_ctx L2) body' (VSort v'))
      by (eapply VIsDefEq_defeqDFC; [exact Hcl | exact (VLCtxDefEq_to_VIsDefEqCtx Hceq) | exact Hbody_v]).
    assert (HG0' : VCtxWF venv (List.length ps) (dom0 :: vl_ctx L2))
      by (split; [exact HG2 | exists u'; exact (VIsDefEq_refl_l Hdom_eq')]).
    destruct (VIsDefEq_uniq_same Hwf Hinj HG0' Hbody_v0 (VIsDefEq_refl_r Hb0_eq)) as [vb0 Hcb0].
    assert (Hb0_eq' : VIsDefEq venv (List.length ps) (dom0 :: vl_ctx L2) b0 body' (VSort v'))
      by (eapply VDF_defeqDF; [exact (VDF_symm Hcb0) | exact Hb0_eq]).
    exists (VForallE dom' body'), (VSort (VLIMax u' v')); unfold VTrTyping; split_and.
    + exists (VForallE dom0 b0); split;
        [ eapply VTrExprS_pi; [exists u'; exact (VIsDefEq_refl_l Hdom_eq') | exists v'; exact (VIsDefEq_refl_l Hb0_eq') | exact Hdom0 | exact Hb0]
        | exists (VSort (VLIMax u' v')); eapply VDF_forallEDF; [exact Hdom_eq' | exact Hb0_eq'] ].
    + apply VTrExprS_to_VTrExpr; constructor; unfold TrLevel; simpl; rewrite Hu0', Hv0'; reflexivity.
    + eapply VHasType_forallE; [exact Hdom_u | exact Hbody_v].
Qed.

Lemma InferChkSound_let_compose env venv ps g gb nm tyA val body nd st_t vt bt res u0 :
  VEnvSound env venv ->
  ctx_alpha_eq gb (push_binding g tyA (Some val)) ->
  InferChkSound env venv ps g tyA st_t ->
  WhnfSound env venv ps g st_t (ESort u0) ->
  InferChkSound env venv ps g val vt ->
  DefEqSound env venv ps g vt tyA ->
  InferChkSound env venv ps gb body bt ->
  expr_eqb res (instantiate bt val) = true ->
  InferChkSound env venv ps g (ELet nm tyA val body nd) res.
Proof.
  intros Hves Hgb_eq [Hsc0_t Hchk_t] Hws_t [Hsc0_v Hchk_v] Hdeq [Hsc0_b Hchk_b] Heqres.
  pose proof (ves_wf Hves) as Hwf.
  pose proof (ves_inj Hves) as Hinj.
  assert (Hlen_gb : List.length (bound_context gb) = S (List.length (bound_context g)))
    by (rewrite (Forall2_length (proj1 Hgb_eq)); reflexivity).
  split.
  - destruct Hsc0_t as [Hrt Hft]; destruct Hsc0_v as [Hrv Hfv]; destruct Hsc0_b as [Hrb Hfb];
    rewrite Hlen_gb in Hrb; split; simpl; [lia | rewrite Hft, Hfv, Hfb; reflexivity].
  - intros k g2 L2 Htc Hsc Htop.
    destruct Hsc as [Hr_l Hf_l]; simpl in Hr_l, Hf_l;
      apply orb_false_iff in Hf_l as [Hf1 Hf_b]; apply orb_false_iff in Hf1 as [Hf_t Hf_v].
    assert (Hsc_t : expr_scoped k tyA) by (split; [lia | exact Hf_t]).
    assert (Hsc_v : expr_scoped k val) by (split; [lia | exact Hf_v]).
    assert (Hsc_b : expr_scoped (S k) body) by (split; [lia | exact Hf_b]).
    destruct (Hchk_t k g2 L2 Htc Hsc_t Htop) as [Hsc_st [tyA' [stt' [HtyA_tr [Hstt_tr HtyA_st]]]]].
    destruct (Hws_t k g2 L2 stt' Htc Hsc_st Htop Hstt_tr) as [_ Hsw_tr].
    destruct (VTrExpr_inv_sort Hsw_tr) as [u' [_ [_ Hu_eq]]].
    destruct (Hchk_v k g2 L2 Htc Hsc_v Htop) as [Hsc_vt [val' [vt' [Hval_tr [Hvt_tr Hval_vt]]]]].
    pose proof (Hdeq k g2 L2 vt' tyA' Htc Hsc_vt Hsc_t Htop Hvt_tr HtyA_tr) as Hvt_tyA.
    destruct Htop as [Hfg' [Hkle' [Hfg2' [Hbase' Hctx2]]]].
    assert (Htop' : VTrTopCtx env venv ps k g g2 L2) by (unfold VTrTopCtx; split_and; assumption).
    pose proof (VTrCtx_to_VLCtxWF Hctx2) as HwfL2.
    pose proof (VLCtxWF_to_VCtxWF HwfL2) as HG2.
    assert (HtyA_u : VHasType venv (List.length ps) (vl_ctx L2) tyA' (VSort u'))
      by (eapply VHasType_conv_U; [exact Hwf | exact Hinj | exact HG2 | exact HtyA_st | apply VIsDefEqU_symm; exact Hu_eq]).
    assert (Hval_tyA : VHasType venv (List.length ps) (vl_ctx L2) val' tyA')
      by (eapply VHasType_conv_U; [exact Hwf | exact Hinj | exact HG2 | exact Hval_vt | exact Hvt_tyA]).
    assert (Htc_p : ctx_top_closed (S k) gb)
      by (eapply ctx_top_closed_alpha; [apply ctx_alpha_eq_sym; exact Hgb_eq | apply ctx_top_closed_push; [exact Htc | exact Hsc_t | intros ? Hv_e; inversion Hv_e; subst; exact Hsc_v]]).
    assert (Htop_p : VTrTopCtx env venv ps (S k) (push_binding g tyA (Some val))
                       (push_binding g2 tyA (Some val)) (vl_push_let L2 tyA' val'))
      by (eapply VTrTopCtx_push_let; [exact Htop' | exact HtyA_tr | exact Hval_tr | exact Hval_tyA]).
    destruct (VTrTopCtx_alpha Hgb_eq Htop_p) as [ga' [_ Htop_gb]].
    destruct (Hchk_b (S k) ga' (vl_push_let L2 tyA' val') Htc_p Hsc_b Htop_gb) as [Hsc_bt [body' [bt' [Hbody_tr [Hbt_tr Hbody_bt]]]]].
    split; [eapply expr_scoped_expr_eqb; [apply expr_eqb_sym; exact Heqres | apply expr_scoped_instantiate; assumption] |].
    destruct HtyA_tr as [tyA0 [HtyA0 [TA0 HtyA_eq]]].
    destruct Hval_tr as [val0 [Hval0 [Tv0 Hval_eq]]].
    destruct (VIsDefEq_uniq_same Hwf Hinj HG2 HtyA_u (VIsDefEq_refl_r HtyA_eq)) as [uA0 HcA0].
    assert (HtyA_eq' : VIsDefEq venv (List.length ps) (vl_ctx L2) tyA0 tyA' (VSort u'))
      by (eapply VDF_defeqDF; [exact (VDF_symm HcA0) | exact HtyA_eq]).
    destruct (VIsDefEq_uniq_same Hwf Hinj HG2 Hval_tyA (VIsDefEq_refl_r Hval_eq)) as [uv0 Hcv0].
    assert (Hval_eq' : VIsDefEq venv (List.length ps) (vl_ctx L2) val0 val' tyA')
      by (eapply VDF_defeqDF; [exact (VDF_symm Hcv0) | exact Hval_eq]).
    assert (Hval0_tyA0 : VHasType venv (List.length ps) (vl_ctx L2) val0 tyA0)
      by (eapply VDF_defeqDF; [exact (VDF_symm HtyA_eq') | exact (VIsDefEq_refl_l Hval_eq')]).
    assert (HwfL' : VLCtxWF venv (List.length ps) (vl_push_let L2 tyA' val'))
      by (apply VLCtxWF_push_let; assumption).
    assert (HwfL0 : VLCtxWF venv (List.length ps) (vl_push_let L2 tyA0 val0))
      by (apply VLCtxWF_push_let; assumption).
    assert (Hceq : VLCtxDefEq venv (List.length ps) (vl_push_let L2 tyA' val') (vl_push_let L2 tyA0 val0)).
    { destruct (VLCtxDefEq_refl Hwf HwfL2) as [Hn [Hf Hb]].
      repeat split; simpl; auto.
      econstructor; [exact Hb | exact (VDF_symm HtyA_eq') | exact (VDF_symm Hval_eq')]. }
    pose proof (VTrExpr_defeq_ctx Hves HwfL' HwfL0 Hceq Hbody_tr) as [b0 [Hb0 Hb0_eq]].
    exists body', bt'; unfold VTrTyping; split_and.
    + exists b0; split; [eapply VTrExprS_let; eassumption | exact Hb0_eq].
    + eapply VTrExpr_expr_eqb_transfer; [apply expr_eqb_sym; exact Heqres |].
      eapply VTrExpr_instantiate_let;
        [ exact Hves | exact HwfL2 | exact Hval_tyA
        | exists val0; split; [exact Hval0 | exists tyA'; exact Hval_eq']
        | exact Hbt_tr ].
    + exact Hbody_bt.
Qed.

(* --- 7.2 Path-Trie DAG Inference (`c_dag_infer` & `c_run_dag_infer`) --- *)

Record DagInferStateSound (env : environment) (venv : VEnv) (ps : list name)
    (lookup : declaration_lookup) (nat_r str_r bool_r : bool)
    (arena : dag_arena) (carena : c_arena_table)
    (amap : positive -> option expr) (cmap : cmap_t)
    (ds : dag_infer_state) : Prop := {
  diss_cs : CStateSound env venv ps lookup nat_r str_r bool_r amap cmap (dis_cs ds);
  diss_trie : forall pid edges,
    PositiveMap.find pid (pt_edges (dis_trie ds)) = Some edges ->
    forall ty_id val_id gb,
      In (ty_id, val_id, gb) edges ->
      exists g0 ae ve_opt,
        cmap pid = Some g0 /\
        c_arena_ref carena ty_id = Accept ae /\
        (match val_id, ve_opt with
         | None, None => True
         | Some vid, Some ve => c_arena_ref carena vid = Accept ve
         | _, _ => False
         end) /\
        c_ctx_wf env venv ps amap cmap gb /\
        ctx_alpha_eq (c_ctx_erase gb) (push_binding g0 (c_erase ae) (option_map c_erase ve_opt));
  diss_checked : forall id m cid ty,
    PositiveMap.find id (dis_checked ds) = Some m ->
    PositiveMap.find cid m = Some ty ->
    exists g0 ce,
      cmap cid = Some g0 /\
      c_arena_ref carena id = Accept ce /\
      c_wf amap ty /\
      InferChkSound env venv ps g0 (c_erase ce) (c_erase ty)
}.

Lemma empty_dag_infer_state_sound env venv ps lookup nat_r str_r bool_r
    arena carena amap cmap cs :
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap cs ->
  DagInferStateSound env venv ps lookup nat_r str_r bool_r arena carena amap cmap
    (empty_dag_infer_state cs).
Proof.
  intro Hcs; constructor; simpl; [exact Hcs | |].
  - intros pid edges Hf; rewrite PositiveMap.gempty in Hf; discriminate.
  - intros id m cid ty Hf; rewrite PositiveMap.gempty in Hf; discriminate.
Qed.

Lemma d_lift_sound {A} env venv ps lookup nat_r str_r bool_r arena carena
    amap cmap ds (m : c_act A) (P : (positive -> option expr) -> cmap_t -> A -> Prop) v ds' :
  DagInferStateSound env venv ps lookup nat_r str_r bool_r arena carena amap cmap ds ->
  (forall st', m (dis_cs ds) = (Accept v, st') ->
     exists amap' cmap',
       amap_extends amap amap' /\
       cmap_extends cmap cmap' /\
       CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
       P amap' cmap' v) ->
  d_lift m ds = (Accept v, ds') ->
  exists amap' cmap',
    amap_extends amap amap' /\
    cmap_extends cmap cmap' /\
    DagInferStateSound env venv ps lookup nat_r str_r bool_r arena carena amap' cmap' ds' /\
    P amap' cmap' v.
Proof.
  intros Hds Hm Hl. unfold d_lift in Hl.
  destruct (m (dis_cs ds)) as [[v0| |] cs'] eqn:Hcs'; try discriminate.
  inversion Hl; subst v0 ds'; clear Hl.
  destruct (Hm cs' eq_refl) as [a' [c' [Ha' [Hc' [Hst' HP]]]]].
  exists a', c'; split_and; [exact Ha' | exact Hc' | | exact HP].
  constructor; simpl; [exact Hst' | |].
  - intros pid edges Hf tid vid gb Hin.
    destruct (diss_trie Hds Hf Hin) as [g0 [ae [ve_opt [Hcm [Hae [Hve [Hgb Hgb_eq]]]]]]].
    exists g0, ae, ve_opt; split_and;
      [apply Hc'; exact Hcm | exact Hae | exact Hve | eapply c_ctx_wf_mono; eassumption | exact Hgb_eq].
  - intros id mm cid ty Hf1 Hf2.
    destruct (diss_checked Hds Hf1 Hf2) as [g0 [ce [Hcm [Hce [Hwty Hic]]]]].
    exists g0, ce; split_and;
      [apply Hc'; exact Hcm | exact Hce | eapply c_wf_mono; eassumption | exact Hic].
Qed.

Lemma pt_find_edge_In ty_id val_id edges gb :
  pt_find_edge ty_id val_id edges = Some gb ->
  In (ty_id, val_id, gb) edges.
Proof.
  induction edges as [|[[t' v'] g'] rest IH]; simpl; intro H; [discriminate |].
  destruct (Pos.eqb ty_id t' && value_key_eqb val_id v') eqn:E.
  - inversion H; subst g'.
    apply andb_true_iff in E as [Ht Hv]; apply Pos.eqb_eq in Ht; subst t'.
    assert (Hv' : val_id = v').
    { destruct val_id, v'; simpl in Hv; try discriminate; try reflexivity.
      apply Pos.eqb_eq in Hv; subst; reflexivity. }
    subst v'; left; reflexivity.
  - right; exact (IH H).
Qed.

Lemma ctx_alpha_eq_push g1 g2 ty1 ty2 val1 val2 :
  ctx_alpha_eq g1 g2 ->
  expr_eqb ty1 ty2 = true ->
  opt_expr_eqb val1 val2 = true ->
  ctx_alpha_eq (push_binding g1 ty1 val1) (push_binding g2 ty2 val2).
Proof.
  intros [Hb [Hf1 Hf2]] Ht Hv; unfold ctx_alpha_eq; split_and; [constructor; [| exact Hb] | exact Hf1 | exact Hf2].
  unfold binding_alpha_eqb; simpl; rewrite Ht, Hv; reflexivity.
Qed.

Lemma d_push_binding_sound env venv ps lookup nat_r str_r bool_r arena carena
    amap cmap ds g ty_id ty val_id val gb ds' :
  DagInferStateSound env venv ps lookup nat_r str_r bool_r arena carena amap cmap ds ->
  c_ctx_wf env venv ps amap cmap g ->
  c_wf amap ty ->
  opt_c_wf amap val ->
  c_arena_ref carena ty_id = Accept ty ->
  (match val_id, val with
   | None, None => True
   | Some vid, Some ve => c_arena_ref carena vid = Accept ve
   | _, _ => False
   end) ->
  (exists L', VTrCtx env venv ps (push_binding (c_ctx_erase g) (c_erase ty) (option_map c_erase val)) L') ->
  d_push_binding g ty_id ty val_id val ds = (Accept gb, ds') ->
  exists amap' cmap',
    amap_extends amap amap' /\
    cmap_extends cmap cmap' /\
    DagInferStateSound env venv ps lookup nat_r str_r bool_r arena carena amap' cmap' ds' /\
    c_ctx_wf env venv ps amap' cmap' gb /\
    ctx_alpha_eq (c_ctx_erase gb) (push_binding (c_ctx_erase g) (c_erase ty) (option_map c_erase val)).
Proof.
  intros Hds Hcg Hwty Hwval Hty_ref Hval_ref Hlive Hdp.
  unfold d_push_binding in Hdp.
  set (pid := cc_id g) in *.
  destruct (PositiveMap.find pid (pt_edges (dis_trie ds))) as [xs|] eqn:Hfind;
    set (edges := match PositiveMap.find pid (pt_edges (dis_trie ds)) with Some xs => xs | None => [] end) in *.
  - destruct (pt_find_edge ty_id val_id xs) as [gb0|] eqn:Hhit.
    + inversion Hdp; subst gb0 ds'; clear Hdp.
      pose proof (pt_find_edge_In Hhit) as Hin.
      destruct (diss_trie Hds Hfind Hin) as [g0 [ae [ve_opt [Hcm0 [Hae [Hve [Hcg_gb Hgb_eq]]]]]]].
      pose proof (c_arena_ref_det Hty_ref Hae); subst ae.
      assert (Hve_eq : ve_opt = val).
      { destruct val_id as [vid|], val as [ve|], ve_opt as [ve0|]; try contradiction; try reflexivity.
        f_equal; symmetry; exact (c_arena_ref_det Hval_ref Hve). }
      subst ve_opt.
      destruct Hcg as [_ [_ [[g1 [Hcm1 Hg_eq]] _]]].
      unfold pid in Hcm0; rewrite Hcm0 in Hcm1; inversion Hcm1; subst g1.
      exists amap, cmap; split_and; [apply amap_extends_refl | apply cmap_extends_refl | exact Hds | exact Hcg_gb |].
      eapply ctx_alpha_eq_trans; [exact Hgb_eq |].
      apply ctx_alpha_eq_push; [apply ctx_alpha_eq_sym; exact Hg_eq | apply expr_eqb_refl | apply opt_expr_eqb_refl].
    + pose proof (c_push_binding_sound (diss_cs Hds) Hcg Hwty Hwval Hlive) as Hpb.
      destruct (c_push_binding g ty val (dis_cs ds)) as [rgb cs'].
      destruct Hpb as [gb0 [a' [c' [Hrgb [Ha' [Hc' [Hst' [Hcg' Hgb_eq]]]]]]]]; subst rgb.
      inversion Hdp; subst gb0 ds'; clear Hdp.
      exists a', c'; split_and; [exact Ha' | exact Hc' | | exact Hcg' | exact Hgb_eq].
      constructor; simpl; [exact Hst' | |].
      * intros pid0 edges0 Hf0 tid0 vid0 gb0 Hin0.
        destruct (Pos.eq_dec pid0 pid) as [->|Hne].
        -- rewrite PositiveMap.gss in Hf0; inversion Hf0; subst edges0.
           destruct Hin0 as [Heq | Hin_old].
           ++ inversion Heq; subst tid0 vid0 gb0.
              destruct Hcg as [_ [_ [[g0 [Hcm0 Hg_eq]] _]]].
              exists g0, ty, val; split_and;
                [apply Hc'; exact Hcm0 | exact Hty_ref | exact Hval_ref | exact Hcg' |].
              eapply ctx_alpha_eq_trans; [exact Hgb_eq |].
              apply ctx_alpha_eq_push; [exact Hg_eq | apply expr_eqb_refl | apply opt_expr_eqb_refl].
           ++ destruct (diss_trie Hds Hfind Hin_old) as [g0 [ae [ve_opt [Hcm0 [Hae [Hve [Hgb0 Hgb0_eq]]]]]]].
              exists g0, ae, ve_opt; split_and;
                [apply Hc'; exact Hcm0 | exact Hae | exact Hve | eapply c_ctx_wf_mono; eassumption | exact Hgb0_eq].
        -- rewrite PositiveMap.gso in Hf0 by congruence.
           destruct (diss_trie Hds Hf0 Hin0) as [g0 [ae [ve_opt [Hcm0 [Hae [Hve [Hgb0 Hgb0_eq]]]]]]].
           exists g0, ae, ve_opt; split_and;
             [apply Hc'; exact Hcm0 | exact Hae | exact Hve | eapply c_ctx_wf_mono; eassumption | exact Hgb0_eq].
      * intros id mm cid ty0 Hf1 Hf2.
        destruct (diss_checked Hds Hf1 Hf2) as [g0 [ce [Hcm [Hce [Hwt0 Hic]]]]].
        exists g0, ce; split_and; [apply Hc'; exact Hcm | exact Hce | eapply c_wf_mono; eassumption | exact Hic].
  - simpl in Hdp.
    pose proof (c_push_binding_sound (diss_cs Hds) Hcg Hwty Hwval Hlive) as Hpb.
    destruct (c_push_binding g ty val (dis_cs ds)) as [rgb cs'].
    destruct Hpb as [gb0 [a' [c' [Hrgb [Ha' [Hc' [Hst' [Hcg' Hgb_eq]]]]]]]]; subst rgb.
    inversion Hdp; subst gb0 ds'; clear Hdp.
    exists a', c'; split_and; [exact Ha' | exact Hc' | | exact Hcg' | exact Hgb_eq].
    constructor; simpl; [exact Hst' | |].
    + intros pid0 edges0 Hf0 tid0 vid0 gb0 Hin0.
      destruct (Pos.eq_dec pid0 pid) as [->|Hne].
      * rewrite PositiveMap.gss in Hf0; inversion Hf0; subst edges0.
        destruct Hin0 as [Heq | []].
        inversion Heq; subst tid0 vid0 gb0.
        destruct Hcg as [_ [_ [[g0 [Hcm0 Hg_eq]] _]]].
        exists g0, ty, val; split_and;
          [apply Hc'; exact Hcm0 | exact Hty_ref | exact Hval_ref | exact Hcg' |].
        eapply ctx_alpha_eq_trans; [exact Hgb_eq |].
        apply ctx_alpha_eq_push; [exact Hg_eq | apply expr_eqb_refl | apply opt_expr_eqb_refl].
      * rewrite PositiveMap.gso in Hf0 by congruence.
        destruct (diss_trie Hds Hf0 Hin0) as [g0 [ae [ve_opt [Hcm0 [Hae [Hve [Hgb0 Hgb0_eq]]]]]]].
        exists g0, ae, ve_opt; split_and;
          [apply Hc'; exact Hcm0 | exact Hae | exact Hve | eapply c_ctx_wf_mono; eassumption | exact Hgb0_eq].
    + intros id mm cid ty0 Hf1 Hf2.
      destruct (diss_checked Hds Hf1 Hf2) as [g0 [ce [Hcm [Hce [Hwt0 Hic]]]]].
      exists g0, ce; split_and; [apply Hc'; exact Hcm | exact Hce | eapply c_wf_mono; eassumption | exact Hic].
Qed.

Lemma dis_put_true_sound env venv ps lookup nat_r str_r bool_r arena carena
    amap cmap ds id cid ty g0 ce :
  DagInferStateSound env venv ps lookup nat_r str_r bool_r arena carena amap cmap ds ->
  cmap cid = Some g0 ->
  c_arena_ref carena id = Accept ce ->
  c_wf amap ty ->
  InferChkSound env venv ps g0 (c_erase ce) (c_erase ty) ->
  DagInferStateSound env venv ps lookup nat_r str_r bool_r arena carena amap cmap
    (dis_put true id cid ty ds).
Proof.
  intros Hds Hcm Hce Hwty Hic.
  constructor; simpl; [exact (diss_cs Hds) | exact (diss_trie Hds) |].
  intros id' m' cid' ty' Hf1 Hf2.
  destruct (Pos.eq_dec id' id) as [->|Hne1].
  - rewrite PositiveMap.gss in Hf1; inversion Hf1; subst m'.
    destruct (Pos.eq_dec cid' cid) as [->|Hne2].
    + rewrite PositiveMap.gss in Hf2; inversion Hf2; subst ty'.
      exists g0, ce; split_and; assumption.
    + rewrite PositiveMap.gso in Hf2 by congruence.
      destruct (PositiveMap.find id (dis_checked ds)) as [mold|] eqn:Hmold;
        [exact (diss_checked Hds Hmold Hf2) | rewrite PositiveMap.gempty in Hf2; discriminate].
  - rewrite PositiveMap.gso in Hf1 by congruence.
    exact (diss_checked Hds Hf1 Hf2).
Qed.

Lemma c_dag_infer_sound budget env venv ps lookup nat_r str_r bool_r rec fuel
    arena carena :
  CMethodsSound env venv ps lookup nat_r str_r bool_r true rec ->
  arena_ok arena ->
  forall amap cmap ds id g ty ds',
    carena_matches amap arena carena ->
    DagInferStateSound env venv ps lookup nat_r str_r bool_r arena carena amap cmap ds ->
    c_ctx_wf env venv ps amap cmap g ->
    c_dag_infer lookup env nat_r str_r budget rec fuel ps arena carena true id g ds = (Accept ty, ds') ->
    exists ce amap' cmap',
      c_arena_ref carena id = Accept ce /\
      amap_extends amap amap' /\
      cmap_extends cmap cmap' /\
      DagInferStateSound env venv ps lookup nat_r str_r bool_r arena carena amap' cmap' ds' /\
      c_wf amap' ty /\
      InferChkSound env venv ps (c_ctx_erase g) (c_erase ce) (c_erase ty).
Proof.
  intros Hrec Haok.
  induction budget as [|budget IH]; intros amap cmap ds id g ty ds' Hmat Hds Hcg Hdi;
    cbn [c_dag_infer] in Hdi.
  all: destruct (c_arena_ref carena id) as [ce| |] eqn:Href; try discriminate; rewrite <- Href.
  all: destruct (carena_ref_matches Hmat Href) as [Hwce [se [Hse Hce_se]]].
  all: pose proof (css_env_sound (diss_cs Hds)) as Hves.
  all: pose proof (ves_wf Hves) as Hwf.
  all: pose proof (ves_inj Hves) as Hinj.
  all: set (is_cl := c_is_closed_no_fvar ce) in *.
  all: set (cid := if is_cl then 1%positive else cc_id g) in *.
  all: destruct (dis_find true id cid ds) as [cached|] eqn:Hhit.
  (* Cache hit — both budget=0 and S budget *)
  1,3: inversion Hdi; subst cached ds'; clear Hdi;
    unfold dis_find in Hhit;
    destruct (PositiveMap.find id (dis_checked ds)) as [mm|] eqn:Hfm; [|discriminate];
    destruct (diss_checked Hds Hfm Hhit) as [g0 [ce0 [Hcm0 [Hce0 [Hwty Hic0]]]]];
    pose proof (c_arena_ref_det Href Hce0); subst ce0;
    exists ce, amap, cmap; split_and;
      [exact Href | apply amap_extends_refl | apply cmap_extends_refl | exact Hds | exact Hwty |];
    unfold cid in Hcm0; destruct is_cl eqn:Hcl;
    [ rewrite (css_cmap_empty (diss_cs Hds)) in Hcm0; inversion Hcm0; subst g0;
      apply InferChkSound_from_closed; [exact (expr_scoped_of_c_is_closed_no_fvar Hwce Hcl) | exact Hic0]
    | destruct Hcg as [_ [_ [[g1 [Hcm1 Haeq]] _]]];
      rewrite Hcm0 in Hcm1; inversion Hcm1; subst g1;
      exact (InferChkSound_alpha (ctx_alpha_eq_sym Haeq) (expr_eqb_refl _) (expr_eqb_refl _) Hic0) ].
  (* Cache miss: shared wrap helper for budget=0 and S budget *)
  all: set (g_eff := if is_cl then empty_c_context else g) in *.
  all: assert (Hcg_eff : c_ctx_wf env venv ps amap cmap g_eff)
    by (unfold g_eff; destruct is_cl; [exact (@c_ctx_wf_empty env venv ps _ _ (css_cmap_empty (diss_cs Hds))) | exact Hcg]).
  all: assert (Hfg_eff : free_context (c_ctx_erase g_eff) = [])
    by (unfold c_ctx_erase; simpl; rewrite (proj1 Hcg_eff); reflexivity).
  all: assert (Hwrap : forall ty0 ds1,
    (exists a1 c1,
       amap_extends amap a1 /\ cmap_extends cmap c1 /\
       DagInferStateSound env venv ps lookup nat_r str_r bool_r arena carena a1 c1 ds1 /\
       c_wf a1 ty0 /\
       InferChkSound env venv ps (c_ctx_erase g_eff) (c_erase ce) (c_erase ty0)) ->
    (Accept ty0, dis_put true id cid ty0 ds1) = (Accept ty, ds') ->
    exists ce0 amap' cmap',
      c_arena_ref carena id = Accept ce0 /\
      amap_extends amap amap' /\
      cmap_extends cmap cmap' /\
      DagInferStateSound env venv ps lookup nat_r str_r bool_r arena carena amap' cmap' ds' /\
      c_wf amap' ty /\
      InferChkSound env venv ps (c_ctx_erase g) (c_erase ce0) (c_erase ty)).
  1,3: intros ty0 ds1 [a1 [c1 [Ha1 [Hc1 [Hds1 [Hwty0 Hic0]]]]]] Heq;
    inversion Heq; subst ty0 ds'; clear Heq;
    exists ce, a1, c1; split_and; [exact Href | exact Ha1 | exact Hc1 | | exact Hwty0 |];
    [ unfold cid, g_eff in *; destruct is_cl eqn:Hcl;
      [ eapply dis_put_true_sound; [exact Hds1 | exact (css_cmap_empty (diss_cs Hds1)) | exact Href | exact Hwty0 | exact Hic0]
      | destruct Hcg as [_ [_ [[g0 [Hcm0 Haeq]] _]]];
        eapply dis_put_true_sound;
          [ exact Hds1 | apply Hc1; exact Hcm0 | exact Href | exact Hwty0
          | exact (InferChkSound_alpha Haeq (expr_eqb_refl _) (expr_eqb_refl _) Hic0) ] ]
    | unfold g_eff in Hic0; destruct is_cl eqn:Hcl;
      [ apply InferChkSound_from_closed; [exact (expr_scoped_of_c_is_closed_no_fvar Hwce Hcl) | exact Hic0]
      | exact Hic0 ] ].
  (* Base case: budget = 0 *)
  - cbv zeta in Hdi.
    destruct (d_lift (c_infer_step lookup env nat_r str_r rec fuel ps true g_eff ce) ds)
      as [[ty0| |] ds1] eqn:Hwk; try discriminate.
    eapply Hwrap; [| exact Hdi].
    eapply (d_lift_sound Hds (P := fun a' _ r => c_wf a' r /\ InferChkSound env venv ps (c_ctx_erase g_eff) (c_erase ce) (c_erase r))) in Hwk;
      [ destruct Hwk as [a1 [c1 [Ha1 [Hc1 [Hds1 [Hw1 Hic1]]]]]];
        exists a1, c1; split_and; assumption
      | intros st1 Hinf;
        destruct (c_infer_step_sound Hrec (diss_cs Hds) Hcg_eff Hwce (or_introl eq_refl) Hinf)
          as [a1 [c1 [Ha1 [Hc1 [Hst1 [Hw1 [Hic1 _]]]]]]];
        exists a1, c1; split_and; [exact Ha1 | exact Hc1 | exact Hst1 | exact Hw1 | exact (Hic1 eq_refl)] ].
  (* Step case: S budget *)
  - destruct (@arena_ref_node _ id _ Haok Hse) as [node [Hnode_find Hnode_scope]].
    assert (Hfallback : forall w,
      w = d_lift (c_infer_step lookup env nat_r str_r rec fuel ps true g_eff ce) ->
      (let '(res, ds1) := w ds in match res with Accept ty0 => (Accept ty0, dis_put true id cid ty0 ds1) | other => (other, ds1) end)
        = (Accept ty, ds') ->
      exists ce0 amap' cmap',
        c_arena_ref carena id = Accept ce0 /\
        amap_extends amap amap' /\
        cmap_extends cmap cmap' /\
        DagInferStateSound env venv ps lookup nat_r str_r bool_r arena carena amap' cmap' ds' /\
        c_wf amap' ty /\
        InferChkSound env venv ps (c_ctx_erase g) (c_erase ce0) (c_erase ty)).
    { intros w -> Hw.
      destruct (d_lift (c_infer_step lookup env nat_r str_r rec fuel ps true g_eff ce) ds)
        as [[ty0| |] ds1] eqn:Hwk; try discriminate.
      eapply Hwrap; [| exact Hw].
      eapply (d_lift_sound Hds (P := fun a' _ r => c_wf a' r /\ InferChkSound env venv ps (c_ctx_erase g_eff) (c_erase ce) (c_erase r))) in Hwk;
        [ destruct Hwk as [a1 [c1 [Ha1 [Hc1 [Hds1 [Hw1 Hic1]]]]]];
          exists a1, c1; split_and; assumption
        | intros st1 Hinf;
          destruct (c_infer_step_sound Hrec (diss_cs Hds) Hcg_eff Hwce (or_introl eq_refl) Hinf)
            as [a1 [c1 [Ha1 [Hc1 [Hst1 [Hw1 [Hic1 _]]]]]]];
          exists a1, c1; split_and; [exact Ha1 | exact Hc1 | exact Hst1 | exact Hw1 | exact (Hic1 eq_refl)] ]. }
    assert (Hsext_refl : scope_extends (arena_scope arena) (arena_scope arena))
      by (intros ? ? H; exact H).
    cbv zeta in Hdi; rewrite Hnode_find in Hdi.
    destruct node as [i|nm|nm|u|nm us|f a|nm bi a b|nm bi a b|nm a v b nd|lit|own idx a|a];
      try (exact (Hfallback _ eq_refl Hdi)).
    + (* DApp f a *)
      cbn [scope_node] in Hnode_scope.
      destruct (scope_ref (arena_scope arena) f) as [sf| |] eqn:Hsf; cbn [bind] in Hnode_scope; try discriminate.
      destruct (scope_ref (arena_scope arena) a) as [sa| |] eqn:Hsa; cbn [bind] in Hnode_scope; try discriminate.
      inversion Hnode_scope as [Hse_eq]; clear Hnode_scope.
      unfold d_bind, d_pure in Hdi.
      destruct (c_arena_ref carena a) as [ae| |] eqn:Hae; try discriminate.
      destruct (carena_ref_matches Hmat Hae) as [Hwae [sa0 [Hsa0 Hae_sa]]].
      pose proof (scope_ref_det Hsa Hsa0); subst sa0.
      destruct (c_dag_infer lookup env nat_r str_r budget rec fuel ps arena carena true f g_eff ds)
        as [[ft0| |] ds1] eqn:Hft0; try discriminate.
      destruct (IH amap cmap ds f g_eff ft0 ds1 Hmat Hds Hcg_eff Hft0)
        as [fe [a1 [c1 [Hfe [Ha1 [Hc1 [Hds1 [Hwft0 Hic_f]]]]]]]].
      assert (Hmat1 : carena_matches a1 arena carena)
        by (eapply carena_matches_mono; [exact Ha1 | exact Hsext_refl | exact Hmat]).
      destruct (carena_ref_matches Hmat1 Hfe) as [_ [sf0 [Hsf0 Hfe_sf]]].
      pose proof (scope_ref_det Hsf Hsf0); subst sf0.
      destruct (d_lift (cm_whnf rec g_eff ft0) ds1) as [[ft| |] ds2] eqn:Hft; try discriminate.
      eapply (d_lift_sound Hds1 (P := fun a' _ r => c_wf a' r /\ WhnfSound env venv ps (c_ctx_erase g_eff) (c_erase ft0) (c_erase r))) in Hft;
        [| intros st' Hw; exact (cms_whnf Hrec (diss_cs Hds1) (c_ctx_wf_mono Ha1 Hc1 Hcg_eff) Hwft0 Hw) ].
      destruct Hft as [a2 [c2 [Ha2 [Hc2 [Hds2 [Hwft Hws_ft]]]]]].
      assert (Ha02 : amap_extends amap a2) by (eapply amap_extends_trans; eassumption).
      assert (Hc02 : cmap_extends cmap c2) by (eapply cmap_extends_trans; eassumption).
      assert (Hmat2 : carena_matches a2 arena carena)
        by (eapply carena_matches_mono; [exact Ha02 | exact Hsext_refl | exact Hmat]).
      destruct ft as [| | | | | | |? nm_p bi_p dom body| | | |]; try discriminate.
      destruct Hwft as [[_ [Hld Hlb]] [[_ [Hfd Hfb]] [[_ [Hpd Hpb]] [_ [Hdd Hdb]]]]].
      assert (Hwdom : c_wf a2 dom) by (repeat split; assumption).
      assert (Hwb : c_wf a2 body) by (repeat split; assumption).
      destruct (c_dag_infer lookup env nat_r str_r budget rec fuel ps arena carena true a g_eff ds2)
        as [[aty| |] ds3] eqn:Haty; try discriminate.
      destruct (IH a2 c2 ds2 a g_eff aty ds3 Hmat2 Hds2 (c_ctx_wf_mono Ha02 Hc02 Hcg_eff) Haty)
        as [ae0 [a3 [c3 [Hae0 [Ha3 [Hc3 [Hds3 [Hwaty Hic_a]]]]]]]].
      pose proof (c_arena_ref_det Hae Hae0); subst ae0.
      assert (Ha03 : amap_extends amap a3) by (eapply amap_extends_trans; eassumption).
      assert (Hc03 : cmap_extends cmap c3) by (eapply cmap_extends_trans; eassumption).
      assert (Hwt_dom : ExprWT env venv ps (c_ctx_erase g_eff) (c_erase dom))
        by (exact (proj1 (ExprWT_pi_inv Hves Hfg_eff (ExprWT_whnf Hfg_eff Hws_ft (proj2 (ExprWT_infer_chk Hfg_eff Hic_f)))))).
      pose proof (proj2 (ExprWT_infer_chk Hfg_eff Hic_a)) as Hwt_aty.
      destruct (d_lift (cm_app_type_defeq rec g_eff ae dom aty) ds3) as [[ok| |] ds4] eqn:Hok; try discriminate.
      eapply (d_lift_sound Hds3 (P := fun _ _ r => r = true -> DefEqSound env venv ps (c_ctx_erase g_eff) (c_erase dom) (c_erase aty))) in Hok;
        [| intros st' Hd; exact (cm_app_type_defeq_sound Hrec (diss_cs Hds3) (c_ctx_wf_mono Ha03 Hc03 Hcg_eff)
                                  (c_wf_mono Ha3 Hwdom) Hwaty Hwt_dom Hwt_aty Hd) ].
      destruct Hok as [a4 [c4 [Ha4 [Hc4 [Hds4 Hdeq_a]]]]].
      assert (Ha04 : amap_extends amap a4) by (eapply amap_extends_trans; eassumption).
      assert (Hc04 : cmap_extends cmap c4) by (eapply cmap_extends_trans; eassumption).
      destruct ok; [|discriminate].
      destruct (d_lift (c_id_op (cm_instantiate_id body ae)) ds4) as [[res| |] ds5] eqn:Hres; try discriminate.
      eapply (d_lift_sound Hds4 (P := fun a' _ r => c_wf a' r /\ expr_eqb (c_erase r) (instantiate (c_erase body) (c_erase ae)) = true)) in Hres;
        [| intros st' Hid;
          pose proof (c_id_op_sound (diss_cs Hds4)
            (f := cm_instantiate_id body ae)
            (P := fun a' r => c_wf a' r /\ expr_eqb (c_erase r) (instantiate (c_erase body) (c_erase ae)) = true)
            (fun nid Hfr => cm_instantiate_id_sound Hfr (c_wf_mono Ha04 Hwae) (c_wf_mono (amap_extends_trans Ha3 Ha4) Hwb))) as Hi;
          rewrite Hid in Hi; destruct Hi as [r0 [a5 [Hr0 [Ha5 [Hst5 [Hwr0 Heqr0]]]]]];
          inversion Hr0; subst r0; exists a5, c4; split_and; [exact Ha5 | apply cmap_extends_refl | exact Hst5 | exact Hwr0 | exact Heqr0] ].
      destruct Hres as [a5 [c5 [Ha5 [Hc5 [Hds5 [Hwres Heqres]]]]]].
      eapply Hwrap; [| exact Hdi].
      exists a5, c5; split_and;
        [ eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption | exact Hds5 | exact Hwres |].
      assert (Hce_app : expr_eqb (EApp (c_erase fe) (c_erase ae)) (c_erase ce) = true).
      { eapply expr_eqb_trans; [| apply expr_eqb_sym; exact Hce_se].
        rewrite <- Hse_eq; simpl; rewrite Hfe_sf, Hae_sa; reflexivity. }
      eapply InferChkSound_alpha; [exact (ctx_alpha_eq_refl Hfg_eff) | exact Hce_app | apply expr_eqb_refl |].
      eapply InferChkSound_app_compose; [exact Hves | exact Hic_f | right; exists nm_p, bi_p; exact Hws_ft | exact Hic_a | exact (Hdeq_a eq_refl) | exact Heqres].
    + (* DLam nm bi a b *)
      cbn [scope_node] in Hnode_scope.
      destruct (scope_ref (arena_scope arena) a) as [sa| |] eqn:Hsa; cbn [bind] in Hnode_scope; try discriminate.
      destruct (scope_ref (arena_scope arena) b) as [sb| |] eqn:Hsb; cbn [bind] in Hnode_scope; try discriminate.
      inversion Hnode_scope as [Hse_eq]; clear Hnode_scope.
      unfold d_bind, d_pure in Hdi.
      destruct (c_arena_ref carena a) as [ae| |] eqn:Hae; try discriminate.
      destruct (carena_ref_matches Hmat Hae) as [Hwae [sa0 [Hsa0 Hae_sa]]].
      pose proof (scope_ref_det Hsa Hsa0); subst sa0.
      destruct (c_dag_infer lookup env nat_r str_r budget rec fuel ps arena carena true a g_eff ds)
        as [[dt0| |] ds1] eqn:Hdt0; try discriminate.
      destruct (IH amap cmap ds a g_eff dt0 ds1 Hmat Hds Hcg_eff Hdt0)
        as [ae0 [a1 [c1 [Hae0 [Ha1 [Hc1 [Hds1 [Hwdt0 Hic_a]]]]]]]].
      pose proof (c_arena_ref_det Hae Hae0); subst ae0.
      destruct (d_lift (cm_whnf rec g_eff dt0) ds1) as [[dt| |] ds2] eqn:Hdt; try discriminate.
      eapply (d_lift_sound Hds1 (P := fun a' _ r => c_wf a' r /\ WhnfSound env venv ps (c_ctx_erase g_eff) (c_erase dt0) (c_erase r))) in Hdt;
        [| intros st' Hw; exact (cms_whnf Hrec (diss_cs Hds1) (c_ctx_wf_mono Ha1 Hc1 Hcg_eff) Hwdt0 Hw) ].
      destruct Hdt as [a2 [c2 [Ha2 [Hc2 [Hds2 [_ Hws_dt]]]]]].
      assert (Ha02 : amap_extends amap a2) by (eapply amap_extends_trans; eassumption).
      assert (Hc02 : cmap_extends cmap c2) by (eapply cmap_extends_trans; eassumption).
      destruct dt as [| | |? u0| | | | | | | |]; try discriminate.
      unfold d_ret in Hdi.
      assert (Hlive_gb : exists L', VTrCtx env venv ps (push_binding (c_ctx_erase g_eff) (c_erase ae) None) L').
      { destruct Hcg_eff as [_ [_ [_ [L HL]]]].
        destruct Hic_a as [Hsc0_a Hic_a'].
        destruct (Hic_a' _ _ _ (ctx_top_closed_full Hfg_eff HL) Hsc0_a (VTrTopCtx_full Hfg_eff HL))
          as [Hsc_dt0 [ae' [dt' [Hae_tr [Hdt0_tr Hae_dt]]]]].
        destruct (Hws_dt _ _ _ dt' (ctx_top_closed_full Hfg_eff HL) Hsc_dt0 (VTrTopCtx_full Hfg_eff HL) Hdt0_tr) as [_ Hdt_tr].
        destruct (VTrExpr_inv_sort Hdt_tr) as [u' [_ [_ Hu_eq]]].
        exists (vl_push_lam L ae'); eapply VTrCtx_push_lam; [exact HL | exact Hae_tr | exists u'].
        eapply VHasType_conv_U; [exact Hwf | exact Hinj | exact (VTrCtx_to_VCtxWF HL) | exact Hae_dt | apply VIsDefEqU_symm; exact Hu_eq]. }
      destruct (d_push_binding g_eff a ae None None ds2) as [[gb| |] ds3] eqn:Hpb; try discriminate.
      destruct (d_push_binding_sound Hds2 (c_ctx_wf_mono Ha02 Hc02 Hcg_eff) (c_wf_mono Ha02 Hwae) (val_id := None) (val := None) I Hae I Hlive_gb Hpb)
        as [a3 [c3 [Ha3 [Hc3 [Hds3 [Hcg3 Hgb_eq]]]]]].
      assert (Ha03 : amap_extends amap a3) by (eapply amap_extends_trans; eassumption).
      assert (Hc03 : cmap_extends cmap c3) by (eapply cmap_extends_trans; eassumption).
      assert (Hmat3 : carena_matches a3 arena carena)
        by (eapply carena_matches_mono; [exact Ha03 | exact Hsext_refl | exact Hmat]).
      destruct (c_dag_infer lookup env nat_r str_r budget rec fuel ps arena carena true b gb ds3)
        as [[bt| |] ds4] eqn:Hbt; try discriminate.
      destruct (IH a3 c3 ds3 b gb bt ds4 Hmat3 Hds3 Hcg3 Hbt)
        as [be [a4 [c4 [Hbe [Ha4 [Hc4 [Hds4 [Hwbt Hic_b]]]]]]]].
      assert (Ha04 : amap_extends amap a4) by (eapply amap_extends_trans; eassumption).
      assert (Hc04 : cmap_extends cmap c4) by (eapply cmap_extends_trans; eassumption).
      assert (Hmat4 : carena_matches a4 arena carena)
        by (eapply carena_matches_mono; [exact Ha04 | exact Hsext_refl | exact Hmat]).
      destruct (carena_ref_matches Hmat4 Hbe) as [_ [sb0 [Hsb0 Hbe_sb]]].
      pose proof (scope_ref_det Hsb Hsb0); subst sb0.
      destruct (d_lift (c_id_op (fun nid => (c_tag_dag nid (mk_cpi nm bi ae bt), Pos.succ nid))) ds4)
        as [[res| |] ds5] eqn:Hres; try discriminate.
      eapply (d_lift_sound Hds4 (P := fun a' _ r => c_wf a' r /\ c_erase r = EPi nm bi (c_erase ae) (c_erase bt))) in Hres;
        [| intros st' Hid;
          pose proof (c_id_op_tag_sound (diss_cs Hds4) (c_wf_mk_cpi nm bi (c_wf_mono Ha04 Hwae) Hwbt)) as Htag;
          rewrite Hid in Htag; destruct Htag as [r0 [a5 [Hr0 [Ha5 [Hst5 [Hwr0 Her0]]]]]];
          inversion Hr0; subst r0; exists a5, c4; split_and; [exact Ha5 | apply cmap_extends_refl | exact Hst5 | exact Hwr0 | exact Her0] ].
      destruct Hres as [a5 [c5 [Ha5 [Hc5 [Hds5 [Hwres Heres]]]]]].
      eapply Hwrap; [| exact Hdi].
      exists a5, c5; split_and;
        [ eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption | exact Hds5 | exact Hwres |].
      assert (Hce_lam : expr_eqb (ELam nm bi (c_erase ae) (c_erase be)) (c_erase ce) = true).
      { eapply expr_eqb_trans; [| apply expr_eqb_sym; exact Hce_se].
        rewrite <- Hse_eq; simpl; rewrite Hae_sa, Hbe_sb; reflexivity. }
      rewrite Heres.
      eapply InferChkSound_alpha; [exact (ctx_alpha_eq_refl Hfg_eff) | exact Hce_lam | apply expr_eqb_refl |].
      eapply InferChkSound_lam_compose; [exact Hves | exact Hgb_eq | exact Hic_a | exact Hws_dt | exact Hic_b].
    + (* DPi nm bi a b *)
      cbn [scope_node] in Hnode_scope.
      destruct (scope_ref (arena_scope arena) a) as [sa| |] eqn:Hsa; cbn [bind] in Hnode_scope; try discriminate.
      destruct (scope_ref (arena_scope arena) b) as [sb| |] eqn:Hsb; cbn [bind] in Hnode_scope; try discriminate.
      inversion Hnode_scope as [Hse_eq]; clear Hnode_scope.
      unfold d_bind, d_pure in Hdi.
      destruct (c_arena_ref carena a) as [ae| |] eqn:Hae; try discriminate.
      destruct (carena_ref_matches Hmat Hae) as [Hwae [sa0 [Hsa0 Hae_sa]]].
      pose proof (scope_ref_det Hsa Hsa0); subst sa0.
      destruct (c_dag_infer lookup env nat_r str_r budget rec fuel ps arena carena true a g_eff ds)
        as [[dt0| |] ds1] eqn:Hdt0; try discriminate.
      destruct (IH amap cmap ds a g_eff dt0 ds1 Hmat Hds Hcg_eff Hdt0)
        as [ae0 [a1 [c1 [Hae0 [Ha1 [Hc1 [Hds1 [Hwdt0 Hic_a]]]]]]]].
      pose proof (c_arena_ref_det Hae Hae0); subst ae0.
      destruct (d_lift (cm_whnf rec g_eff dt0) ds1) as [[dt| |] ds2] eqn:Hdt; try discriminate.
      eapply (d_lift_sound Hds1 (P := fun a' _ r => c_wf a' r /\ WhnfSound env venv ps (c_ctx_erase g_eff) (c_erase dt0) (c_erase r))) in Hdt;
        [| intros st' Hw; exact (cms_whnf Hrec (diss_cs Hds1) (c_ctx_wf_mono Ha1 Hc1 Hcg_eff) Hwdt0 Hw) ].
      destruct Hdt as [a2 [c2 [Ha2 [Hc2 [Hds2 [_ Hws_dt]]]]]].
      assert (Ha02 : amap_extends amap a2) by (eapply amap_extends_trans; eassumption).
      assert (Hc02 : cmap_extends cmap c2) by (eapply cmap_extends_trans; eassumption).
      destruct dt as [| | |? u0| | | | | | | |]; try discriminate.
      unfold d_ret in Hdi.
      assert (Hlive_gb : exists L', VTrCtx env venv ps (push_binding (c_ctx_erase g_eff) (c_erase ae) None) L').
      { destruct Hcg_eff as [_ [_ [_ [L HL]]]].
        destruct Hic_a as [Hsc0_a Hic_a'].
        destruct (Hic_a' _ _ _ (ctx_top_closed_full Hfg_eff HL) Hsc0_a (VTrTopCtx_full Hfg_eff HL))
          as [Hsc_dt0 [ae' [dt' [Hae_tr [Hdt0_tr Hae_dt]]]]].
        destruct (Hws_dt _ _ _ dt' (ctx_top_closed_full Hfg_eff HL) Hsc_dt0 (VTrTopCtx_full Hfg_eff HL) Hdt0_tr) as [_ Hdt_tr].
        destruct (VTrExpr_inv_sort Hdt_tr) as [u' [_ [_ Hu_eq]]].
        exists (vl_push_lam L ae'); eapply VTrCtx_push_lam; [exact HL | exact Hae_tr | exists u'].
        eapply VHasType_conv_U; [exact Hwf | exact Hinj | exact (VTrCtx_to_VCtxWF HL) | exact Hae_dt | apply VIsDefEqU_symm; exact Hu_eq]. }
      destruct (d_push_binding g_eff a ae None None ds2) as [[gb| |] ds3] eqn:Hpb; try discriminate.
      destruct (d_push_binding_sound Hds2 (c_ctx_wf_mono Ha02 Hc02 Hcg_eff) (c_wf_mono Ha02 Hwae) (val_id := None) (val := None) I Hae I Hlive_gb Hpb)
        as [a3 [c3 [Ha3 [Hc3 [Hds3 [Hcg3 Hgb_eq]]]]]].
      assert (Ha03 : amap_extends amap a3) by (eapply amap_extends_trans; eassumption).
      assert (Hc03 : cmap_extends cmap c3) by (eapply cmap_extends_trans; eassumption).
      assert (Hmat3 : carena_matches a3 arena carena)
        by (eapply carena_matches_mono; [exact Ha03 | exact Hsext_refl | exact Hmat]).
      destruct (c_dag_infer lookup env nat_r str_r budget rec fuel ps arena carena true b gb ds3)
        as [[bt0| |] ds4] eqn:Hbt0; try discriminate.
      destruct (IH a3 c3 ds3 b gb bt0 ds4 Hmat3 Hds3 Hcg3 Hbt0)
        as [be [a4 [c4 [Hbe [Ha4 [Hc4 [Hds4 [Hwbt0 Hic_b]]]]]]]].
      assert (Ha04 : amap_extends amap a4) by (eapply amap_extends_trans; eassumption).
      assert (Hc04 : cmap_extends cmap c4) by (eapply cmap_extends_trans; eassumption).
      assert (Hmat4 : carena_matches a4 arena carena)
        by (eapply carena_matches_mono; [exact Ha04 | exact Hsext_refl | exact Hmat]).
      destruct (carena_ref_matches Hmat4 Hbe) as [_ [sb0 [Hsb0 Hbe_sb]]].
      pose proof (scope_ref_det Hsb Hsb0); subst sb0.
      destruct (d_lift (cm_whnf rec gb bt0) ds4) as [[bt| |] ds5] eqn:Hbt; try discriminate.
      eapply (d_lift_sound Hds4 (P := fun a' _ r => c_wf a' r /\ WhnfSound env venv ps (c_ctx_erase gb) (c_erase bt0) (c_erase r))) in Hbt;
        [| intros st' Hw; exact (cms_whnf Hrec (diss_cs Hds4) (c_ctx_wf_mono Ha4 Hc4 Hcg3) Hwbt0 Hw) ].
      destruct Hbt as [a5 [c5 [Ha5 [Hc5 [Hds5 [_ Hws_bt]]]]]].
      destruct bt as [| | |? v0| | | | | | | |]; try discriminate.
      eapply Hwrap; [| exact Hdi].
      exists a5, c5; split_and;
        [ eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption | exact Hds5 | apply c_wf_mk_csort |].
      assert (Hce_pi : expr_eqb (EPi nm bi (c_erase ae) (c_erase be)) (c_erase ce) = true).
      { eapply expr_eqb_trans; [| apply expr_eqb_sym; exact Hce_se].
        rewrite <- Hse_eq; simpl; rewrite Hae_sa, Hbe_sb; reflexivity. }
      eapply InferChkSound_alpha; [exact (ctx_alpha_eq_refl Hfg_eff) | exact Hce_pi | apply expr_eqb_refl |].
      eapply InferChkSound_pi_compose; [exact Hves | exact Hgb_eq | exact Hic_a | exact Hws_dt | exact Hic_b | exact Hws_bt].
    + (* DLet nm a v b nd *)
      cbn [scope_node] in Hnode_scope.
      destruct (scope_ref (arena_scope arena) a) as [sa| |] eqn:Hsa; cbn [bind] in Hnode_scope; try discriminate.
      destruct (scope_ref (arena_scope arena) v) as [sv| |] eqn:Hsv; cbn [bind] in Hnode_scope; try discriminate.
      destruct (scope_ref (arena_scope arena) b) as [sb| |] eqn:Hsb; cbn [bind] in Hnode_scope; try discriminate.
      inversion Hnode_scope as [Hse_eq]; clear Hnode_scope.
      unfold d_bind, d_pure in Hdi.
      destruct (c_arena_ref carena a) as [ae| |] eqn:Hae; try discriminate.
      destruct (carena_ref_matches Hmat Hae) as [Hwae [sa0 [Hsa0 Hae_sa]]].
      pose proof (scope_ref_det Hsa Hsa0); subst sa0.
      destruct (c_arena_ref carena v) as [ve| |] eqn:Hve; try discriminate.
      destruct (carena_ref_matches Hmat Hve) as [Hwve [sv0 [Hsv0 Hve_sv]]].
      pose proof (scope_ref_det Hsv Hsv0); subst sv0.
      destruct (c_dag_infer lookup env nat_r str_r budget rec fuel ps arena carena true a g_eff ds)
        as [[dt0| |] ds1] eqn:Hdt0; try discriminate.
      destruct (IH amap cmap ds a g_eff dt0 ds1 Hmat Hds Hcg_eff Hdt0)
        as [ae0 [a1 [c1 [Hae0 [Ha1 [Hc1 [Hds1 [Hwdt0 Hic_a]]]]]]]].
      pose proof (c_arena_ref_det Hae Hae0); subst ae0.
      destruct (d_lift (cm_whnf rec g_eff dt0) ds1) as [[dt| |] ds2] eqn:Hdt; try discriminate.
      eapply (d_lift_sound Hds1 (P := fun a' _ r => c_wf a' r /\ WhnfSound env venv ps (c_ctx_erase g_eff) (c_erase dt0) (c_erase r))) in Hdt;
        [| intros st' Hw; exact (cms_whnf Hrec (diss_cs Hds1) (c_ctx_wf_mono Ha1 Hc1 Hcg_eff) Hwdt0 Hw) ].
      destruct Hdt as [a2 [c2 [Ha2 [Hc2 [Hds2 [_ Hws_dt]]]]]].
      assert (Ha02 : amap_extends amap a2) by (eapply amap_extends_trans; eassumption).
      assert (Hc02 : cmap_extends cmap c2) by (eapply cmap_extends_trans; eassumption).
      assert (Hmat2 : carena_matches a2 arena carena)
        by (eapply carena_matches_mono; [exact Ha02 | exact Hsext_refl | exact Hmat]).
      destruct dt as [| | |? u0| | | | | | | |]; try discriminate.
      unfold d_ret in Hdi.
      destruct (c_dag_infer lookup env nat_r str_r budget rec fuel ps arena carena true v g_eff ds2)
        as [[vt| |] ds3] eqn:Hvt; try discriminate.
      destruct (IH a2 c2 ds2 v g_eff vt ds3 Hmat2 Hds2 (c_ctx_wf_mono Ha02 Hc02 Hcg_eff) Hvt)
        as [ve0 [a3 [c3 [Hve0 [Ha3 [Hc3 [Hds3 [Hwvt Hic_v]]]]]]]].
      pose proof (c_arena_ref_det Hve Hve0); subst ve0.
      assert (Ha03 : amap_extends amap a3) by (eapply amap_extends_trans; eassumption).
      assert (Hc03 : cmap_extends cmap c3) by (eapply cmap_extends_trans; eassumption).
      pose proof (proj2 (ExprWT_infer_chk Hfg_eff Hic_v)) as Hwt_vt.
      pose proof (proj1 (ExprWT_infer_chk Hfg_eff Hic_a)) as Hwt_ae.
      destruct (d_lift (cm_defeq rec g_eff vt ae) ds3) as [[ok| |] ds4] eqn:Hok; try discriminate.
      eapply (d_lift_sound Hds3 (P := fun _ _ r => r = true -> DefEqSound env venv ps (c_ctx_erase g_eff) (c_erase vt) (c_erase ae))) in Hok;
        [| intros st' Hd; exact (cms_defeq Hrec (diss_cs Hds3) (c_ctx_wf_mono Ha03 Hc03 Hcg_eff)
                                  Hwvt (c_wf_mono Ha03 Hwae) Hwt_vt Hwt_ae Hd) ].
      destruct Hok as [a4 [c4 [Ha4 [Hc4 [Hds4 Hdeq_v]]]]].
      assert (Ha04 : amap_extends amap a4) by (eapply amap_extends_trans; eassumption).
      assert (Hc04 : cmap_extends cmap c4) by (eapply cmap_extends_trans; eassumption).
      destruct ok; [|discriminate].
      assert (Hlive_gb : exists L', VTrCtx env venv ps (push_binding (c_ctx_erase g_eff) (c_erase ae) (Some (c_erase ve))) L').
      { destruct Hcg_eff as [_ [_ [_ [L HL]]]].
        destruct Hic_a as [Hsc0_a Hic_a']; destruct Hic_v as [Hsc0_v Hic_v'].
        destruct (Hic_a' _ _ _ (ctx_top_closed_full Hfg_eff HL) Hsc0_a (VTrTopCtx_full Hfg_eff HL))
          as [Hsc_dt0 [ae' [dt' [Hae_tr [Hdt0_tr Hae_dt]]]]].
        destruct (Hws_dt _ _ _ dt' (ctx_top_closed_full Hfg_eff HL) Hsc_dt0 (VTrTopCtx_full Hfg_eff HL) Hdt0_tr) as [_ Hdt_tr].
        destruct (VTrExpr_inv_sort Hdt_tr) as [u' [_ [_ Hu_eq]]].
        destruct (Hic_v' _ _ _ (ctx_top_closed_full Hfg_eff HL) Hsc0_v (VTrTopCtx_full Hfg_eff HL))
          as [Hsc_vt [ve' [vt' [Hve_tr [Hvt_tr Hve_vt]]]]].
        pose proof (Hdeq_v eq_refl _ _ _ vt' ae' (ctx_top_closed_full Hfg_eff HL) Hsc_vt Hsc0_a (VTrTopCtx_full Hfg_eff HL) Hvt_tr Hae_tr) as Hvt_ae.
        exists (vl_push_let L ae' ve'); eapply VTrCtx_push_let; [exact HL | exact Hae_tr | exact Hve_tr |].
        eapply VHasType_conv_U; [exact Hwf | exact Hinj | exact (VTrCtx_to_VCtxWF HL) | exact Hve_vt | exact Hvt_ae]. }
      destruct (d_push_binding g_eff a ae (Some v) (Some ve) ds4) as [[gb| |] ds5] eqn:Hpb; try discriminate.
      destruct (d_push_binding_sound Hds4 (c_ctx_wf_mono Ha04 Hc04 Hcg_eff) (c_wf_mono Ha04 Hwae)
                  (val_id := Some v) (val := Some ve) (c_wf_mono Ha04 Hwve) Hae Hve Hlive_gb Hpb)
        as [a5 [c5 [Ha5 [Hc5 [Hds5 [Hcg5 Hgb_eq]]]]]].
      assert (Ha05 : amap_extends amap a5) by (eapply amap_extends_trans; eassumption).
      assert (Hc05 : cmap_extends cmap c5) by (eapply cmap_extends_trans; eassumption).
      assert (Hmat5 : carena_matches a5 arena carena)
        by (eapply carena_matches_mono; [exact Ha05 | exact Hsext_refl | exact Hmat]).
      destruct (c_dag_infer lookup env nat_r str_r budget rec fuel ps arena carena true b gb ds5)
        as [[bt| |] ds6] eqn:Hbt; try discriminate.
      destruct (IH a5 c5 ds5 b gb bt ds6 Hmat5 Hds5 Hcg5 Hbt)
        as [be [a6 [c6 [Hbe [Ha6 [Hc6 [Hds6 [Hwbt Hic_b]]]]]]]].
      assert (Ha06 : amap_extends amap a6) by (eapply amap_extends_trans; eassumption).
      assert (Hc06 : cmap_extends cmap c6) by (eapply cmap_extends_trans; eassumption).
      assert (Hmat6 : carena_matches a6 arena carena)
        by (eapply carena_matches_mono; [exact Ha06 | exact Hsext_refl | exact Hmat]).
      destruct (carena_ref_matches Hmat6 Hbe) as [_ [sb0 [Hsb0 Hbe_sb]]].
      pose proof (scope_ref_det Hsb Hsb0); subst sb0.
      destruct (d_lift (c_id_op (cm_instantiate_id bt ve)) ds6) as [[res| |] ds7] eqn:Hres; try discriminate.
      eapply (d_lift_sound Hds6 (P := fun a' _ r => c_wf a' r /\ expr_eqb (c_erase r) (instantiate (c_erase bt) (c_erase ve)) = true)) in Hres;
        [| intros st' Hid;
          pose proof (c_id_op_sound (diss_cs Hds6)
            (f := cm_instantiate_id bt ve)
            (P := fun a' r => c_wf a' r /\ expr_eqb (c_erase r) (instantiate (c_erase bt) (c_erase ve)) = true)
            (fun nid Hfr => cm_instantiate_id_sound Hfr (c_wf_mono Ha06 Hwve) Hwbt)) as Hi;
          rewrite Hid in Hi; destruct Hi as [r0 [a7 [Hr0 [Ha7 [Hst7 [Hwr0 Heqr0]]]]]];
          inversion Hr0; subst r0; exists a7, c6; split_and; [exact Ha7 | apply cmap_extends_refl | exact Hst7 | exact Hwr0 | exact Heqr0] ].
      destruct Hres as [a7 [c7 [Ha7 [Hc7 [Hds7 [Hwres Heqres]]]]]].
      eapply Hwrap; [| exact Hdi].
      exists a7, c7; split_and;
        [ eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption | exact Hds7 | exact Hwres |].
      assert (Hce_let : expr_eqb (ELet nm (c_erase ae) (c_erase ve) (c_erase be) nd) (c_erase ce) = true).
      { eapply expr_eqb_trans; [| apply expr_eqb_sym; exact Hce_se].
        rewrite <- Hse_eq; simpl; rewrite Hae_sa, Hve_sv, Hbe_sb; reflexivity. }
      eapply InferChkSound_alpha; [exact (ctx_alpha_eq_refl Hfg_eff) | exact Hce_let | apply expr_eqb_refl |].
      eapply InferChkSound_let_compose;
        [exact Hves | exact Hgb_eq | exact Hic_a | exact Hws_dt | exact Hic_v | exact (Hdeq_v eq_refl) | exact Hic_b | exact Heqres].
    + (* DMData a *)
      cbn [scope_node] in Hnode_scope.
      destruct (scope_ref (arena_scope arena) a) as [sa| |] eqn:Hsa; cbn [bind] in Hnode_scope; try discriminate.
      inversion Hnode_scope as [Hse_eq]; clear Hnode_scope.
      destruct (c_dag_infer lookup env nat_r str_r budget rec fuel ps arena carena true a g_eff ds)
        as [[ty0| |] ds1] eqn:Ha_inf; try discriminate.
      destruct (IH amap cmap ds a g_eff ty0 ds1 Hmat Hds Hcg_eff Ha_inf)
        as [ae [a1 [c1 [Hae [Ha1 [Hc1 [Hds1 [Hwty0 Hic_a]]]]]]]].
      assert (Hmat1 : carena_matches a1 arena carena)
        by (eapply carena_matches_mono; [exact Ha1 | exact Hsext_refl | exact Hmat]).
      destruct (carena_ref_matches Hmat1 Hae) as [_ [sa0 [Hsa0 Hae_sa]]].
      pose proof (scope_ref_det Hsa Hsa0); subst sa0.
      eapply Hwrap; [| exact Hdi].
      exists a1, c1; split_and; [exact Ha1 | exact Hc1 | exact Hds1 | exact Hwty0 |].
      assert (Hce_md : expr_eqb (EMData (c_erase ae)) (c_erase ce) = true).
      { eapply expr_eqb_trans; [| apply expr_eqb_sym; exact Hce_se].
        rewrite <- Hse_eq; simpl; exact Hae_sa. }
      eapply InferChkSound_alpha; [exact (ctx_alpha_eq_refl Hfg_eff) | exact Hce_md | apply expr_eqb_refl |].
      apply InferChkSound_mdata; exact Hic_a.
Qed.

Lemma c_run_dag_infer_sound env venv ps lookup cfg nat_r str_r bool_r budget
    arena carena root amap cmap st ty st' :
  arena_ok arena ->
  carena_matches amap arena carena ->
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_run_dag_infer lookup cfg env nat_r str_r bool_r budget ps arena carena root st = (Accept ty, st') ->
  exists ce amap' cmap',
    c_arena_ref carena root = Accept ce /\
    amap_extends amap amap' /\
    cmap_extends cmap cmap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
    c_wf amap' ty /\
    InferChkSound env venv ps empty_context (c_erase ce) (c_erase ty).
Proof.
  intros Haok Hmat Hst Hrun.
  unfold c_run_dag_infer in Hrun.
  destruct (fc_rec_depth cfg) as [|n]; [discriminate |].
  pose proof (c_checker_mode_sound n env venv ps lookup cfg nat_r str_r bool_r NormalReduction) as Hrec.
  pose proof (empty_dag_infer_state_sound arena carena Hst) as Hds0.
  pose proof (@c_ctx_wf_empty env venv ps amap _ (css_cmap_empty Hst)) as Hcg0.
  destruct (c_dag_infer lookup env nat_r str_r budget
              (c_checker_mode lookup cfg env nat_r str_r bool_r NormalReduction n ps) n ps
              arena carena true root empty_c_context (empty_dag_infer_state st))
    as [[ty0| |] ds'] eqn:Hdi; try discriminate.
  inversion Hrun; subst ty0 st'; clear Hrun.
  destruct (c_dag_infer_sound Hrec Haok Hmat Hds0 Hcg0 Hdi)
    as [ce [a' [c' [Hce [Ha' [Hc' [Hds' [Hwty Hic]]]]]]]].
  exists ce, a', c'; split_and; [exact Hce | exact Ha' | exact Hc' | exact (diss_cs Hds') | exact Hwty | exact Hic].
Qed.

(* --- 7.3 Cached Top-Level Admission Helpers (`c_admit_dag_delta`) --- *)

Lemma c_whnf_top_sound env venv ps lookup cfg nat_r str_r bool_r amap cmap st g e r st' :
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_ctx_wf env venv ps amap cmap g ->
  c_wf amap e ->
  c_whnf_top lookup cfg env nat_r str_r bool_r ps g e st = (Accept r, st') ->
  exists amap' cmap',
    amap_extends amap amap' /\
    cmap_extends cmap cmap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
    c_wf amap' r /\
    WhnfSound env venv ps (c_ctx_erase g) (c_erase e) (c_erase r).
Proof.
  intros Hst Hcg Hwe Hw. unfold c_whnf_top in Hw.
  destruct (fc_rec_depth cfg) as [|n] eqn:Ef; [unfold c_pure in Hw; discriminate |].
  destruct (ce_supp e); [|unfold c_pure in Hw; discriminate].
  pose proof (c_checker_mode_sound (fc_rec_depth cfg) env venv ps lookup cfg nat_r str_r bool_r NormalReduction) as Hrec.
  exact (cms_whnf Hrec Hst Hcg Hwe Hw).
Qed.

Lemma c_defeq_top_sound env venv ps lookup cfg nat_r str_r bool_r amap cmap st g t s b st' :
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_ctx_wf env venv ps amap cmap g ->
  c_wf amap t ->
  c_wf amap s ->
  ExprWT env venv ps (c_ctx_erase g) (c_erase t) ->
  ExprWT env venv ps (c_ctx_erase g) (c_erase s) ->
  c_defeq_top lookup cfg env nat_r str_r bool_r ps g t s st = (Accept b, st') ->
  exists amap' cmap',
    amap_extends amap amap' /\
    cmap_extends cmap cmap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
    (b = true -> DefEqSound env venv ps (c_ctx_erase g) (c_erase t) (c_erase s)).
Proof.
  intros Hst Hcg Hwt Hws Htt Hts Hd. unfold c_defeq_top in Hd.
  destruct (fc_rec_depth cfg) as [|n] eqn:Ef; [unfold c_pure in Hd; discriminate |].
  destruct (ce_supp t && ce_supp s); [|unfold c_pure in Hd; discriminate].
  pose proof (c_checker_mode_sound (fc_rec_depth cfg) env venv ps lookup cfg nat_r str_r bool_r NormalReduction) as Hrec.
  exact (cms_defeq Hrec Hst Hcg Hwt Hws Htt Hts Hd).
Qed.

Lemma c_input_header_sound env venv ps lookup cfg nat_r str_r bool_r budget n
    arena carena root entry amap cmap st st' :
  arena_ok arena ->
  carena_matches amap arena carena ->
  scope_ref (arena_scope arena) root = Accept entry ->
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_input_header lookup cfg env nat_r str_r bool_r budget n ps arena carena root entry st = (Accept tt, st') ->
  exists amap' cmap',
    amap_extends amap amap' /\
    cmap_extends cmap cmap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
    find_decl n env = None /\
    names_unique ps = true /\
    scoped 0 (scope_expr entry) = true /\
    exists ty' u',
      VTrExpr env venv ps vl_empty (scope_expr entry) ty' /\
      VHasType venv (List.length ps) [] ty' (VSort u') /\
      VConstantWF venv {| vc_uvars := List.length ps; vc_type := ty' |}.
Proof.
  intros Haok Hmat Hse Hst Hhdr.
  pose proof (css_env_sound Hst) as Hves.
  pose proof (ves_wf Hves) as Hwf.
  pose proof (VEnvWF_closed Hwf) as Hcl.
  pose proof (ves_inj Hves) as Hinj.
  unfold c_input_header, c_bind, c_pure, c_ret in Hhdr.
  destruct (lookup n) eqn:Hlk; [discriminate |].
  assert (Hfresh : find_decl n env = None) by (rewrite <- (css_lookup Hst); exact Hlk).
  destruct (names_unique ps) eqn:Huniq; [|discriminate].
  destruct (N.leb (scope_need entry) 0%N) eqn:Hneed; [|discriminate].
  simpl in Hhdr.
  destruct (c_run_dag_infer lookup cfg env nat_r str_r bool_r budget ps arena carena root st)
    as [[inf| |] st1] eqn:Hinf; try discriminate.
  destruct (c_run_dag_infer_sound Haok Hmat Hst Hinf)
    as [ce [a1 [c1 [Hce [Ha1 [Hc1 [Hst1 [Hwinf Hic]]]]]]]].
  destruct (carena_ref_matches Hmat Hce) as [_ [se0 [Hse0 Hce_se]]].
  pose proof (scope_ref_det Hse Hse0); subst se0.
  destruct (c_whnf_top lookup cfg env nat_r str_r bool_r ps empty_c_context inf st1)
    as [[red| |] st2] eqn:Hred; try discriminate.
  destruct (c_whnf_top_sound Hst1 (@c_ctx_wf_empty env venv ps _ _ (css_cmap_empty Hst1)) Hwinf Hred)
    as [a2 [c2 [Ha2 [Hc2 [Hst2 [_ Hws_red]]]]]].
  destruct red as [| | |? u0| | | | | | | |]; try discriminate.
  inversion Hhdr; subst st2; clear Hhdr.
  destruct (scope_need_zero_scoped Haok Hse Hneed) as [_ Hsc0].
  destruct Hic as [Hsc_ce Hic'].
  pose proof (VTrCtx_empty env venv ps) as Hctx0.
  destruct (Hic' 0 empty_context vl_empty (ctx_top_closed_0 (g := empty_context) eq_refl)
              Hsc_ce (VTrTopCtx_0 (g := empty_context) (g2 := empty_context) eq_refl eq_refl Hctx0))
    as [Hsc_inf [ty' [inf' [Hty_tr [Hinf_tr Hty_inf]]]]].
  destruct (Hws_red 0 empty_context vl_empty inf' (ctx_top_closed_0 (g := empty_context) eq_refl)
              Hsc_inf (VTrTopCtx_0 (g := empty_context) (g2 := empty_context) eq_refl eq_refl Hctx0) Hinf_tr)
    as [_ Hred_tr].
  destruct (VTrExpr_inv_sort Hred_tr) as [u' [_ [_ Heq_u]]].
  assert (Hty_u : VHasType venv (List.length ps) [] ty' (VSort u'))
    by (eapply VHasType_conv_U; [exact Hwf | exact Hinj | exact I | exact Hty_inf | apply VIsDefEqU_symm; exact Heq_u]).
  assert (Hty_cl : vclosed ty')
    by (destruct (VIsDefEq_closedN Hcl Hty_u (I : VCtxClosed [])) as [H1 _]; exact H1).
  exists a2, c2; split_and;
    [ eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption
    | exact Hst2 | exact Hfresh | reflexivity | exact Hsc0 |].
  exists ty', u'; split_and;
    [ eapply VTrExpr_expr_eqb_transfer; [exact Hce_se | exact Hty_tr]
    | exact Hty_u
    | split; [exists u'; exact Hty_u | exact Hty_cl] ].
Qed.

Lemma c_input_check_sound env venv ps lookup cfg nat_r str_r bool_r budget
    arena carena tr br ty_c sty sbody amap cmap st st' :
  arena_ok arena ->
  carena_matches amap arena carena ->
  scope_ref (arena_scope arena) tr = Accept sty ->
  scope_ref (arena_scope arena) br = Accept sbody ->
  c_arena_ref carena tr = Accept ty_c ->
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_input_check lookup cfg env nat_r str_r bool_r budget ps arena carena tr br ty_c st = (Accept tt, st') ->
  exists amap' cmap',
    amap_extends amap amap' /\
    cmap_extends cmap cmap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
    exists val' ty' u',
      VTrExpr env venv ps vl_empty (scope_expr sbody) val' /\
      VTrExpr env venv ps vl_empty (scope_expr sty) ty' /\
      VHasType venv (List.length ps) [] ty' (VSort u') /\
      VHasType venv (List.length ps) [] val' ty'.
Proof.
  intros Haok Hmat Hsty Hsbody Htyc Hst Hchk.
  pose proof (css_env_sound Hst) as Hves.
  pose proof (ves_wf Hves) as Hwf.
  pose proof (ves_inj Hves) as Hinj.
  unfold c_input_check, c_bind, c_pure, c_ret in Hchk.
  destruct (carena_ref_matches Hmat Htyc) as [Hwtyc [sty0 [Hsty0 Htyc_eq]]].
  pose proof (scope_ref_det Hsty Hsty0); subst sty0.
  destruct (c_run_dag_infer lookup cfg env nat_r str_r bool_r budget ps arena carena tr st)
    as [[tt0| |] st1] eqn:Htt0; try discriminate.
  destruct (c_run_dag_infer_sound Haok Hmat Hst Htt0)
    as [tyc0 [a1 [c1 [Htyc0 [Ha1 [Hc1 [Hst1 [Hwtt0 Hic_t]]]]]]]].
  pose proof (c_arena_ref_det Htyc Htyc0); subst tyc0.
  pose proof (c_checker_mode_sound (fc_rec_depth cfg) env venv ps lookup cfg nat_r str_r bool_r NormalReduction) as Hrec.
  destruct (cm_whnf (c_checker lookup cfg env nat_r str_r bool_r ps) empty_c_context tt0 st1)
    as [[tt1| |] st2] eqn:Htt1; try discriminate.
  destruct (cms_whnf Hrec Hst1 (@c_ctx_wf_empty env venv ps _ _ (css_cmap_empty Hst1)) Hwtt0 Htt1)
    as [a2 [c2 [Ha2 [Hc2 [Hst2 [_ Hws_tt]]]]]].
  destruct tt1 as [| | |? u0| | | | | | | |]; try discriminate.
  assert (Ha02 : amap_extends amap a2) by (eapply amap_extends_trans; eassumption).
  assert (Hc02 : cmap_extends cmap c2) by (eapply cmap_extends_trans; eassumption).
  assert (Hmat2 : carena_matches a2 arena carena)
    by (eapply carena_matches_mono; [exact Ha02 | intros ? ? H; exact H | exact Hmat]).
  destruct (c_run_dag_infer lookup cfg env nat_r str_r bool_r budget ps arena carena br st2)
    as [[bt| |] st3] eqn:Hbt; try discriminate.
  destruct (c_run_dag_infer_sound Haok Hmat2 Hst2 Hbt)
    as [bc [a3 [c3 [Hbc [Ha3 [Hc3 [Hst3 [Hwbt Hic_b]]]]]]]].
  destruct (carena_ref_matches Hmat2 Hbc) as [_ [sb0 [Hsb0 Hbc_eq]]].
  pose proof (scope_ref_det Hsbody Hsb0); subst sb0.
  assert (Ha03 : amap_extends amap a3) by (eapply amap_extends_trans; eassumption).
  assert (Hc03 : cmap_extends cmap c3) by (eapply cmap_extends_trans; eassumption).
  pose proof (proj2 (ExprWT_infer_chk (g := empty_context) eq_refl Hic_b)) as Hwt_bt.
  pose proof (proj1 (ExprWT_infer_chk (g := empty_context) eq_refl Hic_t)) as Hwt_tyc.
  destruct (c_defeq_top lookup cfg env nat_r str_r bool_r ps empty_c_context bt ty_c st3)
    as [[ok| |] st4] eqn:Hok; try discriminate.
  destruct (c_defeq_top_sound Hst3 (@c_ctx_wf_empty env venv ps _ _ (css_cmap_empty Hst3)) Hwbt (c_wf_mono Ha03 Hwtyc) Hwt_bt Hwt_tyc Hok)
    as [a4 [c4 [Ha4 [Hc4 [Hst4 Hdeq]]]]].
  destruct ok; [|discriminate].
  inversion Hchk; subst st4; clear Hchk.
  destruct Hic_t as [Hsc_t Hic_t']; destruct Hic_b as [Hsc_b Hic_b'].
  pose proof (VTrCtx_empty env venv ps) as Hctx0.
  destruct (Hic_t' 0 empty_context vl_empty (ctx_top_closed_0 (g := empty_context) eq_refl)
              Hsc_t (VTrTopCtx_0 (g := empty_context) (g2 := empty_context) eq_refl eq_refl Hctx0))
    as [Hsc_tt0 [ty' [tt0' [Hty_tr [Htt0_tr Hty_tt]]]]].
  destruct (Hws_tt 0 empty_context vl_empty tt0' (ctx_top_closed_0 (g := empty_context) eq_refl)
              Hsc_tt0 (VTrTopCtx_0 (g := empty_context) (g2 := empty_context) eq_refl eq_refl Hctx0) Htt0_tr)
    as [_ Htt1_tr].
  destruct (VTrExpr_inv_sort Htt1_tr) as [u' [_ [_ Heq_u]]].
  destruct (Hic_b' 0 empty_context vl_empty (ctx_top_closed_0 (g := empty_context) eq_refl)
              Hsc_b (VTrTopCtx_0 (g := empty_context) (g2 := empty_context) eq_refl eq_refl Hctx0))
    as [Hsc_bt [val' [bt' [Hval_tr [Hbt_tr Hval_bt]]]]].
  pose proof (Hdeq eq_refl 0 empty_context vl_empty bt' ty'
                (ctx_top_closed_0 (g := empty_context) eq_refl) Hsc_bt Hsc_t
                (VTrTopCtx_0 (g := empty_context) (g2 := empty_context) eq_refl eq_refl Hctx0) Hbt_tr Hty_tr) as Hbt_ty.
  exists a4, c4; split_and;
    [ eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption | exact Hst4 |].
  exists val', ty', u'; split_and.
  - eapply VTrExpr_expr_eqb_transfer; [exact Hbc_eq | exact Hval_tr].
  - eapply VTrExpr_expr_eqb_transfer; [exact Htyc_eq | exact Hty_tr].
  - eapply VHasType_conv_U; [exact Hwf | exact Hinj | exact I | exact Hty_tt | apply VIsDefEqU_symm; exact Heq_u].
  - eapply VHasType_conv_U; [exact Hwf | exact Hinj | exact I | exact Hval_bt | exact Hbt_ty].
Qed.

Lemma c_input_proposition_sound env venv ps lookup cfg nat_r str_r bool_r budget
    arena carena root sty amap cmap st st' :
  arena_ok arena ->
  carena_matches amap arena carena ->
  scope_ref (arena_scope arena) root = Accept sty ->
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_input_proposition lookup cfg env nat_r str_r bool_r budget ps arena carena root st = (Accept tt, st') ->
  exists amap' cmap',
    amap_extends amap amap' /\
    cmap_extends cmap cmap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
    exists ty',
      VTrExpr env venv ps vl_empty (scope_expr sty) ty' /\
      VHasType venv (List.length ps) [] ty' (VSort VLZero).
Proof.
  intros Haok Hmat Hsty Hst Hprop.
  pose proof (css_env_sound Hst) as Hves.
  pose proof (ves_wf Hves) as Hwf.
  pose proof (ves_inj Hves) as Hinj.
  unfold c_input_proposition, c_bind, c_pure, c_ret in Hprop.
  destruct (c_run_dag_infer lookup cfg env nat_r str_r bool_r budget ps arena carena root st)
    as [[inf| |] st1] eqn:Hinf; try discriminate.
  destruct (c_run_dag_infer_sound Haok Hmat Hst Hinf)
    as [ce [a1 [c1 [Hce [Ha1 [Hc1 [Hst1 [Hwinf Hic]]]]]]]].
  destruct (carena_ref_matches Hmat Hce) as [_ [se0 [Hse0 Hce_se]]].
  pose proof (scope_ref_det Hsty Hse0); subst se0.
  destruct (c_whnf_top lookup cfg env nat_r str_r bool_r ps empty_c_context inf st1)
    as [[red| |] st2] eqn:Hred; try discriminate.
  destruct (c_whnf_top_sound Hst1 (@c_ctx_wf_empty env venv ps _ _ (css_cmap_empty Hst1)) Hwinf Hred)
    as [a2 [c2 [Ha2 [Hc2 [Hst2 [_ Hws_red]]]]]].
  destruct red as [| | |? u0| | | | | | | |]; try discriminate.
  destruct (c_is_prop_level (fc_rec_depth cfg) u0) as [[|]| |] eqn:Hz; try discriminate.
  inversion Hprop; subst st2; clear Hprop.
  destruct Hic as [Hsc_ce Hic'].
  pose proof (VTrCtx_empty env venv ps) as Hctx0.
  destruct (Hic' 0 empty_context vl_empty (ctx_top_closed_0 (g := empty_context) eq_refl)
              Hsc_ce (VTrTopCtx_0 (g := empty_context) (g2 := empty_context) eq_refl eq_refl Hctx0))
    as [Hsc_inf [ty' [inf' [Hty_tr [Hinf_tr Hty_inf]]]]].
  destruct (Hws_red 0 empty_context vl_empty inf' (ctx_top_closed_0 (g := empty_context) eq_refl)
              Hsc_inf (VTrTopCtx_0 (g := empty_context) (g2 := empty_context) eq_refl eq_refl Hctx0) Hinf_tr)
    as [_ Hred_tr].
  destruct (VTrExpr_inv_sort Hred_tr) as [u' [Hu [Hu_wf Heq_u]]].
  assert (Hty_u : VHasType venv (List.length ps) [] ty' (VSort u'))
    by (eapply VHasType_conv_U; [exact Hwf | exact Hinj | exact I | exact Hty_inf | apply VIsDefEqU_symm; exact Heq_u]).
  exists a2, c2; split_and;
    [ eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption | exact Hst2 |].
  exists ty'; split; [eapply VTrExpr_expr_eqb_transfer; [exact Hce_se | exact Hty_tr] |].
  eapply VDF_defeqDF;
    [ eapply VDF_sortDF; [exact Hu_wf | exact I | exact (c_is_prop_level_sound Hu Hz)]
    | exact Hty_u ].
Qed.

Theorem c_admit_dag_delta_sound lookup cfg env venv nat_r str_r bool_r
    kind budget n ps rows tr br added :
  VEnvSound env venv ->
  VEnvNamesAligned env venv ->
  (forall nm, lookup nm = find_decl nm env) ->
  nat_r = Checker.core_nat_ready env ->
  str_r = Checker.core_string_ready env ->
  bool_r = Checker.core_bool_ready env ->
  c_admit_dag_delta lookup cfg env nat_r str_r bool_r kind budget n ps rows tr br = Accept added ->
  exists d ci venv',
    added = [d] /\
    find_decl (decl_name d) env = None /\
    vc_uvars ci = List.length (decl_params d) /\
    VTrExpr (d :: env) venv' (decl_params d) vl_empty (decl_type d) (vc_type ci) /\
    VIsType venv' (vc_uvars ci) [] (vc_type ci) /\
    vclosed (vc_type ci) /\
    venv_ordered venv venv' /\
    VEnvWF venv' /\
    DefEqInjectivity venv' /\
    venv_constants venv' (decl_name d) = Some ci /\
    VEnvNamesAligned (d :: env) venv' /\
    match decl_kind_of d with
    | DDefinition | DTheorem | DOpaque | DPrimitive _ => True
    | _ => False
    end /\
    match decl_value d with
    | None => False
    | Some val =>
        exists val',
          VTrExpr (d :: env) venv' (decl_params d) vl_empty val val' /\
          VHasType venv' (vc_uvars ci) [] val' (vc_type ci) /\
          vclosed val' /\
          match decl_kind_of d with
          | DDefinition | DTheorem | DPrimitive _ =>
              venv_defeqs venv'
                {| vdf_uvars := vc_uvars ci;
                   vdf_lhs := VConst (decl_name d) (vlevel_params (vc_uvars ci));
                   vdf_rhs := val';
                   vdf_type := vc_type ci |}
          | _ => venv_defeqs venv' = venv_defeqs venv
          end
    end.
Proof.
  intros Hves Halign Hlk Hnr Hsr Hbr Hadm.
  pose proof (ves_wf Hves) as Hwf.
  pose proof (VEnvWF_closed Hwf) as Hcl.
  pose proof (ves_inj Hves) as Hinj.
  unfold c_admit_dag_delta in Hadm.
  destruct (fc_rec_depth cfg) as [|depth] eqn:Edepth; [discriminate |].
  destruct (arena_build empty_arena rows) as [arena| |] eqn:Har; cbn [bind] in Hadm; try discriminate.
  destruct (c_arena_build_hc nat_r str_r (PositiveMap.empty cexpr) rows empty_hc_store)
    as [[carena hc0]| |] eqn:Hcar; cbn [bind] in Hadm; try discriminate.
  destruct (scope_ref (arena_scope arena) tr) as [sty| |] eqn:Hsty; cbn [bind] in Hadm; try discriminate.
  destruct (scope_ref (arena_scope arena) br) as [sbody| |] eqn:Hsbody; cbn [bind] in Hadm; try discriminate.
  destruct (c_arena_ref carena tr) as [ty_c| |] eqn:Htyc; cbn [bind] in Hadm; try discriminate.
  pose proof (arena_build_ok rows empty_arena_ok Har) as Haok.
  destruct (c_arena_build_hc_sound (nat_r := nat_r) (str_r := str_r) hc_wf_empty carena_matches_empty Har Hcar) as [amap0 [_ [Hhc0 Hmat0]]].
  pose proof (initial_checker_state_sound ps Hves Hlk Hnr Hsr Hbr Hhc0) as Hst0.
  assert (Hbuild_env : forall hints dk (Hdk : match dk with DDefinition | DTheorem | DOpaque | DPrimitive _ => True | _ => False end),
    find_decl n env = None ->
    forall ty' u' val',
      VTrExpr env venv ps vl_empty (scope_expr sty) ty' ->
      VHasType venv (List.length ps) [] ty' (VSort u') ->
      VConstantWF venv {| vc_uvars := List.length ps; vc_type := ty' |} ->
      VTrExpr env venv ps vl_empty (scope_expr sbody) val' ->
      VHasType venv (List.length ps) [] val' ty' ->
      let d := {| decl_hints := hints; decl_name := n; decl_params := ps;
                  decl_type := scope_expr sty; decl_value := Some (scope_expr sbody);
                  decl_kind_of := dk |} in
      exists ci venv',
        [d] = [d] /\
        find_decl (decl_name d) env = None /\
        vc_uvars ci = List.length (decl_params d) /\
        VTrExpr (d :: env) venv' (decl_params d) vl_empty (decl_type d) (vc_type ci) /\
        VIsType venv' (vc_uvars ci) [] (vc_type ci) /\
        vclosed (vc_type ci) /\
        venv_ordered venv venv' /\
        VEnvWF venv' /\
        DefEqInjectivity venv' /\
        venv_constants venv' (decl_name d) = Some ci /\
        VEnvNamesAligned (d :: env) venv' /\
        match decl_kind_of d with
        | DDefinition | DTheorem | DOpaque | DPrimitive _ => True
        | _ => False
        end /\
        exists val0',
          VTrExpr (d :: env) venv' (decl_params d) vl_empty (scope_expr sbody) val0' /\
          VHasType venv' (vc_uvars ci) [] val0' (vc_type ci) /\
          vclosed val0' /\
          match decl_kind_of d with
          | DDefinition | DTheorem | DPrimitive _ =>
              venv_defeqs venv'
                {| vdf_uvars := vc_uvars ci;
                   vdf_lhs := VConst (decl_name d) (vlevel_params (vc_uvars ci));
                   vdf_rhs := val0';
                   vdf_type := vc_type ci |}
          | _ => venv_defeqs venv' = venv_defeqs venv
          end).
  { intros hints dk Hdk Hfresh ty' u' val' Hty_tr Hty_u Hcwf Hval_tr Hval_ty d.
    pose proof (Halign n Hfresh) as Hnone.
    set (ci := {| vc_uvars := List.length ps; vc_type := ty' |}).
    destruct (venv_add_const_exists ci Hnone) as [venv1 [Hadd1 [Hord1 Hc1]]].
    assert (Hwf1 : VEnvWF venv1) by (eapply VEnvWF_add_const; eassumption).
    assert (Hinj1 : DefEqInjectivity venv1)
      by (eapply DefEqInjectivity_add_const; [exact Hwf | exact Hinj | exact Hcwf | exact Hadd1]).
    assert (Hother1 : forall m, m <> n -> venv_constants venv1 m = venv_constants venv m).
    { intros m Hneq. unfold venv_add_const in Hadd1; rewrite Hnone in Hadd1; inversion Hadd1; subst venv1; simpl.
      destruct (name_eqb m n) eqn:Emn; [apply name_eqb_eq in Emn; contradiction | reflexivity]. }
    assert (Halign1 : VEnvNamesAligned (d :: env) venv1).
    { intros m Hm; simpl in Hm.
      destruct (name_eqb m n) eqn:Emn; [discriminate |].
      rewrite Hother1 by (intro Heq; subst; rewrite name_eqb_refl in Emn; discriminate).
      exact (Halign m Hm). }
    assert (Hval_ty1 : VHasType venv1 (List.length ps) [] val' ty')
      by (eapply VEnvOrdered_preserve_VHasType; [exact Hord1 | exact Hval_ty]).
    assert (Hval_cl : vclosed val')
      by (destruct (VIsDefEq_closedN Hcl Hval_ty (I : VCtxClosed [])) as [Hv _]; exact Hv).
    pose proof (@env_extends_cons_fresh env d Hfresh) as Hext.
    destruct dk; try contradiction.
    - (* DDefinition *)
      set (dv := {| vdv_const := {| vcv_name := n; vcv_const := ci |}; vdv_value := val' |}).
      assert (Hdfwf : VDefEqWF venv1 (vdef_to_defeq dv))
        by (apply VDefValWF_to_VDefEqWF; [exact Hwf1 | exact Hc1 | exact Hval_ty1]).
      set (venv2 := venv_add_defeq venv1 (vdef_to_defeq dv)).
      assert (Hord12 : venv_ordered venv1 venv2) by (apply venv_add_defeq_ordered).
      assert (Hord2 : venv_ordered venv venv2) by (eapply venv_ordered_trans; eassumption).
      assert (Hwf2 : VEnvWF venv2) by (eapply VEnvWF_add_defeq; [exact Hwf1 | exact Hdfwf]).
      assert (Hinj2 : DefEqInjectivity venv2)
        by (eapply DefEqInjectivity_add_def; [exact Hwf | exact Hinj | exact Hval_ty | exact Hadd1]).
      exists ci, venv2; split_and;
        [ reflexivity | exact Hfresh | reflexivity
        | eapply VTrExpr_extend_env; [exact Hext | exact Hord2 | exact Hty_tr]
        | exists u'; eapply VEnvOrdered_preserve_VHasType; [exact Hord2 | exact Hty_u]
        | exact (proj2 Hcwf) | exact Hord2 | exact Hwf2 | exact Hinj2 | exact Hc1 | exact Halign1 | exact I |].
      exists val'; split_and;
        [ eapply VTrExpr_extend_env; [exact Hext | exact Hord2 | exact Hval_tr]
        | eapply VEnvOrdered_preserve_VHasType; [exact Hord12 | exact Hval_ty1]
        | exact Hval_cl | left; reflexivity ].
    - (* DTheorem *)
      set (dv := {| vdv_const := {| vcv_name := n; vcv_const := ci |}; vdv_value := val' |}).
      assert (Hdfwf : VDefEqWF venv1 (vdef_to_defeq dv))
        by (apply VDefValWF_to_VDefEqWF; [exact Hwf1 | exact Hc1 | exact Hval_ty1]).
      set (venv2 := venv_add_defeq venv1 (vdef_to_defeq dv)).
      assert (Hord12 : venv_ordered venv1 venv2) by (apply venv_add_defeq_ordered).
      assert (Hord2 : venv_ordered venv venv2) by (eapply venv_ordered_trans; eassumption).
      assert (Hwf2 : VEnvWF venv2) by (eapply VEnvWF_add_defeq; [exact Hwf1 | exact Hdfwf]).
      assert (Hinj2 : DefEqInjectivity venv2)
        by (eapply DefEqInjectivity_add_def; [exact Hwf | exact Hinj | exact Hval_ty | exact Hadd1]).
      exists ci, venv2; split_and;
        [ reflexivity | exact Hfresh | reflexivity
        | eapply VTrExpr_extend_env; [exact Hext | exact Hord2 | exact Hty_tr]
        | exists u'; eapply VEnvOrdered_preserve_VHasType; [exact Hord2 | exact Hty_u]
        | exact (proj2 Hcwf) | exact Hord2 | exact Hwf2 | exact Hinj2 | exact Hc1 | exact Halign1 | exact I |].
      exists val'; split_and;
        [ eapply VTrExpr_extend_env; [exact Hext | exact Hord2 | exact Hval_tr]
        | eapply VEnvOrdered_preserve_VHasType; [exact Hord12 | exact Hval_ty1]
        | exact Hval_cl | left; reflexivity ].
    - (* DOpaque *)
      exists ci, venv1; split_and;
        [ reflexivity | exact Hfresh | reflexivity
        | eapply VTrExpr_extend_env; [exact Hext | exact Hord1 | exact Hty_tr]
        | exists u'; eapply VEnvOrdered_preserve_VHasType; [exact Hord1 | exact Hty_u]
        | exact (proj2 Hcwf) | exact Hord1 | exact Hwf1 | exact Hinj1 | exact Hc1 | exact Halign1 | exact I |].
      exists val'; split_and;
        [ eapply VTrExpr_extend_env; [exact Hext | exact Hord1 | exact Hval_tr]
        | exact Hval_ty1 | exact Hval_cl
        | unfold venv_add_const in Hadd1; rewrite Hnone in Hadd1; inversion Hadd1; reflexivity ].
    - (* DPrimitive *)
      set (dv := {| vdv_const := {| vcv_name := n; vcv_const := ci |}; vdv_value := val' |}).
      assert (Hdfwf : VDefEqWF venv1 (vdef_to_defeq dv))
        by (apply VDefValWF_to_VDefEqWF; [exact Hwf1 | exact Hc1 | exact Hval_ty1]).
      set (venv2 := venv_add_defeq venv1 (vdef_to_defeq dv)).
      assert (Hord12 : venv_ordered venv1 venv2) by (apply venv_add_defeq_ordered).
      assert (Hord2 : venv_ordered venv venv2) by (eapply venv_ordered_trans; eassumption).
      assert (Hwf2 : VEnvWF venv2) by (eapply VEnvWF_add_defeq; [exact Hwf1 | exact Hdfwf]).
      assert (Hinj2 : DefEqInjectivity venv2)
        by (eapply DefEqInjectivity_add_def; [exact Hwf | exact Hinj | exact Hval_ty | exact Hadd1]).
      exists ci, venv2; split_and;
        [ reflexivity | exact Hfresh | reflexivity
        | eapply VTrExpr_extend_env; [exact Hext | exact Hord2 | exact Hty_tr]
        | exists u'; eapply VEnvOrdered_preserve_VHasType; [exact Hord2 | exact Hty_u]
        | exact (proj2 Hcwf) | exact Hord2 | exact Hwf2 | exact Hinj2 | exact Hc1 | exact Halign1 | exact I |].
      exists val'; split_and;
        [ eapply VTrExpr_extend_env; [exact Hext | exact Hord2 | exact Hval_tr]
        | eapply VEnvOrdered_preserve_VHasType; [exact Hord12 | exact Hval_ty1]
        | exact Hval_cl | left; reflexivity ]. }
  destruct kind as [hints | |]; cbv zeta in Hadm; unfold c_bind, c_pure, c_ret in Hadm.
  - (* DagDefinition hints *)
    destruct (c_input_header lookup cfg env nat_r str_r bool_r budget n ps arena carena tr sty (initial_checker_state hc0))
      as [[[]| |] st1] eqn:Hhdr; cbn [fst bind] in Hadm; try discriminate.
    destruct (c_input_header_sound Haok Hmat0 Hsty Hst0 Hhdr)
      as [a1 [c1 [Ha1 [Hc1 [Hst1 [Hfresh [_ [_ [ty' [u' [Hty_tr [Hty_u Hcwf]]]]]]]]]]]].
    destruct (N.leb (scope_need sbody) 0%N); cbn [fst bind require] in Hadm; try discriminate.
    assert (Hmat1 : carena_matches a1 arena carena)
      by (eapply carena_matches_mono; [exact Ha1 | intros ? ? H; exact H | exact Hmat0]).
    destruct (c_input_check lookup cfg env nat_r str_r bool_r budget ps arena carena tr br ty_c st1)
      as [[[]| |] st2] eqn:Hchk; cbn [fst bind] in Hadm; try discriminate.
    destruct (c_input_check_sound Haok Hmat1 Hsty Hsbody Htyc Hst1 Hchk)
      as [_ [_ [_ [_ [_ [val' [ty2' [_ [Hval_tr [Hty2_tr [_ Hval_ty2]]]]]]]]]]].
    pose proof (VTrExpr_uniq Hves (VTrCtx_to_VLCtxWF (VTrCtx_empty env venv ps)) Hty2_tr Hty_tr) as Hty_eq.
    assert (Hval_ty : VHasType venv (List.length ps) [] val' ty')
      by (eapply VHasType_conv_U; [exact Hwf | exact Hinj | exact I | exact Hval_ty2 | exact Hty_eq]).
    destruct (classify_primitive (S depth) env n ps (scope_expr sty) (scope_expr sbody))
      as [[p|]| |] eqn:Hp; cbn [fst bind] in Hadm; try discriminate;
      inversion Hadm; subst added; clear Hadm.
    + destruct (Hbuild_env hints (DPrimitive p) I Hfresh ty' u' val' Hty_tr Hty_u Hcwf Hval_tr Hval_ty)
        as [ci [venv' Hres]].
      eexists _, ci, venv'; exact Hres.
    + destruct (Hbuild_env hints DDefinition I Hfresh ty' u' val' Hty_tr Hty_u Hcwf Hval_tr Hval_ty)
        as [ci [venv' Hres]].
      eexists _, ci, venv'; exact Hres.
  - (* DagTheorem *)
    destruct (name_mem n reserved_names); cbn [fst bind] in Hadm; [discriminate |].
    destruct (c_input_header lookup cfg env nat_r str_r bool_r budget n ps arena carena tr sty (initial_checker_state hc0))
      as [[[]| |] st1] eqn:Hhdr; cbn [fst bind] in Hadm; try discriminate.
    destruct (c_input_header_sound Haok Hmat0 Hsty Hst0 Hhdr)
      as [a1 [c1 [Ha1 [Hc1 [Hst1 [Hfresh [_ [_ [ty' [u' [Hty_tr [Hty_u Hcwf]]]]]]]]]]]].
    assert (Hmat1 : carena_matches a1 arena carena)
      by (eapply carena_matches_mono; [exact Ha1 | intros ? ? H; exact H | exact Hmat0]).
    destruct (c_input_proposition lookup cfg env nat_r str_r bool_r budget ps arena carena tr st1)
      as [[[]| |] st2] eqn:Hprop; cbn [fst bind] in Hadm; try discriminate.
    destruct (c_input_proposition_sound Haok Hmat1 Hsty Hst1 Hprop)
      as [a2 [c2 [Ha2 [Hc2 [Hst2 _]]]]].
    destruct (N.leb (scope_need sbody) 0%N); cbn [fst bind] in Hadm; try discriminate.
    assert (Hmat2 : carena_matches a2 arena carena)
      by (eapply carena_matches_mono; [exact Ha2 | intros ? ? H; exact H | exact Hmat1]).
    destruct (c_input_check lookup cfg env nat_r str_r bool_r budget ps arena carena tr br ty_c st2)
      as [[[]| |] st3] eqn:Hchk; cbn [fst bind] in Hadm; try discriminate.
    destruct (c_input_check_sound Haok Hmat2 Hsty Hsbody Htyc Hst2 Hchk)
      as [_ [_ [_ [_ [_ [val' [ty2' [_ [Hval_tr [Hty2_tr [_ Hval_ty2]]]]]]]]]]].
    pose proof (VTrExpr_uniq Hves (VTrCtx_to_VLCtxWF (VTrCtx_empty env venv ps)) Hty2_tr Hty_tr) as Hty_eq.
    assert (Hval_ty : VHasType venv (List.length ps) [] val' ty')
      by (eapply VHasType_conv_U; [exact Hwf | exact Hinj | exact I | exact Hval_ty2 | exact Hty_eq]).
    inversion Hadm; subst added; clear Hadm.
    destruct (Hbuild_env HintOpaque DTheorem I Hfresh ty' u' val' Hty_tr Hty_u Hcwf Hval_tr Hval_ty)
      as [ci [venv' Hres]].
    eexists _, ci, venv'; exact Hres.
  - (* DagOpaque *)
    destruct (name_mem n reserved_names); cbn [fst bind] in Hadm; [discriminate |].
    destruct (c_input_header lookup cfg env nat_r str_r bool_r budget n ps arena carena tr sty (initial_checker_state hc0))
      as [[[]| |] st1] eqn:Hhdr; cbn [fst bind] in Hadm; try discriminate.
    destruct (c_input_header_sound Haok Hmat0 Hsty Hst0 Hhdr)
      as [a1 [c1 [Ha1 [Hc1 [Hst1 [Hfresh [_ [_ [ty' [u' [Hty_tr [Hty_u Hcwf]]]]]]]]]]]].
    destruct (N.leb (scope_need sbody) 0%N); cbn [fst bind] in Hadm; try discriminate.
    assert (Hmat1 : carena_matches a1 arena carena)
      by (eapply carena_matches_mono; [exact Ha1 | intros ? ? H; exact H | exact Hmat0]).
    destruct (c_input_check lookup cfg env nat_r str_r bool_r budget ps arena carena tr br ty_c st1)
      as [[[]| |] st2] eqn:Hchk; cbn [fst bind] in Hadm; try discriminate.
    destruct (c_input_check_sound Haok Hmat1 Hsty Hsbody Htyc Hst1 Hchk)
      as [_ [_ [_ [_ [_ [val' [ty2' [_ [Hval_tr [Hty2_tr [_ Hval_ty2]]]]]]]]]]].
    pose proof (VTrExpr_uniq Hves (VTrCtx_to_VLCtxWF (VTrCtx_empty env venv ps)) Hty2_tr Hty_tr) as Hty_eq.
    assert (Hval_ty : VHasType venv (List.length ps) [] val' ty')
      by (eapply VHasType_conv_U; [exact Hwf | exact Hinj | exact I | exact Hval_ty2 | exact Hty_eq]).
    inversion Hadm; subst added; clear Hadm.
    destruct (Hbuild_env HintOpaque DOpaque I Hfresh ty' u' val' Hty_tr Hty_u Hcwf Hval_tr Hval_ty)
      as [ci [venv' Hres]].
    eexists _, ci, venv'; exact Hres.
Qed.

Theorem c_admit_dag_delta_pure_sound lookup cfg env venv nat_r str_r bool_r
    kind budget n ps rows tr br added :
  PureConstEnv env ->
  VEnvSound env venv ->
  VEnvNamesAligned env venv ->
  (forall nm, lookup nm = find_decl nm env) ->
  nat_r = Checker.core_nat_ready env ->
  str_r = Checker.core_string_ready env ->
  bool_r = Checker.core_bool_ready env ->
  c_admit_dag_delta lookup cfg env nat_r str_r bool_r kind budget n ps rows tr br = Accept added ->
  exists venv',
    PureConstEnv (added ++ env) /\
    venv_ordered venv venv' /\
    VEnvWF venv' /\
    VEnvNamesAligned (added ++ env) venv' /\
    VEnvSound (added ++ env) venv'.
Proof.
  intros Hpure Hves Halign Hlk Hnr Hsr Hbr Hadm.
  destruct (c_admit_dag_delta_sound Hves Halign Hlk Hnr Hsr Hbr Hadm)
    as [d [ci [venv' [Hadd [Hfresh [Huv [Hty_tr [Hty_is [Hty_cl [Hord [Hwf' [Hinj' [Hc' [Halign' [Hdk Hval]]]]]]]]]]]]]]].
  subst added; simpl.
  assert (Hkind_pure :
    match decl_kind_of d with
    | DAssumption | DDefinition | DTheorem | DOpaque | DPrimitive _
    | DUnsupported | DUnsafe _ | DPartial => True
    | _ => False
    end) by (destruct (decl_kind_of d); try contradiction; exact I).
  assert (Hpure' : PureConstEnv (d :: env)).
  { intros n0 d0 Hf0; simpl in Hf0.
    destruct (name_eqb n0 (decl_name d)); [inversion Hf0; subst d0; exact Hkind_pure | exact (Hpure _ _ Hf0)]. }
  assert (Hext : env_extends env (d :: env)) by (exact (@env_extends_cons_fresh env d Hfresh)).
  exists venv'; split_and; try assumption.
  constructor;
    try exact Hwf';
    try exact Hinj';
    try (apply PureConstEnv_prims; exact Hpure').
  - intros U G ind1 ind2 i1 i2 us1 us2 a1 a2 _ Hi1.
    rewrite PureConstEnv_no_ind in Hi1 by exact Hpure'; discriminate.
  - intros n0 d0 Hf0; simpl in Hf0.
    destruct (name_eqb n0 (decl_name d)) eqn:En.
    + apply name_eqb_eq in En; subst n0; inversion Hf0; subst d0; clear Hf0.
      destruct (decl_kind_of d); try exact I; exists ci; split_and; assumption.
    + pose proof (ves_constants Hves Hf0) as Hc0.
      destruct (decl_kind_of d0); try exact I;
        (destruct Hc0 as [ci0 [Hci0 [Huv0 [Ht0 [His0 Hcl0]]]]];
         exists ci0; split_and;
         [ exact (venv_ord_const Hord Hci0)
         | exact Huv0
         | eapply VTrExpr_extend_env; [exact Hext | exact Hord | exact Ht0]
         | eapply VEnvOrdered_preserve_VIsType; [exact Hord | exact His0]
         | exact Hcl0 ]).
  - intros n0 d0 val0 Hf0 Hk0 Hv0; simpl in Hf0.
    destruct (name_eqb n0 (decl_name d)) eqn:En.
    + apply name_eqb_eq in En; subst n0; inversion Hf0; subst d0; clear Hf0.
      rewrite Hv0 in Hval.
      destruct (decl_kind_of d); try contradiction;
        destruct Hval as [val' [Hvt [_ [Hvc Hdf]]]];
        exists ci, val'; split_and; assumption.
    + destruct (ves_delta Hves Hf0 Hk0 Hv0) as [ci0 [val' [Hci0 [Huv0 [Hvt [Hvc Hdf]]]]]].
      exists ci0, val'; split_and;
        [ exact (venv_ord_const Hord Hci0)
        | exact Huv0
        | eapply VTrExpr_extend_env; [exact Hext | exact Hord | exact Hvt]
        | exact Hvc
        | exact (venv_ord_defeq Hord Hdf) ].
  - intros U G n0 d0 cn cd us cus args rep idx fn a1 a2 _ Hf0 Hk0.
    specialize (Hpure' _ _ Hf0); destruct Hk0 as [[Hk0 _]|[Hk0 _]]; rewrite Hk0 in Hpure'; contradiction.
  - intros U G rname d0 info rus args mj own cn ci0 cus fs rule rhs_v _ Hf0 Hk0.
    specialize (Hpure' _ _ Hf0); rewrite Hk0 in Hpure'; contradiction.
  - intros rname d0 info rule Hf0 Hk0.
    specialize (Hpure' _ _ Hf0); rewrite Hk0 in Hpure'; contradiction.
  - intros rname d0 info own oinfo ctor ci0 Hf0 Hk0.
    specialize (Hpure' _ _ Hf0); rewrite Hk0 in Hpure'; contradiction.
  - intros own info ctor c d0 idx Hi; rewrite PureConstEnv_no_ind in Hi by exact Hpure'; discriminate.
  - intros U G own info ctor c d0 idx us cus ps0 idxs fs fv sv _ Hi; rewrite PureConstEnv_no_ind in Hi by exact Hpure'; discriminate.
  - intros U G own info ctor c d0 ci_c idx us ps0 idxs sv usort typ fty mp _ Hi; rewrite PureConstEnv_no_ind in Hi by exact Hpure'; discriminate.
  - intros U G own info ctor c d0 us ps0 sv _ _ Hi; rewrite PureConstEnv_no_ind in Hi by exact Hpure'; discriminate.
  - intros U G cn ci0 cus args T _ Hc0; rewrite PureConstEnv_no_ctor in Hc0 by exact Hpure'; discriminate.
  - intros own info d_ind ctor c d_ctor Hf0 Hk0; specialize (Hpure' _ _ Hf0); rewrite Hk0 in Hpure'; contradiction.
  - intros U G own info us args usort _ Hi; rewrite PureConstEnv_no_ind in Hi by exact Hpure'; discriminate.
  - intros U G own info ctor c d0 us ps0 idxs T _ Hi; rewrite PureConstEnv_no_ind in Hi by exact Hpure'; discriminate.
  - intros U n0 k G G' own info T0 us args _ _ Hi; rewrite PureConstEnv_no_ind in Hi by exact Hpure'; discriminate.
Qed.

(* --- 7.4 Public Runtime Entry Points & Unified Stream Soundness --- *)

Theorem admit_batch_cached_unified_step_sound cfg (s next : runtime_state) venv req :
  unified_request req ->
  PureConstEnv (state_environment s) ->
  VEnvSound (state_environment s) venv ->
  VEnvNamesAligned (state_environment s) venv ->
  admit_batch_cached cfg s req = Accept next ->
  exists venv',
    PureConstEnv (state_environment next) /\
    venv_ordered venv venv' /\
    VEnvWF venv' /\
    VEnvNamesAligned (state_environment next) venv' /\
    VEnvSound (state_environment next) venv'.
Proof.
  intros Hreq Hpure Hves Halign Hadm.
  unfold admit_batch_cached in Hadm.
  destruct (cached_batch_delta cfg s req) as [added| |] eqn:Hdel; cbn [bind] in Hadm; try discriminate.
  inversion Hadm; subst next; clear Hadm.
  rewrite extend_state_environment.
  unfold cached_batch_delta in Hdel.
  destruct (fuel_config_nonzero cfg); [|discriminate].
  set (env := state_environment s) in *.
  destruct req as [kind budget n ps rows tr br | inp | qn qps qty qk | types ctors recs | inps];
    try contradiction.
  - (* BatchDag — verified directly through CachedChecker's hash-consed DAG engine! *)
    pose proof (state_lookup_correct s) as Hlk.
    pose proof (core_nat_ready_refines (fun nm _ => state_lookup s nm) env Hlk) as Hnr.
    pose proof (core_string_ready_refines (fun nm _ => state_lookup s nm) env Hlk) as Hsr.
    pose proof (core_bool_ready_refines (fun nm _ => state_lookup s nm) env Hlk) as Hbr.
    exact (c_admit_dag_delta_pure_sound Hpure Hves Halign Hlk Hnr Hsr Hbr Hdel).
  - (* BatchOrdinary *)
    pose proof (@single_delta_exact _ _ (extended_single (fc_rec_depth cfg) env inp)) as Hex.
    rewrite Hdel in Hex; cbn [attach_prefix result_map bind] in Hex; symmetry in Hex.
    destruct inp as [n ps ty [|] | hints n ps ty val [| |] | n ps ty body | n ps ty val [|] |].
    + destruct (admit_extended_restricted_pure_step (input := InputAxiom n ps ty true) Hpure Hves Halign I Hex)
        as [Hp1 [Ho1 [Hw1 [Hs1 Ha1]]]].
      exists venv; split_and; assumption.
    + exact (VEnvSound_pure_admit Hpure Hves Halign Hex).
    + exact (VEnvSound_pure_admit Hpure Hves Halign Hex).
    + destruct (admit_extended_restricted_pure_step (input := InputDefinition hints n ps ty val InputPartial) Hpure Hves Halign I Hex)
        as [Hp1 [Ho1 [Hw1 [Hs1 Ha1]]]].
      exists venv; split_and; assumption.
    + destruct (admit_extended_restricted_pure_step (input := InputDefinition hints n ps ty val InputUnsafe) Hpure Hves Halign I Hex)
        as [Hp1 [Ho1 [Hw1 [Hs1 Ha1]]]].
      exists venv; split_and; assumption.
    + exact (VEnvSound_pure_admit Hpure Hves Halign Hex).
    + destruct (admit_extended_restricted_pure_step (input := InputOpaque n ps ty val true) Hpure Hves Halign I Hex)
        as [Hp1 [Ho1 [Hw1 [Hs1 Ha1]]]].
      exists venv; split_and; assumption.
    + exact (VEnvSound_pure_admit Hpure Hves Halign Hex).
    + simpl in Hex; discriminate.
  - (* BatchInductive unsafe *)
    pose proof (inductive_delta_exact (fc_rec_depth cfg) env types ctors recs) as Hex.
    rewrite Hdel in Hex; cbn [attach_prefix result_map bind] in Hex; symmetry in Hex.
    destruct (admit_inductive_extended_unsafe_sound Hves Hreq Hex) as [Hwf1 [Hves1 [gen [Hgen_eq Hgen]]]].
    exists venv; split_and; [| apply venv_ordered_refl | exact Hwf1 | | exact Hves1].
    + intros m d0 Hf; rewrite Hgen_eq in Hf.
      clear -Hpure Hgen Hf.
      induction gen as [|a0 rest_a IHa]; simpl in Hf; [exact (Hpure _ _ Hf) |].
      inversion Hgen as [|? ? [_ Ha_k] Hrest_a]; subst.
      destruct (name_eqb m (decl_name a0));
        [inversion Hf; subst d0; destruct (decl_kind_of a0); try contradiction; exact I | exact (IHa Hrest_a Hf)].
    + intros m Hm; rewrite Hgen_eq in Hm.
      clear -Halign Hm. induction gen as [|a0 rest_a IHa]; simpl in Hm; [exact (Halign m Hm) |].
      destruct (name_eqb m (decl_name a0)); [discriminate | exact (IHa Hm)].
  - (* BatchMutual *)
    pose proof (mutual_delta_exact (fc_rec_depth cfg) env inps) as Hex.
    rewrite Hdel in Hex; cbn [attach_prefix result_map bind] in Hex; symmetry in Hex.
    destruct (admit_mutual_sound Hves Hex) as [Hves1 Hwf1].
    assert (Hmut_info : exists gen,
      added ++ env = gen ++ env /\
      Forall (fun d => is_restricted_kind (decl_kind_of d)) gen).
    { unfold admit_mutual in Hex.
      destruct inps as [|i0 rs]; [discriminate |].
      destruct i0 as [|h0 n0 ps0 t0 v0 mode| | |]; try discriminate.
      cbn [bind require] in Hex.
      destruct (negb (safety_eqb mode InputSafe)) eqn:Hns; cbn [bind require] in Hex; [|discriminate].
      destruct (names_unique _) eqn:Hu; cbn [bind require] in Hex; [|discriminate].
      destruct (check_mutual_headers (fc_rec_depth cfg) (safety_environment mode env) ps0 mode _)
        as [phs| |] eqn:Hhdr; cbn [bind require] in Hex; try discriminate.
      destruct (check_mutual_values (fc_rec_depth cfg) (phs ++ safety_environment mode env) _)
        as [gen| |] eqn:Hvals; cbn [bind require] in Hex; try discriminate.
      inversion Hex as [Hgen_eq]; clear Hex.
      exists gen; split; [reflexivity |].
      pose proof (check_mutual_headers_names Hhdr) as Hha.
      clear -Hns Hha Hvals.
      revert gen Hvals Hha.
      generalize (InputDefinition h0 n0 ps0 t0 v0 mode :: rs) as xs.
      intros xs; induction xs as [|x xs IH]; intros gen Hv Hall; simpl in Hv.
      - inversion Hv; subst; constructor.
      - destruct x as [|h n q t v s0| | |]; try discriminate.
        inversion Hall as [|? ? Hhd Hhr]; subst; destruct Hhd as [Hsm _].
        destruct (check_value (fc_rec_depth cfg) _ q t v) as [[]| |]; simpl in Hv; try discriminate.
        destruct (check_mutual_values (fc_rec_depth cfg) _ xs) as [rg| |] eqn:Hrg; simpl in Hv; try discriminate.
        inversion Hv; subst; constructor; [| exact (IH rg eq_refl Hhr)].
        destruct s0; destruct mode; simpl in Hsm, Hns; try discriminate; exact I. }
    destruct Hmut_info as [gen [Hmid_eq Hgen_rk]].
    exists venv; split_and; [| apply venv_ordered_refl | exact Hwf1 | | exact Hves1].
    + intros m d0 Hf; rewrite Hmid_eq in Hf.
      clear -Hpure Hgen_rk Hf.
      induction gen as [|g0 gs IH]; simpl in Hf; [exact (Hpure _ _ Hf) |].
      inversion Hgen_rk as [|? ? Hrk Hrest]; subst.
      destruct (name_eqb m (decl_name g0));
        [inversion Hf; subst d0; destruct (decl_kind_of g0); try contradiction; exact I | exact (IH Hrest Hf)].
    + intros m Hm; rewrite Hmid_eq in Hm.
      clear -Halign Hm. induction gen as [|g0 gs IH]; simpl in Hm; [exact (Halign m Hm) |].
      destruct (name_eqb m (decl_name g0)); [discriminate | exact (IH Hm)].
Qed.

Theorem admit_batch_cached_quotient_sound cfg (s next : runtime_state) venv n ps ty kind :
  VEnvSound (state_environment s) venv ->
  admit_batch_cached cfg s (BatchQuotient n ps ty kind) = Accept next ->
  let generated := canonical_quotient kind in
  state_environment next = generated :: state_environment s /\
  find_decl n (state_environment s) = None /\
  n = decl_name generated /\
  List.length ps = List.length (decl_params generated) /\
  (exists ty' u',
     VTrExpr (state_environment s) venv ps vl_empty ty ty' /\
     VHasType venv (List.length ps) [] ty' (VSort u') /\
     VConstantWF venv {| vc_uvars := List.length ps; vc_type := ty' |}) /\
  (VQuotReady venv ->
     venv_constants venv q_name = None ->
     venv_constants venv q_mk_name = None ->
     venv_constants venv q_lift_name = None ->
     venv_constants venv q_ind_name = None ->
     exists venv_q,
       venv_add_quot venv = Some venv_q /\
       venv_ordered venv venv_q /\
       VEnvWF venv_q /\
       (forall U G u1 u2, VCtxWF venv_q U G -> VIsDefEqU venv_q U G (VSort u1) (VSort u2) -> vlevel_equiv u1 u2) /\
       (forall U G u A B, VCtxWF venv_q U G -> VIsDefEqU venv_q U G (VSort u) (VForallE A B) -> False) /\
       venv_constants venv_q q_name = Some quotConst /\
       venv_constants venv_q q_mk_name = Some quotMkConst /\
       venv_constants venv_q q_lift_name = Some quotLiftConst /\
       venv_constants venv_q q_ind_name = Some quotIndConst /\
       venv_defeqs venv_q quotDefEq).
Proof.
  intros Hves Hadm.
  unfold admit_batch_cached in Hadm.
  destruct (cached_batch_delta cfg s (BatchQuotient n ps ty kind)) as [added| |] eqn:Hdel;
    cbn [bind] in Hadm; try discriminate.
  inversion Hadm; subst next; clear Hadm.
  rewrite extend_state_environment.
  unfold cached_batch_delta in Hdel; destruct (fuel_config_nonzero cfg); [|discriminate].
  pose proof (@single_delta_exact _ _ (quotient_single (fc_rec_depth cfg) (state_environment s) n ps ty kind)) as Hex.
  rewrite Hdel in Hex; cbn [attach_prefix result_map bind] in Hex; symmetry in Hex.
  exact (admit_quotient_sound Hves Hex).
Qed.

Theorem cached_transaction_sound cfg (s s' : runtime_state) venv req res :
  PureConstEnv (state_environment s) ->
  VEnvSound (state_environment s) venv ->
  VEnvNamesAligned (state_environment s) venv ->
  cached_transaction cfg s req = (s', res) ->
  match res with
  | Accept tt =>
      unified_request req ->
      exists venv',
        PureConstEnv (state_environment s') /\
        venv_ordered venv venv' /\
        VEnvWF venv' /\
        VEnvNamesAligned (state_environment s') venv' /\
        VEnvSound (state_environment s') venv'
  | _ =>
      s' = s /\
      PureConstEnv (state_environment s') /\
      VEnvSound (state_environment s') venv /\
      VEnvWF venv /\
      VEnvNamesAligned (state_environment s') venv
  end.
Proof.
  intros Hpure Hves Halign Htx.
  unfold cached_transaction in Htx.
  destruct (admit_batch_cached cfg s req) as [nxt|reason|reason] eqn:Hadm;
    inversion Htx; subst; clear Htx.
  - intro Hreq. exact (admit_batch_cached_unified_step_sound Hreq Hpure Hves Halign Hadm).
  - split_and; [reflexivity | exact Hpure | exact Hves | exact (ves_wf Hves) | exact Halign].
  - split_and; [reflexivity | exact Hpure | exact Hves | exact (ves_wf Hves) | exact Halign].
Qed.

Fixpoint cached_stream (cfg : fuel_config) (s : runtime_state)
    (requests : list admission_batch) : result runtime_state :=
  match requests with
  | [] => Accept s
  | req :: rest =>
      mid <- admit_batch_cached cfg s req ;;
      cached_stream cfg mid rest
  end.

Theorem cached_stream_unified_sound cfg requests :
  Forall unified_request requests ->
  forall (s final : runtime_state) venv,
    PureConstEnv (state_environment s) ->
    VEnvSound (state_environment s) venv ->
    VEnvNamesAligned (state_environment s) venv ->
    cached_stream cfg s requests = Accept final ->
    exists venv',
      PureConstEnv (state_environment final) /\
      venv_ordered venv venv' /\
      VEnvWF venv' /\
      VEnvNamesAligned (state_environment final) venv' /\
      VEnvSound (state_environment final) venv'.
Proof.
  induction requests as [|req rest IH]; intros Hall s final venv Hpure Hves Halign Hstr;
    simpl in Hstr.
  - inversion Hstr; subst final.
    exists venv; split_and; [exact Hpure | apply venv_ordered_refl | exact (ves_wf Hves) | exact Halign | exact Hves].
  - inversion Hall as [|? ? Hreq Hrest]; subst.
    destruct (admit_batch_cached cfg s req) as [mid| |] eqn:Hstep; cbn [bind] in Hstr; try discriminate.
    destruct (admit_batch_cached_unified_step_sound Hreq Hpure Hves Halign Hstep)
      as [venv1 [Hp1 [Ho1 [Hw1 [Ha1 Hs1]]]]].
    destruct (IH Hrest mid final venv1 Hp1 Hs1 Ha1 Hstr)
      as [venv2 [Hp2 [Ho2 [Hw2 [Ha2 Hs2]]]]].
    exists venv2; split_and;
      [exact Hp2 | eapply venv_ordered_trans; eassumption | exact Hw2 | exact Ha2 | exact Hs2].
Qed.

Theorem cached_stream_unified_from_initial_sound cfg requests (final : runtime_state) :
  DefEqInjectivity venv_empty ->
  Forall unified_request requests ->
  cached_stream cfg initial_state requests = Accept final ->
  exists venv',
    VEnvWF venv' /\
    VEnvSound (state_environment final) venv'.
Proof.
  intros Hinj_empty Hall Hstr.
  destruct (cached_stream_unified_sound Hall (s := initial_state)
              PureConstEnv_empty (VEnvSound_empty Hinj_empty) VEnvNamesAligned_empty Hstr)
    as [venv' [_ [_ [Hwf' [_ Hves']]]]].
  exists venv'; split; assumption.
Qed.

Theorem cached_stream_from_initial_sound cfg requests (final : runtime_state) :
  DefEqInjectivity venv_empty ->
  Forall pure_request requests ->
  cached_stream cfg initial_state requests = Accept final ->
  exists venv',
    VEnvWF venv' /\
    VEnvSound (state_environment final) venv'.
Proof.
  intros Hinj_empty Hall Hstr.
  eapply cached_stream_unified_from_initial_sound; [exact Hinj_empty | | exact Hstr].
  eapply Forall_impl; [exact pure_request_unified | exact Hall].
Qed.

Print Assumptions c_infer_step_sound.
Print Assumptions c_defeq_step_sound.
Print Assumptions c_checker_mode_sound.
Print Assumptions c_dag_infer_sound.
Print Assumptions c_run_dag_infer_sound.
Print Assumptions c_admit_dag_delta_sound.
Print Assumptions c_admit_dag_delta_pure_sound.
Print Assumptions admit_batch_cached_unified_step_sound.
Print Assumptions admit_batch_cached_quotient_sound.
Print Assumptions cached_transaction_sound.
Print Assumptions cached_stream_unified_sound.
Print Assumptions cached_stream_unified_from_initial_sound.
Print Assumptions cached_stream_from_initial_sound.
