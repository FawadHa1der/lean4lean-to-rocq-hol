(* SPDX-License-Identifier: Apache-2.0
   Copyright 2026 Fawad Haider.

   Non-vacuity counterexample and constructive preservation of
   `l4_defeq_injectivity972` (`pattern_confluence972.ml`) across declaration
   extensions (direct 1-to-1 HOL Light port of `rocq/InjectivityPreservation.v`):
   1. Explicit counterexample `l4_not_all_venv_wf_defeq_injectivity976`:
      `~(!env. l4_venv_wf966 env ==> l4_defeq_injectivity972 env)` via a
      well-formed `L4VDefEq961` equating `L4VSort961 L4VLZero961` with
      `L4VForallE961 (L4VSort961 L4VLZero961) (L4VSort961 L4VLZero961)` at type
      `L4VSort961 (L4VLSucc961 L4VLZero961)`.
   2. Unconditional preservation `l4_defeq_injectivity_add_def976` of ALL 4
      fields of `l4_defeq_injectivity972` under `l4_venv_add_const971` +
      `l4_venv_add_defeq971 (l4_vdv_to_defeq971 dv)` via syntactic
      delta-unfolding `l4_vunfold_const976` and 1-step
      `l4_vhas_type_stratified_defeq970` stratified-depth alignment.
   3. Unconditional preservation `l4_defeq_injectivity_add_const976` of ALL 4
      fields of `l4_defeq_injectivity972` under `l4_venv_add_const971` via
      finite `L4VConst961` connected components, bottom context variables,
      `l4_vis_defeq_subst_df970`, and `l4_vis_defeq_eq_up_to_levels970`.
   4. Unconditional preservation of sort injectivity and sort/Pi disjointness
      under `l4_venv_add_quot971` via the identity-quotient syntactic
      interpretation (`l4_defeq_injectivity_add_quot_sort_inv976`,
      `l4_defeq_injectivity_add_quot_sort_forallE_inv976`).
   5. Inductive pure environment reachability `l4_venv_pure_wf976` implying
      `l4_defeq_injectivity972` from ONLY
      `l4_defeq_injectivity972 l4_venv_empty961`.

   Zero new axioms, zero unsound theorem constructors. *)

needs "hol/pattern_confluence972.ml";;
needs "hol/env_decl_theory971.ml";;

(* ========================================================================= *)
(* 1. Counterexample: l4_venv_wf966 Alone Does NOT Imply Injectivity         *)
(* ========================================================================= *)

let l4_bad_sort_forall_df976 = new_definition
 `l4_bad_sort_forall_df976 =
   L4VDefEq961 0
     (L4VSort961 L4VLZero961)
     (L4VForallE961 (L4VSort961 L4VLZero961) (L4VSort961 L4VLZero961))
     (L4VSort961 (L4VLSucc961 L4VLZero961))`;;

let l4_bad_sort_forall_df_wf976 = prove
 (`l4_vdefeq_wf966 l4_venv_empty961 l4_bad_sort_forall_df976`,
  REWRITE_TAC [l4_vdefeq_wf966;l4_bad_sort_forall_df976;
               l4_vdf_uvars961;l4_vdf_lhs961;l4_vdf_rhs961;l4_vdf_type961;
               l4_vclosedN961;l4_vhas_type961] THEN
  CONJ_TAC THENL
  [MATCH_MP_TAC l4_vis_defeq_sort961 THEN
   REWRITE_TAC [l4_vlevel_wf961;l4_vlevel_equiv_refl961];
   MATCH_MP_TAC l4_vis_defeq_conv961 THEN
   MAP_EVERY EXISTS_TAC
     [`L4VSort961 (L4VLIMax961 (L4VLSucc961 L4VLZero961) (L4VLSucc961 L4VLZero961))`;
      `L4VLSucc961 (L4VLIMax961 (L4VLSucc961 L4VLZero961) (L4VLSucc961 L4VLZero961))`] THEN
   CONJ_TAC THENL
   [MATCH_MP_TAC l4_vis_defeq_sort961 THEN
    REWRITE_TAC [l4_vlevel_wf961;l4_vlevel_equiv961;l4_vlevel_eval961;
                 l4_vlevel_imax_nat961] THEN
    ARITH_TAC;
    MATCH_MP_TAC l4_vis_defeq_forall961 THEN CONJ_TAC THEN
    MATCH_MP_TAC l4_vis_defeq_sort961 THEN
    REWRITE_TAC [l4_vlevel_wf961;l4_vlevel_equiv_refl961]]]);;

let l4_not_all_venv_wf_defeq_injectivity976 = prove
 (`~(!env. l4_venv_wf966 env ==> l4_defeq_injectivity972 env)`,
  DISCH_THEN (fun hall ->
    let env_bad = `l4_venv_add_defeq971 l4_venv_empty961 l4_bad_sort_forall_df976` in
    MP_TAC (SPEC env_bad hall)) THEN
  SUBGOAL_THEN
    `l4_venv_wf966 (l4_venv_add_defeq971 l4_venv_empty961 l4_bad_sort_forall_df976)`
    (fun th -> REWRITE_TAC [th]) THENL
  [MP_TAC (SPECL [`l4_venv_empty961`;`l4_bad_sort_forall_df976`] l4_venv_add_defeq_wf971) THEN
   SIMP_TAC [l4_venv_empty_wf966;l4_bad_sort_forall_df_wf976];
   ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC (SPECL
    [`l4_venv_add_defeq971 l4_venv_empty961 l4_bad_sort_forall_df976`;
     `0`;`[]:l4_vexpr961 list`;`L4VLZero961`;
     `L4VSort961 L4VLZero961`;`L4VSort961 L4VLZero961`]
    l4_vis_defeq_u_sort_forallE_inv972) THEN
  ASM_REWRITE_TAC [l4_vctx_wf966;l4_vis_defeq_u961] THEN
  EXISTS_TAC `L4VSort961 (L4VLSucc961 L4VLZero961)` THEN
  MP_TAC (SPECL
    [`l4_venv_add_defeq971 l4_venv_empty961 l4_bad_sort_forall_df976`;
     `0`;`[]:l4_vexpr961 list`;`l4_bad_sort_forall_df976`;`[]:l4_vlevel961 list`]
    l4_vis_defeq_extra961) THEN
  REWRITE_TAC [l4_venv_add_defeq_self971;ALL;LENGTH;
               l4_bad_sort_forall_df976;l4_vdf_uvars961;l4_vdf_lhs961;
               l4_vdf_rhs961;l4_vdf_type961;l4_vinstL961;l4_vlevel_inst961]);;

(* ========================================================================= *)
(* 2. Constant-Absence Invariant & Level-Parameter / Context Helpers         *)
(* ========================================================================= *)

let l4_vexpr_no_const976 = new_recursive_definition l4_vexpr_RECURSION961
 `(l4_vexpr_no_const976 c (L4VBVar961 i) <=> T) /\
  (l4_vexpr_no_const976 c (L4VSort961 u) <=> T) /\
  (l4_vexpr_no_const976 c (L4VConst961 c' ls) <=> ~(c' = c)) /\
  (l4_vexpr_no_const976 c (L4VApp961 f a) <=>
     l4_vexpr_no_const976 c f /\ l4_vexpr_no_const976 c a) /\
  (l4_vexpr_no_const976 c (L4VLam961 dom body) <=>
     l4_vexpr_no_const976 c dom /\ l4_vexpr_no_const976 c body) /\
  (l4_vexpr_no_const976 c (L4VForallE961 dom cod) <=>
     l4_vexpr_no_const976 c dom /\ l4_vexpr_no_const976 c cod)`;;

let l4_vexpr_no_const_vliftN976 = prove
 (`!e c n k. l4_vexpr_no_const976 c e ==> l4_vexpr_no_const976 c (l4_vliftN961 e n k)`,
  MATCH_MP_TAC l4_vexpr_INDUCT961 THEN
  REWRITE_TAC [l4_vexpr_no_const976;l4_vliftN961] THEN MESON_TAC []);;

let l4_vexpr_no_const_vlift976 = prove
 (`!e c. l4_vexpr_no_const976 c e ==> l4_vexpr_no_const976 c (l4_vlift961 e)`,
  REWRITE_TAC [l4_vlift961;l4_vexpr_no_const_vliftN976]);;

let l4_vexpr_no_const_vinst976 = prove
 (`!e c v k.
   l4_vexpr_no_const976 c e /\ l4_vexpr_no_const976 c v ==>
   l4_vexpr_no_const976 c (l4_vinst961 e v k)`,
  MATCH_MP_TAC l4_vexpr_INDUCT961 THEN
  REWRITE_TAC [l4_vexpr_no_const976;l4_vinst961;l4_vinst_var961] THEN
  REPEAT CONJ_TAC THENL
  [REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN
   REWRITE_TAC [l4_vexpr_no_const976] THEN MESON_TAC [l4_vexpr_no_const_vliftN976];
   MESON_TAC [];
   MESON_TAC [];
   MESON_TAC []]);;

let l4_vexpr_no_const_vinst0976 = prove
 (`!e c v.
   l4_vexpr_no_const976 c e /\ l4_vexpr_no_const976 c v ==>
   l4_vexpr_no_const976 c (l4_vinst0961 e v)`,
  REWRITE_TAC [l4_vinst0961;l4_vexpr_no_const_vinst976]);;

let l4_vexpr_no_const_vinstL976 = prove
 (`!e c ls. l4_vexpr_no_const976 c e ==> l4_vexpr_no_const976 c (l4_vinstL961 ls e)`,
  MATCH_MP_TAC l4_vexpr_INDUCT961 THEN
  REWRITE_TAC [l4_vexpr_no_const976;l4_vinstL961] THEN MESON_TAC []);;

let l4_vlookup_no_const976 = prove
 (`!g i ty.
   l4_vlookup961 g i ty ==>
   (!c. ALL (l4_vexpr_no_const976 c) g ==> l4_vexpr_no_const976 c ty)`,
  MATCH_MP_TAC l4_vlookup_INDUCT961 THEN
  REWRITE_TAC [ALL] THEN MESON_TAC [l4_vexpr_no_const_vlift976]);;

let l4_venv_no_const976 = new_definition
 `l4_venv_no_const976 env c <=>
   ~l4_venv_contains971 env c /\
   (!m ci. l4_venv_lookup_const961 env m ci ==> l4_vexpr_no_const976 c (l4_vc_type961 ci)) /\
   (!df. l4_venv_has_defeq961 env df ==>
      l4_vexpr_no_const976 c (l4_vdf_lhs961 df) /\
      l4_vexpr_no_const976 c (l4_vdf_rhs961 df) /\
      l4_vexpr_no_const976 c (l4_vdf_type961 df))`;;

let l4_vis_defeq_no_const_ind976 = prove
 (`!env uvars g e1 e2 ty.
   l4_vis_defeq961 env uvars g e1 e2 ty ==>
   (!c.
     l4_venv_no_const976 env c /\
     ALL (l4_vexpr_no_const976 c) g ==>
     l4_vexpr_no_const976 c e1 /\
     l4_vexpr_no_const976 c e2 /\
     l4_vexpr_no_const976 c ty)`,
  MATCH_MP_TAC l4_vis_defeq_INDUCT961 THEN REPEAT CONJ_TAC THENL
  [(* bvar *)
   REWRITE_TAC [l4_vexpr_no_const976] THEN MESON_TAC [l4_vlookup_no_const976];
   (* symm *)
   MESON_TAC [];
   (* trans *)
   MESON_TAC [];
   (* sort *)
   REWRITE_TAC [l4_vexpr_no_const976];
   (* const *)
   REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `c0:l4_name` THEN
   REWRITE_TAC [l4_venv_no_const976;l4_venv_contains971;l4_vexpr_no_const976] THEN
   STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC [];
    ASM_MESON_TAC [];
    MATCH_MP_TAC l4_vexpr_no_const_vinstL976 THEN ASM_MESON_TAC []];
   (* app *)
   REWRITE_TAC [l4_vexpr_no_const976] THEN MESON_TAC [l4_vexpr_no_const_vinst0976];
   (* lam *)
   REWRITE_TAC [l4_vexpr_no_const976;ALL] THEN MESON_TAC [];
   (* forall *)
   REWRITE_TAC [l4_vexpr_no_const976;ALL] THEN MESON_TAC [];
   (* conv *)
   MESON_TAC [];
   (* beta *)
   REWRITE_TAC [l4_vexpr_no_const976;ALL] THEN MESON_TAC [l4_vexpr_no_const_vinst0976];
   (* eta *)
   REWRITE_TAC [l4_vexpr_no_const976] THEN MESON_TAC [l4_vexpr_no_const_vlift976];
   (* proofIrrel *)
   MESON_TAC [];
   (* extra *)
   REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `c0:l4_name` THEN
   REWRITE_TAC [l4_venv_no_const976] THEN STRIP_TAC THEN
   REPEAT CONJ_TAC THEN MATCH_MP_TAC l4_vexpr_no_const_vinstL976 THEN ASM_MESON_TAC []]);;

let l4_vis_defeq_no_const976 = prove
 (`!env c uvars g e1 e2 ty.
   ~l4_venv_contains971 env c /\
   (!m ci. l4_venv_lookup_const961 env m ci ==> l4_vexpr_no_const976 c (l4_vc_type961 ci)) /\
   (!df. l4_venv_has_defeq961 env df ==>
      l4_vexpr_no_const976 c (l4_vdf_lhs961 df) /\
      l4_vexpr_no_const976 c (l4_vdf_rhs961 df) /\
      l4_vexpr_no_const976 c (l4_vdf_type961 df)) /\
   ALL (l4_vexpr_no_const976 c) g /\
   l4_vis_defeq961 env uvars g e1 e2 ty ==>
   l4_vexpr_no_const976 c e1 /\
   l4_vexpr_no_const976 c e2 /\
   l4_vexpr_no_const976 c ty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPECL [`env:l4_venv961`;`uvars:num`;`g:l4_vexpr961 list`;
                 `e1:l4_vexpr961`;`e2:l4_vexpr961`;`ty:l4_vexpr961`]
    l4_vis_defeq_no_const_ind976) THEN
  ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o SPEC `c:l4_name`) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [l4_venv_no_const976] THEN
  CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let l4_venv_wf_no_const_atom976 = prove
 (`!env. l4_venv_wf966 env ==> !c. ~l4_venv_contains971 env c ==> l4_venv_no_const976 env c`,
  MATCH_MP_TAC l4_venv_wf_STRONG_INDUCT966 THEN REPEAT CONJ_TAC THENL
  [REWRITE_TAC [l4_venv_no_const976;l4_venv_lookup_const961;l4_venv_has_defeq961;
                l4_venv_consts_list961;l4_venv_defeqs_list961;MEM];
   REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `c:l4_name` THEN DISCH_TAC THEN
   SUBGOAL_THEN `~l4_venv_contains971 (L4VEnv961 cs dfs) c` (LABEL_TAC "Hnc_prev") THENL
   [UNDISCH_TAC `~l4_venv_contains971 (L4VEnv961 (CONS (n,ci) cs) dfs) c` THEN
    REWRITE_TAC [l4_venv_contains971;l4_venv_lookup_const961;l4_venv_consts_list961;MEM] THEN
    MESON_TAC [];
    ALL_TAC] THEN
   SUBGOAL_THEN `l4_venv_no_const976 (L4VEnv961 cs dfs) c` (LABEL_TAC "Hvnc") THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
   SUBGOAL_THEN `l4_vexpr_no_const976 c (l4_vc_type961 ci)` (LABEL_TAC "Hci_nc") THENL
   [UNDISCH_TAC `l4_vconstant_wf966 (L4VEnv961 cs dfs) ci` THEN
    REWRITE_TAC [l4_vconstant_wf966;l4_vis_type961;l4_vhas_type961] THEN
    DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_TAC `u:l4_vlevel961`) (K ALL_TAC)) THEN
    MP_TAC (SPECL [`L4VEnv961 cs dfs`;`l4_vc_uvars961 ci`;`[]:l4_vexpr961 list`;
                   `l4_vc_type961 ci`;`l4_vc_type961 ci`;`L4VSort961 u`]
      l4_vis_defeq_no_const_ind976) THEN
    ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o SPEC `c:l4_name`) THEN
    ASM_SIMP_TAC [ALL];
    ALL_TAC] THEN
   USE_THEN "Hvnc" (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "Hlk_old") (LABEL_TAC "Hdf_old")) o REWRITE_RULE [l4_venv_no_const976]) THEN
   REWRITE_TAC [l4_venv_no_const976] THEN ASM_REWRITE_TAC [] THEN
   REWRITE_TAC [l4_venv_lookup_const961;l4_venv_has_defeq961;
                l4_venv_consts_list961;l4_venv_defeqs_list961;MEM;PAIR_EQ] THEN
   CONJ_TAC THENL
   [REPEAT STRIP_TAC THENL
    [ASM_REWRITE_TAC [];
     USE_THEN "Hlk_old" (MATCH_MP_TAC o REWRITE_RULE [l4_venv_lookup_const961;l4_venv_consts_list961]) THEN
     EXISTS_TAC `m:l4_name` THEN FIRST_ASSUM ACCEPT_TAC];
    USE_THEN "Hdf_old" (ACCEPT_TAC o REWRITE_RULE [l4_venv_has_defeq961;l4_venv_defeqs_list961])];
   REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `c:l4_name` THEN DISCH_TAC THEN
   SUBGOAL_THEN `~l4_venv_contains971 (L4VEnv961 cs dfs) c` (LABEL_TAC "Hnc_prev") THENL
   [UNDISCH_TAC `~l4_venv_contains971 (L4VEnv961 cs (CONS df dfs)) c` THEN
    REWRITE_TAC [l4_venv_contains971;l4_venv_lookup_const961;l4_venv_consts_list961];
    ALL_TAC] THEN
   SUBGOAL_THEN `l4_venv_no_const976 (L4VEnv961 cs dfs) c` (LABEL_TAC "Hvnc") THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
   SUBGOAL_THEN `l4_vexpr_no_const976 c (l4_vdf_lhs961 df) /\
                 l4_vexpr_no_const976 c (l4_vdf_rhs961 df) /\
                 l4_vexpr_no_const976 c (l4_vdf_type961 df)` (LABEL_TAC "Hdf_nc") THENL
   [UNDISCH_TAC `l4_vdefeq_wf966 (L4VEnv961 cs dfs) df` THEN
    REWRITE_TAC [l4_vdefeq_wf966;l4_vhas_type961] THEN
    DISCH_THEN (CONJUNCTS_THEN2 (LABEL_TAC "Hlhs") (LABEL_TAC "Hrhs")) THEN
    MP_TAC (SPECL [`L4VEnv961 cs dfs`;`l4_vdf_uvars961 df`;`[]:l4_vexpr961 list`;
                   `l4_vdf_lhs961 df`;`l4_vdf_lhs961 df`;`l4_vdf_type961 df`]
      l4_vis_defeq_no_const_ind976) THEN
    ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o SPEC `c:l4_name`) THEN
    MP_TAC (SPECL [`L4VEnv961 cs dfs`;`l4_vdf_uvars961 df`;`[]:l4_vexpr961 list`;
                   `l4_vdf_rhs961 df`;`l4_vdf_rhs961 df`;`l4_vdf_type961 df`]
      l4_vis_defeq_no_const_ind976) THEN
    ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o SPEC `c:l4_name`) THEN
    ASM_SIMP_TAC [ALL];
    ALL_TAC] THEN
   USE_THEN "Hvnc" (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "Hlk_old") (LABEL_TAC "Hdf_old")) o REWRITE_RULE [l4_venv_no_const976]) THEN
   REWRITE_TAC [l4_venv_no_const976] THEN ASM_REWRITE_TAC [] THEN
   REWRITE_TAC [l4_venv_lookup_const961;l4_venv_has_defeq961;
                l4_venv_consts_list961;l4_venv_defeqs_list961;MEM] THEN
   CONJ_TAC THENL
   [USE_THEN "Hlk_old" (ACCEPT_TAC o REWRITE_RULE [l4_venv_lookup_const961;l4_venv_consts_list961]);
    GEN_TAC THEN DISCH_THEN (DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THENL
    [USE_THEN "Hdf_nc" ACCEPT_TAC;
     USE_THEN "Hdf_old" (MATCH_MP_TAC o REWRITE_RULE [l4_venv_has_defeq961;l4_venv_defeqs_list961]) THEN
     FIRST_ASSUM ACCEPT_TAC]]]);;

let l4_venv_wf_no_const976 = prove
 (`!env. l4_venv_wf966 env ==>
   !c. ~l4_venv_contains971 env c ==>
     (!m ci. l4_venv_lookup_const961 env m ci ==> l4_vexpr_no_const976 c (l4_vc_type961 ci)) /\
     (!df. l4_venv_has_defeq961 env df ==>
        l4_vexpr_no_const976 c (l4_vdf_lhs961 df) /\
        l4_vexpr_no_const976 c (l4_vdf_rhs961 df) /\
        l4_vexpr_no_const976 c (l4_vdf_type961 df))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `c:l4_name` THEN DISCH_TAC THEN
  MP_TAC (SPEC `env:l4_venv961` l4_venv_wf_no_const_atom976) THEN
  ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o SPEC `c:l4_name`) THEN
  ASM_REWRITE_TAC [l4_venv_no_const976]);;

let l4_vis_defeq_no_const_wf976 = prove
 (`!env c uvars g e1 e2 ty.
   l4_venv_wf966 env /\
   ~l4_venv_contains971 env c /\
   ALL (l4_vexpr_no_const976 c) g /\
   l4_vis_defeq961 env uvars g e1 e2 ty ==>
   l4_vexpr_no_const976 c e1 /\
   l4_vexpr_no_const976 c e2 /\
   l4_vexpr_no_const976 c ty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC (SPECL [`env:l4_venv961`;`uvars:num`;`g:l4_vexpr961 list`;
                 `e1:l4_vexpr961`;`e2:l4_vexpr961`;`ty:l4_vexpr961`]
    l4_vis_defeq_no_const_ind976) THEN
  ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o SPEC `c:l4_name`) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC [l4_venv_wf_no_const_atom976]);;

let l4_vnth_level_el976 = prove
 (`!ls i. i < LENGTH ls ==> l4_vnth_level961 ls i = EL i ls`,
  LIST_INDUCT_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC [LENGTH;LT;l4_vnth_level961;EL;HD;TL;NOT_SUC;SUC_SUB1;LT_SUC] THEN
  ASM_SIMP_TAC []);;

let l4_el_vlevel_params_from976 = prove
 (`!n k i. i < n ==> EL i (l4_vlevel_params_from966 k n) = L4VLParam961 (k + i)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THENL
  [ARITH_TAC;
   STRUCT_CASES_TAC (SPEC `i:num` num_CASES) THEN
   REWRITE_TAC [l4_vlevel_params_from966;EL;HD;TL;ADD_CLAUSES;LT_SUC] THEN
   DISCH_TAC THEN
   FIRST_X_ASSUM (MP_TAC o SPECL [`SUC k`;`n':num`]) THEN
   ASM_REWRITE_TAC [ARITH_RULE `SUC k + n' = SUC (k + n')`]]);;

let l4_map_vlevel_inst_params_list976 = prove
 (`!ls uvars.
   LENGTH ls = uvars ==>
   MAP (l4_vlevel_inst961 ls) (l4_vlevel_params966 uvars) = ls`,
  REPEAT STRIP_TAC THEN REWRITE_TAC [LIST_EQ] THEN
  ASM_REWRITE_TAC [LENGTH_MAP;l4_vlevel_params_length966] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `i < LENGTH (l4_vlevel_params966 uvars)` ASSUME_TAC THENL
  [ASM_REWRITE_TAC [l4_vlevel_params_length966]; ALL_TAC] THEN
  ASM_SIMP_TAC [EL_MAP;l4_vlevel_params966] THEN
  SUBGOAL_THEN `EL i (l4_vlevel_params_from966 0 uvars) = L4VLParam961 i` SUBST1_TAC THENL
  [MP_TAC (SPECL [`uvars:num`;`0`;`i:num`] l4_el_vlevel_params_from976) THEN
   ASM_REWRITE_TAC [ADD_CLAUSES];
   REWRITE_TAC [l4_vlevel_inst961] THEN
   MATCH_MP_TAC l4_vnth_level_el976 THEN ASM_REWRITE_TAC []]);;

let l4_vctx_liftN_map_f976 = REWRITE_RULE [RIGHT_IMP_FORALL_THM;IMP_IMP] (prove
 (`!n k g g'.
   l4_vctx_liftN966 n k g g' ==>
   (!(f:l4_vexpr961->l4_vexpr961).
      (!e m j. l4_vliftN961 (f e) m j = f (l4_vliftN961 e m j)) ==>
      l4_vctx_liftN966 n k (MAP f g) (MAP f g'))`,
  MATCH_MP_TAC l4_vctx_liftN_INDUCT966 THEN CONJ_TAC THENL
  [REPEAT STRIP_TAC THEN REWRITE_TAC [MAP_APPEND] THEN
   MATCH_MP_TAC l4_vctx_liftN_zero966 THEN ASM_REWRITE_TAC [LENGTH_MAP];
   REPEAT STRIP_TAC THEN REWRITE_TAC [MAP] THEN
   FIRST_ASSUM (fun th -> REWRITE_TAC [GSYM th]) THEN
   MATCH_MP_TAC l4_vctx_liftN_succ966 THEN ASM_SIMP_TAC []]));;

let l4_vctx_liftN_STRONG_INDUCT976 = prove
 (`!P.
   (!n g prefix. LENGTH prefix = n ==> P n 0 g (APPEND prefix g)) /\
   (!n k g g' a. l4_vctx_liftN966 n k g g' /\ P n k g g' ==>
     P n (SUC k) (CONS a g) (CONS (l4_vliftN961 a n k) g')) ==>
   (!n k g g'. l4_vctx_liftN966 n k g g' ==> P n k g g')`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n k g g'. l4_vctx_liftN966 n k g g' ==> l4_vctx_liftN966 n k g g' /\ P n k g g'`
    (fun th -> MESON_TAC [th]) THEN
  MATCH_MP_TAC l4_vctx_liftN_INDUCT966 THEN
  ASM_MESON_TAC [l4_vctx_liftN_RULES966]);;

let l4_vlookup_map_f976 = REWRITE_RULE [RIGHT_IMP_FORALL_THM;IMP_IMP] (prove
 (`!g i ty.
   l4_vlookup961 g i ty ==>
   (!(f:l4_vexpr961->l4_vexpr961).
      (!e. l4_vlift961 (f e) = f (l4_vlift961 e)) ==>
      l4_vlookup961 (MAP f g) i (f ty))`,
  MATCH_MP_TAC l4_vlookup_INDUCT961 THEN CONJ_TAC THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC [MAP] THENL
  [FIRST_ASSUM (fun th -> REWRITE_TAC [GSYM th]) THEN REWRITE_TAC [l4_vlookup_RULES961];
   FIRST_ASSUM (fun th -> REWRITE_TAC [GSYM th]) THEN
   MATCH_MP_TAC (CONJUNCT2 l4_vlookup_RULES961) THEN ASM_SIMP_TAC []]));;

let l4_vctx_wf_closed976 = prove
 (`!g env uvars.
   l4_venv_closed966 env /\ l4_vctx_wf966 env uvars g ==> l4_vctx_closed966 g`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC [l4_vctx_wf966;l4_vctx_closed966;l4_vis_type961;l4_vhas_type961] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `l4_vctx_closed966 t` ASSUME_TAC THENL [ASM_MESON_TAC []; ALL_TAC] THEN
  ASM_REWRITE_TAC [] THEN
  MP_TAC (SPECL [`env:l4_venv961`;`uvars:num`;`t:l4_vexpr961 list`;
                 `h:l4_vexpr961`;`h:l4_vexpr961`;`L4VSort961 u`] l4_vis_defeq_closedN966) THEN
  ASM_SIMP_TAC []);;

let l4_vctx_wf_level_wf976 = prove
 (`!g env uvars.
   l4_venv_wf966 env /\ l4_vctx_wf966 env uvars g ==> l4_vctx_level_wf966 uvars g`,
  MESON_TAC [l4_vctx_strong_of_wf970;l4_vctx_strong_level_wf970]);;

let l4_vis_defeq_wf_level_wf976 = prove
 (`!env uvars g e1 e2 ty.
   l4_venv_wf966 env /\ l4_vctx_wf966 env uvars g /\
   l4_vis_defeq961 env uvars g e1 e2 ty ==>
   l4_vexpr_level_wf966 uvars e1 /\
   l4_vexpr_level_wf966 uvars e2 /\
   l4_vexpr_level_wf966 uvars ty`,
  MESON_TAC [l4_vis_defeq_level_wf966;l4_vctx_wf_level_wf976]);;

let l4_vis_defeq_wf_closedN976 = prove
 (`!env uvars g e1 e2 ty.
   l4_venv_wf966 env /\ l4_vctx_wf966 env uvars g /\
   l4_vis_defeq961 env uvars g e1 e2 ty ==>
   l4_vclosedN961 e1 (LENGTH g) /\
   l4_vclosedN961 e2 (LENGTH g) /\
   l4_vclosedN961 ty (LENGTH g)`,
  MESON_TAC [l4_vis_defeq_closedN966;l4_venv_wf_closed966;l4_vctx_wf_closed976]);;

let l4_vis_defeq_refl_l_eq976 = REWRITE_RULE [l4_vhas_type961] l4_vis_defeq_refl_l961;;
let l4_vis_defeq_refl_r_eq976 = REWRITE_RULE [l4_vhas_type961] l4_vis_defeq_refl_r961;;

let l4_vhas_type_stratified_forallE_inv976 = prove
 (`!env uvars g dom cod ty n.
   l4_vhas_type_stratified970 env uvars g (L4VForallE961 dom cod) ty T n ==>
   ?m u v.
     m < n /\
     l4_vlevel_wf961 uvars u /\
     l4_vlevel_wf961 uvars v /\
     l4_vhas_type_stratified970 env uvars g dom (L4VSort961 u) T m /\
     l4_vhas_type_stratified970 env uvars (CONS dom g) cod (L4VSort961 v) T m`,
  REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`env:l4_venv961`;`uvars:num`;`g:l4_vexpr961 list`;
                 `L4VForallE961 dom cod`;`ty:l4_vexpr961`;`n:num`]
    l4_vhas_type_stratified_to_core970) THEN
  ASM_REWRITE_TAC [] THEN
  DISCH_THEN (X_CHOOSE_THEN `ty0:l4_vexpr961` MP_TAC) THEN
  GEN_REWRITE_TAC LAND_CONV [l4_vhas_type_stratified_CASES970] THEN
  REWRITE_TAC [distinctness "l4_vexpr961";injectivity "l4_vexpr961"] THEN
  STRIP_TAC THEN l4_subst_vars_tac966 THEN
  MAP_EVERY EXISTS_TAC [`n':num`;`u:l4_vlevel961`;`v:l4_vlevel961`] THEN
  ASM_REWRITE_TAC [ARITH_RULE `n' < SUC n'`]);;

let l4_all2_vlevel_equiv_symm976 = prove
 (`!ls1 ls2. ALL2 l4_vlevel_equiv961 ls1 ls2 ==> ALL2 l4_vlevel_equiv961 ls2 ls1`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN
  STRUCT_CASES_TAC (ISPEC `ls2:l4_vlevel961 list` list_CASES) THEN
  REWRITE_TAC [ALL2] THEN ASM_MESON_TAC [l4_vlevel_equiv_symm961]);;

let l4_all2_vlevel_equiv_trans976 = prove
 (`!ls1 ls2 ls3.
   ALL2 l4_vlevel_equiv961 ls1 ls2 /\ ALL2 l4_vlevel_equiv961 ls2 ls3 ==>
   ALL2 l4_vlevel_equiv961 ls1 ls3`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC (ISPEC `ls2:l4_vlevel961 list` list_CASES) THEN
  STRUCT_CASES_TAC (ISPEC `ls3:l4_vlevel961 list` list_CASES) THEN
  REWRITE_TAC [ALL2] THEN ASM_MESON_TAC [l4_vlevel_equiv_trans961]);;

let l4_all2_vlevel_equiv_length976 = prove
 (`!ls1 ls2. ALL2 l4_vlevel_equiv961 ls1 ls2 ==> LENGTH ls1 = LENGTH ls2`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN
  STRUCT_CASES_TAC (ISPEC `ls2:l4_vlevel961 list` list_CASES) THEN
  REWRITE_TAC [ALL2;LENGTH] THEN ASM_MESON_TAC []);;

(* ========================================================================= *)
(* 3. Preservation of ALL 4 Fields of DefEqInjectivity under add_def         *)
(* ========================================================================= *)

let l4_vunfold_const976 = new_recursive_definition l4_vexpr_RECURSION961
 `(l4_vunfold_const976 c rhs (L4VBVar961 i) = L4VBVar961 i) /\
  (l4_vunfold_const976 c rhs (L4VSort961 u) = L4VSort961 u) /\
  (l4_vunfold_const976 c rhs (L4VConst961 c' ls) =
     if c' = c then l4_vinstL961 ls rhs else L4VConst961 c' ls) /\
  (l4_vunfold_const976 c rhs (L4VApp961 f a) =
     L4VApp961 (l4_vunfold_const976 c rhs f) (l4_vunfold_const976 c rhs a)) /\
  (l4_vunfold_const976 c rhs (L4VLam961 dom body) =
     L4VLam961 (l4_vunfold_const976 c rhs dom) (l4_vunfold_const976 c rhs body)) /\
  (l4_vunfold_const976 c rhs (L4VForallE961 dom cod) =
     L4VForallE961 (l4_vunfold_const976 c rhs dom) (l4_vunfold_const976 c rhs cod))`;;

let l4_vunfold_const_no_const976 = prove
 (`!e c rhs. l4_vexpr_no_const976 c e ==> l4_vunfold_const976 c rhs e = e`,
  MATCH_MP_TAC l4_vexpr_INDUCT961 THEN
  REWRITE_TAC [l4_vexpr_no_const976;l4_vunfold_const976] THEN
  REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC []);;

let l4_vunfold_const_vliftN976 = prove
 (`!e c rhs n k.
   l4_vclosedN961 rhs 0 ==>
   l4_vliftN961 (l4_vunfold_const976 c rhs e) n k =
   l4_vunfold_const976 c rhs (l4_vliftN961 e n k)`,
  MATCH_MP_TAC l4_vexpr_INDUCT961 THEN
  REWRITE_TAC [l4_vunfold_const976;l4_vliftN961] THEN
  REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
  [COND_CASES_TAC THEN REWRITE_TAC [l4_vliftN961] THEN
   MATCH_MP_TAC l4_vclosedN_vliftN_eq966 THEN
   MATCH_MP_TAC l4_vclosedN_mono966 THEN EXISTS_TAC `0` THEN
   ASM_REWRITE_TAC [LE_0;l4_vinstL_preserves_vclosedN966];
   ASM_SIMP_TAC [];
   ASM_SIMP_TAC [];
   ASM_SIMP_TAC []]);;

let l4_vunfold_const_vlift976 = prove
 (`!e c rhs.
   l4_vclosedN961 rhs 0 ==>
   l4_vlift961 (l4_vunfold_const976 c rhs e) =
   l4_vunfold_const976 c rhs (l4_vlift961 e)`,
  REWRITE_TAC [l4_vlift961;l4_vunfold_const_vliftN976]);;

let l4_vunfold_const_vinst976 = prove
 (`!e c rhs v k.
   l4_vclosedN961 rhs 0 ==>
   l4_vinst961 (l4_vunfold_const976 c rhs e) (l4_vunfold_const976 c rhs v) k =
   l4_vunfold_const976 c rhs (l4_vinst961 e v k)`,
  MATCH_MP_TAC l4_vexpr_INDUCT961 THEN
  REWRITE_TAC [l4_vunfold_const976;l4_vinst961;l4_vinst_var961] THEN
  REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
  [REPEAT (COND_CASES_TAC THEN REWRITE_TAC [l4_vunfold_const976]) THEN
   ASM_SIMP_TAC [l4_vunfold_const_vliftN976];
   COND_CASES_TAC THEN REWRITE_TAC [l4_vinst961] THEN
   MATCH_MP_TAC l4_vclosedN_vinst_eq966 THEN
   MATCH_MP_TAC l4_vclosedN_mono966 THEN EXISTS_TAC `0` THEN
   ASM_REWRITE_TAC [LE_0;l4_vinstL_preserves_vclosedN966];
   ASM_SIMP_TAC [];
   ASM_SIMP_TAC [];
   ASM_SIMP_TAC []]);;

let l4_vunfold_const_vinst0976 = prove
 (`!e c rhs v.
   l4_vclosedN961 rhs 0 ==>
   l4_vinst0961 (l4_vunfold_const976 c rhs e) (l4_vunfold_const976 c rhs v) =
   l4_vunfold_const976 c rhs (l4_vinst0961 e v)`,
  REWRITE_TAC [l4_vinst0961;l4_vunfold_const_vinst976]);;

let l4_vunfold_const_vinstL976 = prove
 (`!e c rhs ls.
   l4_vunfold_const976 c rhs (l4_vinstL961 ls e) =
   l4_vinstL961 ls (l4_vunfold_const976 c rhs e)`,
  MATCH_MP_TAC l4_vexpr_INDUCT961 THEN
  REWRITE_TAC [l4_vunfold_const976;l4_vinstL961] THEN
  REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
  [COND_CASES_TAC THEN REWRITE_TAC [l4_vinstL961;l4_vinstL_vinstL966];
   ASM_SIMP_TAC [];
   ASM_SIMP_TAC [];
   ASM_SIMP_TAC []]);;

(* Forward translation: every derivation in env2 unfolds into env *)
let l4_ad_forward_ind976 = prove
 (`!env uvars g e1 e2 ty.
   l4_vis_defeq961 env uvars g e1 e2 ty ==>
   (!env0 dv env1.
      l4_venv_wf966 env0 /\
      l4_vdef_val_wf971 env0 dv /\
      l4_venv_add_const971 env0 (l4_vdv_name971 dv) (l4_vdv_const971 dv) = SOME env1 /\
      env = l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv) ==>
      let unf = l4_vunfold_const976 (l4_vdv_name971 dv) (l4_vdv_value971 dv) in
      l4_vis_defeq961 env0 uvars (MAP unf g) (unf e1) (unf e2) (unf ty))`,
  MATCH_MP_TAC l4_vis_defeq_INDUCT961 THEN REPEAT CONJ_TAC THENL
  [(* bvar *)
   REPEAT STRIP_TAC THEN REWRITE_TAC [LET_DEF;LET_END_DEF;l4_vunfold_const976] THEN
   MATCH_MP_TAC l4_vis_defeq_bvar961 THEN
   SUBGOAL_THEN `l4_vclosedN961 (l4_vdv_value971 dv) 0` ASSUME_TAC THENL
   [MP_TAC (SPECL [`env0:l4_venv961`;`l4_vdv_uvars971 dv`;`[]:l4_vexpr961 list`;
                   `l4_vdv_value971 dv`;`l4_vdv_value971 dv`;`l4_vdv_type971 dv`]
      l4_vis_defeq_closedN966) THEN
    RULE_ASSUM_TAC (REWRITE_RULE [l4_vdef_val_wf971;l4_vhas_type961]) THEN
    ASM_SIMP_TAC [l4_venv_wf_closed966;l4_vctx_closed966;LENGTH];
    ALL_TAC] THEN
   MATCH_MP_TAC (SPECL [`g:l4_vexpr961 list`;`i:num`;`ty:l4_vexpr961`;
     `l4_vunfold_const976 (l4_vdv_name971 dv) (l4_vdv_value971 dv)`] l4_vlookup_map_f976) THEN
   ASM_SIMP_TAC [l4_vunfold_const_vlift976];
   (* symm *)
   REWRITE_TAC [LET_DEF;LET_END_DEF] THEN MESON_TAC [l4_vis_defeq_symm961];
   (* trans *)
   REWRITE_TAC [LET_DEF;LET_END_DEF] THEN MESON_TAC [l4_vis_defeq_trans961];
   (* sort *)
   REPEAT STRIP_TAC THEN REWRITE_TAC [LET_DEF;LET_END_DEF;l4_vunfold_const976] THEN
   MATCH_MP_TAC l4_vis_defeq_sort961 THEN ASM_REWRITE_TAC [];
   (* const *)
   REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
   REWRITE_TAC [LET_DEF;LET_END_DEF;l4_vunfold_const976] THEN
   SUBGOAL_THEN `~l4_venv_contains971 env0 (l4_vdv_name971 dv)` (LABEL_TAC "Hnc") THENL
   [ASM_MESON_TAC [l4_venv_add_const_eq_some971]; ALL_TAC] THEN
   MP_TAC (SPEC `l4_vdv_name971 dv` (MATCH_MP l4_venv_wf_no_const976 (ASSUME `l4_venv_wf966 env0`))) THEN
   ASM_REWRITE_TAC [] THEN STRIP_TAC THEN
   UNDISCH_TAC `l4_venv_lookup_const961 env c cinfo` THEN
   ASM_REWRITE_TAC [l4_venv_add_defeq_lookup971] THEN
   MP_TAC (SPECL [`env0:l4_venv961`;`l4_vdv_name971 dv`;`l4_vdv_const971 dv`;
                  `env1:l4_venv961`;`c:l4_name`;`cinfo:l4_vconstant961`]
     l4_venv_add_const_lookup971) THEN
   ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN
   DISCH_THEN (DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [ASM_REWRITE_TAC [l4_vunfold_const_vinstL976] THEN
    SUBGOAL_THEN `l4_vexpr_no_const976 (l4_vdv_name971 dv) (l4_vc_type961 (l4_vdv_const971 dv))`
      (fun th -> REWRITE_TAC [MATCH_MP l4_vunfold_const_no_const976 th]) THENL
    [RULE_ASSUM_TAC (REWRITE_RULE [l4_vdef_val_wf971;l4_vhas_type961;l4_vdv_type971]) THEN
     MP_TAC (SPECL [`env0:l4_venv961`;`l4_vdv_name971 dv`;`l4_vdv_uvars971 dv`;
                    `[]:l4_vexpr961 list`;`l4_vdv_value971 dv`;`l4_vdv_value971 dv`;
                    `l4_vc_type961 (l4_vdv_const971 dv)`] l4_vis_defeq_no_const_wf976) THEN
     ASM_SIMP_TAC [ALL];
     ALL_TAC] THEN
    MATCH_MP_TAC l4_vis_defeq_weak0966 THEN
    ASM_SIMP_TAC [l4_venv_wf_closed966] THEN
    SUBGOAL_THEN `[]:l4_vexpr961 list = MAP (l4_vinstL961 ls1) []` SUBST1_TAC THENL
    [REWRITE_TAC [MAP]; ALL_TAC] THEN
    MATCH_MP_TAC l4_vis_defeq_instL_r970 THEN
    EXISTS_TAC `l4_vdv_uvars971 dv` THEN
    RULE_ASSUM_TAC (REWRITE_RULE [l4_vdef_val_wf971;l4_vhas_type961;l4_vdv_type971]) THEN
    ASM_REWRITE_TAC [l4_vctx_wf966];
    SUBGOAL_THEN `~(c = l4_vdv_name971 dv)` (fun th -> REWRITE_TAC [th]) THENL
    [ASM_MESON_TAC [l4_venv_contains971]; ALL_TAC] THEN
    REWRITE_TAC [l4_vunfold_const_vinstL976] THEN
    SUBGOAL_THEN `l4_vunfold_const976 (l4_vdv_name971 dv) (l4_vdv_value971 dv) (l4_vc_type961 cinfo) =
                  l4_vc_type961 cinfo` SUBST1_TAC THENL
    [MATCH_MP_TAC l4_vunfold_const_no_const976 THEN ASM_MESON_TAC [];
     MATCH_MP_TAC l4_vis_defeq_const961 THEN ASM_REWRITE_TAC []]];
   (* app *)
   REPEAT STRIP_TAC THEN REWRITE_TAC [LET_DEF;LET_END_DEF;l4_vunfold_const976] THEN
   SUBGOAL_THEN `l4_vclosedN961 (l4_vdv_value971 dv) 0` ASSUME_TAC THENL
   [MP_TAC (SPECL [`env0:l4_venv961`;`l4_vdv_uvars971 dv`;`[]:l4_vexpr961 list`;
                   `l4_vdv_value971 dv`;`l4_vdv_value971 dv`;`l4_vdv_type971 dv`]
      l4_vis_defeq_closedN966) THEN
    RULE_ASSUM_TAC (REWRITE_RULE [l4_vdef_val_wf971;l4_vhas_type961]) THEN
    ASM_SIMP_TAC [l4_venv_wf_closed966;l4_vctx_closed966;LENGTH];
    ALL_TAC] THEN
   ASM_SIMP_TAC [GSYM l4_vunfold_const_vinst0976] THEN
   MATCH_MP_TAC l4_vis_defeq_app961 THEN
   EXISTS_TAC `l4_vunfold_const976 (l4_vdv_name971 dv) (l4_vdv_value971 dv) dom` THEN
   RULE_ASSUM_TAC (REWRITE_RULE [LET_DEF;LET_END_DEF;l4_vunfold_const976]) THEN
   ASM_MESON_TAC [];
   (* lam *)
   REPEAT STRIP_TAC THEN REWRITE_TAC [LET_DEF;LET_END_DEF;l4_vunfold_const976] THEN
   MATCH_MP_TAC l4_vis_defeq_lam961 THEN EXISTS_TAC `u:l4_vlevel961` THEN
   RULE_ASSUM_TAC (REWRITE_RULE [LET_DEF;LET_END_DEF;l4_vunfold_const976;MAP]) THEN
   ASM_MESON_TAC [];
   (* forall *)
   REPEAT STRIP_TAC THEN REWRITE_TAC [LET_DEF;LET_END_DEF;l4_vunfold_const976] THEN
   MATCH_MP_TAC l4_vis_defeq_forall961 THEN
   RULE_ASSUM_TAC (REWRITE_RULE [LET_DEF;LET_END_DEF;l4_vunfold_const976;MAP]) THEN
   ASM_MESON_TAC [];
   (* conv *)
   REWRITE_TAC [LET_DEF;LET_END_DEF;l4_vunfold_const976] THEN MESON_TAC [l4_vis_defeq_conv961];
   (* beta *)
   REPEAT STRIP_TAC THEN REWRITE_TAC [LET_DEF;LET_END_DEF;l4_vunfold_const976] THEN
   SUBGOAL_THEN `l4_vclosedN961 (l4_vdv_value971 dv) 0` ASSUME_TAC THENL
   [MP_TAC (SPECL [`env0:l4_venv961`;`l4_vdv_uvars971 dv`;`[]:l4_vexpr961 list`;
                   `l4_vdv_value971 dv`;`l4_vdv_value971 dv`;`l4_vdv_type971 dv`]
      l4_vis_defeq_closedN966) THEN
    RULE_ASSUM_TAC (REWRITE_RULE [l4_vdef_val_wf971;l4_vhas_type961]) THEN
    ASM_SIMP_TAC [l4_venv_wf_closed966;l4_vctx_closed966;LENGTH];
    ALL_TAC] THEN
   ASM_SIMP_TAC [GSYM l4_vunfold_const_vinst0976] THEN
   MATCH_MP_TAC l4_vis_defeq_beta961 THEN
   RULE_ASSUM_TAC (REWRITE_RULE [LET_DEF;LET_END_DEF;l4_vunfold_const976;MAP]) THEN
   ASM_MESON_TAC [];
   (* eta *)
   REPEAT STRIP_TAC THEN REWRITE_TAC [LET_DEF;LET_END_DEF;l4_vunfold_const976] THEN
   SUBGOAL_THEN `l4_vclosedN961 (l4_vdv_value971 dv) 0` ASSUME_TAC THENL
   [MP_TAC (SPECL [`env0:l4_venv961`;`l4_vdv_uvars971 dv`;`[]:l4_vexpr961 list`;
                   `l4_vdv_value971 dv`;`l4_vdv_value971 dv`;`l4_vdv_type971 dv`]
      l4_vis_defeq_closedN966) THEN
    RULE_ASSUM_TAC (REWRITE_RULE [l4_vdef_val_wf971;l4_vhas_type961]) THEN
    ASM_SIMP_TAC [l4_venv_wf_closed966;l4_vctx_closed966;LENGTH];
    ALL_TAC] THEN
   ASM_SIMP_TAC [GSYM l4_vunfold_const_vlift976] THEN
   MATCH_MP_TAC l4_vis_defeq_eta961 THEN
   RULE_ASSUM_TAC (REWRITE_RULE [LET_DEF;LET_END_DEF;l4_vunfold_const976]) THEN
   ASM_MESON_TAC [];
   (* proofIrrel *)
   REWRITE_TAC [LET_DEF;LET_END_DEF;l4_vunfold_const976] THEN
   MESON_TAC [l4_vis_defeq_proof_irrel961];
   (* extra *)
   REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
   REWRITE_TAC [LET_DEF;LET_END_DEF] THEN
   SUBGOAL_THEN `~l4_venv_contains971 env0 (l4_vdv_name971 dv)` (LABEL_TAC "Hnc") THENL
   [ASM_MESON_TAC [l4_venv_add_const_eq_some971]; ALL_TAC] THEN
   MP_TAC (SPEC `l4_vdv_name971 dv` (MATCH_MP l4_venv_wf_no_const976 (ASSUME `l4_venv_wf966 env0`))) THEN
   ASM_REWRITE_TAC [] THEN STRIP_TAC THEN
   UNDISCH_TAC `l4_venv_has_defeq961 env df` THEN
   ASM_REWRITE_TAC [l4_venv_add_defeq_has_defeq971] THEN
   MP_TAC (SPECL [`env0:l4_venv961`;`l4_vdv_name971 dv`;`l4_vdv_const971 dv`;
                  `env1:l4_venv961`;`df:l4_vdefeq961`] l4_venv_add_const_has_defeq971) THEN
   ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN
   DISCH_THEN (DISJ_CASES_THEN ASSUME_TAC) THENL
   [ASM_REWRITE_TAC [l4_vdv_to_defeq971;l4_vdf_lhs961;l4_vdf_rhs961;l4_vdf_type961;
                     l4_vunfold_const_vinstL976;l4_vunfold_const976] THEN
    SUBGOAL_THEN
      `l4_vexpr_no_const976 (l4_vdv_name971 dv) (l4_vdv_value971 dv) /\
       l4_vexpr_no_const976 (l4_vdv_name971 dv) (l4_vdv_type971 dv)`
      (fun th -> REWRITE_TAC [MATCH_MP l4_vunfold_const_no_const976 (CONJUNCT1 th);
                              MATCH_MP l4_vunfold_const_no_const976 (CONJUNCT2 th)]) THENL
    [RULE_ASSUM_TAC (REWRITE_RULE [l4_vdef_val_wf971;l4_vhas_type961]) THEN
     MP_TAC (SPECL [`env0:l4_venv961`;`l4_vdv_name971 dv`;`l4_vdv_uvars971 dv`;
                    `[]:l4_vexpr961 list`;`l4_vdv_value971 dv`;`l4_vdv_value971 dv`;
                    `l4_vdv_type971 dv`] l4_vis_defeq_no_const_wf976) THEN
     ASM_SIMP_TAC [ALL];
     ALL_TAC] THEN
    REWRITE_TAC [l4_vinstL_vinstL966] THEN
    SUBGOAL_THEN
      `MAP (l4_vlevel_inst961 ls) (l4_vlevel_params966 (l4_vdv_uvars971 dv)) = ls`
      SUBST1_TAC THENL
    [MATCH_MP_TAC l4_map_vlevel_inst_params_list976 THEN
     UNDISCH_TAC `LENGTH (ls:l4_vlevel961 list) = l4_vdf_uvars961 df` THEN
     ASM_REWRITE_TAC [l4_vdv_to_defeq971;l4_vdf_uvars961];
     ALL_TAC] THEN
    MATCH_MP_TAC l4_vis_defeq_weak0966 THEN ASM_SIMP_TAC [l4_venv_wf_closed966] THEN
    SUBGOAL_THEN `[]:l4_vexpr961 list = MAP (l4_vinstL961 ls) []` SUBST1_TAC THENL
    [REWRITE_TAC [MAP]; ALL_TAC] THEN
    MATCH_MP_TAC l4_vis_defeq_instL966 THEN EXISTS_TAC `l4_vdv_uvars971 dv` THEN
    RULE_ASSUM_TAC (REWRITE_RULE [l4_vdef_val_wf971;l4_vhas_type961]) THEN
    ASM_REWRITE_TAC [];
    REWRITE_TAC [l4_vunfold_const_vinstL976] THEN
    SUBGOAL_THEN
      `l4_vunfold_const976 (l4_vdv_name971 dv) (l4_vdv_value971 dv) (l4_vdf_lhs961 df) = l4_vdf_lhs961 df /\
       l4_vunfold_const976 (l4_vdv_name971 dv) (l4_vdv_value971 dv) (l4_vdf_rhs961 df) = l4_vdf_rhs961 df /\
       l4_vunfold_const976 (l4_vdv_name971 dv) (l4_vdv_value971 dv) (l4_vdf_type961 df) = l4_vdf_type961 df`
      (fun th -> REWRITE_TAC [th]) THENL
    [REPEAT CONJ_TAC THEN MATCH_MP_TAC l4_vunfold_const_no_const976 THEN ASM_MESON_TAC [];
     MATCH_MP_TAC l4_vis_defeq_extra961 THEN ASM_REWRITE_TAC []]]]);;

let l4_ad_forward976 = prove
 (`!env dv env1 uvars g e1 e2 ty.
   l4_venv_wf966 env /\
   l4_vdef_val_wf971 env dv /\
   l4_venv_add_const971 env (l4_vdv_name971 dv) (l4_vdv_const971 dv) = SOME env1 /\
   l4_vis_defeq961 (l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv)) uvars g e1 e2 ty ==>
   l4_vis_defeq961 env uvars
     (MAP (l4_vunfold_const976 (l4_vdv_name971 dv) (l4_vdv_value971 dv)) g)
     (l4_vunfold_const976 (l4_vdv_name971 dv) (l4_vdv_value971 dv) e1)
     (l4_vunfold_const976 (l4_vdv_name971 dv) (l4_vdv_value971 dv) e2)
     (l4_vunfold_const976 (l4_vdv_name971 dv) (l4_vdv_value971 dv) ty)`,
  MESON_TAC [REWRITE_RULE [LET_DEF;LET_END_DEF] l4_ad_forward_ind976]);;

let l4_ad_forward_ctx976 = prove
 (`!g env dv env1 uvars.
   l4_venv_wf966 env /\
   l4_vdef_val_wf971 env dv /\
   l4_venv_add_const971 env (l4_vdv_name971 dv) (l4_vdv_const971 dv) = SOME env1 /\
   l4_vctx_wf966 (l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv)) uvars g ==>
   l4_vctx_wf966 env uvars
     (MAP (l4_vunfold_const976 (l4_vdv_name971 dv) (l4_vdv_value971 dv)) g)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC [MAP;l4_vctx_wf966;l4_vis_type961;l4_vhas_type961] THEN
  STRIP_TAC THEN CONJ_TAC THENL
  [ASM_MESON_TAC [];
   EXISTS_TAC `u:l4_vlevel961` THEN
   MP_TAC (SPECL [`env:l4_venv961`;`dv:l4_vdef_val971`;`env1:l4_venv961`;
                  `uvars:num`;`t:l4_vexpr961 list`;`h:l4_vexpr961`;
                  `h:l4_vexpr961`;`L4VSort961 u`] l4_ad_forward976) THEN
   ASM_REWRITE_TAC [l4_vunfold_const976]]);;

(* Backward equivalence: every well-typed term in env2 is defeq to its unfolding *)
let l4_ad_has_type_strong_unf_ind976 = prove
 (`!env uvars g e ty b.
   l4_vhas_type_strong970 env uvars g e ty b ==>
   (!env0 dv env1.
      l4_venv_wf966 env0 /\
      l4_vdef_val_wf971 env0 dv /\
      l4_venv_add_const971 env0 (l4_vdv_name971 dv) (l4_vdv_const971 dv) = SOME env1 /\
      env = l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv) ==>
      l4_vis_defeq961 env uvars g e
        (l4_vunfold_const976 (l4_vdv_name971 dv) (l4_vdv_value971 dv) e) ty)`,
  MATCH_MP_TAC l4_vhas_type_strong_INDUCT970 THEN REPEAT CONJ_TAC THENL
  [(* bvar *)
   REPEAT STRIP_TAC THEN REWRITE_TAC [l4_vunfold_const976] THEN
   MATCH_MP_TAC l4_vis_defeq_bvar961 THEN ASM_REWRITE_TAC [];
   (* sort *)
   REPEAT STRIP_TAC THEN REWRITE_TAC [l4_vunfold_const976] THEN
   MATCH_MP_TAC l4_vis_defeq_conv961 THEN
   MAP_EVERY EXISTS_TAC [`L4VSort961 (L4VLSucc961 l1)`;`L4VLSucc961 (L4VLSucc961 l1)`] THEN
   CONJ_TAC THEN MATCH_MP_TAC l4_vis_defeq_sort961 THEN
   ASM_SIMP_TAC [l4_vlevel_wf961;l4_vlevel_succ_equiv970;l4_vlevel_equiv_refl961];
   (* const *)
   REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
   REWRITE_TAC [l4_vunfold_const976] THEN
   UNDISCH_TAC `l4_venv_lookup_const961 env c ci` THEN
   ASM_REWRITE_TAC [l4_venv_add_defeq_lookup971] THEN
   MP_TAC (SPECL [`env0:l4_venv961`;`l4_vdv_name971 dv`;`l4_vdv_const971 dv`;
                  `env1:l4_venv961`;`c:l4_name`;`ci:l4_vconstant961`]
     l4_venv_add_const_lookup971) THEN
   ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN
   DISCH_THEN (DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [ASM_REWRITE_TAC [] THEN
    MP_TAC (SPECL [`l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv)`;`uvars:num`;
                   `g:l4_vexpr961 list`;`l4_vdv_to_defeq971 dv`;`ls:l4_vlevel961 list`]
      l4_vis_defeq_extra961) THEN
    REWRITE_TAC [l4_venv_add_defeq_self971;l4_vdv_to_defeq971;
                 l4_vdf_uvars961;l4_vdf_lhs961;l4_vdf_rhs961;l4_vdf_type961;
                 l4_vdv_uvars971;l4_vdv_type971;l4_vinstL961] THEN
    SUBGOAL_THEN `LENGTH (ls:l4_vlevel961 list) = l4_vc_uvars961 (l4_vdv_const971 dv)` ASSUME_TAC THENL
    [ASM_MESON_TAC []; ALL_TAC] THEN
    ASM_SIMP_TAC [l4_map_vlevel_inst_params_list976];
    SUBGOAL_THEN `~(c = l4_vdv_name971 dv)` (fun th -> REWRITE_TAC [th]) THENL
    [ASM_MESON_TAC [l4_venv_add_const_eq_some971;l4_venv_contains971]; ALL_TAC] THEN
    MATCH_MP_TAC l4_vis_defeq_const961 THEN
    ASM_REWRITE_TAC [l4_venv_add_defeq_lookup971;l4_all2_vlevel_equiv_refl970] THEN
    ASM_MESON_TAC [l4_venv_add_const_lookup971]];
   (* app *)
   REPEAT STRIP_TAC THEN REWRITE_TAC [l4_vunfold_const976] THEN
   MATCH_MP_TAC l4_vis_defeq_app961 THEN EXISTS_TAC `dom:l4_vexpr961` THEN
   ASM_MESON_TAC [];
   (* lam *)
   REPEAT STRIP_TAC THEN REWRITE_TAC [l4_vunfold_const976] THEN
   MATCH_MP_TAC l4_vis_defeq_lam961 THEN EXISTS_TAC `u:l4_vlevel961` THEN
   ASM_MESON_TAC [];
   (* forall *)
   REPEAT STRIP_TAC THEN REWRITE_TAC [l4_vunfold_const976] THEN
   MATCH_MP_TAC l4_vis_defeq_forall961 THEN ASM_MESON_TAC [];
   (* base *)
   MESON_TAC [];
   (* defeq *)
   REPEAT STRIP_TAC THEN MATCH_MP_TAC l4_vis_defeq_conv961 THEN
   MAP_EVERY EXISTS_TAC [`ty1:l4_vexpr961`;`u:l4_vlevel961`] THEN
   ASM_MESON_TAC [l4_vis_defeq_strong_to_defeq970]]);;

let l4_ad_env2_wf976 = prove
 (`!env dv env1.
   l4_venv_wf966 env /\
   l4_vdef_val_wf971 env dv /\
   l4_venv_add_const971 env (l4_vdv_name971 dv) (l4_vdv_const971 dv) = SOME env1 ==>
   l4_venv_wf966 (l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv)) /\
   l4_venv_ordered961 env (l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `l4_vconstant_wf966 env (l4_vdv_const971 dv)` ASSUME_TAC THENL
  [ASM_MESON_TAC [l4_vdef_val_wf_to_const_wf971]; ALL_TAC] THEN
  SUBGOAL_THEN `l4_venv_wf966 env1 /\ l4_venv_ordered961 env env1 /\
                l4_venv_lookup_const961 env1 (l4_vdv_name971 dv) (l4_vdv_const971 dv)`
    STRIP_ASSUME_TAC THENL
  [ASM_MESON_TAC [l4_venv_add_const_wf971;l4_venv_add_const_self971]; ALL_TAC] THEN
  SUBGOAL_THEN `l4_vdefeq_wf966 env1 (l4_vdv_to_defeq971 dv)` ASSUME_TAC THENL
  [MATCH_MP_TAC l4_vdef_val_to_defeq_wf971 THEN
   ASM_MESON_TAC [l4_vdef_val_wf_mono971];
   ALL_TAC] THEN
  ASM_MESON_TAC [l4_venv_add_defeq_wf971;l4_venv_ordered_trans961]);;

let l4_ad_has_type_unf976 = prove
 (`!env dv env1 uvars g e ty.
   l4_venv_wf966 env /\
   l4_vdef_val_wf971 env dv /\
   l4_venv_add_const971 env (l4_vdv_name971 dv) (l4_vdv_const971 dv) = SOME env1 /\
   l4_vctx_wf966 (l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv)) uvars g /\
   l4_vhas_type961 (l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv)) uvars g e ty ==>
   l4_vis_defeq961 (l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv)) uvars g e
     (l4_vunfold_const976 (l4_vdv_name971 dv) (l4_vdv_value971 dv) e) ty`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `env2 = l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv)` THEN
  SUBGOAL_THEN `l4_venv_wf966 env2` ASSUME_TAC THENL
  [EXPAND_TAC "env2" THEN ASM_MESON_TAC [l4_ad_env2_wf976]; ALL_TAC] THEN
  SUBGOAL_THEN `l4_vhas_type_strong970 env2 uvars g e ty T` ASSUME_TAC THENL
  [RULE_ASSUM_TAC (REWRITE_RULE [l4_vhas_type961]) THEN
   ASM_MESON_TAC [l4_vis_defeq_strong_thm970;l4_vis_defeq_strong_has_type'970];
   ALL_TAC] THEN
  ASM_MESON_TAC [l4_ad_has_type_strong_unf_ind976]);;

let l4_ad_ctx_unf976 = prove
 (`!g env dv env1 uvars.
   l4_venv_wf966 env /\
   l4_vdef_val_wf971 env dv /\
   l4_venv_add_const971 env (l4_vdv_name971 dv) (l4_vdv_const971 dv) = SOME env1 /\
   l4_vctx_wf966 (l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv)) uvars g ==>
   l4_vis_defeq_ctx966 (l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv)) uvars []
     (MAP (l4_vunfold_const976 (l4_vdv_name971 dv) (l4_vdv_value971 dv)) g) g`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC [MAP;l4_vctx_wf966;l4_vis_type961] THEN STRIP_TAC THENL
  [REWRITE_TAC [l4_vis_defeq_ctx_zero966];
   ABBREV_TAC `env2 = l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv)` THEN
   SUBGOAL_THEN `l4_venv_closed966 env2` ASSUME_TAC THENL
   [MATCH_MP_TAC l4_venv_wf_closed966 THEN EXPAND_TAC "env2" THEN
    ASM_MESON_TAC [l4_ad_env2_wf976];
    ALL_TAC] THEN
   SUBGOAL_THEN `l4_vis_defeq_ctx966 env2 uvars []
     (MAP (l4_vunfold_const976 (l4_vdv_name971 dv) (l4_vdv_value971 dv)) t) t` ASSUME_TAC THENL
   [EXPAND_TAC "env2" THEN ASM_MESON_TAC []; ALL_TAC] THEN
   MATCH_MP_TAC l4_vis_defeq_ctx_succ966 THEN EXISTS_TAC `u:l4_vlevel961` THEN
   ASM_REWRITE_TAC [] THEN
   MATCH_MP_TAC l4_vis_defeq_defeqDFC966 THEN
   MAP_EVERY EXISTS_TAC [`[]:l4_vexpr961 list`;`t:l4_vexpr961 list`] THEN
   ASM_REWRITE_TAC [] THEN CONJ_TAC THENL
   [ASM_MESON_TAC [l4_vis_defeq_ctx_symm966];
    MATCH_MP_TAC l4_vis_defeq_symm961 THEN
    EXPAND_TAC "env2" THEN MATCH_MP_TAC l4_ad_has_type_unf976 THEN
    EXISTS_TAC `env:l4_venv961` THEN ASM_REWRITE_TAC []]]);;

let l4_ad_lift_back976 = prove
 (`!env dv env1 uvars g e1 e2 ty.
   l4_venv_wf966 env /\
   l4_vdef_val_wf971 env dv /\
   l4_venv_add_const971 env (l4_vdv_name971 dv) (l4_vdv_const971 dv) = SOME env1 /\
   l4_vctx_wf966 (l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv)) uvars g /\
   l4_vis_defeq961 env uvars
     (MAP (l4_vunfold_const976 (l4_vdv_name971 dv) (l4_vdv_value971 dv)) g) e1 e2 ty ==>
   l4_vis_defeq961 (l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv)) uvars g e1 e2 ty`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `env2 = l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv)` THEN
  SUBGOAL_THEN `l4_venv_wf966 env2 /\ l4_venv_ordered961 env env2` STRIP_ASSUME_TAC THENL
  [EXPAND_TAC "env2" THEN ASM_MESON_TAC [l4_ad_env2_wf976]; ALL_TAC] THEN
  MATCH_MP_TAC l4_vis_defeq_defeqDFC966 THEN
  MAP_EVERY EXISTS_TAC
    [`[]:l4_vexpr961 list`;
     `MAP (l4_vunfold_const976 (l4_vdv_name971 dv) (l4_vdv_value971 dv)) g`] THEN
  REPEAT CONJ_TAC THENL
  [ASM_MESON_TAC [l4_venv_wf_closed966];
   ASM_MESON_TAC [l4_ad_ctx_unf976];
   ASM_MESON_TAC [l4_venv_ordered_preserve_vis_defeq961]]);;

(* Uniqueness-assisted type alignment in env2 via env *)
let l4_ad_type_conv976 = prove
 (`!env dv env1 uvars g e a b.
   l4_venv_wf966 env /\
   l4_defeq_injectivity972 env /\
   l4_vdef_val_wf971 env dv /\
   l4_venv_add_const971 env (l4_vdv_name971 dv) (l4_vdv_const971 dv) = SOME env1 /\
   l4_vctx_wf966 (l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv)) uvars g /\
   l4_vhas_type961 (l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv)) uvars g e a /\
   l4_vhas_type961 (l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv)) uvars g e b ==>
   ?u. l4_vis_defeq961 (l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv))
         uvars g a b (L4VSort961 u)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `env2 = l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv)` THEN
  ABBREV_TAC `unf = l4_vunfold_const976 (l4_vdv_name971 dv) (l4_vdv_value971 dv)` THEN
  SUBGOAL_THEN `l4_venv_wf966 env2` ASSUME_TAC THENL
  [EXPAND_TAC "env2" THEN ASM_MESON_TAC [l4_ad_env2_wf976]; ALL_TAC] THEN
  SUBGOAL_THEN `l4_vctx_wf966 env uvars (MAP (unf:l4_vexpr961->l4_vexpr961) g)` (LABEL_TAC "HG'") THENL
  [EXPAND_TAC "unf" THEN EXPAND_TAC "env2" THEN
   MATCH_MP_TAC l4_ad_forward_ctx976 THEN ASM_MESON_TAC [];
   ALL_TAC] THEN
  SUBGOAL_THEN `l4_vis_defeq961 env uvars (MAP (unf:l4_vexpr961->l4_vexpr961) g) ((unf:l4_vexpr961->l4_vexpr961) e) ((unf:l4_vexpr961->l4_vexpr961) e) ((unf:l4_vexpr961->l4_vexpr961) a) /\
                l4_vis_defeq961 env uvars (MAP (unf:l4_vexpr961->l4_vexpr961) g) ((unf:l4_vexpr961->l4_vexpr961) e) ((unf:l4_vexpr961->l4_vexpr961) e) ((unf:l4_vexpr961->l4_vexpr961) b)`
    STRIP_ASSUME_TAC THENL
  [RULE_ASSUM_TAC (REWRITE_RULE [l4_vhas_type961]) THEN
   EXPAND_TAC "unf" THEN CONJ_TAC THEN MATCH_MP_TAC l4_ad_forward976 THEN
   EXISTS_TAC `env1:l4_venv961` THEN ASM_REWRITE_TAC [];
   ALL_TAC] THEN
  MP_TAC (SPECL [`env:l4_venv961`;`uvars:num`;`MAP (unf:l4_vexpr961->l4_vexpr961) g`;
                 `(unf:l4_vexpr961->l4_vexpr961) e`;`(unf:l4_vexpr961->l4_vexpr961) e`;
                 `(unf:l4_vexpr961->l4_vexpr961) e`;
                 `(unf:l4_vexpr961->l4_vexpr961) a`;`(unf:l4_vexpr961->l4_vexpr961) b`]
    l4_vis_defeq_uniq_same972) THEN
  ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN `u:l4_vlevel961` (LABEL_TAC "Hu")) THEN
  SUBGOAL_THEN `l4_vis_defeq961 env2 uvars g ((unf:l4_vexpr961->l4_vexpr961) a) ((unf:l4_vexpr961->l4_vexpr961) b) (L4VSort961 u)` (LABEL_TAC "Hu2") THENL
  [EXPAND_TAC "env2" THEN MATCH_MP_TAC l4_ad_lift_back976 THEN
   EXISTS_TAC `env:l4_venv961` THEN EXPAND_TAC "unf" THEN ASM_REWRITE_TAC [];
   ALL_TAC] THEN
  SUBGOAL_THEN `(?uA. l4_vhas_type961 env2 uvars g a (L4VSort961 uA)) /\
                (?uB. l4_vhas_type961 env2 uvars g b (L4VSort961 uB))` STRIP_ASSUME_TAC THENL
  [CONJ_TAC THEN REWRITE_TAC [GSYM l4_vis_type961] THEN
   MATCH_MP_TAC l4_vis_defeq_is_type966 THEN
   RULE_ASSUM_TAC (REWRITE_RULE [l4_vhas_type961]) THEN ASM_MESON_TAC [];
   ALL_TAC] THEN
  SUBGOAL_THEN `l4_vis_defeq961 env2 uvars g a ((unf:l4_vexpr961->l4_vexpr961) a) (L4VSort961 uA) /\
                l4_vis_defeq961 env2 uvars g b ((unf:l4_vexpr961->l4_vexpr961) b) (L4VSort961 uB)` STRIP_ASSUME_TAC THENL
  [EXPAND_TAC "unf" THEN EXPAND_TAC "env2" THEN CONJ_TAC THEN
   MATCH_MP_TAC l4_ad_has_type_unf976 THEN EXISTS_TAC `env:l4_venv961` THEN ASM_REWRITE_TAC [];
   ALL_TAC] THEN
  SUBGOAL_THEN `l4_vis_defeq961 env uvars (MAP (unf:l4_vexpr961->l4_vexpr961) g) ((unf:l4_vexpr961->l4_vexpr961) a) ((unf:l4_vexpr961->l4_vexpr961) a) (L4VSort961 uA) /\
                l4_vis_defeq961 env uvars (MAP (unf:l4_vexpr961->l4_vexpr961) g) ((unf:l4_vexpr961->l4_vexpr961) b) ((unf:l4_vexpr961->l4_vexpr961) b) (L4VSort961 uB)`
    STRIP_ASSUME_TAC THENL
  [RULE_ASSUM_TAC (REWRITE_RULE [l4_vhas_type961]) THEN
   CONJ_TAC THENL
   [MP_TAC (SPECL [`env:l4_venv961`;`dv:l4_vdef_val971`;`env1:l4_venv961`;
                   `uvars:num`;`g:l4_vexpr961 list`;`a:l4_vexpr961`;`a:l4_vexpr961`;
                   `L4VSort961 uA`] l4_ad_forward976) THEN
    ASM_REWRITE_TAC [l4_vunfold_const976];
    MP_TAC (SPECL [`env:l4_venv961`;`dv:l4_vdef_val971`;`env1:l4_venv961`;
                   `uvars:num`;`g:l4_vexpr961 list`;`b:l4_vexpr961`;`b:l4_vexpr961`;
                   `L4VSort961 uB`] l4_ad_forward976) THEN
    ASM_REWRITE_TAC [l4_vunfold_const976]];
   ALL_TAC] THEN
  SUBGOAL_THEN `l4_vlevel_equiv961 uA u /\ l4_vlevel_equiv961 uB u` STRIP_ASSUME_TAC THENL
  [CONJ_TAC THEN MATCH_MP_TAC l4_vis_defeq_u_sort_inv972 THEN
   MAP_EVERY EXISTS_TAC [`env:l4_venv961`;`uvars:num`;`MAP (unf:l4_vexpr961->l4_vexpr961) g`] THEN
   ASM_REWRITE_TAC [l4_vis_defeq_u961] THENL
   [MP_TAC (SPECL [`env:l4_venv961`;`uvars:num`;`MAP (unf:l4_vexpr961->l4_vexpr961) g`;
                   `(unf:l4_vexpr961->l4_vexpr961) a`;`(unf:l4_vexpr961->l4_vexpr961) a`;
                   `(unf:l4_vexpr961->l4_vexpr961) b`;`L4VSort961 uA`;`L4VSort961 u`]
      l4_vis_defeq_uniq_same972) THEN
    ASM_REWRITE_TAC [] THEN MESON_TAC [];
    SUBGOAL_THEN `l4_vis_defeq961 env uvars (MAP (unf:l4_vexpr961->l4_vexpr961) g)
                    ((unf:l4_vexpr961->l4_vexpr961) b) ((unf:l4_vexpr961->l4_vexpr961) b) (L4VSort961 u)`
      ASSUME_TAC THENL
    [MATCH_MP_TAC l4_vis_defeq_refl_r_eq976 THEN
     EXISTS_TAC `(unf:l4_vexpr961->l4_vexpr961) a` THEN ASM_REWRITE_TAC [];
     ALL_TAC] THEN
    MP_TAC (SPECL [`env:l4_venv961`;`uvars:num`;`MAP (unf:l4_vexpr961->l4_vexpr961) g`;
                   `(unf:l4_vexpr961->l4_vexpr961) b`;`(unf:l4_vexpr961->l4_vexpr961) b`;
                   `(unf:l4_vexpr961->l4_vexpr961) b`;`L4VSort961 uB`;`L4VSort961 u`]
      l4_vis_defeq_uniq_same972) THEN
    ASM_REWRITE_TAC [] THEN MESON_TAC []];
   ALL_TAC] THEN
  SUBGOAL_THEN `l4_vlevel_wf961 uvars uA /\ l4_vlevel_wf961 uvars uB /\ l4_vlevel_wf961 uvars u`
    STRIP_ASSUME_TAC THENL
  [REPEAT CONJ_TAC THENL
   [MP_TAC (SPECL [`env2:l4_venv961`;`uvars:num`;`g:l4_vexpr961 list`;
                   `a:l4_vexpr961`;`a:l4_vexpr961`;`L4VSort961 uA`] l4_vis_defeq_wf_level_wf976) THEN
    RULE_ASSUM_TAC (REWRITE_RULE [l4_vhas_type961]) THEN
    ASM_SIMP_TAC [l4_vctx_wf_level_wf976;l4_vexpr_level_wf966];
    MP_TAC (SPECL [`env2:l4_venv961`;`uvars:num`;`g:l4_vexpr961 list`;
                   `b:l4_vexpr961`;`b:l4_vexpr961`;`L4VSort961 uB`] l4_vis_defeq_wf_level_wf976) THEN
    RULE_ASSUM_TAC (REWRITE_RULE [l4_vhas_type961]) THEN
    ASM_SIMP_TAC [l4_vctx_wf_level_wf976;l4_vexpr_level_wf966];
    MP_TAC (SPECL [`env:l4_venv961`;`uvars:num`;`MAP (unf:l4_vexpr961->l4_vexpr961) g`;
                   `(unf:l4_vexpr961->l4_vexpr961) a`;`(unf:l4_vexpr961->l4_vexpr961) b`;
                   `L4VSort961 u`] l4_vis_defeq_wf_level_wf976) THEN
    ASM_SIMP_TAC [l4_vctx_wf_level_wf976;l4_vexpr_level_wf966]];
   ALL_TAC] THEN
  EXISTS_TAC `u:l4_vlevel961` THEN
  MATCH_MP_TAC l4_vis_defeq_trans961 THEN
  EXISTS_TAC `(unf:l4_vexpr961->l4_vexpr961) a` THEN CONJ_TAC THENL
  [MATCH_MP_TAC l4_vis_defeq_conv961 THEN
   MAP_EVERY EXISTS_TAC [`L4VSort961 uA`;`L4VLSucc961 uA`] THEN
   ASM_REWRITE_TAC [] THEN MATCH_MP_TAC l4_vis_defeq_sort961 THEN ASM_REWRITE_TAC [];
   MATCH_MP_TAC l4_vis_defeq_trans961 THEN
   EXISTS_TAC `(unf:l4_vexpr961->l4_vexpr961) b` THEN CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC l4_vis_defeq_symm961 THEN
    MATCH_MP_TAC l4_vis_defeq_conv961 THEN
    MAP_EVERY EXISTS_TAC [`L4VSort961 uB`;`L4VLSucc961 uB`] THEN
    ASM_REWRITE_TAC [] THEN MATCH_MP_TAC l4_vis_defeq_sort961 THEN ASM_REWRITE_TAC []]]);;

let l4_ad_has_type_sort_of_weakN976 = prove
 (`!env dv env1 uvars n k g g' a ta u.
   l4_venv_wf966 env /\
   l4_defeq_injectivity972 env /\
   l4_vdef_val_wf971 env dv /\
   l4_venv_add_const971 env (l4_vdv_name971 dv) (l4_vdv_const971 dv) = SOME env1 /\
   l4_vctx_wf966 (l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv)) uvars g /\
   l4_vctx_wf966 (l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv)) uvars g' /\
   l4_vctx_liftN966 n k g g' /\
   l4_vhas_type961 (l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv)) uvars g a ta /\
   l4_vhas_type961 (l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv)) uvars g'
     (l4_vliftN961 a n k) (L4VSort961 u) ==>
   l4_vhas_type961 (l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv)) uvars g a (L4VSort961 u)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `env2 = l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv)` THEN
  ABBREV_TAC `unf = l4_vunfold_const976 (l4_vdv_name971 dv) (l4_vdv_value971 dv)` THEN
  SUBGOAL_THEN `l4_venv_wf966 env2 /\ l4_vclosedN961 (l4_vdv_value971 dv) 0` STRIP_ASSUME_TAC THENL
  [CONJ_TAC THENL
   [EXPAND_TAC "env2" THEN ASM_MESON_TAC [l4_ad_env2_wf976];
    MP_TAC (SPECL [`env:l4_venv961`;`l4_vdv_uvars971 dv`;`[]:l4_vexpr961 list`;
                   `l4_vdv_value971 dv`;`l4_vdv_value971 dv`;`l4_vdv_type971 dv`]
      l4_vis_defeq_closedN966) THEN
    RULE_ASSUM_TAC (REWRITE_RULE [l4_vdef_val_wf971;l4_vhas_type961]) THEN
    ASM_SIMP_TAC [l4_venv_wf_closed966;l4_vctx_closed966;LENGTH]];
   ALL_TAC] THEN
  SUBGOAL_THEN `!e m j. l4_vliftN961 ((unf:l4_vexpr961->l4_vexpr961) e) m j = (unf:l4_vexpr961->l4_vexpr961) (l4_vliftN961 e m j)` (LABEL_TAC "Hcomm") THENL
  [EXPAND_TAC "unf" THEN ASM_SIMP_TAC [l4_vunfold_const_vliftN976]; ALL_TAC] THEN
  SUBGOAL_THEN `l4_vctx_wf966 env uvars (MAP (unf:l4_vexpr961->l4_vexpr961) g) /\ l4_vctx_wf966 env uvars (MAP (unf:l4_vexpr961->l4_vexpr961) g')`
    STRIP_ASSUME_TAC THENL
  [EXPAND_TAC "unf" THEN CONJ_TAC THEN MATCH_MP_TAC l4_ad_forward_ctx976 THEN
   EXISTS_TAC `env1:l4_venv961` THEN ASM_REWRITE_TAC [];
   ALL_TAC] THEN
  SUBGOAL_THEN `l4_vctx_liftN966 n k (MAP (unf:l4_vexpr961->l4_vexpr961) g) (MAP (unf:l4_vexpr961->l4_vexpr961) g')` (LABEL_TAC "Wu") THENL
  [MATCH_MP_TAC l4_vctx_liftN_map_f976 THEN ASM_REWRITE_TAC []; ALL_TAC] THEN
  SUBGOAL_THEN `l4_vis_defeq961 env uvars (MAP (unf:l4_vexpr961->l4_vexpr961) g')
                  (l4_vliftN961 ((unf:l4_vexpr961->l4_vexpr961) a) n k) (l4_vliftN961 ((unf:l4_vexpr961->l4_vexpr961) a) n k) (L4VSort961 u)`
    (LABEL_TAC "HA'_u") THENL
  [ASM_REWRITE_TAC [] THEN
   MP_TAC (SPECL [`env:l4_venv961`;`dv:l4_vdef_val971`;`env1:l4_venv961`;
                  `uvars:num`;`g':l4_vexpr961 list`;
                  `l4_vliftN961 a n k`;`l4_vliftN961 a n k`;`L4VSort961 u`] l4_ad_forward976) THEN
   RULE_ASSUM_TAC (REWRITE_RULE [l4_vhas_type961]) THEN
   ASM_REWRITE_TAC [l4_vunfold_const976];
   ALL_TAC] THEN
  REMOVE_THEN "Hcomm" (K ALL_TAC) THEN
  SUBGOAL_THEN `l4_vis_defeq961 env uvars (MAP (unf:l4_vexpr961->l4_vexpr961) g')
                  (l4_vliftN961 ((unf:l4_vexpr961->l4_vexpr961) a) n k) (l4_vliftN961 ((unf:l4_vexpr961->l4_vexpr961) a) n k) (l4_vliftN961 ((unf:l4_vexpr961->l4_vexpr961) ta) n k)`
    (LABEL_TAC "HTA_w") THENL
  [MATCH_MP_TAC l4_vis_defeq_weakN966 THEN EXISTS_TAC `MAP (unf:l4_vexpr961->l4_vexpr961) g` THEN
   ASM_SIMP_TAC [l4_venv_wf_closed966] THEN
   EXPAND_TAC "unf" THEN MATCH_MP_TAC l4_ad_forward976 THEN
   EXISTS_TAC `env1:l4_venv961` THEN
   RULE_ASSUM_TAC (REWRITE_RULE [l4_vhas_type961]) THEN ASM_REWRITE_TAC [];
   ALL_TAC] THEN
  MP_TAC (SPECL [`env:l4_venv961`;`uvars:num`;`MAP (unf:l4_vexpr961->l4_vexpr961) g'`;
                 `l4_vliftN961 ((unf:l4_vexpr961->l4_vexpr961) a) n k`;`l4_vliftN961 ((unf:l4_vexpr961->l4_vexpr961) a) n k`;
                 `l4_vliftN961 ((unf:l4_vexpr961->l4_vexpr961) a) n k`;
                 `l4_vliftN961 ((unf:l4_vexpr961->l4_vexpr961) ta) n k`;`L4VSort961 u`] l4_vis_defeq_uniq_same972) THEN
  ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC `us:l4_vlevel961`) THEN
  SUBGOAL_THEN `l4_vis_defeq_u961 env uvars (MAP (unf:l4_vexpr961->l4_vexpr961) g) ((unf:l4_vexpr961->l4_vexpr961) ta) (L4VSort961 u)` MP_TAC THENL
  [MP_TAC (SPECL [`env:l4_venv961`;`uvars:num`;`n:num`;`k:num`;
                  `MAP (unf:l4_vexpr961->l4_vexpr961) g`;`MAP (unf:l4_vexpr961->l4_vexpr961) g'`;
                  `(unf:l4_vexpr961->l4_vexpr961) ta`;`L4VSort961 u`]
     l4_vis_defeq_u_weakN_iff972) THEN
   ASM_REWRITE_TAC [l4_vliftN961;l4_vis_defeq_u961] THEN
   DISCH_THEN (SUBST1_TAC o SYM) THEN EXISTS_TAC `L4VSort961 us` THEN ASM_REWRITE_TAC [];
   ALL_TAC] THEN
  REWRITE_TAC [l4_vis_defeq_u961] THEN DISCH_THEN (X_CHOOSE_TAC `ts:l4_vexpr961`) THEN
  SUBGOAL_THEN `l4_vis_defeq961 env2 uvars g ((unf:l4_vexpr961->l4_vexpr961) ta) (L4VSort961 u) ts` (LABEL_TAC "HTs2") THENL
  [EXPAND_TAC "env2" THEN MATCH_MP_TAC l4_ad_lift_back976 THEN
   EXISTS_TAC `env:l4_venv961` THEN EXPAND_TAC "unf" THEN ASM_REWRITE_TAC [];
   ALL_TAC] THEN
  SUBGOAL_THEN `?uT. l4_vhas_type961 env2 uvars g ta (L4VSort961 uT)`
    (X_CHOOSE_TAC `uT:l4_vlevel961`) THENL
  [REWRITE_TAC [GSYM l4_vis_type961] THEN MATCH_MP_TAC l4_vis_defeq_is_type966 THEN
   RULE_ASSUM_TAC (REWRITE_RULE [l4_vhas_type961]) THEN ASM_MESON_TAC [];
   ALL_TAC] THEN
  SUBGOAL_THEN `l4_vis_defeq961 env2 uvars g ta ((unf:l4_vexpr961->l4_vexpr961) ta) (L4VSort961 uT)` (LABEL_TAC "HTA_unf") THENL
  [EXPAND_TAC "unf" THEN EXPAND_TAC "env2" THEN MATCH_MP_TAC l4_ad_has_type_unf976 THEN
   EXISTS_TAC `env:l4_venv961` THEN ASM_REWRITE_TAC [];
   ALL_TAC] THEN
  MP_TAC (SPECL [`env:l4_venv961`;`dv:l4_vdef_val971`;`env1:l4_venv961`;
                 `uvars:num`;`g:l4_vexpr961 list`;`(unf:l4_vexpr961->l4_vexpr961) ta`;
                 `L4VSort961 uT`;`ts:l4_vexpr961`] l4_ad_type_conv976) THEN
  ANTS_TAC THENL
  [ASM_REWRITE_TAC [l4_vhas_type961] THEN
   ASM_MESON_TAC [l4_vis_defeq_refl_r_eq976;l4_vis_defeq_refl_l_eq976];
   ALL_TAC] THEN
  DISCH_THEN (X_CHOOSE_TAC `uv:l4_vlevel961`) THEN
  REWRITE_TAC [l4_vhas_type961] THEN
  MATCH_MP_TAC l4_vis_defeq_conv961 THEN
  MAP_EVERY EXISTS_TAC [`ta:l4_vexpr961`;`uT:l4_vlevel961`] THEN CONJ_TAC THENL
  [MATCH_MP_TAC l4_vis_defeq_trans961 THEN EXISTS_TAC `(unf:l4_vexpr961->l4_vexpr961) ta` THEN
   ASM_REWRITE_TAC [] THEN MATCH_MP_TAC l4_vis_defeq_conv961 THEN
   MAP_EVERY EXISTS_TAC [`ts:l4_vexpr961`;`uv:l4_vlevel961`] THEN
   ASM_MESON_TAC [l4_vis_defeq_symm961];
   RULE_ASSUM_TAC (REWRITE_RULE [l4_vhas_type961]) THEN ASM_REWRITE_TAC []]);;

(* Lookup existence inversion under l4_vctx_liftN966 *)
let l4_vlookup_of_lt_length976 = prove
 (`!g i. i < LENGTH g ==> ?b. l4_vlookup961 g i b`,
  LIST_INDUCT_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC [LENGTH;LT;LT_0;LT_SUC] THENL
  [EXISTS_TAC `l4_vlift961 h` THEN REWRITE_TAC [l4_vlookup_RULES961];
   DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC [] THEN
   DISCH_THEN (X_CHOOSE_TAC `b:l4_vexpr961`) THEN EXISTS_TAC `l4_vlift961 b` THEN
   MATCH_MP_TAC (CONJUNCT2 l4_vlookup_RULES961) THEN ASM_REWRITE_TAC []]);;

let l4_vctx_liftN_lookup_ex_inv976 = prove
 (`!n k g g'.
   l4_vctx_liftN966 n k g g' ==>
   (!i a0. l4_vlookup961 g' (l4_vlift_var961 n i k) a0 ==> ?b0. l4_vlookup961 g i b0)`,
  MATCH_MP_TAC l4_vctx_liftN_INDUCT966 THEN CONJ_TAC THENL
  [REPEAT STRIP_TAC THEN
   SUBGOAL_THEN `LENGTH (prefix:l4_vexpr961 list) + i < LENGTH (APPEND prefix g)` MP_TAC THENL
   [MATCH_MP_TAC l4_vlookup_length_lt966 THEN EXISTS_TAC `a0:l4_vexpr961` THEN
    UNDISCH_TAC `l4_vlookup961 (APPEND prefix g) (l4_vlift_var961 n i 0) a0` THEN
    ASM_REWRITE_TAC [l4_vlift_var961;LT];
    REWRITE_TAC [LENGTH_APPEND] THEN DISCH_TAC THEN
    MATCH_MP_TAC l4_vlookup_of_lt_length976 THEN ASM_ARITH_TAC];
   REPEAT STRIP_TAC THEN
   UNDISCH_TAC `l4_vlookup961 (CONS (l4_vliftN961 a n k) g') (l4_vlift_var961 n i (SUC k)) a0` THEN
   STRUCT_CASES_TAC (SPEC `i:num` num_CASES) THENL
   [DISCH_TAC THEN EXISTS_TAC `l4_vlift961 a` THEN REWRITE_TAC [l4_vlookup_RULES961];
    REWRITE_TAC [l4_vlift_var_succ966] THEN
    GEN_REWRITE_TAC LAND_CONV [l4_vlookup_CASES961] THEN
    REWRITE_TAC [injectivity "list";distinctness "num";injectivity "num"] THEN
    STRIP_TAC THEN l4_subst_vars_tac966 THEN
    FIRST_X_ASSUM (MP_TAC o SPECL [`n':num`;`b:l4_vexpr961`]) THEN ASM_REWRITE_TAC [] THEN
    DISCH_THEN (X_CHOOSE_TAC `b0:l4_vexpr961`) THEN EXISTS_TAC `l4_vlift961 b0` THEN
    MATCH_MP_TAC (CONJUNCT2 l4_vlookup_RULES961) THEN ASM_REWRITE_TAC []]]);;

(* Structural weakening inversion for well-typed expressions in env2 *)
let l4_ad_weakN_expr_wf976 = prove
 (`!e env dv env1 uvars n k g g'.
   l4_venv_wf966 env /\
   l4_defeq_injectivity972 env /\
   l4_vdef_val_wf971 env dv /\
   l4_venv_add_const971 env (l4_vdv_name971 dv) (l4_vdv_const971 dv) = SOME env1 /\
   l4_vctx_wf966 (l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv)) uvars g /\
   l4_vctx_wf966 (l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv)) uvars g' /\
   l4_vctx_liftN966 n k g g' /\
   (?t. l4_vhas_type961 (l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv)) uvars g'
          (l4_vliftN961 e n k) t) ==>
   ?t. l4_vhas_type961 (l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv)) uvars g e t`,
  MATCH_MP_TAC l4_vexpr_INDUCT961 THEN REPEAT CONJ_TAC THENL
  [(* BVar *)
   REPEAT STRIP_TAC THEN
   ABBREV_TAC `env2 = l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv)` THEN
   SUBGOAL_THEN `l4_venv_wf966 env2` ASSUME_TAC THENL
   [EXPAND_TAC "env2" THEN ASM_MESON_TAC [l4_ad_env2_wf976]; ALL_TAC] THEN
   UNDISCH_TAC `l4_vhas_type961 env2 uvars g' (l4_vliftN961 (L4VBVar961 a) n k) t` THEN
   REWRITE_TAC [l4_vliftN961] THEN DISCH_TAC THEN
   MP_TAC (SPECL [`env2:l4_venv961`;`uvars:num`;`g':l4_vexpr961 list`;
                  `l4_vlift_var961 n a k`;`t:l4_vexpr961`] l4_vhas_type_bvar_inv970) THEN
   ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC `a0:l4_vexpr961`) THEN
   MP_TAC (SPECL [`n:num`;`k:num`;`g:l4_vexpr961 list`;`g':l4_vexpr961 list`]
     l4_vctx_liftN_lookup_ex_inv976) THEN
   ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o SPECL [`a:num`;`a0:l4_vexpr961`]) THEN
   ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC `b0:l4_vexpr961`) THEN
   EXISTS_TAC `b0:l4_vexpr961` THEN REWRITE_TAC [l4_vhas_type961] THEN
   MATCH_MP_TAC l4_vis_defeq_bvar961 THEN ASM_REWRITE_TAC [];
   (* Sort *)
   REPEAT STRIP_TAC THEN
   EXISTS_TAC `L4VSort961 (L4VLSucc961 a)` THEN
   MATCH_MP_TAC l4_vhas_type_sort971 THEN
   UNDISCH_TAC `l4_vhas_type961 (l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv)) uvars g'
                  (l4_vliftN961 (L4VSort961 a) n k) t` THEN
   REWRITE_TAC [l4_vliftN961;l4_vhas_type961] THEN DISCH_TAC THEN
   MP_TAC (SPECL [`l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv)`;`uvars:num`;
                  `g':l4_vexpr961 list`;`L4VSort961 a`;`L4VSort961 a`;`t:l4_vexpr961`]
     l4_vis_defeq_sort_inv'966) THEN
   ASM_REWRITE_TAC [] THEN MESON_TAC [];
   (* Const *)
   REPEAT STRIP_TAC THEN
   ABBREV_TAC `env2 = l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv)` THEN
   SUBGOAL_THEN `l4_venv_wf966 env2` ASSUME_TAC THENL
   [EXPAND_TAC "env2" THEN ASM_MESON_TAC [l4_ad_env2_wf976]; ALL_TAC] THEN
   UNDISCH_TAC `l4_vhas_type961 env2 uvars g' (l4_vliftN961 (L4VConst961 a0 a1) n k) t` THEN
   REWRITE_TAC [l4_vliftN961] THEN DISCH_TAC THEN
   MP_TAC (SPECL [`env2:l4_venv961`;`uvars:num`;`g':l4_vexpr961 list`;
                  `a0:l4_name`;`a1:l4_vlevel961 list`;`t:l4_vexpr961`] l4_vhas_type_const_inv970) THEN
   ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN `ci':l4_vconstant961` STRIP_ASSUME_TAC) THEN
   EXISTS_TAC `l4_vinstL961 a1 (l4_vc_type961 ci')` THEN
   MATCH_MP_TAC l4_vhas_type_const971 THEN ASM_REWRITE_TAC [];
   (* App *)
   MAP_EVERY X_GEN_TAC [`f:l4_vexpr961`;`a:l4_vexpr961`] THEN STRIP_TAC THEN
   REPEAT STRIP_TAC THEN
   ABBREV_TAC `env2 = l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv)` THEN
   ABBREV_TAC `unf = l4_vunfold_const976 (l4_vdv_name971 dv) (l4_vdv_value971 dv)` THEN
   SUBGOAL_THEN `l4_venv_wf966 env2 /\ l4_vclosedN961 (l4_vdv_value971 dv) 0` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
    [EXPAND_TAC "env2" THEN ASM_MESON_TAC [l4_ad_env2_wf976];
     MP_TAC (SPECL [`env:l4_venv961`;`l4_vdv_uvars971 dv`;`[]:l4_vexpr961 list`;
                    `l4_vdv_value971 dv`;`l4_vdv_value971 dv`;`l4_vdv_type971 dv`]
       l4_vis_defeq_closedN966) THEN
     RULE_ASSUM_TAC (REWRITE_RULE [l4_vdef_val_wf971;l4_vhas_type961]) THEN
     ASM_SIMP_TAC [l4_venv_wf_closed966;l4_vctx_closed966;LENGTH]];
    ALL_TAC] THEN
   UNDISCH_TAC `l4_vhas_type961 env2 uvars g' (l4_vliftN961 (L4VApp961 f a) n k) t` THEN
   REWRITE_TAC [l4_vliftN961] THEN DISCH_TAC THEN
   MP_TAC (SPECL [`env2:l4_venv961`;`uvars:num`;`g':l4_vexpr961 list`;
                  `l4_vliftN961 f n k`;`l4_vliftN961 a n k`;`t:l4_vexpr961`] l4_vhas_type_app_inv970) THEN
   ASM_REWRITE_TAC [] THEN
   DISCH_THEN (X_CHOOSE_THEN `a0:l4_vexpr961` (X_CHOOSE_THEN `b0:l4_vexpr961` STRIP_ASSUME_TAC)) THEN
   SUBGOAL_THEN `(?tf. l4_vhas_type961 env2 uvars g f tf) /\ (?ta. l4_vhas_type961 env2 uvars g a ta)`
     STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN EXPAND_TAC "env2" THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC []; ALL_TAC] THEN
   SUBGOAL_THEN `!e m j. l4_vliftN961 ((unf:l4_vexpr961->l4_vexpr961) e) m j = (unf:l4_vexpr961->l4_vexpr961) (l4_vliftN961 e m j)` (LABEL_TAC "Hcomm") THENL
   [EXPAND_TAC "unf" THEN ASM_SIMP_TAC [l4_vunfold_const_vliftN976]; ALL_TAC] THEN
   SUBGOAL_THEN `l4_vctx_wf966 env uvars (MAP (unf:l4_vexpr961->l4_vexpr961) g) /\ l4_vctx_wf966 env uvars (MAP (unf:l4_vexpr961->l4_vexpr961) g')`
     STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "unf" THEN CONJ_TAC THEN MATCH_MP_TAC l4_ad_forward_ctx976 THEN
    EXISTS_TAC `env1:l4_venv961` THEN ASM_REWRITE_TAC [];
    ALL_TAC] THEN
   SUBGOAL_THEN `l4_vctx_liftN966 n k (MAP (unf:l4_vexpr961->l4_vexpr961) g) (MAP (unf:l4_vexpr961->l4_vexpr961) g')` (LABEL_TAC "Wu") THENL
   [MATCH_MP_TAC l4_vctx_liftN_map_f976 THEN ASM_REWRITE_TAC []; ALL_TAC] THEN
   SUBGOAL_THEN `l4_vis_defeq_u961 env uvars (MAP (unf:l4_vexpr961->l4_vexpr961) g)
                   (L4VApp961 ((unf:l4_vexpr961->l4_vexpr961) f) ((unf:l4_vexpr961->l4_vexpr961) a)) (L4VApp961 ((unf:l4_vexpr961->l4_vexpr961) f) ((unf:l4_vexpr961->l4_vexpr961) a))` MP_TAC THENL
   [MP_TAC (SPECL [`env:l4_venv961`;`uvars:num`;`n:num`;`k:num`;
                   `MAP (unf:l4_vexpr961->l4_vexpr961) g`;`MAP (unf:l4_vexpr961->l4_vexpr961) g'`;
                   `L4VApp961 ((unf:l4_vexpr961->l4_vexpr961) f) ((unf:l4_vexpr961->l4_vexpr961) a)`;`L4VApp961 ((unf:l4_vexpr961->l4_vexpr961) f) ((unf:l4_vexpr961->l4_vexpr961) a)`]
      l4_vis_defeq_u_weakN_iff972) THEN
    ASM_REWRITE_TAC [l4_vliftN961;l4_vis_defeq_u961] THEN
    DISCH_THEN (SUBST1_TAC o SYM) THEN
    EXISTS_TAC `(unf:l4_vexpr961->l4_vexpr961) t` THEN
    SUBGOAL_THEN `L4VApp961 ((unf:l4_vexpr961->l4_vexpr961) (l4_vliftN961 f n k)) ((unf:l4_vexpr961->l4_vexpr961) (l4_vliftN961 a n k)) =
                  (unf:l4_vexpr961->l4_vexpr961) (L4VApp961 (l4_vliftN961 f n k) (l4_vliftN961 a n k))` SUBST1_TAC THENL
    [EXPAND_TAC "unf" THEN REWRITE_TAC [l4_vunfold_const976]; ALL_TAC] THEN
    EXPAND_TAC "unf" THEN MATCH_MP_TAC l4_ad_forward976 THEN
    EXISTS_TAC `env1:l4_venv961` THEN
    RULE_ASSUM_TAC (REWRITE_RULE [l4_vhas_type961]) THEN ASM_REWRITE_TAC [];
    ALL_TAC] THEN
   REMOVE_THEN "Hcomm" (K ALL_TAC) THEN
   REWRITE_TAC [l4_vis_defeq_u961;GSYM l4_vhas_type961] THEN
   DISCH_THEN (X_CHOOSE_TAC `tu:l4_vexpr961`) THEN
   MP_TAC (SPECL [`env:l4_venv961`;`uvars:num`;`MAP (unf:l4_vexpr961->l4_vexpr961) g`;
                  `(unf:l4_vexpr961->l4_vexpr961) f`;`(unf:l4_vexpr961->l4_vexpr961) a`;
                  `tu:l4_vexpr961`] l4_vhas_type_app_inv970) THEN
   ASM_REWRITE_TAC [] THEN
   DISCH_THEN (X_CHOOSE_THEN `au:l4_vexpr961` (X_CHOOSE_THEN `bu:l4_vexpr961` STRIP_ASSUME_TAC)) THEN
   SUBGOAL_THEN `l4_vhas_type961 env2 uvars g ((unf:l4_vexpr961->l4_vexpr961) f) (L4VForallE961 au bu) /\
                 l4_vhas_type961 env2 uvars g ((unf:l4_vexpr961->l4_vexpr961) a) au` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC [l4_vhas_type961] THEN EXPAND_TAC "env2" THEN CONJ_TAC THEN
    MATCH_MP_TAC l4_ad_lift_back976 THEN EXISTS_TAC `env:l4_venv961` THEN
    EXPAND_TAC "unf" THEN RULE_ASSUM_TAC (REWRITE_RULE [l4_vhas_type961]) THEN ASM_REWRITE_TAC [];
    ALL_TAC] THEN
   SUBGOAL_THEN `l4_vis_defeq961 env2 uvars g f ((unf:l4_vexpr961->l4_vexpr961) f) tf /\
                 l4_vis_defeq961 env2 uvars g a ((unf:l4_vexpr961->l4_vexpr961) a) ta` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "unf" THEN EXPAND_TAC "env2" THEN CONJ_TAC THEN
    MATCH_MP_TAC l4_ad_has_type_unf976 THEN EXISTS_TAC `env:l4_venv961` THEN ASM_REWRITE_TAC [];
    ALL_TAC] THEN
   SUBGOAL_THEN `(?uf. l4_vis_defeq961 env2 uvars g tf (L4VForallE961 au bu) (L4VSort961 uf)) /\
                 (?ua. l4_vis_defeq961 env2 uvars g ta au (L4VSort961 ua))` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "env2" THEN CONJ_TAC THEN MATCH_MP_TAC l4_ad_type_conv976 THENL
    [MAP_EVERY EXISTS_TAC [`env:l4_venv961`;`(unf:l4_vexpr961->l4_vexpr961) f`] THEN
     ASM_REWRITE_TAC [] THEN MATCH_MP_TAC l4_vis_defeq_refl_r961 THEN
     EXISTS_TAC `f:l4_vexpr961` THEN ASM_REWRITE_TAC [];
     MAP_EVERY EXISTS_TAC [`env:l4_venv961`;`(unf:l4_vexpr961->l4_vexpr961) a`] THEN
     ASM_REWRITE_TAC [] THEN MATCH_MP_TAC l4_vis_defeq_refl_r961 THEN
     EXISTS_TAC `a:l4_vexpr961` THEN ASM_REWRITE_TAC []];
    ALL_TAC] THEN
   EXISTS_TAC `l4_vinst0961 bu a` THEN MATCH_MP_TAC l4_vhas_type_app971 THEN
   EXISTS_TAC `au:l4_vexpr961` THEN REWRITE_TAC [l4_vhas_type961] THEN CONJ_TAC THENL
   [MATCH_MP_TAC l4_vis_defeq_conv961 THEN
    MAP_EVERY EXISTS_TAC [`tf:l4_vexpr961`;`uf:l4_vlevel961`] THEN
    RULE_ASSUM_TAC (REWRITE_RULE [l4_vhas_type961]) THEN ASM_REWRITE_TAC [];
    MATCH_MP_TAC l4_vis_defeq_conv961 THEN
    MAP_EVERY EXISTS_TAC [`ta:l4_vexpr961`;`ua:l4_vlevel961`] THEN
    RULE_ASSUM_TAC (REWRITE_RULE [l4_vhas_type961]) THEN ASM_REWRITE_TAC []];
   (* Lam *)
   MAP_EVERY X_GEN_TAC [`dom:l4_vexpr961`;`body:l4_vexpr961`] THEN STRIP_TAC THEN
   REPEAT STRIP_TAC THEN
   ABBREV_TAC `env2 = l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv)` THEN
   SUBGOAL_THEN `l4_venv_wf966 env2` ASSUME_TAC THENL
   [EXPAND_TAC "env2" THEN ASM_MESON_TAC [l4_ad_env2_wf976]; ALL_TAC] THEN
   UNDISCH_TAC `l4_vhas_type961 env2 uvars g' (l4_vliftN961 (L4VLam961 dom body) n k) t` THEN
   REWRITE_TAC [l4_vliftN961] THEN DISCH_TAC THEN
   MP_TAC (SPECL [`env2:l4_venv961`;`uvars:num`;`g':l4_vexpr961 list`;
                  `l4_vliftN961 dom n k`;`l4_vliftN961 body n (SUC k)`;`t:l4_vexpr961`]
     l4_vhas_type_lam_inv970) THEN
   ASM_REWRITE_TAC [l4_vis_type961] THEN
   DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_TAC `u:l4_vlevel961`) (X_CHOOSE_TAC `b0:l4_vexpr961`)) THEN
   SUBGOAL_THEN `?ta. l4_vhas_type961 env2 uvars g dom ta` (X_CHOOSE_TAC `ta:l4_vexpr961`) THENL
   [EXPAND_TAC "env2" THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC []; ALL_TAC] THEN
   SUBGOAL_THEN `l4_vhas_type961 env2 uvars g dom (L4VSort961 u)` ASSUME_TAC THENL
   [EXPAND_TAC "env2" THEN MATCH_MP_TAC l4_ad_has_type_sort_of_weakN976 THEN
    MAP_EVERY EXISTS_TAC [`env:l4_venv961`;`n:num`;`k:num`;`g':l4_vexpr961 list`;`ta:l4_vexpr961`] THEN
    ASM_REWRITE_TAC [];
    ALL_TAC] THEN
   SUBGOAL_THEN `l4_vctx_wf966 env2 uvars (CONS dom g) /\
                 l4_vctx_wf966 env2 uvars (CONS (l4_vliftN961 dom n k) g')` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC [l4_vctx_wf966;l4_vis_type961] THEN ASM_MESON_TAC []; ALL_TAC] THEN
   SUBGOAL_THEN `?tb. l4_vhas_type961 env2 uvars (CONS dom g) body tb`
     (X_CHOOSE_TAC `tb:l4_vexpr961`) THENL
   [EXPAND_TAC "env2" THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`env:l4_venv961`;`n:num`;`SUC k`;`CONS (l4_vliftN961 dom n k) g'`] THEN
    ASM_SIMP_TAC [l4_vctx_liftN_succ966] THEN EXISTS_TAC `b0:l4_vexpr961` THEN ASM_REWRITE_TAC [];
    ALL_TAC] THEN
   EXISTS_TAC `L4VForallE961 dom tb` THEN MATCH_MP_TAC l4_vhas_type_lam971 THEN
   EXISTS_TAC `u:l4_vlevel961` THEN ASM_REWRITE_TAC [];
   (* ForallE *)
   MAP_EVERY X_GEN_TAC [`dom:l4_vexpr961`;`cod:l4_vexpr961`] THEN STRIP_TAC THEN
   REPEAT STRIP_TAC THEN
   ABBREV_TAC `env2 = l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv)` THEN
   SUBGOAL_THEN `l4_venv_wf966 env2` ASSUME_TAC THENL
   [EXPAND_TAC "env2" THEN ASM_MESON_TAC [l4_ad_env2_wf976]; ALL_TAC] THEN
   UNDISCH_TAC `l4_vhas_type961 env2 uvars g' (l4_vliftN961 (L4VForallE961 dom cod) n k) t` THEN
   REWRITE_TAC [l4_vliftN961] THEN DISCH_TAC THEN
   SUBGOAL_THEN `l4_vis_type961 env2 uvars g' (l4_vliftN961 dom n k) /\
                 l4_vis_type961 env2 uvars (CONS (l4_vliftN961 dom n k) g') (l4_vliftN961 cod n (SUC k))`
     MP_TAC THENL
   [MP_TAC (SPECL [`env2:l4_venv961`;`uvars:num`;`g':l4_vexpr961 list`;
                   `L4VForallE961 (l4_vliftN961 dom n k) (l4_vliftN961 cod n (SUC k))`;
                   `L4VForallE961 (l4_vliftN961 dom n k) (l4_vliftN961 cod n (SUC k))`;
                   `t:l4_vexpr961`] l4_vis_defeq_forall_inv_ind966) THEN
    RULE_ASSUM_TAC (REWRITE_RULE [l4_vhas_type961]) THEN
    ASM_REWRITE_TAC [] THEN
    DISCH_THEN (MATCH_MP_TAC o SPECL [`l4_vliftN961 dom n k`;`l4_vliftN961 cod n (SUC k)`]) THEN
    ASM_SIMP_TAC [l4_venv_wf_closed966;l4_venv_wf_forall_inv966];
    ALL_TAC] THEN
   REWRITE_TAC [l4_vis_type961] THEN
   DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_TAC `u:l4_vlevel961`) (X_CHOOSE_TAC `v:l4_vlevel961`)) THEN
   SUBGOAL_THEN `?ta. l4_vhas_type961 env2 uvars g dom ta` (X_CHOOSE_TAC `ta:l4_vexpr961`) THENL
   [EXPAND_TAC "env2" THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC []; ALL_TAC] THEN
   SUBGOAL_THEN `l4_vhas_type961 env2 uvars g dom (L4VSort961 u)` ASSUME_TAC THENL
   [EXPAND_TAC "env2" THEN MATCH_MP_TAC l4_ad_has_type_sort_of_weakN976 THEN
    MAP_EVERY EXISTS_TAC [`env:l4_venv961`;`n:num`;`k:num`;`g':l4_vexpr961 list`;`ta:l4_vexpr961`] THEN
    ASM_REWRITE_TAC [];
    ALL_TAC] THEN
   SUBGOAL_THEN `l4_vctx_wf966 env2 uvars (CONS dom g) /\
                 l4_vctx_wf966 env2 uvars (CONS (l4_vliftN961 dom n k) g')` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC [l4_vctx_wf966;l4_vis_type961] THEN ASM_MESON_TAC []; ALL_TAC] THEN
   SUBGOAL_THEN `?tb. l4_vhas_type961 env2 uvars (CONS dom g) cod tb`
     (X_CHOOSE_TAC `tb:l4_vexpr961`) THENL
   [EXPAND_TAC "env2" THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`env:l4_venv961`;`n:num`;`SUC k`;`CONS (l4_vliftN961 dom n k) g'`] THEN
    ASM_SIMP_TAC [l4_vctx_liftN_succ966] THEN EXISTS_TAC `L4VSort961 v` THEN ASM_REWRITE_TAC [];
    ALL_TAC] THEN
   SUBGOAL_THEN `l4_vhas_type961 env2 uvars (CONS dom g) cod (L4VSort961 v)` ASSUME_TAC THENL
   [EXPAND_TAC "env2" THEN MATCH_MP_TAC l4_ad_has_type_sort_of_weakN976 THEN
    MAP_EVERY EXISTS_TAC [`env:l4_venv961`;`n:num`;`SUC k`;
                          `CONS (l4_vliftN961 dom n k) g'`;`tb:l4_vexpr961`] THEN
    ASM_SIMP_TAC [l4_vctx_liftN_succ966];
    ALL_TAC] THEN
   EXISTS_TAC `L4VSort961 (L4VLIMax961 u v)` THEN
   MATCH_MP_TAC l4_vhas_type_forall971 THEN ASM_REWRITE_TAC []]);;

let l4_ad_weakN_ctx_wf_ind976 = REWRITE_RULE [RIGHT_IMP_FORALL_THM;IMP_IMP] (prove
 (`!n k g g'.
   l4_vctx_liftN966 n k g g' ==>
   (!env dv env1 uvars.
      l4_venv_wf966 env /\
      l4_defeq_injectivity972 env /\
      l4_vdef_val_wf971 env dv /\
      l4_venv_add_const971 env (l4_vdv_name971 dv) (l4_vdv_const971 dv) = SOME env1 /\
      l4_vctx_wf966 (l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv)) uvars g' ==>
      l4_vctx_wf966 (l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv)) uvars g)`,
  MATCH_MP_TAC l4_vctx_liftN_STRONG_INDUCT976 THEN CONJ_TAC THENL
  [REPEAT GEN_TAC THEN DISCH_THEN (K ALL_TAC) THEN
   REPEAT GEN_TAC THEN STRIP_TAC THEN
   SUBGOAL_THEN `!p g0 env2. l4_vctx_wf966 env2 uvars (APPEND p g0) ==> l4_vctx_wf966 env2 uvars g0`
     (fun th -> ASM_MESON_TAC [th]) THEN
   LIST_INDUCT_TAC THEN REWRITE_TAC [APPEND;l4_vctx_wf966] THEN ASM_MESON_TAC [];
   REPEAT STRIP_TAC THEN
   ABBREV_TAC `env2 = l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv)` THEN
   RULE_ASSUM_TAC (REWRITE_RULE [l4_vctx_wf966;l4_vis_type961]) THEN
   FIRST_X_ASSUM (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `u:l4_vlevel961`)) THEN
   SUBGOAL_THEN `l4_vctx_wf966 env2 uvars g` ASSUME_TAC THENL [ASM_MESON_TAC []; ALL_TAC] THEN
   ASM_REWRITE_TAC [l4_vctx_wf966;l4_vis_type961] THEN
   SUBGOAL_THEN `?tc. l4_vhas_type961 env2 uvars g a tc` (X_CHOOSE_TAC `tc:l4_vexpr961`) THENL
   [EXPAND_TAC "env2" THEN MATCH_MP_TAC l4_ad_weakN_expr_wf976 THEN
    MAP_EVERY EXISTS_TAC [`env:l4_venv961`;`n:num`;`k:num`;`g':l4_vexpr961 list`] THEN
    ASM_REWRITE_TAC [] THEN EXISTS_TAC `L4VSort961 u` THEN ASM_REWRITE_TAC [];
    ALL_TAC] THEN
   EXISTS_TAC `u:l4_vlevel961` THEN
   EXPAND_TAC "env2" THEN MATCH_MP_TAC l4_ad_has_type_sort_of_weakN976 THEN
   MAP_EVERY EXISTS_TAC [`env:l4_venv961`;`n:num`;`k:num`;`g':l4_vexpr961 list`;`tc:l4_vexpr961`] THEN
   ASM_REWRITE_TAC []]));;

let l4_defeq_injectivity_add_def976 = prove
 (`!env dv env1.
   l4_venv_wf966 env /\
   l4_defeq_injectivity972 env /\
   l4_vdef_val_wf971 env dv /\
   l4_venv_add_const971 env (l4_vdv_name971 dv) (l4_vdv_const971 dv) = SOME env1 ==>
   l4_defeq_injectivity972 (l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `env2 = l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv)` THEN
  ABBREV_TAC `unf = l4_vunfold_const976 (l4_vdv_name971 dv) (l4_vdv_value971 dv)` THEN
  SUBGOAL_THEN `l4_venv_wf966 env2 /\ l4_vclosedN961 (l4_vdv_value971 dv) 0` STRIP_ASSUME_TAC THENL
  [CONJ_TAC THENL
   [EXPAND_TAC "env2" THEN ASM_MESON_TAC [l4_ad_env2_wf976];
    MP_TAC (SPECL [`env:l4_venv961`;`l4_vdv_uvars971 dv`;`[]:l4_vexpr961 list`;
                   `l4_vdv_value971 dv`;`l4_vdv_value971 dv`;`l4_vdv_type971 dv`]
      l4_vis_defeq_closedN966) THEN
    RULE_ASSUM_TAC (REWRITE_RULE [l4_vdef_val_wf971;l4_vhas_type961]) THEN
    ASM_SIMP_TAC [l4_venv_wf_closed966;l4_vctx_closed966;LENGTH]];
   ALL_TAC] THEN
  REWRITE_TAC [l4_defeq_injectivity972] THEN REPEAT CONJ_TAC THENL
  [(* 1. sort_inv *)
   REPEAT STRIP_TAC THEN
   UNDISCH_TAC `l4_vis_defeq_u961 env2 uvars g (L4VSort961 u) (L4VSort961 v)` THEN
   REWRITE_TAC [l4_vis_defeq_u961] THEN DISCH_THEN (X_CHOOSE_TAC `ty:l4_vexpr961`) THEN
   MATCH_MP_TAC l4_vis_defeq_u_sort_inv972 THEN
   MAP_EVERY EXISTS_TAC [`env:l4_venv961`;`uvars:num`;`MAP (unf:l4_vexpr961->l4_vexpr961) g`] THEN
   ASM_REWRITE_TAC [l4_vis_defeq_u961] THEN CONJ_TAC THENL
   [EXPAND_TAC "unf" THEN MATCH_MP_TAC l4_ad_forward_ctx976 THEN
    EXISTS_TAC `env1:l4_venv961` THEN ASM_REWRITE_TAC [];
    EXISTS_TAC `(unf:l4_vexpr961->l4_vexpr961) ty` THEN
    MP_TAC (SPECL [`env:l4_venv961`;`dv:l4_vdef_val971`;`env1:l4_venv961`;
                   `uvars:num`;`g:l4_vexpr961 list`;`L4VSort961 u`;`L4VSort961 v`;
                   `ty:l4_vexpr961`] l4_ad_forward976) THEN
    ASM_REWRITE_TAC [l4_vunfold_const976]];
   (* 2. forallE_inv_stratified *)
   REPEAT GEN_TAC THEN STRIP_TAC THEN
   UNDISCH_TAC `l4_vis_defeq_u961 env2 uvars g (L4VForallE961 dom cod) (L4VForallE961 dom' cod')` THEN
   REWRITE_TAC [l4_vis_defeq_u961] THEN DISCH_THEN (X_CHOOSE_TAC `t_eq:l4_vexpr961`) THEN
   MP_TAC (SPECL [`env2:l4_venv961`;`uvars:num`;`g:l4_vexpr961 list`;
                  `dom:l4_vexpr961`;`cod:l4_vexpr961`;`ty:l4_vexpr961`;`n:num`]
     l4_vhas_type_stratified_forallE_inv976) THEN
   ASM_REWRITE_TAC [] THEN
   DISCH_THEN (X_CHOOSE_THEN `m1:num` (X_CHOOSE_THEN `u1:l4_vlevel961`
     (X_CHOOSE_THEN `v1:l4_vlevel961` STRIP_ASSUME_TAC))) THEN
   MP_TAC (SPECL [`env2:l4_venv961`;`uvars:num`;`g:l4_vexpr961 list`;
                  `dom':l4_vexpr961`;`cod':l4_vexpr961`;`ty':l4_vexpr961`;`n':num`]
     l4_vhas_type_stratified_forallE_inv976) THEN
   ASM_REWRITE_TAC [] THEN
   DISCH_THEN (X_CHOOSE_THEN `m2:num` (X_CHOOSE_THEN `u2:l4_vlevel961`
     (X_CHOOSE_THEN `v2:l4_vlevel961` STRIP_ASSUME_TAC))) THEN
   SUBGOAL_THEN
     `l4_vhas_type961 env2 uvars g dom (L4VSort961 u1) /\
      l4_vhas_type961 env2 uvars (CONS dom g) cod (L4VSort961 v1) /\
      l4_vhas_type961 env2 uvars g dom' (L4VSort961 u2) /\
      l4_vhas_type961 env2 uvars (CONS dom' g) cod' (L4VSort961 v2)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC [l4_vhas_type_stratified_has_type970]; ALL_TAC] THEN
   SUBGOAL_THEN `l4_vctx_wf966 env uvars (MAP (unf:l4_vexpr961->l4_vexpr961) g)` (LABEL_TAC "HG_u") THENL
   [EXPAND_TAC "unf" THEN MATCH_MP_TAC l4_ad_forward_ctx976 THEN
    EXISTS_TAC `env1:l4_venv961` THEN ASM_REWRITE_TAC [];
    ALL_TAC] THEN
   SUBGOAL_THEN `l4_vis_defeq961 env uvars (MAP (unf:l4_vexpr961->l4_vexpr961) g)
                   (L4VForallE961 ((unf:l4_vexpr961->l4_vexpr961) dom) ((unf:l4_vexpr961->l4_vexpr961) cod))
                   (L4VForallE961 ((unf:l4_vexpr961->l4_vexpr961) dom') ((unf:l4_vexpr961->l4_vexpr961) cod')) ((unf:l4_vexpr961->l4_vexpr961) t_eq)` (LABEL_TAC "Heq_u") THENL
   [MP_TAC (SPECL [`env:l4_venv961`;`dv:l4_vdef_val971`;`env1:l4_venv961`;
                   `uvars:num`;`g:l4_vexpr961 list`;
                   `L4VForallE961 dom cod`;`L4VForallE961 dom' cod'`;`t_eq:l4_vexpr961`]
      l4_ad_forward976) THEN
    ASM_REWRITE_TAC [l4_vunfold_const976];
    ALL_TAC] THEN
   MP_TAC (SPECL [`env:l4_venv961`;`uvars:num`;`MAP (unf:l4_vexpr961->l4_vexpr961) g`;
                  `(unf:l4_vexpr961->l4_vexpr961) dom`;`(unf:l4_vexpr961->l4_vexpr961) cod`;
                  `(unf:l4_vexpr961->l4_vexpr961) dom'`;`(unf:l4_vexpr961->l4_vexpr961) cod'`]
     l4_vis_defeq_u_forallE_inv972) THEN
   ANTS_TAC THENL
   [ASM_REWRITE_TAC [l4_vis_defeq_u961] THEN EXISTS_TAC `(unf:l4_vexpr961->l4_vexpr961) t_eq` THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
   DISCH_THEN (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `u0:l4_vlevel961` (LABEL_TAC "HA0"))
     (X_CHOOSE_THEN `v0:l4_vlevel961` (LABEL_TAC "HB0"))) THEN
   SUBGOAL_THEN
     `l4_vis_defeq961 env uvars (MAP (unf:l4_vexpr961->l4_vexpr961) g) ((unf:l4_vexpr961->l4_vexpr961) dom) ((unf:l4_vexpr961->l4_vexpr961) dom) (L4VSort961 u1) /\
      l4_vis_defeq961 env uvars (CONS ((unf:l4_vexpr961->l4_vexpr961) dom) (MAP (unf:l4_vexpr961->l4_vexpr961) g)) ((unf:l4_vexpr961->l4_vexpr961) cod) ((unf:l4_vexpr961->l4_vexpr961) cod) (L4VSort961 v1) /\
      l4_vis_defeq961 env uvars (MAP (unf:l4_vexpr961->l4_vexpr961) g) ((unf:l4_vexpr961->l4_vexpr961) dom') ((unf:l4_vexpr961->l4_vexpr961) dom') (L4VSort961 u2) /\
      l4_vis_defeq961 env uvars (CONS ((unf:l4_vexpr961->l4_vexpr961) dom') (MAP (unf:l4_vexpr961->l4_vexpr961) g)) ((unf:l4_vexpr961->l4_vexpr961) cod') ((unf:l4_vexpr961->l4_vexpr961) cod') (L4VSort961 v2)`
     STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
    [MP_TAC (SPECL [`env:l4_venv961`;`dv:l4_vdef_val971`;`env1:l4_venv961`;
                    `uvars:num`;`g:l4_vexpr961 list`;`dom:l4_vexpr961`;`dom:l4_vexpr961`;
                    `L4VSort961 u1`] l4_ad_forward976) THEN
     ASM_REWRITE_TAC [l4_vunfold_const976;GSYM l4_vhas_type961];
     MP_TAC (SPECL [`env:l4_venv961`;`dv:l4_vdef_val971`;`env1:l4_venv961`;
                    `uvars:num`;`CONS (dom:l4_vexpr961) g`;`cod:l4_vexpr961`;`cod:l4_vexpr961`;
                    `L4VSort961 v1`] l4_ad_forward976) THEN
     ASM_REWRITE_TAC [l4_vunfold_const976;MAP;GSYM l4_vhas_type961];
     MP_TAC (SPECL [`env:l4_venv961`;`dv:l4_vdef_val971`;`env1:l4_venv961`;
                    `uvars:num`;`g:l4_vexpr961 list`;`dom':l4_vexpr961`;`dom':l4_vexpr961`;
                    `L4VSort961 u2`] l4_ad_forward976) THEN
     ASM_REWRITE_TAC [l4_vunfold_const976;GSYM l4_vhas_type961];
     MP_TAC (SPECL [`env:l4_venv961`;`dv:l4_vdef_val971`;`env1:l4_venv961`;
                    `uvars:num`;`CONS (dom':l4_vexpr961) g`;`cod':l4_vexpr961`;`cod':l4_vexpr961`;
                    `L4VSort961 v2`] l4_ad_forward976) THEN
     ASM_REWRITE_TAC [l4_vunfold_const976;MAP;GSYM l4_vhas_type961]];
    ALL_TAC] THEN
   (* Align u0 with u1 *)
   SUBGOAL_THEN `l4_vlevel_equiv961 u0 u1 /\ l4_vlevel_wf961 uvars u0` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
    [MATCH_MP_TAC l4_vis_defeq_u_sort_inv972 THEN
     MAP_EVERY EXISTS_TAC [`env:l4_venv961`;`uvars:num`;`MAP (unf:l4_vexpr961->l4_vexpr961) g`] THEN
     ASM_REWRITE_TAC [l4_vis_defeq_u961] THEN
     MP_TAC (SPECL [`env:l4_venv961`;`uvars:num`;`MAP (unf:l4_vexpr961->l4_vexpr961) g`;
                    `(unf:l4_vexpr961->l4_vexpr961) dom`;`(unf:l4_vexpr961->l4_vexpr961) dom`;
                    `(unf:l4_vexpr961->l4_vexpr961) dom`;`L4VSort961 u0`;`L4VSort961 u1`]
       l4_vis_defeq_uniq_same972) THEN
     ASM_MESON_TAC [l4_vis_defeq_refl_l_eq976];
     MP_TAC (SPECL [`env:l4_venv961`;`uvars:num`;`MAP (unf:l4_vexpr961->l4_vexpr961) g`;
                    `(unf:l4_vexpr961->l4_vexpr961) dom`;`(unf:l4_vexpr961->l4_vexpr961) dom'`;
                    `L4VSort961 u0`] l4_vis_defeq_wf_level_wf976) THEN
     ASM_SIMP_TAC [l4_vctx_wf_level_wf976;l4_vexpr_level_wf966]];
    ALL_TAC] THEN
   SUBGOAL_THEN `l4_vis_defeq961 env uvars (MAP (unf:l4_vexpr961->l4_vexpr961) g) ((unf:l4_vexpr961->l4_vexpr961) dom) ((unf:l4_vexpr961->l4_vexpr961) dom') (L4VSort961 u1)`
     (LABEL_TAC "HA_u1") THENL
   [MATCH_MP_TAC l4_vis_defeq_conv961 THEN
    MAP_EVERY EXISTS_TAC [`L4VSort961 u0`;`L4VLSucc961 u0`] THEN
    ASM_REWRITE_TAC [] THEN MATCH_MP_TAC l4_vis_defeq_sort961 THEN ASM_REWRITE_TAC [];
    ALL_TAC] THEN
   SUBGOAL_THEN `l4_vctx_wf966 env uvars (CONS ((unf:l4_vexpr961->l4_vexpr961) dom) (MAP (unf:l4_vexpr961->l4_vexpr961) g)) /\
                 l4_vctx_wf966 env uvars (CONS ((unf:l4_vexpr961->l4_vexpr961) dom') (MAP (unf:l4_vexpr961->l4_vexpr961) g))` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC [l4_vctx_wf966;l4_vis_type961;l4_vhas_type961] THEN ASM_MESON_TAC [];
    ALL_TAC] THEN
   (* Align v0 with v1 *)
   SUBGOAL_THEN `l4_vlevel_equiv961 v0 v1 /\ l4_vlevel_wf961 uvars v0` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
    [MATCH_MP_TAC l4_vis_defeq_u_sort_inv972 THEN
     MAP_EVERY EXISTS_TAC [`env:l4_venv961`;`uvars:num`;
                           `CONS ((unf:l4_vexpr961->l4_vexpr961) dom) (MAP (unf:l4_vexpr961->l4_vexpr961) g)`] THEN
     ASM_REWRITE_TAC [l4_vis_defeq_u961] THEN
     MP_TAC (SPECL [`env:l4_venv961`;`uvars:num`;
                    `CONS ((unf:l4_vexpr961->l4_vexpr961) dom) (MAP (unf:l4_vexpr961->l4_vexpr961) g)`;
                    `(unf:l4_vexpr961->l4_vexpr961) cod`;`(unf:l4_vexpr961->l4_vexpr961) cod`;
                    `(unf:l4_vexpr961->l4_vexpr961) cod`;`L4VSort961 v0`;`L4VSort961 v1`]
       l4_vis_defeq_uniq_same972) THEN
     ASM_MESON_TAC [l4_vis_defeq_refl_l_eq976];
     MP_TAC (SPECL [`env:l4_venv961`;`uvars:num`;
                    `CONS ((unf:l4_vexpr961->l4_vexpr961) dom) (MAP (unf:l4_vexpr961->l4_vexpr961) g)`;
                    `(unf:l4_vexpr961->l4_vexpr961) cod`;`(unf:l4_vexpr961->l4_vexpr961) cod'`;
                    `L4VSort961 v0`] l4_vis_defeq_wf_level_wf976) THEN
     ASM_SIMP_TAC [l4_vctx_wf_level_wf976;l4_vexpr_level_wf966]];
    ALL_TAC] THEN
   SUBGOAL_THEN `l4_vis_defeq961 env uvars (CONS ((unf:l4_vexpr961->l4_vexpr961) dom) (MAP (unf:l4_vexpr961->l4_vexpr961) g))
                   ((unf:l4_vexpr961->l4_vexpr961) cod) ((unf:l4_vexpr961->l4_vexpr961) cod') (L4VSort961 v1)` (LABEL_TAC "HB_v1") THENL
   [MATCH_MP_TAC l4_vis_defeq_conv961 THEN
    MAP_EVERY EXISTS_TAC [`L4VSort961 v0`;`L4VLSucc961 v0`] THEN
    ASM_REWRITE_TAC [] THEN MATCH_MP_TAC l4_vis_defeq_sort961 THEN ASM_REWRITE_TAC [];
    ALL_TAC] THEN
   (* Show vlevel_equiv v1 v2 and u1 u2 *)
   SUBGOAL_THEN `l4_vlevel_equiv961 v1 v2` (LABEL_TAC "Heq_v12") THENL
   [SUBGOAL_THEN `l4_vis_defeq961 env uvars (CONS ((unf:l4_vexpr961->l4_vexpr961) dom') (MAP (unf:l4_vexpr961->l4_vexpr961) g))
                    ((unf:l4_vexpr961->l4_vexpr961) cod') ((unf:l4_vexpr961->l4_vexpr961) cod') (L4VSort961 v1)` ASSUME_TAC THENL
    [MATCH_MP_TAC l4_vis_defeq_defeqDFC966 THEN
     MAP_EVERY EXISTS_TAC [`MAP (unf:l4_vexpr961->l4_vexpr961) g`;
                           `CONS ((unf:l4_vexpr961->l4_vexpr961) dom) (MAP (unf:l4_vexpr961->l4_vexpr961) g)`] THEN
     ASM_SIMP_TAC [l4_venv_wf_closed966] THEN CONJ_TAC THENL
     [MATCH_MP_TAC l4_vis_defeq_ctx_succ966 THEN EXISTS_TAC `u1:l4_vlevel961` THEN
      ASM_REWRITE_TAC [l4_vis_defeq_ctx_zero966];
      ASM_MESON_TAC [l4_vis_defeq_refl_r_eq976]];
     ALL_TAC] THEN
    MATCH_MP_TAC l4_vis_defeq_u_sort_inv972 THEN
    MAP_EVERY EXISTS_TAC [`env:l4_venv961`;`uvars:num`;
                          `CONS ((unf:l4_vexpr961->l4_vexpr961) dom') (MAP (unf:l4_vexpr961->l4_vexpr961) g)`] THEN
    ASM_REWRITE_TAC [l4_vis_defeq_u961] THEN
    MP_TAC (SPECL [`env:l4_venv961`;`uvars:num`;
                   `CONS ((unf:l4_vexpr961->l4_vexpr961) dom') (MAP (unf:l4_vexpr961->l4_vexpr961) g)`;
                   `(unf:l4_vexpr961->l4_vexpr961) cod'`;`(unf:l4_vexpr961->l4_vexpr961) cod'`;
                   `(unf:l4_vexpr961->l4_vexpr961) cod'`;`L4VSort961 v1`;`L4VSort961 v2`]
      l4_vis_defeq_uniq_same972) THEN
    ASM_REWRITE_TAC [] THEN MESON_TAC [];
    ALL_TAC] THEN
   SUBGOAL_THEN `l4_vlevel_equiv961 u1 u2` (LABEL_TAC "Heq_u12") THENL
   [MATCH_MP_TAC l4_vis_defeq_u_sort_inv972 THEN
    MAP_EVERY EXISTS_TAC [`env:l4_venv961`;`uvars:num`;`MAP (unf:l4_vexpr961->l4_vexpr961) g`] THEN
    ASM_REWRITE_TAC [l4_vis_defeq_u961] THEN
    MP_TAC (SPECL [`env:l4_venv961`;`uvars:num`;`MAP (unf:l4_vexpr961->l4_vexpr961) g`;
                   `(unf:l4_vexpr961->l4_vexpr961) dom'`;`(unf:l4_vexpr961->l4_vexpr961) dom'`;
                   `(unf:l4_vexpr961->l4_vexpr961) dom'`;`L4VSort961 u1`;`L4VSort961 u2`]
      l4_vis_defeq_uniq_same972) THEN
    ASM_MESON_TAC [l4_vis_defeq_refl_r_eq976];
    ALL_TAC] THEN
   (* Lift back HA_u1 and HB_v1 to env2 and bridge dom <-> unf dom, cod <-> unf cod *)
   SUBGOAL_THEN `l4_vctx_wf966 env2 uvars (CONS dom g) /\ l4_vctx_wf966 env2 uvars (CONS dom' g)`
     STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC [l4_vctx_wf966;l4_vis_type961] THEN ASM_MESON_TAC []; ALL_TAC] THEN
   SUBGOAL_THEN `l4_vis_defeq961 env2 uvars g ((unf:l4_vexpr961->l4_vexpr961) dom) ((unf:l4_vexpr961->l4_vexpr961) dom') (L4VSort961 u1) /\
                 l4_vis_defeq961 env2 uvars (CONS dom g) ((unf:l4_vexpr961->l4_vexpr961) cod) ((unf:l4_vexpr961->l4_vexpr961) cod') (L4VSort961 v1)`
     STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "env2" THEN CONJ_TAC THEN MATCH_MP_TAC l4_ad_lift_back976 THEN
    EXISTS_TAC `env:l4_venv961` THEN EXPAND_TAC "unf" THEN ASM_REWRITE_TAC [MAP];
    ALL_TAC] THEN
   SUBGOAL_THEN `l4_vis_defeq961 env2 uvars g dom ((unf:l4_vexpr961->l4_vexpr961) dom) (L4VSort961 u1) /\
                 l4_vis_defeq961 env2 uvars g dom' ((unf:l4_vexpr961->l4_vexpr961) dom') (L4VSort961 u2) /\
                 l4_vis_defeq961 env2 uvars (CONS dom g) cod ((unf:l4_vexpr961->l4_vexpr961) cod) (L4VSort961 v1) /\
                 l4_vis_defeq961 env2 uvars (CONS dom' g) cod' ((unf:l4_vexpr961->l4_vexpr961) cod') (L4VSort961 v2)`
     STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "unf" THEN EXPAND_TAC "env2" THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC l4_ad_has_type_unf976 THEN EXISTS_TAC `env:l4_venv961` THEN ASM_REWRITE_TAC [];
    ALL_TAC] THEN
   SUBGOAL_THEN `l4_vis_defeq961 env2 uvars g dom dom' (L4VSort961 u1)` (LABEL_TAC "HAA'") THENL
   [MATCH_MP_TAC l4_vis_defeq_trans961 THEN EXISTS_TAC `(unf:l4_vexpr961->l4_vexpr961) dom` THEN
    ASM_REWRITE_TAC [] THEN
    MATCH_MP_TAC l4_vis_defeq_trans961 THEN EXISTS_TAC `(unf:l4_vexpr961->l4_vexpr961) dom'` THEN
    ASM_REWRITE_TAC [] THEN MATCH_MP_TAC l4_vis_defeq_symm961 THEN
    MATCH_MP_TAC l4_vis_defeq_conv961 THEN
    MAP_EVERY EXISTS_TAC [`L4VSort961 u2`;`L4VLSucc961 u2`] THEN
    ASM_REWRITE_TAC [] THEN MATCH_MP_TAC l4_vis_defeq_sort961 THEN
    ASM_MESON_TAC [l4_vlevel_equiv_symm961];
    ALL_TAC] THEN
   SUBGOAL_THEN `l4_vis_defeq961 env2 uvars (CONS dom g) cod cod' (L4VSort961 v1)` (LABEL_TAC "HBB'") THENL
   [MATCH_MP_TAC l4_vis_defeq_trans961 THEN EXISTS_TAC `(unf:l4_vexpr961->l4_vexpr961) cod` THEN
    ASM_REWRITE_TAC [] THEN
    MATCH_MP_TAC l4_vis_defeq_trans961 THEN EXISTS_TAC `(unf:l4_vexpr961->l4_vexpr961) cod'` THEN
    ASM_REWRITE_TAC [] THEN MATCH_MP_TAC l4_vis_defeq_symm961 THEN
    MATCH_MP_TAC l4_vis_defeq_defeqDFC966 THEN
    MAP_EVERY EXISTS_TAC [`g:l4_vexpr961 list`;`CONS (dom':l4_vexpr961) g`] THEN
    ASM_SIMP_TAC [l4_venv_wf_closed966] THEN CONJ_TAC THENL
    [MATCH_MP_TAC l4_vis_defeq_ctx_succ966 THEN EXISTS_TAC `u1:l4_vlevel961` THEN
     ASM_MESON_TAC [l4_vis_defeq_ctx_zero966;l4_vis_defeq_symm961];
     MATCH_MP_TAC l4_vis_defeq_conv961 THEN
     MAP_EVERY EXISTS_TAC [`L4VSort961 v2`;`L4VLSucc961 v2`] THEN
     ASM_REWRITE_TAC [] THEN MATCH_MP_TAC l4_vis_defeq_sort961 THEN
     ASM_MESON_TAC [l4_vlevel_equiv_symm961]];
    ALL_TAC] THEN
   CONJ_TAC THENL
   [EXISTS_TAC `u1:l4_vlevel961` THEN ASM_REWRITE_TAC [] THEN
    MATCH_MP_TAC l4_vhas_type_stratified_mono970 THEN EXISTS_TAC `m1:num` THEN
    ASM_REWRITE_TAC [] THEN ASM_ARITH_TAC;
    EXISTS_TAC `v1:l4_vlevel961` THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL
    [MATCH_MP_TAC l4_vhas_type_stratified_mono970 THEN EXISTS_TAC `m1:num` THEN
     ASM_REWRITE_TAC [] THEN ASM_ARITH_TAC;
     MATCH_MP_TAC l4_vhas_type_stratified_mono970 THEN EXISTS_TAC `SUC m2` THEN
     CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
     MATCH_MP_TAC l4_vhas_type_stratified_defeq970 THEN
     MAP_EVERY EXISTS_TAC [`L4VLSucc961 v2`;`L4VSort961 v2`] THEN
     ASM_REWRITE_TAC [l4_vlevel_wf961] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC l4_vis_defeq_sort961 THEN ASM_MESON_TAC [l4_vlevel_equiv_symm961];
      MATCH_MP_TAC l4_vhas_type_stratified_base970 THEN
      MATCH_MP_TAC l4_vhas_type_stratified_sort970 THEN
      ASM_REWRITE_TAC [l4_vlevel_equiv_refl961];
      MATCH_MP_TAC l4_vhas_type_stratified_base970 THEN
      MATCH_MP_TAC l4_vhas_type_stratified_sort970 THEN
      ASM_REWRITE_TAC []]]];
   (* 3. sort_forallE_inv *)
   REPEAT STRIP_TAC THEN
   UNDISCH_TAC `l4_vis_defeq_u961 env2 uvars g (L4VSort961 u) (L4VForallE961 dom cod)` THEN
   REWRITE_TAC [l4_vis_defeq_u961] THEN DISCH_THEN (X_CHOOSE_TAC `ty:l4_vexpr961`) THEN
   MP_TAC (SPECL [`env:l4_venv961`;`uvars:num`;`MAP (unf:l4_vexpr961->l4_vexpr961) g`;
                  `u:l4_vlevel961`;`(unf:l4_vexpr961->l4_vexpr961) dom`;
                  `(unf:l4_vexpr961->l4_vexpr961) cod`] l4_vis_defeq_u_sort_forallE_inv972) THEN
   ANTS_TAC THENL
   [ASM_REWRITE_TAC [] THEN EXPAND_TAC "unf" THEN MATCH_MP_TAC l4_ad_forward_ctx976 THEN
    EXISTS_TAC `env1:l4_venv961` THEN ASM_REWRITE_TAC [];
    REWRITE_TAC [l4_vis_defeq_u961] THEN
    EXISTS_TAC `(unf:l4_vexpr961->l4_vexpr961) ty` THEN
    MP_TAC (SPECL [`env:l4_venv961`;`dv:l4_vdef_val971`;`env1:l4_venv961`;
                   `uvars:num`;`g:l4_vexpr961 list`;`L4VSort961 u`;
                   `L4VForallE961 dom cod`;`ty:l4_vexpr961`] l4_ad_forward976) THEN
    ASM_REWRITE_TAC [l4_vunfold_const976]];
   (* 4. weakN_iff *)
   REPEAT STRIP_TAC THEN EQ_TAC THENL
   [REWRITE_TAC [l4_vis_defeq_u961] THEN DISCH_THEN (X_CHOOSE_TAC `ty:l4_vexpr961`) THEN
    SUBGOAL_THEN `l4_vctx_wf966 env2 uvars g` (LABEL_TAC "HG") THENL
    [EXPAND_TAC "env2" THEN MATCH_MP_TAC l4_ad_weakN_ctx_wf_ind976 THEN
     MAP_EVERY EXISTS_TAC [`n:num`;`k:num`;`g':l4_vexpr961 list`;`env:l4_venv961`] THEN
     ASM_REWRITE_TAC [];
     ALL_TAC] THEN
    SUBGOAL_THEN `(?t1. l4_vhas_type961 env2 uvars g e1 t1) /\
                  (?t2. l4_vhas_type961 env2 uvars g e2 t2)` STRIP_ASSUME_TAC THENL
    [CONJ_TAC THEN EXPAND_TAC "env2" THEN MATCH_MP_TAC l4_ad_weakN_expr_wf976 THEN
     MAP_EVERY EXISTS_TAC [`env:l4_venv961`;`n:num`;`k:num`;`g':l4_vexpr961 list`] THEN
     ASM_REWRITE_TAC [l4_vhas_type961] THEN
     ASM_MESON_TAC [l4_vis_defeq_refl_l_eq976;l4_vis_defeq_refl_r_eq976];
     ALL_TAC] THEN
    SUBGOAL_THEN `!e m j. l4_vliftN961 ((unf:l4_vexpr961->l4_vexpr961) e) m j = (unf:l4_vexpr961->l4_vexpr961) (l4_vliftN961 e m j)` (LABEL_TAC "Hcomm") THENL
    [EXPAND_TAC "unf" THEN ASM_SIMP_TAC [l4_vunfold_const_vliftN976]; ALL_TAC] THEN
    SUBGOAL_THEN `l4_vctx_wf966 env uvars (MAP (unf:l4_vexpr961->l4_vexpr961) g')` (LABEL_TAC "HG'_u") THENL
    [EXPAND_TAC "unf" THEN MATCH_MP_TAC l4_ad_forward_ctx976 THEN
     EXISTS_TAC `env1:l4_venv961` THEN ASM_REWRITE_TAC [];
     ALL_TAC] THEN
    SUBGOAL_THEN `l4_vctx_liftN966 n k (MAP (unf:l4_vexpr961->l4_vexpr961) g) (MAP (unf:l4_vexpr961->l4_vexpr961) g')` (LABEL_TAC "Wu") THENL
    [MATCH_MP_TAC l4_vctx_liftN_map_f976 THEN ASM_REWRITE_TAC []; ALL_TAC] THEN
    SUBGOAL_THEN `l4_vis_defeq_u961 env uvars (MAP (unf:l4_vexpr961->l4_vexpr961) g) ((unf:l4_vexpr961->l4_vexpr961) e1) ((unf:l4_vexpr961->l4_vexpr961) e2)` MP_TAC THENL
    [MP_TAC (SPECL [`env:l4_venv961`;`uvars:num`;`n:num`;`k:num`;
                    `MAP (unf:l4_vexpr961->l4_vexpr961) g`;`MAP (unf:l4_vexpr961->l4_vexpr961) g'`;
                    `(unf:l4_vexpr961->l4_vexpr961) e1`;`(unf:l4_vexpr961->l4_vexpr961) e2`]
       l4_vis_defeq_u_weakN_iff972) THEN
     ASM_REWRITE_TAC [l4_vis_defeq_u961] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN
     EXISTS_TAC `(unf:l4_vexpr961->l4_vexpr961) ty` THEN
     EXPAND_TAC "unf" THEN MATCH_MP_TAC l4_ad_forward976 THEN
     EXISTS_TAC `env1:l4_venv961` THEN ASM_REWRITE_TAC [];
     ALL_TAC] THEN
    REMOVE_THEN "Hcomm" (K ALL_TAC) THEN
    REWRITE_TAC [l4_vis_defeq_u961] THEN DISCH_THEN (X_CHOOSE_TAC `tu:l4_vexpr961`) THEN
    SUBGOAL_THEN `l4_vis_defeq961 env2 uvars g ((unf:l4_vexpr961->l4_vexpr961) e1) ((unf:l4_vexpr961->l4_vexpr961) e2) tu` (LABEL_TAC "HTu2") THENL
    [EXPAND_TAC "env2" THEN MATCH_MP_TAC l4_ad_lift_back976 THEN
     EXISTS_TAC `env:l4_venv961` THEN EXPAND_TAC "unf" THEN ASM_REWRITE_TAC [];
     ALL_TAC] THEN
    SUBGOAL_THEN `l4_vis_defeq961 env2 uvars g e1 ((unf:l4_vexpr961->l4_vexpr961) e1) t1 /\
                  l4_vis_defeq961 env2 uvars g e2 ((unf:l4_vexpr961->l4_vexpr961) e2) t2` STRIP_ASSUME_TAC THENL
    [EXPAND_TAC "unf" THEN EXPAND_TAC "env2" THEN CONJ_TAC THEN
     MATCH_MP_TAC l4_ad_has_type_unf976 THEN EXISTS_TAC `env:l4_venv961` THEN ASM_REWRITE_TAC [];
     ALL_TAC] THEN
    SUBGOAL_THEN `(?u1. l4_vis_defeq961 env2 uvars g t1 tu (L4VSort961 u1)) /\
                  (?u2. l4_vis_defeq961 env2 uvars g t2 tu (L4VSort961 u2))` STRIP_ASSUME_TAC THENL
    [EXPAND_TAC "env2" THEN CONJ_TAC THEN MATCH_MP_TAC l4_ad_type_conv976 THENL
     [MAP_EVERY EXISTS_TAC [`env:l4_venv961`;`(unf:l4_vexpr961->l4_vexpr961) e1`] THEN
      ASM_REWRITE_TAC [] THEN CONJ_TAC THENL
      [MATCH_MP_TAC l4_vis_defeq_refl_r961 THEN EXISTS_TAC `e1:l4_vexpr961` THEN ASM_REWRITE_TAC [];
       MATCH_MP_TAC l4_vis_defeq_refl_l961 THEN EXISTS_TAC `(unf:l4_vexpr961->l4_vexpr961) e2` THEN ASM_REWRITE_TAC []];
      MAP_EVERY EXISTS_TAC [`env:l4_venv961`;`(unf:l4_vexpr961->l4_vexpr961) e2`] THEN
      ASM_REWRITE_TAC [] THEN CONJ_TAC THENL
      [MATCH_MP_TAC l4_vis_defeq_refl_r961 THEN EXISTS_TAC `e2:l4_vexpr961` THEN ASM_REWRITE_TAC [];
       MATCH_MP_TAC l4_vis_defeq_refl_r961 THEN EXISTS_TAC `(unf:l4_vexpr961->l4_vexpr961) e1` THEN ASM_REWRITE_TAC []]];
     ALL_TAC] THEN
    EXISTS_TAC `tu:l4_vexpr961` THEN
    MATCH_MP_TAC l4_vis_defeq_trans961 THEN EXISTS_TAC `(unf:l4_vexpr961->l4_vexpr961) e1` THEN
    CONJ_TAC THENL
    [MATCH_MP_TAC l4_vis_defeq_conv961 THEN MAP_EVERY EXISTS_TAC [`t1:l4_vexpr961`;`u1:l4_vlevel961`] THEN
     ASM_REWRITE_TAC [];
     MATCH_MP_TAC l4_vis_defeq_trans961 THEN EXISTS_TAC `(unf:l4_vexpr961->l4_vexpr961) e2` THEN
     ASM_REWRITE_TAC [] THEN MATCH_MP_TAC l4_vis_defeq_symm961 THEN
     MATCH_MP_TAC l4_vis_defeq_conv961 THEN MAP_EVERY EXISTS_TAC [`t2:l4_vexpr961`;`u2:l4_vlevel961`] THEN
     ASM_REWRITE_TAC []];
    REWRITE_TAC [l4_vis_defeq_u961] THEN DISCH_THEN (X_CHOOSE_TAC `ty:l4_vexpr961`) THEN
    EXISTS_TAC `l4_vliftN961 ty n k` THEN
    MATCH_MP_TAC l4_vis_defeq_weakN966 THEN EXISTS_TAC `g:l4_vexpr961 list` THEN
    ASM_SIMP_TAC [l4_venv_wf_closed966]]]);;

(* ========================================================================= *)
(* 4. Preservation of ALL 4 Fields of DefEqInjectivity under add_const       *)
(* ========================================================================= *)

(* Finite-graph union-find on universe level lists *)
let l4_merge_edge976 = new_definition
 `l4_merge_edge976 (a:l4_vlevel961 list) (b:l4_vlevel961 list)
    (f:l4_vlevel961 list->l4_vlevel961 list) x =
   if f x = f b then f a else f x`;;

let l4_union_find976 = new_recursive_definition list_RECURSION
 `(l4_union_find976 [] (x:l4_vlevel961 list) = x) /\
  (l4_union_find976 (CONS e es) x =
     l4_merge_edge976 (FST e) (SND e) (l4_union_find976 es) x)`;;

let l4_uf_edge_eq976 = prove
 (`!es a b. MEM (a,b) es ==> l4_union_find976 es a = l4_union_find976 es b`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC [MEM;l4_union_find976] THEN
  DISCH_THEN (DISJ_CASES_THEN ASSUME_TAC) THENL
  [FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN
   REWRITE_TAC [FST;SND;l4_merge_edge976] THEN COND_CASES_TAC THEN REFL_TAC;
   REWRITE_TAC [l4_merge_edge976] THEN
   SUBGOAL_THEN `l4_union_find976 t a = l4_union_find976 t b` SUBST1_TAC THENL
   [ASM_MESON_TAC []; REFL_TAC]]);;

let l4_uf_equiv976 = prove
 (`!es x.
   ALL (\p. ALL2 l4_vlevel_equiv961 (FST p) (SND p)) es ==>
   ALL2 l4_vlevel_equiv961 (l4_union_find976 es x) x`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN
  REWRITE_TAC [ALL;l4_union_find976;l4_all2_vlevel_equiv_refl970] THEN
  STRIP_TAC THEN REWRITE_TAC [l4_merge_edge976] THEN COND_CASES_TAC THENL
  [MATCH_MP_TAC l4_all2_vlevel_equiv_trans976 THEN
   EXISTS_TAC `FST (h:l4_vlevel961 list # l4_vlevel961 list)` THEN
   CONJ_TAC THENL [ASM_MESON_TAC []; ALL_TAC] THEN
   MATCH_MP_TAC l4_all2_vlevel_equiv_trans976 THEN
   EXISTS_TAC `SND (h:l4_vlevel961 list # l4_vlevel961 list)` THEN
   ASM_REWRITE_TAC [] THEN
   MATCH_MP_TAC l4_all2_vlevel_equiv_trans976 THEN
   EXISTS_TAC `l4_union_find976 t (SND (h:l4_vlevel961 list # l4_vlevel961 list))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC l4_all2_vlevel_equiv_symm976 THEN ASM_MESON_TAC [];
    FIRST_ASSUM (fun th -> REWRITE_TAC [GSYM th]) THEN ASM_MESON_TAC []];
   ASM_MESON_TAC []]);;

let l4_uf_in_verts976 = prove
 (`!es v x.
   (!a b. MEM (a,b) es ==> MEM a v /\ MEM b v) /\ MEM x v ==>
   MEM (l4_union_find976 es x) v`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC [l4_union_find976;MEM] THEN
  STRIP_TAC THEN REWRITE_TAC [l4_merge_edge976] THEN COND_CASES_TAC THENL
  [FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC [];
    FIRST_ASSUM (MP_TAC o SPECL [`FST (h:l4_vlevel961 list # l4_vlevel961 list)`;
                                 `SND (h:l4_vlevel961 list # l4_vlevel961 list)`]) THEN
    REWRITE_TAC [PAIR] THEN MESON_TAC []];
   FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC []]);;

let l4_list_index976 = new_recursive_definition list_RECURSION
 `(l4_list_index976 [] (x:l4_vlevel961 list) = 0) /\
  (l4_list_index976 (CONS y ys) x = if y = x then 0 else SUC (l4_list_index976 ys x))`;;

let l4_list_index_spec976 = prove
 (`!v x. MEM x v ==> l4_list_index976 v x < LENGTH v /\ EL (l4_list_index976 v x) v = x`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN REWRITE_TAC [MEM;l4_list_index976;LENGTH] THEN
  STRIP_TAC THENL
  [ASM_REWRITE_TAC [EL;HD;ARITH_RULE `0 < SUC n`];
   COND_CASES_TAC THENL
   [ASM_REWRITE_TAC [EL;HD;ARITH_RULE `0 < SUC n`];
    ASM_SIMP_TAC [EL;TL;LT_SUC]]]);;

let l4_edge_endpoints976 = new_recursive_definition list_RECURSION
 `(l4_edge_endpoints976 [] = ([]:(l4_vlevel961 list) list)) /\
  (l4_edge_endpoints976 (CONS e es) =
     CONS (FST e) (CONS (SND e) (l4_edge_endpoints976 es)))`;;

let l4_edge_endpoints_in976 = prove
 (`!es a b. MEM (a,b) es ==>
   MEM a (l4_edge_endpoints976 es) /\ MEM b (l4_edge_endpoints976 es)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC [MEM;l4_edge_endpoints976] THEN
  STRIP_TAC THENL [FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN REWRITE_TAC [FST;SND]; ASM_MESON_TAC []]);;

let l4_edge_endpoints_append976 = prove
 (`!es1 es2.
   l4_edge_endpoints976 (APPEND es1 es2) =
   APPEND (l4_edge_endpoints976 es1) (l4_edge_endpoints976 es2)`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN ASM_REWRITE_TAC [APPEND;l4_edge_endpoints976]);;

let l4_edge_endpoints_sub976 = prove
 (`!es1 es2 x.
   (!p. MEM p es1 ==> MEM p es2) /\ MEM x (l4_edge_endpoints976 es1) ==>
   MEM x (l4_edge_endpoints976 es2)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC [MEM;l4_edge_endpoints976] THEN
  STRIP_TAC THENL
  [ASM_MESON_TAC [PAIR;l4_edge_endpoints_in976];
   ASM_MESON_TAC [PAIR;l4_edge_endpoints_in976];
   ASM_MESON_TAC []]);;

(* Constant-to-de-Bruijn-variable erasure *)
let l4_erase_c976 = new_recursive_definition l4_vexpr_RECURSION961
 `(l4_erase_c976 (L4VBVar961 i) c idx d = L4VBVar961 i) /\
  (l4_erase_c976 (L4VSort961 u) c idx d = L4VSort961 u) /\
  (l4_erase_c976 (L4VConst961 c' ls) c idx d =
     if c' = c then L4VBVar961 (d + idx ls) else L4VConst961 c' ls) /\
  (l4_erase_c976 (L4VApp961 f a) c idx d =
     L4VApp961 (l4_erase_c976 f c idx d) (l4_erase_c976 a c idx d)) /\
  (l4_erase_c976 (L4VLam961 dom body) c idx d =
     L4VLam961 (l4_erase_c976 dom c idx d) (l4_erase_c976 body c idx (SUC d))) /\
  (l4_erase_c976 (L4VForallE961 dom cod) c idx d =
     L4VForallE961 (l4_erase_c976 dom c idx d) (l4_erase_c976 cod c idx (SUC d)))`;;

let l4_erase_c_ctx976 = new_recursive_definition list_RECURSION
 `(l4_erase_c_ctx976 [] c idx = []) /\
  (l4_erase_c_ctx976 (CONS a g) c idx =
     CONS (l4_erase_c976 a c idx (LENGTH g)) (l4_erase_c_ctx976 g c idx))`;;

let l4_erase_c_ctx_length976 = prove
 (`!g c idx. LENGTH (l4_erase_c_ctx976 g c idx) = LENGTH g`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC [l4_erase_c_ctx976;LENGTH]);;

let l4_erase_c_no_const976 = prove
 (`!e c idx d. l4_vexpr_no_const976 c e ==> l4_erase_c976 e c idx d = e`,
  MATCH_MP_TAC l4_vexpr_INDUCT961 THEN
  REWRITE_TAC [l4_vexpr_no_const976;l4_erase_c976] THEN
  REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC []);;

let l4_erase_c_vliftN976 = prove
 (`!e c idx d n k.
   k <= d ==>
   l4_vliftN961 (l4_erase_c976 e c idx d) n k =
   l4_erase_c976 (l4_vliftN961 e n k) c idx (n + d)`,
  MATCH_MP_TAC l4_vexpr_INDUCT961 THEN
  REWRITE_TAC [l4_erase_c976;l4_vliftN961] THEN REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
  [COND_CASES_TAC THEN REWRITE_TAC [l4_vliftN961;l4_vlift_var961] THEN
   COND_CASES_TAC THENL [ASM_ARITH_TAC; AP_TERM_TAC THEN ARITH_TAC];
   ASM_SIMP_TAC [];
   ASM_SIMP_TAC [] THEN
   SUBGOAL_THEN `SUC (n + d) = n + SUC d` SUBST1_TAC THENL
   [ARITH_TAC; AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
   ASM_SIMP_TAC [] THEN
   SUBGOAL_THEN `SUC (n + d) = n + SUC d` SUBST1_TAC THENL
   [ARITH_TAC; AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]]);;

let l4_erase_c_vlift976 = prove
 (`!e c idx d.
   l4_vlift961 (l4_erase_c976 e c idx d) =
   l4_erase_c976 (l4_vlift961 e) c idx (SUC d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC [l4_vlift961;ARITH_RULE `SUC d = 1 + d`] THEN
  MATCH_MP_TAC l4_erase_c_vliftN976 THEN ARITH_TAC);;

let l4_erase_c_vinst976 = prove
 (`!e c idx v d k.
   l4_vinst961 (l4_erase_c976 e c idx (SUC (k + d))) (l4_erase_c976 v c idx d) k =
   l4_erase_c976 (l4_vinst961 e v k) c idx (k + d)`,
  MATCH_MP_TAC l4_vexpr_INDUCT961 THEN
  REWRITE_TAC [l4_erase_c976;l4_vinst961;l4_vinst_var961] THEN REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
  [REPEAT (COND_CASES_TAC THEN REWRITE_TAC [l4_erase_c976]) THEN
   MATCH_MP_TAC l4_erase_c_vliftN976 THEN ARITH_TAC;
   COND_CASES_TAC THEN REWRITE_TAC [l4_vinst961;l4_vinst_var961] THEN
   SUBGOAL_THEN `~(SUC (k + d) + (idx:l4_vlevel961 list->num) a1 < k) /\
                 ~(SUC (k + d) + (idx:l4_vlevel961 list->num) a1 = k) /\
                 (SUC (k + d) + (idx:l4_vlevel961 list->num) a1) - 1 =
                 (k + d) + (idx:l4_vlevel961 list->num) a1`
     (fun th -> REWRITE_TAC [th]) THEN ARITH_TAC;
   ASM_SIMP_TAC [];
   ASM_SIMP_TAC [] THEN
   SUBGOAL_THEN `SUC (SUC (k + d)) = SUC (SUC k + d) /\ SUC (k + d) = SUC k + d`
     (fun th -> REWRITE_TAC [th]) THENL [ARITH_TAC; ASM_REWRITE_TAC []];
   ASM_SIMP_TAC [] THEN
   SUBGOAL_THEN `SUC (SUC (k + d)) = SUC (SUC k + d) /\ SUC (k + d) = SUC k + d`
     (fun th -> REWRITE_TAC [th]) THENL [ARITH_TAC; ASM_REWRITE_TAC []]]);;

let l4_erase_c_vinst0976 = prove
 (`!e c idx v d.
   l4_vinst0961 (l4_erase_c976 e c idx (SUC d)) (l4_erase_c976 v c idx d) =
   l4_erase_c976 (l4_vinst0961 e v) c idx d`,
  REPEAT GEN_TAC THEN REWRITE_TAC [l4_vinst0961] THEN
  MP_TAC (SPECL [`e:l4_vexpr961`;`c:l4_name`;`idx:l4_vlevel961 list->num`;
                 `v:l4_vexpr961`;`d:num`;`0`] l4_erase_c_vinst976) THEN
  REWRITE_TAC [ADD_CLAUSES]);;

let l4_erase_c_vlookup976 = REWRITE_RULE [RIGHT_IMP_FORALL_THM;IMP_IMP] (prove
 (`!g i ty.
   l4_vlookup961 g i ty ==>
   (!c idx cbot.
      l4_vlookup961 (APPEND (l4_erase_c_ctx976 g c idx) cbot) i
        (l4_erase_c976 ty c idx (LENGTH g)))`,
  MATCH_MP_TAC l4_vlookup_INDUCT961 THEN CONJ_TAC THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC [l4_erase_c_ctx976;APPEND;LENGTH;GSYM l4_erase_c_vlift976] THENL
  [REWRITE_TAC [l4_vlookup_RULES961];
   MATCH_MP_TAC (CONJUNCT2 l4_vlookup_RULES961) THEN ASM_REWRITE_TAC []]));;

let l4_vlookup_cbot976 = prove
 (`!g_pre cbot k.
   k < LENGTH cbot /\ l4_vclosedN961 (EL k cbot) 0 ==>
   l4_vlookup961 (APPEND g_pre cbot) (LENGTH g_pre + k) (EL k cbot)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC [APPEND;LENGTH;ADD_CLAUSES] THENL
  [SPEC_TAC (`k:num`,`k:num`) THEN SPEC_TAC (`cbot:l4_vexpr961 list`,`cbot:l4_vexpr961 list`) THEN
   LIST_INDUCT_TAC THEN INDUCT_TAC THEN REWRITE_TAC [LENGTH;LT;LT_0;EL;HD;TL;LT_SUC] THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `h = l4_vlift961 h` (fun th -> GEN_REWRITE_TAC RAND_CONV [th] THEN REWRITE_TAC [l4_vlookup_RULES961]) THEN
    REWRITE_TAC [l4_vlift961] THEN ONCE_REWRITE_TAC [EQ_SYM_EQ] THEN MATCH_MP_TAC l4_vclosedN_vliftN_eq966 THEN ASM_REWRITE_TAC [];
    STRIP_TAC THEN
    SUBGOAL_THEN `EL k t = l4_vlift961 (EL k t)` (fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THENL
    [REWRITE_TAC [l4_vlift961] THEN ONCE_REWRITE_TAC [EQ_SYM_EQ] THEN MATCH_MP_TAC l4_vclosedN_vliftN_eq966 THEN ASM_REWRITE_TAC [];
     MATCH_MP_TAC (CONJUNCT2 l4_vlookup_RULES961) THEN ASM_SIMP_TAC []]];
   STRIP_TAC THEN
   SUBGOAL_THEN `EL k cbot = l4_vlift961 (EL k cbot)` (fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THENL
   [REWRITE_TAC [l4_vlift961] THEN ONCE_REWRITE_TAC [EQ_SYM_EQ] THEN MATCH_MP_TAC l4_vclosedN_vliftN_eq966 THEN ASM_REWRITE_TAC [];
    MATCH_MP_TAC (CONJUNCT2 l4_vlookup_RULES961) THEN ASM_SIMP_TAC []]]);;

let l4_vctx_liftN_k_le976 = prove
 (`!n k g g'.
   l4_vctx_liftN966 n k g g' ==> k <= LENGTH g /\ LENGTH g' = n + LENGTH g`,
  MATCH_MP_TAC l4_vctx_liftN_INDUCT966 THEN
  REWRITE_TAC [LENGTH_APPEND;LENGTH] THEN ARITH_TAC);;

let l4_erase_c_ctx_append976 = prove
 (`!as_l g c idx.
   ?as'. LENGTH as' = LENGTH as_l /\
         l4_erase_c_ctx976 (APPEND as_l g) c idx = APPEND as' (l4_erase_c_ctx976 g c idx)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC [APPEND;l4_erase_c_ctx976] THENL
  [EXISTS_TAC `[]:l4_vexpr961 list` THEN REWRITE_TAC [LENGTH;APPEND];
   FIRST_X_ASSUM (MP_TAC o SPECL [`g:l4_vexpr961 list`;`c:l4_name`;`idx:l4_vlevel961 list->num`]) THEN
   DISCH_THEN (X_CHOOSE_THEN `as':l4_vexpr961 list` STRIP_ASSUME_TAC) THEN
   EXISTS_TAC `CONS (l4_erase_c976 h c idx (LENGTH (APPEND (t:l4_vexpr961 list) g))) as'` THEN
   ASM_REWRITE_TAC [LENGTH;APPEND]]);;

let l4_erase_c_vctx_liftN976 = REWRITE_RULE [RIGHT_IMP_FORALL_THM;IMP_IMP] (prove
 (`!n k g g'.
   l4_vctx_liftN966 n k g g' ==>
   (!c idx cbot.
      l4_vctx_liftN966 n k
        (APPEND (l4_erase_c_ctx976 g c idx) cbot)
        (APPEND (l4_erase_c_ctx976 g' c idx) cbot))`,
  MATCH_MP_TAC l4_vctx_liftN_STRONG_INDUCT976 THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
  [MP_TAC (SPECL [`prefix:l4_vexpr961 list`;`g:l4_vexpr961 list`;`c:l4_name`;`idx:l4_vlevel961 list->num`]
     l4_erase_c_ctx_append976) THEN
   DISCH_THEN (X_CHOOSE_THEN `as':l4_vexpr961 list` STRIP_ASSUME_TAC) THEN
   ASM_REWRITE_TAC [GSYM APPEND_ASSOC] THEN
   MATCH_MP_TAC l4_vctx_liftN_zero966 THEN ASM_REWRITE_TAC [];
   MP_TAC (SPECL [`n:num`;`k:num`;`g:l4_vexpr961 list`;`g':l4_vexpr961 list`] l4_vctx_liftN_k_le976) THEN
   ASM_REWRITE_TAC [] THEN STRIP_TAC THEN
   ASM_REWRITE_TAC [l4_erase_c_ctx976;APPEND] THEN
   SUBGOAL_THEN `l4_erase_c976 (l4_vliftN961 a n k) c idx (n + LENGTH (g:l4_vexpr961 list)) =
                 l4_vliftN961 (l4_erase_c976 a c idx (LENGTH (g:l4_vexpr961 list))) n k` SUBST1_TAC THENL
   [ONCE_REWRITE_TAC [EQ_SYM_EQ] THEN MATCH_MP_TAC l4_erase_c_vliftN976 THEN ASM_REWRITE_TAC [];
    MATCH_MP_TAC l4_vctx_liftN_succ966 THEN ASM_REWRITE_TAC []]]));;

(* Syntactic occurrences of `L4VConst961 c ls` *)
let l4_expr_c_levels976 = new_recursive_definition l4_vexpr_RECURSION961
 `(l4_expr_c_levels976 (L4VBVar961 i) c = []) /\
  (l4_expr_c_levels976 (L4VSort961 u) c = []) /\
  (l4_expr_c_levels976 (L4VConst961 c' ls) c = if c' = c then [ls] else []) /\
  (l4_expr_c_levels976 (L4VApp961 f a) c =
     APPEND (l4_expr_c_levels976 f c) (l4_expr_c_levels976 a c)) /\
  (l4_expr_c_levels976 (L4VLam961 dom body) c =
     APPEND (l4_expr_c_levels976 dom c) (l4_expr_c_levels976 body c)) /\
  (l4_expr_c_levels976 (L4VForallE961 dom cod) c =
     APPEND (l4_expr_c_levels976 dom c) (l4_expr_c_levels976 cod c))`;;

let l4_ctx_c_levels976 = new_recursive_definition list_RECURSION
 `(l4_ctx_c_levels976 [] c = []) /\
  (l4_ctx_c_levels976 (CONS a g) c = APPEND (l4_expr_c_levels976 a c) (l4_ctx_c_levels976 g c))`;;

let l4_expr_c_levels_no_const976 = prove
 (`!e c. l4_vexpr_no_const976 c e ==> l4_expr_c_levels976 e c = []`,
  MATCH_MP_TAC l4_vexpr_INDUCT961 THEN
  REWRITE_TAC [l4_vexpr_no_const976;l4_expr_c_levels976;APPEND] THEN
  REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC [APPEND]);;

let l4_expr_c_levels_vliftN976 = prove
 (`!e c n k. l4_expr_c_levels976 (l4_vliftN961 e n k) c = l4_expr_c_levels976 e c`,
  MATCH_MP_TAC l4_vexpr_INDUCT961 THEN
  REWRITE_TAC [l4_vliftN961;l4_expr_c_levels976] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC []);;

let l4_expr_c_levels_vinst976 = prove
 (`!e c v k x.
   MEM x (l4_expr_c_levels976 (l4_vinst961 e v k) c) ==>
   MEM x (l4_expr_c_levels976 e c) \/ MEM x (l4_expr_c_levels976 v c)`,
  MATCH_MP_TAC l4_vexpr_INDUCT961 THEN
  REWRITE_TAC [l4_vinst961;l4_vinst_var961;l4_expr_c_levels976;MEM;MEM_APPEND] THEN
  REPEAT CONJ_TAC THENL
  [REPEAT GEN_TAC THEN REPEAT (COND_CASES_TAC THEN REWRITE_TAC [l4_expr_c_levels976;MEM]) THEN
   REWRITE_TAC [l4_expr_c_levels_vliftN976];
   MESON_TAC [];
   MESON_TAC [];
   MESON_TAC []]);;

let l4_expr_c_levels_vlookup976 = prove
 (`!g i ty.
   l4_vlookup961 g i ty ==>
   (!c x. MEM x (l4_expr_c_levels976 ty c) ==> MEM x (l4_ctx_c_levels976 g c))`,
  MATCH_MP_TAC l4_vlookup_INDUCT961 THEN
  REWRITE_TAC [l4_vlift961;l4_expr_c_levels_vliftN976;l4_ctx_c_levels976;MEM_APPEND] THEN
  MESON_TAC []);;

let l4_vclosedN_vliftN_inv976 = prove
 (`!e n k d. k <= d /\ l4_vclosedN961 (l4_vliftN961 e n k) (n + d) ==> l4_vclosedN961 e d`,
  MATCH_MP_TAC l4_vexpr_INDUCT961 THEN
  REWRITE_TAC [l4_vliftN961;l4_vclosedN961;l4_vlift_var961] THEN REPEAT CONJ_TAC THENL
  [REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
   MESON_TAC [];
   REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC [];
    FIRST_X_ASSUM (MATCH_MP_TAC o SPECL [`n:num`;`SUC k`;`SUC d`]) THEN
    ASM_REWRITE_TAC [ADD_CLAUSES;LE_SUC]]]);;

let l4_veq_up_to_levels_symm976 = prove
 (`!uvars e1 e2. l4_veq_up_to_levels970 uvars e1 e2 ==> l4_veq_up_to_levels970 uvars e2 e1`,
  MATCH_MP_TAC l4_veq_up_to_levels_INDUCT970 THEN
  MESON_TAC [l4_veq_up_to_levels_RULES970;l4_vlevel_equiv_symm961;l4_all2_vlevel_equiv_symm976]);;

(* AddConst predicates & helpers *)
let l4_ac_edges_valid976 = new_definition
 `l4_ac_edges_valid976 uvars u0 es <=>
   ALL (\p. ALL (l4_vlevel_wf961 uvars) (FST p) /\
            ALL (l4_vlevel_wf961 uvars) (SND p) /\
            LENGTH (FST p) = u0 /\
            ALL2 l4_vlevel_equiv961 (FST p) (SND p)) es`;;

let l4_ac_verts_valid976 = new_definition
 `l4_ac_verts_valid976 uvars u0 vs <=>
   ALL (\ls. ALL (l4_vlevel_wf961 uvars) ls /\ LENGTH ls = u0) vs`;;

let l4_ac_cbot976 = new_definition
 `l4_ac_cbot976 ty0 vs = MAP (\ls. l4_vinstL961 ls ty0) vs`;;

let l4_ac_idx976 = new_definition
 `l4_ac_idx976 es vs ls = l4_list_index976 vs (l4_union_find976 es ls)`;;

let l4_ac_edges_valid_append976 = prove
 (`!uvars u0 es1 es2.
   l4_ac_edges_valid976 uvars u0 es1 /\ l4_ac_edges_valid976 uvars u0 es2 ==>
   l4_ac_edges_valid976 uvars u0 (APPEND es1 es2)`,
  REWRITE_TAC [l4_ac_edges_valid976;ALL_APPEND]);;

let l4_ac_edges_to_equiv976 = prove
 (`!uvars u0 es.
   l4_ac_edges_valid976 uvars u0 es ==>
   ALL (\p. ALL2 l4_vlevel_equiv961 (FST p) (SND p)) es`,
  REWRITE_TAC [l4_ac_edges_valid976;GSYM ALL_MEM] THEN MESON_TAC []);;

let l4_ac_verts_valid_endpoints976 = prove
 (`!es uvars u0.
   l4_ac_edges_valid976 uvars u0 es ==>
   l4_ac_verts_valid976 uvars u0 (l4_edge_endpoints976 es)`,
  REWRITE_TAC [l4_ac_edges_valid976;l4_ac_verts_valid976] THEN
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC [l4_edge_endpoints976;ALL] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
  [ASM_REWRITE_TAC [];
   ASM_REWRITE_TAC [];
   ASM_REWRITE_TAC [];
   ASM_MESON_TAC [l4_all2_vlevel_equiv_length976];
   FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []]);;

let l4_ac_cbot_wf976 = prove
 (`!vs env ci uvars.
   l4_venv_wf966 env /\
   l4_vconstant_wf966 env ci /\
   l4_ac_verts_valid976 uvars (l4_vc_uvars961 ci) vs ==>
   l4_vctx_wf966 env uvars (l4_ac_cbot976 (l4_vc_type961 ci) vs)`,
  REWRITE_TAC [l4_ac_verts_valid976;l4_ac_cbot976] THEN
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC [ALL;MAP;l4_vctx_wf966] THEN
  STRIP_TAC THEN CONJ_TAC THENL
  [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [];
   UNDISCH_TAC `l4_vconstant_wf966 env ci` THEN
   REWRITE_TAC [l4_vconstant_wf966;l4_vis_type961;l4_vhas_type961] THEN
   DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_TAC `u_ci:l4_vlevel961`) ASSUME_TAC) THEN
   EXISTS_TAC `l4_vlevel_inst961 h u_ci` THEN
   MATCH_MP_TAC l4_vis_defeq_weak0966 THEN ASM_SIMP_TAC [l4_venv_wf_closed966] THEN
   MP_TAC (SPECL [`env:l4_venv961`;`l4_vc_uvars961 ci`;`uvars:num`;`h:l4_vlevel961 list`;
                  `[]:l4_vexpr961 list`;`l4_vc_type961 ci`;`l4_vc_type961 ci`;`L4VSort961 u_ci`]
     l4_vis_defeq_instL966) THEN
   ASM_REWRITE_TAC [MAP;l4_vinstL961]]);;

let l4_ac_forward_exists_ind976 = prove
 (`!env1 uvars g e1 e2 ty.
   l4_vis_defeq961 env1 uvars g e1 e2 ty ==>
   (!env c ci.
      l4_venv_wf966 env /\
      l4_vconstant_wf966 env ci /\
      l4_venv_add_const971 env c ci = SOME env1 ==>
      ?es.
        l4_ac_edges_valid976 uvars (l4_vc_uvars961 ci) es /\
        (!x. MEM x (l4_expr_c_levels976 e1 c) ==>
             MEM x (l4_edge_endpoints976 es) \/ MEM x (l4_ctx_c_levels976 g c)) /\
        (!x. MEM x (l4_expr_c_levels976 e2 c) ==>
             MEM x (l4_edge_endpoints976 es) \/ MEM x (l4_ctx_c_levels976 g c)) /\
        (!x. MEM x (l4_expr_c_levels976 ty c) ==>
             MEM x (l4_edge_endpoints976 es) \/ MEM x (l4_ctx_c_levels976 g c)) /\
        (!es' vs.
           (!p. MEM p es ==> MEM p es') /\
           l4_ac_edges_valid976 uvars (l4_vc_uvars961 ci) es' /\
           l4_ac_verts_valid976 uvars (l4_vc_uvars961 ci) vs /\
           (!a b. MEM (a,b) es' ==> MEM a vs /\ MEM b vs) ==>
           let idx = l4_ac_idx976 es' vs in
           l4_vis_defeq961 env uvars
             (APPEND (l4_erase_c_ctx976 g c idx) (l4_ac_cbot976 (l4_vc_type961 ci) vs))
             (l4_erase_c976 e1 c idx (LENGTH (g:l4_vexpr961 list)))
             (l4_erase_c976 e2 c idx (LENGTH (g:l4_vexpr961 list)))
             (l4_erase_c976 ty c idx (LENGTH (g:l4_vexpr961 list)))))`,
  MATCH_MP_TAC l4_vis_defeq_INDUCT961 THEN REPEAT CONJ_TAC THENL
  [(* bvar *)
   REPEAT STRIP_TAC THEN EXISTS_TAC `[]:(l4_vlevel961 list # l4_vlevel961 list) list` THEN
   REWRITE_TAC [l4_ac_edges_valid976;ALL;l4_expr_c_levels976;MEM;LET_DEF;LET_END_DEF;l4_erase_c976] THEN
   CONJ_TAC THENL
   [ASM_MESON_TAC [l4_expr_c_levels_vlookup976];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC l4_vis_defeq_bvar961 THEN
    MATCH_MP_TAC l4_erase_c_vlookup976 THEN ASM_REWRITE_TAC []];
   (* symm *)
   REPEAT STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o SPECL [`env':l4_venv961`;`c:l4_name`;`ci:l4_vconstant961`]) THEN
   ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN `es:(l4_vlevel961 list # l4_vlevel961 list) list` STRIP_ASSUME_TAC) THEN
   EXISTS_TAC `es:(l4_vlevel961 list # l4_vlevel961 list) list` THEN ASM_REWRITE_TAC [LET_DEF;LET_END_DEF] THEN
   REPEAT STRIP_TAC THEN MATCH_MP_TAC l4_vis_defeq_symm961 THEN
   RULE_ASSUM_TAC (REWRITE_RULE [LET_DEF;LET_END_DEF]) THEN
   FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [];
   (* trans *)
   REPEAT STRIP_TAC THEN
   FIRST_X_ASSUM (MP_TAC o SPECL [`env':l4_venv961`;`c:l4_name`;`ci:l4_vconstant961`]) THEN
   FIRST_X_ASSUM (MP_TAC o SPECL [`env':l4_venv961`;`c:l4_name`;`ci:l4_vconstant961`]) THEN
   ASM_REWRITE_TAC [] THEN
   DISCH_THEN (X_CHOOSE_THEN `es1:(l4_vlevel961 list # l4_vlevel961 list) list` STRIP_ASSUME_TAC) THEN
   DISCH_THEN (X_CHOOSE_THEN `es2:(l4_vlevel961 list # l4_vlevel961 list) list` STRIP_ASSUME_TAC) THEN
   EXISTS_TAC `APPEND (es1:(l4_vlevel961 list # l4_vlevel961 list) list) es2` THEN
   REWRITE_TAC [l4_edge_endpoints_append976;MEM_APPEND;LET_DEF;LET_END_DEF] THEN
   REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC [l4_ac_edges_valid_append976];
    ASM_MESON_TAC [];
    ASM_MESON_TAC [];
    ASM_MESON_TAC [];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC l4_vis_defeq_trans961 THEN
    EXISTS_TAC `l4_erase_c976 e2 c (l4_ac_idx976 es' vs) (LENGTH (g:l4_vexpr961 list))` THEN
    RULE_ASSUM_TAC (REWRITE_RULE [LET_DEF;LET_END_DEF]) THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC []];
   (* sort *)
   REPEAT STRIP_TAC THEN EXISTS_TAC `[]:(l4_vlevel961 list # l4_vlevel961 list) list` THEN
   REWRITE_TAC [l4_ac_edges_valid976;ALL;l4_expr_c_levels976;MEM;LET_DEF;LET_END_DEF;l4_erase_c976] THEN
   REPEAT STRIP_TAC THEN MATCH_MP_TAC l4_vis_defeq_sort961 THEN ASM_REWRITE_TAC [];
   (* const *)
   REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
   SUBGOAL_THEN `~l4_venv_contains971 env' c'` (LABEL_TAC "Hnc") THENL
   [ASM_MESON_TAC [l4_venv_add_const_eq_some971]; ALL_TAC] THEN
   MP_TAC (SPEC `c':l4_name` (MATCH_MP l4_venv_wf_no_const976 (ASSUME `l4_venv_wf966 env'`))) THEN
   ASM_REWRITE_TAC [] THEN STRIP_TAC THEN
   UNDISCH_TAC `l4_venv_lookup_const961 env c cinfo` THEN
   MP_TAC (SPECL [`env':l4_venv961`;`c':l4_name`;`ci:l4_vconstant961`;
                  `env:l4_venv961`;`c:l4_name`;`cinfo:l4_vconstant961`]
     l4_venv_add_const_lookup971) THEN
   ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN
   DISCH_THEN (DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [(* c = c' *)
    SUBGOAL_THEN `l4_vexpr_no_const976 c' (l4_vc_type961 ci)` (LABEL_TAC "Hty_nc") THENL
    [UNDISCH_TAC `l4_vconstant_wf966 env' ci` THEN
     REWRITE_TAC [l4_vconstant_wf966;l4_vis_type961;l4_vhas_type961] THEN
     DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_TAC `u0:l4_vlevel961`) ASSUME_TAC) THEN
     MP_TAC (SPECL [`env':l4_venv961`;`c':l4_name`;`l4_vc_uvars961 ci`;
                    `[]:l4_vexpr961 list`;`l4_vc_type961 ci`;`l4_vc_type961 ci`;`L4VSort961 u0`]
       l4_vis_defeq_no_const_wf976) THEN
     ASM_SIMP_TAC [ALL];
     ALL_TAC] THEN
    EXISTS_TAC `[(ls1:l4_vlevel961 list, ls2:l4_vlevel961 list)]` THEN
    ASM_REWRITE_TAC [l4_ac_edges_valid976;ALL;FST;SND;l4_expr_c_levels976;l4_edge_endpoints976;
                     MEM;LET_DEF;LET_END_DEF;l4_erase_c976] THEN
    REPEAT CONJ_TAC THENL
    [MESON_TAC [];
     MESON_TAC [];
     SUBGOAL_THEN `l4_expr_c_levels976 (l4_vinstL961 ls1 (l4_vc_type961 ci)) c' = []`
       (fun th -> REWRITE_TAC [th;MEM]) THEN
     MATCH_MP_TAC l4_expr_c_levels_no_const976 THEN
     MATCH_MP_TAC l4_vexpr_no_const_vinstL976 THEN ASM_REWRITE_TAC [];
     REPEAT STRIP_TAC THEN
     SUBGOAL_THEN `l4_erase_c976 (l4_vinstL961 ls1 (l4_vc_type961 ci)) c' (l4_ac_idx976 es' vs) (LENGTH (g:l4_vexpr961 list)) =
                   l4_vinstL961 ls1 (l4_vc_type961 ci)` SUBST1_TAC THENL
     [MATCH_MP_TAC l4_erase_c_no_const976 THEN MATCH_MP_TAC l4_vexpr_no_const_vinstL976 THEN
      ASM_REWRITE_TAC [];
      ALL_TAC] THEN
     SUBGOAL_THEN `MEM (ls1, ls2) (es':(l4_vlevel961 list # l4_vlevel961 list) list)` (LABEL_TAC "Hin12") THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC [MEM]; ALL_TAC] THEN
     SUBGOAL_THEN `MEM (ls1:l4_vlevel961 list) vs /\ MEM (ls2:l4_vlevel961 list) vs` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC []; ALL_TAC] THEN
     SUBGOAL_THEN `l4_union_find976 es' ls1 = l4_union_find976 es' ls2` (LABEL_TAC "Huf_eq") THENL
     [MATCH_MP_TAC l4_uf_edge_eq976 THEN ASM_REWRITE_TAC []; ALL_TAC] THEN
     ASM_REWRITE_TAC [l4_ac_idx976] THEN
     ABBREV_TAC `k = l4_list_index976 vs (l4_union_find976 es' ls2)` THEN
     SUBGOAL_THEN `MEM (l4_union_find976 es' ls2) vs` ASSUME_TAC THENL
     [MATCH_MP_TAC l4_uf_in_verts976 THEN ASM_REWRITE_TAC []; ALL_TAC] THEN
     SUBGOAL_THEN `k < LENGTH (vs:(l4_vlevel961 list) list) /\ EL k vs = l4_union_find976 es' ls2`
       STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "k" THEN MATCH_MP_TAC l4_list_index_spec976 THEN ASM_REWRITE_TAC []; ALL_TAC] THEN
     SUBGOAL_THEN `ALL2 l4_vlevel_equiv961 (EL k vs) ls1` (LABEL_TAC "Hrep_eq") THENL
     [ASM_REWRITE_TAC [] THEN
      USE_THEN "Huf_eq" (fun th -> REWRITE_TAC [GSYM th]) THEN
      MATCH_MP_TAC l4_uf_equiv976 THEN MATCH_MP_TAC l4_ac_edges_to_equiv976 THEN
      MAP_EVERY EXISTS_TAC [`uvars:num`;`l4_vc_uvars961 ci`] THEN ASM_REWRITE_TAC [l4_ac_edges_valid976];
      ALL_TAC] THEN
     SUBGOAL_THEN `ALL (l4_vlevel_wf961 uvars) (EL k vs) /\ LENGTH (EL k (vs:(l4_vlevel961 list) list)) = l4_vc_uvars961 ci`
       STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `l4_ac_verts_valid976 uvars (l4_vc_uvars961 ci) vs` THEN
      REWRITE_TAC [l4_ac_verts_valid976;GSYM ALL_MEM] THEN
      DISCH_THEN (MP_TAC o SPEC `EL k (vs:(l4_vlevel961 list) list)`) THEN
      ASM_SIMP_TAC [MEM_EL];
      ALL_TAC] THEN
     UNDISCH_TAC `l4_vconstant_wf966 env' ci` THEN
     REWRITE_TAC [l4_vconstant_wf966;l4_vis_type961;l4_vhas_type961] THEN
     DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_TAC `u_ci:l4_vlevel961`) ASSUME_TAC) THEN
     MATCH_MP_TAC l4_vis_defeq_conv961 THEN
     MAP_EVERY EXISTS_TAC
       [`l4_vinstL961 (EL k vs) (l4_vc_type961 ci)`;`l4_vlevel_inst961 (EL k vs) u_ci`] THEN
     CONJ_TAC THENL
     [MATCH_MP_TAC l4_vis_defeq_weak0966 THEN
      SUBGOAL_THEN `l4_venv_closed966 env'` (fun th -> REWRITE_TAC [th]) THENL
      [MATCH_MP_TAC l4_venv_wf_closed966 THEN ASM_REWRITE_TAC []; ALL_TAC] THEN
      SUBGOAL_THEN `[]:l4_vexpr961 list = MAP (l4_vinstL961 (EL k vs)) []` SUBST1_TAC THENL
      [REWRITE_TAC [MAP]; ALL_TAC] THEN
      SUBGOAL_THEN `L4VSort961 (l4_vlevel_inst961 (EL k vs) u_ci) =
                    l4_vinstL961 (EL k vs) (L4VSort961 u_ci)` SUBST1_TAC THENL
      [REWRITE_TAC [l4_vinstL961]; ALL_TAC] THEN
      MATCH_MP_TAC l4_vis_defeq_instL_r970 THEN
      EXISTS_TAC `l4_vc_uvars961 ci` THEN
      REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE REWRITE_TAC [l4_vctx_wf966]);
      MATCH_MP_TAC l4_vis_defeq_bvar961 THEN
      SUBGOAL_THEN `LENGTH (g:l4_vexpr961 list) = LENGTH (l4_erase_c_ctx976 g c' (l4_ac_idx976 es' vs))`
        SUBST1_TAC THENL [REWRITE_TAC [l4_erase_c_ctx_length976]; ALL_TAC] THEN
      SUBGOAL_THEN `l4_vinstL961 (EL k vs) (l4_vc_type961 ci) =
                    EL k (l4_ac_cbot976 (l4_vc_type961 ci) vs)` SUBST1_TAC THENL
      [REWRITE_TAC [l4_ac_cbot976] THEN ASM_SIMP_TAC [EL_MAP]; ALL_TAC] THEN
      MATCH_MP_TAC l4_vlookup_cbot976 THEN
      REWRITE_TAC [l4_ac_cbot976;LENGTH_MAP] THEN
      ASM_SIMP_TAC [EL_MAP;l4_vinstL_preserves_vclosedN966]]];
    (* c <> c' *)
    SUBGOAL_THEN `~(c:l4_name = c')` (LABEL_TAC "Hne") THENL
    [ASM_MESON_TAC [l4_venv_contains971]; ALL_TAC] THEN
    EXISTS_TAC `[]:(l4_vlevel961 list # l4_vlevel961 list) list` THEN
    ASM_REWRITE_TAC [l4_ac_edges_valid976;ALL;l4_expr_c_levels976;MEM;LET_DEF;LET_END_DEF;l4_erase_c976] THEN
    CONJ_TAC THENL
    [SUBGOAL_THEN `l4_expr_c_levels976 (l4_vinstL961 ls1 (l4_vc_type961 cinfo)) c' = []`
       (fun th -> REWRITE_TAC [th;MEM]) THEN
     MATCH_MP_TAC l4_expr_c_levels_no_const976 THEN
     MATCH_MP_TAC l4_vexpr_no_const_vinstL976 THEN ASM_MESON_TAC [];
     REPEAT STRIP_TAC THEN
     SUBGOAL_THEN `l4_erase_c976 (l4_vinstL961 ls1 (l4_vc_type961 cinfo)) c'
                     (l4_ac_idx976 es' vs) (LENGTH (g:l4_vexpr961 list)) =
                   l4_vinstL961 ls1 (l4_vc_type961 cinfo)` SUBST1_TAC THENL
     [MATCH_MP_TAC l4_erase_c_no_const976 THEN MATCH_MP_TAC l4_vexpr_no_const_vinstL976 THEN
      ASM_MESON_TAC [];
      MATCH_MP_TAC l4_vis_defeq_const961 THEN ASM_REWRITE_TAC []]]];
   (* app *)
   REPEAT STRIP_TAC THEN
   FIRST_X_ASSUM (MP_TAC o SPECL [`env':l4_venv961`;`c:l4_name`;`ci:l4_vconstant961`]) THEN
   FIRST_X_ASSUM (MP_TAC o SPECL [`env':l4_venv961`;`c:l4_name`;`ci:l4_vconstant961`]) THEN
   ASM_REWRITE_TAC [] THEN
   DISCH_THEN (X_CHOOSE_THEN `es1:(l4_vlevel961 list # l4_vlevel961 list) list` STRIP_ASSUME_TAC) THEN
   DISCH_THEN (X_CHOOSE_THEN `es2:(l4_vlevel961 list # l4_vlevel961 list) list` STRIP_ASSUME_TAC) THEN
   EXISTS_TAC `APPEND (es1:(l4_vlevel961 list # l4_vlevel961 list) list) es2` THEN
   REWRITE_TAC [l4_edge_endpoints_append976;l4_expr_c_levels976;MEM_APPEND;LET_DEF;LET_END_DEF;l4_erase_c976] THEN
   REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC [l4_ac_edges_valid_append976];
    ASM_MESON_TAC [];
    ASM_MESON_TAC [];
    X_GEN_TAC `x:l4_vlevel961 list` THEN REWRITE_TAC [l4_vinst0961] THEN
    DISCH_THEN (MP_TAC o MATCH_MP l4_expr_c_levels_vinst976) THEN
    RULE_ASSUM_TAC (REWRITE_RULE [l4_expr_c_levels976;MEM_APPEND]) THEN ASM_MESON_TAC [];
    REPEAT STRIP_TAC THEN REWRITE_TAC [GSYM l4_erase_c_vinst0976] THEN
    MATCH_MP_TAC l4_vis_defeq_app961 THEN
    EXISTS_TAC `l4_erase_c976 dom c (l4_ac_idx976 es' vs) (LENGTH (g:l4_vexpr961 list))` THEN
    RULE_ASSUM_TAC (REWRITE_RULE [LET_DEF;LET_END_DEF;l4_erase_c976]) THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC []];
   (* lam *)
   REPEAT STRIP_TAC THEN
   FIRST_X_ASSUM (MP_TAC o SPECL [`env':l4_venv961`;`c:l4_name`;`ci:l4_vconstant961`]) THEN
   FIRST_X_ASSUM (MP_TAC o SPECL [`env':l4_venv961`;`c:l4_name`;`ci:l4_vconstant961`]) THEN
   ASM_REWRITE_TAC [] THEN
   DISCH_THEN (X_CHOOSE_THEN `es1:(l4_vlevel961 list # l4_vlevel961 list) list` STRIP_ASSUME_TAC) THEN
   DISCH_THEN (X_CHOOSE_THEN `es2:(l4_vlevel961 list # l4_vlevel961 list) list` STRIP_ASSUME_TAC) THEN
   EXISTS_TAC `APPEND (es1:(l4_vlevel961 list # l4_vlevel961 list) list) es2` THEN
   REWRITE_TAC [l4_edge_endpoints_append976;l4_expr_c_levels976;MEM_APPEND;LET_DEF;LET_END_DEF;l4_erase_c976] THEN
   RULE_ASSUM_TAC (REWRITE_RULE [l4_ctx_c_levels976;MEM_APPEND]) THEN
   REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC [l4_ac_edges_valid_append976];
    ASM_MESON_TAC [];
    ASM_MESON_TAC [];
    ASM_MESON_TAC [];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC l4_vis_defeq_lam961 THEN EXISTS_TAC `u:l4_vlevel961` THEN
    RULE_ASSUM_TAC (REWRITE_RULE [LET_DEF;LET_END_DEF;l4_erase_c976;l4_erase_c_ctx976;APPEND;LENGTH]) THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC []];
   (* forall *)
   REPEAT STRIP_TAC THEN
   FIRST_X_ASSUM (MP_TAC o SPECL [`env':l4_venv961`;`c:l4_name`;`ci:l4_vconstant961`]) THEN
   FIRST_X_ASSUM (MP_TAC o SPECL [`env':l4_venv961`;`c:l4_name`;`ci:l4_vconstant961`]) THEN
   ASM_REWRITE_TAC [] THEN
   DISCH_THEN (X_CHOOSE_THEN `es1:(l4_vlevel961 list # l4_vlevel961 list) list` STRIP_ASSUME_TAC) THEN
   DISCH_THEN (X_CHOOSE_THEN `es2:(l4_vlevel961 list # l4_vlevel961 list) list` STRIP_ASSUME_TAC) THEN
   EXISTS_TAC `APPEND (es1:(l4_vlevel961 list # l4_vlevel961 list) list) es2` THEN
   REWRITE_TAC [l4_edge_endpoints_append976;l4_expr_c_levels976;MEM;MEM_APPEND;LET_DEF;LET_END_DEF;l4_erase_c976] THEN
   RULE_ASSUM_TAC (REWRITE_RULE [l4_ctx_c_levels976;MEM_APPEND]) THEN
   REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC [l4_ac_edges_valid_append976];
    ASM_MESON_TAC [];
    ASM_MESON_TAC [];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC l4_vis_defeq_forall961 THEN
    RULE_ASSUM_TAC (REWRITE_RULE [LET_DEF;LET_END_DEF;l4_erase_c976;l4_erase_c_ctx976;APPEND;LENGTH]) THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC []];
   (* conv *)
   REPEAT STRIP_TAC THEN
   FIRST_X_ASSUM (MP_TAC o SPECL [`env':l4_venv961`;`c:l4_name`;`ci:l4_vconstant961`]) THEN
   FIRST_X_ASSUM (MP_TAC o SPECL [`env':l4_venv961`;`c:l4_name`;`ci:l4_vconstant961`]) THEN
   ASM_REWRITE_TAC [] THEN
   DISCH_THEN (X_CHOOSE_THEN `es1:(l4_vlevel961 list # l4_vlevel961 list) list` STRIP_ASSUME_TAC) THEN
   DISCH_THEN (X_CHOOSE_THEN `es2:(l4_vlevel961 list # l4_vlevel961 list) list` STRIP_ASSUME_TAC) THEN
   EXISTS_TAC `APPEND (es1:(l4_vlevel961 list # l4_vlevel961 list) list) es2` THEN
   REWRITE_TAC [l4_edge_endpoints_append976;MEM_APPEND;LET_DEF;LET_END_DEF] THEN
   REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC [l4_ac_edges_valid_append976];
    ASM_MESON_TAC [];
    ASM_MESON_TAC [];
    ASM_MESON_TAC [];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC l4_vis_defeq_conv961 THEN
    MAP_EVERY EXISTS_TAC
      [`l4_erase_c976 ty1 c (l4_ac_idx976 es' vs) (LENGTH (g:l4_vexpr961 list))`;`u:l4_vlevel961`] THEN
    RULE_ASSUM_TAC (REWRITE_RULE [LET_DEF;LET_END_DEF;l4_erase_c976]) THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC []];
   (* beta *)
   REPEAT STRIP_TAC THEN
   FIRST_X_ASSUM (MP_TAC o SPECL [`env':l4_venv961`;`c:l4_name`;`ci:l4_vconstant961`]) THEN
   FIRST_X_ASSUM (MP_TAC o SPECL [`env':l4_venv961`;`c:l4_name`;`ci:l4_vconstant961`]) THEN
   ASM_REWRITE_TAC [] THEN
   DISCH_THEN (X_CHOOSE_THEN `es1:(l4_vlevel961 list # l4_vlevel961 list) list` STRIP_ASSUME_TAC) THEN
   DISCH_THEN (X_CHOOSE_THEN `es2:(l4_vlevel961 list # l4_vlevel961 list) list` STRIP_ASSUME_TAC) THEN
   EXISTS_TAC `APPEND (es1:(l4_vlevel961 list # l4_vlevel961 list) list) es2` THEN
   REWRITE_TAC [l4_edge_endpoints_append976;l4_expr_c_levels976;MEM_APPEND;LET_DEF;LET_END_DEF;l4_erase_c976] THEN
   RULE_ASSUM_TAC (REWRITE_RULE [l4_ctx_c_levels976;MEM_APPEND]) THEN
   REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC [l4_ac_edges_valid_append976];
    ASM_MESON_TAC [];
    X_GEN_TAC `x:l4_vlevel961 list` THEN REWRITE_TAC [l4_vinst0961] THEN
    DISCH_THEN (MP_TAC o MATCH_MP l4_expr_c_levels_vinst976) THEN ASM_MESON_TAC [];
    X_GEN_TAC `x:l4_vlevel961 list` THEN REWRITE_TAC [l4_vinst0961] THEN
    DISCH_THEN (MP_TAC o MATCH_MP l4_expr_c_levels_vinst976) THEN ASM_MESON_TAC [];
    REPEAT STRIP_TAC THEN REWRITE_TAC [GSYM l4_erase_c_vinst0976] THEN
    MATCH_MP_TAC l4_vis_defeq_beta961 THEN
    RULE_ASSUM_TAC (REWRITE_RULE [LET_DEF;LET_END_DEF;l4_erase_c976;l4_erase_c_ctx976;APPEND;LENGTH]) THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC []];
   (* eta *)
   REPEAT STRIP_TAC THEN
   FIRST_X_ASSUM (MP_TAC o SPECL [`env':l4_venv961`;`c:l4_name`;`ci:l4_vconstant961`]) THEN
   ASM_REWRITE_TAC [] THEN
   DISCH_THEN (X_CHOOSE_THEN `es1:(l4_vlevel961 list # l4_vlevel961 list) list` STRIP_ASSUME_TAC) THEN
   EXISTS_TAC `es1:(l4_vlevel961 list # l4_vlevel961 list) list` THEN
   REWRITE_TAC [l4_expr_c_levels976;l4_vlift961;l4_expr_c_levels_vliftN976;
                APPEND;APPEND_NIL;MEM_APPEND;LET_DEF;LET_END_DEF;l4_erase_c976] THEN
   RULE_ASSUM_TAC (REWRITE_RULE [l4_expr_c_levels976;MEM_APPEND]) THEN
   REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC [];
    ASM_MESON_TAC [];
    ASM_MESON_TAC [];
    ASM_MESON_TAC [];
    REPEAT STRIP_TAC THEN REWRITE_TAC [GSYM l4_vlift961;GSYM l4_erase_c_vlift976] THEN
    MATCH_MP_TAC l4_vis_defeq_eta961 THEN
    RULE_ASSUM_TAC (REWRITE_RULE [LET_DEF;LET_END_DEF;l4_erase_c976]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []];
   (* proofIrrel *)
   REPEAT STRIP_TAC THEN
   FIRST_X_ASSUM (MP_TAC o SPECL [`env':l4_venv961`;`c:l4_name`;`ci:l4_vconstant961`]) THEN
   FIRST_X_ASSUM (MP_TAC o SPECL [`env':l4_venv961`;`c:l4_name`;`ci:l4_vconstant961`]) THEN
   FIRST_X_ASSUM (MP_TAC o SPECL [`env':l4_venv961`;`c:l4_name`;`ci:l4_vconstant961`]) THEN
   ASM_REWRITE_TAC [] THEN
   DISCH_THEN (X_CHOOSE_THEN `es1:(l4_vlevel961 list # l4_vlevel961 list) list` STRIP_ASSUME_TAC) THEN
   DISCH_THEN (X_CHOOSE_THEN `es2:(l4_vlevel961 list # l4_vlevel961 list) list` STRIP_ASSUME_TAC) THEN
   DISCH_THEN (X_CHOOSE_THEN `es3:(l4_vlevel961 list # l4_vlevel961 list) list` STRIP_ASSUME_TAC) THEN
   EXISTS_TAC `APPEND (es1:(l4_vlevel961 list # l4_vlevel961 list) list) (APPEND es2 es3)` THEN
   REWRITE_TAC [l4_edge_endpoints_append976;MEM_APPEND;LET_DEF;LET_END_DEF] THEN
   REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC [l4_ac_edges_valid_append976];
    ASM_MESON_TAC [];
    ASM_MESON_TAC [];
    ASM_MESON_TAC [];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC l4_vis_defeq_proof_irrel961 THEN
    RULE_ASSUM_TAC (REWRITE_RULE [LET_DEF;LET_END_DEF;l4_erase_c976]) THEN
    REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC []];
   (* extra *)
   REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
   SUBGOAL_THEN `~l4_venv_contains971 env' c` (LABEL_TAC "Hnc") THENL
   [ASM_MESON_TAC [l4_venv_add_const_eq_some971]; ALL_TAC] THEN
   MP_TAC (SPEC `c:l4_name` (MATCH_MP l4_venv_wf_no_const976 (ASSUME `l4_venv_wf966 env'`))) THEN
   ASM_REWRITE_TAC [] THEN STRIP_TAC THEN
   SUBGOAL_THEN `l4_venv_has_defeq961 env' df` ASSUME_TAC THENL
   [ASM_MESON_TAC [l4_venv_add_const_has_defeq971]; ALL_TAC] THEN
   SUBGOAL_THEN
     `l4_vexpr_no_const976 c (l4_vinstL961 ls (l4_vdf_lhs961 df)) /\
      l4_vexpr_no_const976 c (l4_vinstL961 ls (l4_vdf_rhs961 df)) /\
      l4_vexpr_no_const976 c (l4_vinstL961 ls (l4_vdf_type961 df))` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC l4_vexpr_no_const_vinstL976 THEN ASM_MESON_TAC [];
    ALL_TAC] THEN
   EXISTS_TAC `[]:(l4_vlevel961 list # l4_vlevel961 list) list` THEN
   ASM_SIMP_TAC [l4_ac_edges_valid976;ALL;l4_expr_c_levels_no_const976;MEM;LET_DEF;LET_END_DEF;
                 l4_erase_c_no_const976] THEN
   REPEAT STRIP_TAC THEN MATCH_MP_TAC l4_vis_defeq_extra961 THEN ASM_REWRITE_TAC []]);;

let l4_ac_forward_exists976 = prove
 (`!env c ci env1 uvars g e1 e2 ty.
   l4_venv_wf966 env /\
   l4_vconstant_wf966 env ci /\
   l4_venv_add_const971 env c ci = SOME env1 /\
   l4_vis_defeq961 env1 uvars g e1 e2 ty ==>
   ?es.
     l4_ac_edges_valid976 uvars (l4_vc_uvars961 ci) es /\
     (!x. MEM x (l4_expr_c_levels976 e1 c) ==>
          MEM x (l4_edge_endpoints976 es) \/ MEM x (l4_ctx_c_levels976 g c)) /\
     (!x. MEM x (l4_expr_c_levels976 e2 c) ==>
          MEM x (l4_edge_endpoints976 es) \/ MEM x (l4_ctx_c_levels976 g c)) /\
     (!x. MEM x (l4_expr_c_levels976 ty c) ==>
          MEM x (l4_edge_endpoints976 es) \/ MEM x (l4_ctx_c_levels976 g c)) /\
     (!es' vs.
        (!p. MEM p es ==> MEM p es') /\
        l4_ac_edges_valid976 uvars (l4_vc_uvars961 ci) es' /\
        l4_ac_verts_valid976 uvars (l4_vc_uvars961 ci) vs /\
        (!a b. MEM (a,b) es' ==> MEM a vs /\ MEM b vs) ==>
        l4_vis_defeq961 env uvars
          (APPEND (l4_erase_c_ctx976 g c (l4_ac_idx976 es' vs)) (l4_ac_cbot976 (l4_vc_type961 ci) vs))
          (l4_erase_c976 e1 c (l4_ac_idx976 es' vs) (LENGTH (g:l4_vexpr961 list)))
          (l4_erase_c976 e2 c (l4_ac_idx976 es' vs) (LENGTH (g:l4_vexpr961 list)))
          (l4_erase_c976 ty c (l4_ac_idx976 es' vs) (LENGTH (g:l4_vexpr961 list))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC (SPECL [`env1:l4_venv961`;`uvars:num`;`g:l4_vexpr961 list`;
                 `e1:l4_vexpr961`;`e2:l4_vexpr961`;`ty:l4_vexpr961`]
    (REWRITE_RULE [LET_DEF;LET_END_DEF] l4_ac_forward_exists_ind976)) THEN
  ASM_REWRITE_TAC [] THEN
  DISCH_THEN (MP_TAC o SPECL [`env:l4_venv961`;`c:l4_name`;`ci:l4_vconstant961`]) THEN
  ASM_REWRITE_TAC []);;

let l4_ac_forward_ctx_exists976 = prove
 (`!g env c ci env1 uvars.
   l4_venv_wf966 env /\
   l4_vconstant_wf966 env ci /\
   l4_venv_add_const971 env c ci = SOME env1 /\
   l4_vctx_wf966 env1 uvars g ==>
   ?es.
     l4_ac_edges_valid976 uvars (l4_vc_uvars961 ci) es /\
     (!x. MEM x (l4_ctx_c_levels976 g c) ==> MEM x (l4_edge_endpoints976 es)) /\
     (!es' vs.
        (!p. MEM p es ==> MEM p es') /\
        l4_ac_edges_valid976 uvars (l4_vc_uvars961 ci) es' /\
        l4_ac_verts_valid976 uvars (l4_vc_uvars961 ci) vs /\
        (!a b. MEM (a,b) es' ==> MEM a vs /\ MEM b vs) ==>
        l4_vctx_wf966 env uvars
          (APPEND (l4_erase_c_ctx976 g c (l4_ac_idx976 es' vs)) (l4_ac_cbot976 (l4_vc_type961 ci) vs)))`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC [l4_vctx_wf966;l4_ctx_c_levels976;l4_erase_c_ctx976;APPEND;l4_vis_type961;l4_vhas_type961] THENL
  [STRIP_TAC THEN EXISTS_TAC `[]:(l4_vlevel961 list # l4_vlevel961 list) list` THEN
   REWRITE_TAC [l4_ac_edges_valid976;ALL;MEM] THEN
   REPEAT STRIP_TAC THEN MATCH_MP_TAC l4_ac_cbot_wf976 THEN ASM_REWRITE_TAC [];
   DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `u:l4_vlevel961`))))) THEN
   FIRST_X_ASSUM (MP_TAC o SPECL [`env:l4_venv961`;`c:l4_name`;`ci:l4_vconstant961`;`env1:l4_venv961`;`uvars:num`]) THEN
   ASM_REWRITE_TAC [] THEN
   DISCH_THEN (X_CHOOSE_THEN `es1:(l4_vlevel961 list # l4_vlevel961 list) list` STRIP_ASSUME_TAC) THEN
   MP_TAC (SPECL [`env:l4_venv961`;`c:l4_name`;`ci:l4_vconstant961`;`env1:l4_venv961`;
                  `uvars:num`;`t:l4_vexpr961 list`;`h:l4_vexpr961`;`h:l4_vexpr961`;`L4VSort961 u`]
     l4_ac_forward_exists976) THEN
   ASM_REWRITE_TAC [] THEN
   DISCH_THEN (X_CHOOSE_THEN `es2:(l4_vlevel961 list # l4_vlevel961 list) list` STRIP_ASSUME_TAC) THEN
   EXISTS_TAC `APPEND (es1:(l4_vlevel961 list # l4_vlevel961 list) list) es2` THEN
   REWRITE_TAC [l4_edge_endpoints_append976;MEM_APPEND] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC [l4_ac_edges_valid_append976];
    ASM_MESON_TAC [];
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
    [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC [];
     EXISTS_TAC `u:l4_vlevel961` THEN
     RULE_ASSUM_TAC (REWRITE_RULE [l4_erase_c976]) THEN
     FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC []]]]);;

(* Backward substitution: maps bottom context slots back to `L4VConst961 c (EL k vs)` *)
let l4_ac_subst976 = new_definition
 `l4_ac_subst976 c (vs:(l4_vlevel961 list) list) d i =
   if i < d then L4VBVar961 i
   else if i - d < LENGTH vs then L4VConst961 c (EL (i - d) vs)
   else L4VSort961 L4VLZero961`;;

let l4_ac_subst_lift976 = prove
 (`!c vs d. l4_vsubst_lift969 (l4_ac_subst976 c vs d) = l4_ac_subst976 c vs (SUC d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC [FUN_EQ_THM] THEN INDUCT_TAC THEN
  REWRITE_TAC [l4_vsubst_lift969;l4_ac_subst976;ARITH_RULE `0 < SUC d`;LT_SUC;SUB_SUC] THEN
  COND_CASES_TAC THENL
  [REWRITE_TAC [l4_vlift961;l4_vliftN961;l4_vlift_var961;LT;ARITH_RULE `1 + x = SUC x`];
   COND_CASES_TAC THEN REWRITE_TAC [l4_vlift961;l4_vliftN961]]);;

let l4_ac_subst_tail_skip976 = prove
 (`!c vs d.
   l4_vsubst_lift_r969 (l4_ac_subst976 c vs d) (L4VLSkip969 L4VLRefl969) =
   l4_vsubst_tail969 (l4_ac_subst976 c vs (SUC d))`,
  REPEAT GEN_TAC THEN REWRITE_TAC [FUN_EQ_THM;l4_vsubst_lift_r969;l4_vsubst_tail969;
                                   l4_ac_subst976;LT_SUC;SUB_SUC;GSYM l4_vlift_eq_vlift_prime969] THEN
  X_GEN_TAC `i:num` THEN COND_CASES_TAC THENL
  [REWRITE_TAC [l4_vlift961;l4_vliftN961;l4_vlift_var961;LT;ARITH_RULE `1 + i = SUC i`];
   COND_CASES_TAC THEN REWRITE_TAC [l4_vlift961;l4_vliftN961]]);;

let l4_ac_subst_erase_eq_up_to_levels976 = prove
 (`!e c uvars u0 es' vs d.
   l4_ac_edges_valid976 uvars u0 es' /\
   l4_ac_verts_valid976 uvars u0 vs /\
   (!a b. MEM (a,b) es' ==> MEM a vs /\ MEM b vs) /\
   l4_vclosedN961 e d /\
   l4_vexpr_level_wf966 uvars e /\
   (!x. MEM x (l4_expr_c_levels976 e c) ==> MEM x vs) ==>
   l4_veq_up_to_levels970 uvars
     (l4_vsubst969 (l4_erase_c976 e c (l4_ac_idx976 es' vs) d) (l4_ac_subst976 c vs d)) e`,
  MATCH_MP_TAC l4_vexpr_INDUCT961 THEN REPEAT CONJ_TAC THENL
  [(* BVar *)
   REPEAT STRIP_TAC THEN REWRITE_TAC [l4_erase_c976;l4_vsubst969;l4_ac_subst976] THEN
   RULE_ASSUM_TAC (REWRITE_RULE [l4_vclosedN961]) THEN
   ASM_REWRITE_TAC [l4_veq_up_to_levels_bvar970];
   (* Sort *)
   REPEAT STRIP_TAC THEN REWRITE_TAC [l4_erase_c976;l4_vsubst969] THEN
   MATCH_MP_TAC l4_veq_up_to_levels_sort970 THEN
   RULE_ASSUM_TAC (REWRITE_RULE [l4_vexpr_level_wf966]) THEN
   ASM_REWRITE_TAC [l4_vlevel_equiv_refl961];
   (* Const *)
   REPEAT STRIP_TAC THEN REWRITE_TAC [l4_erase_c976] THEN
   ASM_CASES_TAC `a0:l4_name = c` THEN ASM_REWRITE_TAC [l4_vsubst969] THENL
   [REWRITE_TAC [l4_ac_subst976] THEN
    SUBGOAL_THEN `MEM (a1:l4_vlevel961 list) vs` ASSUME_TAC THENL
    [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [l4_expr_c_levels976;MEM]; ALL_TAC] THEN
    SUBGOAL_THEN `MEM (l4_union_find976 es' a1) vs` ASSUME_TAC THENL
    [MATCH_MP_TAC l4_uf_in_verts976 THEN ASM_REWRITE_TAC []; ALL_TAC] THEN
    REWRITE_TAC [l4_ac_idx976] THEN
    ABBREV_TAC `k = l4_list_index976 vs (l4_union_find976 es' a1)` THEN
    SUBGOAL_THEN `k < LENGTH (vs:(l4_vlevel961 list) list) /\ EL k vs = l4_union_find976 es' a1`
      STRIP_ASSUME_TAC THENL
    [EXPAND_TAC "k" THEN MATCH_MP_TAC l4_list_index_spec976 THEN ASM_REWRITE_TAC []; ALL_TAC] THEN
    SUBGOAL_THEN `~(d + k < d) /\ (d + k) - d = k` (fun th -> ASM_REWRITE_TAC [th]) THENL
    [ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC l4_veq_up_to_levels_const970 THEN
    RULE_ASSUM_TAC (REWRITE_RULE [l4_vexpr_level_wf966]) THEN ASM_REWRITE_TAC [] THEN
    CONJ_TAC THENL
    [UNDISCH_TAC `l4_ac_verts_valid976 uvars u0 vs` THEN
     REWRITE_TAC [l4_ac_verts_valid976;GSYM ALL_MEM] THEN
     DISCH_THEN (MP_TAC o SPEC `EL k (vs:(l4_vlevel961 list) list)`) THEN
     ASM_SIMP_TAC [MEM_EL];
     ASM_REWRITE_TAC [] THEN MATCH_MP_TAC l4_uf_equiv976 THEN
     MATCH_MP_TAC l4_ac_edges_to_equiv976 THEN
     MAP_EVERY EXISTS_TAC [`uvars:num`;`u0:num`] THEN ASM_REWRITE_TAC []];
    MATCH_MP_TAC l4_veq_up_to_levels_const970 THEN
    RULE_ASSUM_TAC (REWRITE_RULE [l4_vexpr_level_wf966]) THEN
    ASM_REWRITE_TAC [l4_all2_vlevel_equiv_refl970]];
   (* App *)
   REPEAT STRIP_TAC THEN REWRITE_TAC [l4_erase_c976;l4_vsubst969] THEN
   MATCH_MP_TAC l4_veq_up_to_levels_app970 THEN
   RULE_ASSUM_TAC (REWRITE_RULE [l4_vclosedN961;l4_vexpr_level_wf966;l4_expr_c_levels976;MEM_APPEND]) THEN
   CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC [];
   (* Lam *)
   REPEAT STRIP_TAC THEN REWRITE_TAC [l4_erase_c976;l4_vsubst969;l4_ac_subst_lift976] THEN
   MATCH_MP_TAC l4_veq_up_to_levels_lam970 THEN
   RULE_ASSUM_TAC (REWRITE_RULE [l4_vclosedN961;l4_vexpr_level_wf966;l4_expr_c_levels976;MEM_APPEND]) THEN
   CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC [];
   (* ForallE *)
   REPEAT STRIP_TAC THEN REWRITE_TAC [l4_erase_c976;l4_vsubst969;l4_ac_subst_lift976] THEN
   MATCH_MP_TAC l4_veq_up_to_levels_forall970 THEN
   RULE_ASSUM_TAC (REWRITE_RULE [l4_vclosedN961;l4_vexpr_level_wf966;l4_expr_c_levels976;MEM_APPEND]) THEN
   CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC []]);;

let l4_ac_subst_cbot_ctx976 = prove
 (`!vs env c ci env1 uvars.
   l4_venv_wf966 env /\
   l4_vconstant_wf966 env ci /\
   l4_venv_add_const971 env c ci = SOME env1 /\
   l4_ac_verts_valid976 uvars (l4_vc_uvars961 ci) vs ==>
   l4_vctx_subst_eq969 env1 uvars []
     (l4_ac_subst976 c vs 0) (l4_ac_subst976 c vs 0) (l4_ac_cbot976 (l4_vc_type961 ci) vs)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC [l4_ac_verts_valid976;l4_ac_cbot976;ALL;MAP] THENL
  [REWRITE_TAC [l4_vctx_subst_eq_nil969];
   STRIP_TAC THEN
   SUBGOAL_THEN `l4_venv_wf966 env1 /\ l4_venv_ordered961 env env1 /\ l4_venv_lookup_const961 env1 c ci`
     STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC [l4_venv_add_const_wf971;l4_venv_add_const_self971]; ALL_TAC] THEN
   UNDISCH_TAC `l4_vconstant_wf966 env ci` THEN
   REWRITE_TAC [l4_vconstant_wf966;l4_vis_type961;l4_vhas_type961] THEN
   DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_TAC `u_ci:l4_vlevel961`) ASSUME_TAC) THEN
   MATCH_MP_TAC l4_vctx_subst_eq_cons969 THEN
   EXISTS_TAC `l4_vlevel_inst961 h u_ci` THEN
   SUBGOAL_THEN `l4_vsubst_tail969 (l4_ac_subst976 c (CONS h t) 0) = l4_ac_subst976 c t 0`
     (fun th -> REWRITE_TAC [th]) THENL
   [REWRITE_TAC [FUN_EQ_THM;l4_vsubst_tail969;l4_ac_subst976;LT;SUB_0;LENGTH;LT_SUC;EL;TL];
    ALL_TAC] THEN
   REPEAT CONJ_TAC THENL
   [REWRITE_TAC [GSYM l4_ac_cbot976] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `env:l4_venv961` THEN
    ASM_REWRITE_TAC [l4_vconstant_wf966;l4_vis_type961;l4_vhas_type961;l4_ac_verts_valid976] THEN
    EXISTS_TAC `u_ci:l4_vlevel961` THEN ASM_REWRITE_TAC [];
    REWRITE_TAC [l4_vhas_type961] THEN MATCH_MP_TAC l4_vis_defeq_weak0966 THEN
    ASM_SIMP_TAC [l4_venv_wf_closed966] THEN
    MATCH_MP_TAC (REWRITE_RULE [RIGHT_IMP_FORALL_THM;IMP_IMP] l4_venv_ordered_preserve_vis_defeq961) THEN
    EXISTS_TAC `env:l4_venv961` THEN
    ASM_REWRITE_TAC [] THEN
    MP_TAC (SPECL [`env:l4_venv961`;`l4_vc_uvars961 ci`;`uvars:num`;`h:l4_vlevel961 list`;
                   `[]:l4_vexpr961 list`;`l4_vc_type961 ci`;`l4_vc_type961 ci`;`L4VSort961 u_ci`]
      l4_vis_defeq_instL966) THEN
    ASM_REWRITE_TAC [MAP;l4_vinstL961];
    REWRITE_TAC [l4_vsubst_head969;l4_ac_subst976;LT;SUB_0;LENGTH;ARITH_RULE `0 < SUC n`;EL;HD] THEN
    SUBGOAL_THEN `l4_vsubst969 (l4_vinstL961 h (l4_vc_type961 ci)) (l4_ac_subst976 c t 0) =
                  l4_vinstL961 h (l4_vc_type961 ci)` SUBST1_TAC THENL
    [MATCH_MP_TAC l4_vclosed0_vsubst_eq969 THEN ASM_REWRITE_TAC [l4_vinstL_preserves_vclosedN966];
     MATCH_MP_TAC l4_vis_defeq_const961 THEN ASM_REWRITE_TAC [l4_all2_vlevel_equiv_refl970]]]]);;

let l4_ac_subst_ctx976 = prove
 (`!g env c ci env1 uvars es' vs.
   l4_venv_wf966 env /\
   l4_vconstant_wf966 env ci /\
   l4_venv_add_const971 env c ci = SOME env1 /\
   l4_ac_edges_valid976 uvars (l4_vc_uvars961 ci) es' /\
   l4_ac_verts_valid976 uvars (l4_vc_uvars961 ci) vs /\
   (!a b. MEM (a,b) es' ==> MEM a vs /\ MEM b vs) /\
   l4_vctx_wf966 env1 uvars g /\
   l4_vctx_wf966 env uvars
     (APPEND (l4_erase_c_ctx976 g c (l4_ac_idx976 es' vs)) (l4_ac_cbot976 (l4_vc_type961 ci) vs)) /\
   (!x. MEM x (l4_ctx_c_levels976 g c) ==> MEM x vs) ==>
   l4_vctx_subst_eq969 env1 uvars g
     (l4_ac_subst976 c vs (LENGTH (g:l4_vexpr961 list))) (l4_ac_subst976 c vs (LENGTH (g:l4_vexpr961 list)))
     (APPEND (l4_erase_c_ctx976 g c (l4_ac_idx976 es' vs)) (l4_ac_cbot976 (l4_vc_type961 ci) vs))`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC [LENGTH;l4_erase_c_ctx976;APPEND;l4_vctx_wf966;l4_ctx_c_levels976;MEM_APPEND;
               l4_vis_type961] THENL
  [STRIP_TAC THEN MATCH_MP_TAC l4_ac_subst_cbot_ctx976 THEN
   EXISTS_TAC `env:l4_venv961` THEN ASM_REWRITE_TAC [];
   STRIP_TAC THEN
   SUBGOAL_THEN `l4_venv_wf966 env1 /\ l4_venv_ordered961 env env1` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC [l4_venv_add_const_wf971]; ALL_TAC] THEN
   SUBGOAL_THEN `l4_vctx_subst_eq969 env1 uvars t
                   (l4_ac_subst976 c vs (LENGTH (t:l4_vexpr961 list))) (l4_ac_subst976 c vs (LENGTH (t:l4_vexpr961 list)))
                   (APPEND (l4_erase_c_ctx976 t c (l4_ac_idx976 es' vs))
                           (l4_ac_cbot976 (l4_vc_type961 ci) vs))` (LABEL_TAC "Wprev") THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `env:l4_venv961` THEN ASM_MESON_TAC [];
    ALL_TAC] THEN
   SUBGOAL_THEN `l4_vclosedN961 h (LENGTH (t:l4_vexpr961 list)) /\ l4_vexpr_level_wf966 uvars h` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
    [MP_TAC (SPECL [`env1:l4_venv961`;`uvars:num`;`t:l4_vexpr961 list`;
                    `h:l4_vexpr961`;`h:l4_vexpr961`;`L4VSort961 u`] l4_vis_defeq_wf_closedN976) THEN
     RULE_ASSUM_TAC (REWRITE_RULE [l4_vhas_type961]) THEN
     ASM_SIMP_TAC [l4_venv_wf_closed966;l4_vctx_wf_closed976];
     MP_TAC (SPECL [`env1:l4_venv961`;`uvars:num`;`t:l4_vexpr961 list`;
                    `h:l4_vexpr961`;`h:l4_vexpr961`;`L4VSort961 u`] l4_vis_defeq_wf_level_wf976) THEN
     RULE_ASSUM_TAC (REWRITE_RULE [l4_vhas_type961]) THEN
     ASM_SIMP_TAC [l4_vctx_wf_level_wf976]];
    ALL_TAC] THEN
   SUBGOAL_THEN `l4_veq_up_to_levels970 uvars
                   (l4_vsubst969 (l4_erase_c976 h c (l4_ac_idx976 es' vs) (LENGTH (t:l4_vexpr961 list)))
                                 (l4_ac_subst976 c vs (LENGTH (t:l4_vexpr961 list)))) h` (LABEL_TAC "Heul") THENL
   [MATCH_MP_TAC l4_ac_subst_erase_eq_up_to_levels976 THEN
    EXISTS_TAC `l4_vc_uvars961 ci` THEN ASM_MESON_TAC [];
    ALL_TAC] THEN
   SUBGOAL_THEN `l4_vis_defeq961 env1 uvars t h
                   (l4_vsubst969 (l4_erase_c976 h c (l4_ac_idx976 es' vs) (LENGTH (t:l4_vexpr961 list)))
                                 (l4_ac_subst976 c vs (LENGTH (t:l4_vexpr961 list)))) (L4VSort961 u)` (LABEL_TAC "HA_eul") THENL
   [MATCH_MP_TAC l4_vis_defeq_eq_up_to_levels970 THEN EXISTS_TAC `h:l4_vexpr961` THEN
    RULE_ASSUM_TAC (REWRITE_RULE [l4_vhas_type961]) THEN
    ASM_SIMP_TAC [l4_veq_up_to_levels_symm976];
    ALL_TAC] THEN
   MATCH_MP_TAC l4_vctx_subst_eq_cons969 THEN EXISTS_TAC `u':l4_vlevel961` THEN
   REWRITE_TAC [GSYM l4_ac_subst_tail_skip976] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC l4_vctx_subst_eq_skip969 THEN ASM_SIMP_TAC [l4_venv_wf_closed966];
    MATCH_MP_TAC l4_venv_ordered_preserve_vhas_type961 THEN EXISTS_TAC `env:l4_venv961` THEN
    ASM_REWRITE_TAC [];
    REWRITE_TAC [l4_vsubst_head969;l4_ac_subst976;ARITH_RULE `0 < SUC n`;
                 GSYM l4_vlift_prime_vsubst969;GSYM l4_vlift_eq_vlift_prime969] THEN
    MATCH_MP_TAC l4_vis_defeq_conv961 THEN
    MAP_EVERY EXISTS_TAC [`l4_vlift961 h`;`u:l4_vlevel961`] THEN CONJ_TAC THENL
    [MP_TAC (SPECL [`env1:l4_venv961`;`uvars:num`;`t:l4_vexpr961 list`;`h:l4_vexpr961`;`h:l4_vexpr961`;
                    `l4_vsubst969 (l4_erase_c976 h c (l4_ac_idx976 es' vs) (LENGTH (t:l4_vexpr961 list)))
                                  (l4_ac_subst976 c vs (LENGTH (t:l4_vexpr961 list)))`;`L4VSort961 u`] l4_vis_defeq_weak966) THEN
     ASM_SIMP_TAC [l4_venv_wf_closed966;l4_vlift961;l4_vliftN961];
     MATCH_MP_TAC l4_vis_defeq_bvar961 THEN REWRITE_TAC [l4_vlookup_RULES961]]]]);;

let l4_ac_lift_back976 = prove
 (`!env c ci env1 uvars es' vs g e1 e2 ty.
   l4_venv_wf966 env /\
   l4_vconstant_wf966 env ci /\
   l4_venv_add_const971 env c ci = SOME env1 /\
   l4_ac_edges_valid976 uvars (l4_vc_uvars961 ci) es' /\
   l4_ac_verts_valid976 uvars (l4_vc_uvars961 ci) vs /\
   (!a b. MEM (a,b) es' ==> MEM a vs /\ MEM b vs) /\
   l4_vctx_wf966 env1 uvars g /\
   l4_vctx_wf966 env uvars
     (APPEND (l4_erase_c_ctx976 g c (l4_ac_idx976 es' vs)) (l4_ac_cbot976 (l4_vc_type961 ci) vs)) /\
   (!x. MEM x (l4_ctx_c_levels976 g c) ==> MEM x vs) /\
   l4_vclosedN961 e1 (LENGTH (g:l4_vexpr961 list)) /\ l4_vexpr_level_wf966 uvars e1 /\
   (!x. MEM x (l4_expr_c_levels976 e1 c) ==> MEM x vs) /\
   l4_vclosedN961 e2 (LENGTH (g:l4_vexpr961 list)) /\ l4_vexpr_level_wf966 uvars e2 /\
   (!x. MEM x (l4_expr_c_levels976 e2 c) ==> MEM x vs) /\
   l4_vis_defeq961 env uvars
     (APPEND (l4_erase_c_ctx976 g c (l4_ac_idx976 es' vs)) (l4_ac_cbot976 (l4_vc_type961 ci) vs))
     (l4_erase_c976 e1 c (l4_ac_idx976 es' vs) (LENGTH (g:l4_vexpr961 list)))
     (l4_erase_c976 e2 c (l4_ac_idx976 es' vs) (LENGTH (g:l4_vexpr961 list))) ty ==>
   l4_vis_defeq961 env1 uvars g e1 e2 (l4_vsubst969 ty (l4_ac_subst976 c vs (LENGTH (g:l4_vexpr961 list))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `l4_venv_wf966 env1 /\ l4_venv_ordered961 env env1` STRIP_ASSUME_TAC THENL
  [ASM_MESON_TAC [l4_venv_add_const_wf971]; ALL_TAC] THEN
  SUBGOAL_THEN `l4_vctx_subst_eq969 env1 uvars g
                  (l4_ac_subst976 c vs (LENGTH (g:l4_vexpr961 list))) (l4_ac_subst976 c vs (LENGTH (g:l4_vexpr961 list)))
                  (APPEND (l4_erase_c_ctx976 g c (l4_ac_idx976 es' vs))
                          (l4_ac_cbot976 (l4_vc_type961 ci) vs))` (LABEL_TAC "W") THENL
  [MATCH_MP_TAC l4_ac_subst_ctx976 THEN
   EXISTS_TAC `env:l4_venv961` THEN ASM_REWRITE_TAC [];
   ALL_TAC] THEN
  SUBGOAL_THEN
    `l4_vis_defeq961 env1 uvars g
       (l4_vsubst969 (l4_erase_c976 e1 c (l4_ac_idx976 es' vs) (LENGTH (g:l4_vexpr961 list))) (l4_ac_subst976 c vs (LENGTH (g:l4_vexpr961 list))))
       (l4_vsubst969 (l4_erase_c976 e2 c (l4_ac_idx976 es' vs) (LENGTH (g:l4_vexpr961 list))) (l4_ac_subst976 c vs (LENGTH (g:l4_vexpr961 list))))
       (l4_vsubst969 ty (l4_ac_subst976 c vs (LENGTH (g:l4_vexpr961 list))))` (LABEL_TAC "Hs") THENL
  [MATCH_MP_TAC l4_vis_defeq_subst970 THEN
   EXISTS_TAC `APPEND (l4_erase_c_ctx976 g c (l4_ac_idx976 es' vs))
                      (l4_ac_cbot976 (l4_vc_type961 ci) vs)` THEN
   ASM_REWRITE_TAC [] THEN
   MATCH_MP_TAC (REWRITE_RULE [RIGHT_IMP_FORALL_THM;IMP_IMP] l4_venv_ordered_preserve_vis_defeq961) THEN
   EXISTS_TAC `env:l4_venv961` THEN
   ASM_REWRITE_TAC [];
   ALL_TAC] THEN
  SUBGOAL_THEN
    `l4_veq_up_to_levels970 uvars
       (l4_vsubst969 (l4_erase_c976 e1 c (l4_ac_idx976 es' vs) (LENGTH (g:l4_vexpr961 list))) (l4_ac_subst976 c vs (LENGTH (g:l4_vexpr961 list)))) e1 /\
     l4_veq_up_to_levels970 uvars
       (l4_vsubst969 (l4_erase_c976 e2 c (l4_ac_idx976 es' vs) (LENGTH (g:l4_vexpr961 list))) (l4_ac_subst976 c vs (LENGTH (g:l4_vexpr961 list)))) e2`
    STRIP_ASSUME_TAC THENL
  [CONJ_TAC THEN MATCH_MP_TAC l4_ac_subst_erase_eq_up_to_levels976 THEN
   EXISTS_TAC `l4_vc_uvars961 ci` THEN ASM_REWRITE_TAC [];
   ALL_TAC] THEN
  MATCH_MP_TAC l4_vis_defeq_symm961 THEN
  MATCH_MP_TAC l4_vis_defeq_eq_up_to_levels970 THEN
  EXISTS_TAC `l4_vsubst969 (l4_erase_c976 e1 c (l4_ac_idx976 es' vs) (LENGTH (g:l4_vexpr961 list))) (l4_ac_subst976 c vs (LENGTH (g:l4_vexpr961 list)))` THEN
  ASM_REWRITE_TAC [] THEN MATCH_MP_TAC l4_vis_defeq_symm961 THEN
  MATCH_MP_TAC l4_vis_defeq_eq_up_to_levels970 THEN
  EXISTS_TAC `l4_vsubst969 (l4_erase_c976 e2 c (l4_ac_idx976 es' vs) (LENGTH (g:l4_vexpr961 list))) (l4_ac_subst976 c vs (LENGTH (g:l4_vexpr961 list)))` THEN
  ASM_REWRITE_TAC []);;

let l4_ac_weakN_ctx_wf_ind976 = REWRITE_RULE [RIGHT_IMP_FORALL_THM;IMP_IMP] (prove
 (`!n k g g'.
   l4_vctx_liftN966 n k g g' ==>
   (!env c ci env1 uvars es' vs.
      l4_venv_wf966 env /\
      l4_defeq_injectivity972 env /\
      l4_vconstant_wf966 env ci /\
      l4_venv_add_const971 env c ci = SOME env1 /\
      l4_ac_edges_valid976 uvars (l4_vc_uvars961 ci) es' /\
      l4_ac_verts_valid976 uvars (l4_vc_uvars961 ci) vs /\
      (!a b. MEM (a,b) es' ==> MEM a vs /\ MEM b vs) /\
      l4_vctx_wf966 env1 uvars g' /\
      (!x. MEM x (l4_ctx_c_levels976 g' c) ==> MEM x vs) /\
      l4_vctx_wf966 env uvars
        (APPEND (l4_erase_c_ctx976 g' c (l4_ac_idx976 es' vs)) (l4_ac_cbot976 (l4_vc_type961 ci) vs)) ==>
      l4_vctx_wf966 env1 uvars g /\
      l4_vctx_wf966 env uvars
        (APPEND (l4_erase_c_ctx976 g c (l4_ac_idx976 es' vs)) (l4_ac_cbot976 (l4_vc_type961 ci) vs)) /\
      (!x. MEM x (l4_ctx_c_levels976 g c) ==> MEM x vs))`,
  MATCH_MP_TAC l4_vctx_liftN_STRONG_INDUCT976 THEN CONJ_TAC THENL
  [REPEAT GEN_TAC THEN DISCH_THEN (K ALL_TAC) THEN REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN `!p g0. l4_vctx_wf966 env1 uvars (APPEND p g0) ==> l4_vctx_wf966 env1 uvars g0`
      (fun th -> ASM_MESON_TAC [th]) THEN
    LIST_INDUCT_TAC THEN REWRITE_TAC [APPEND;l4_vctx_wf966] THEN ASM_MESON_TAC [];
    MP_TAC (SPECL [`prefix:l4_vexpr961 list`;`g:l4_vexpr961 list`;`c:l4_name`;`l4_ac_idx976 es' vs`]
      l4_erase_c_ctx_append976) THEN
    DISCH_THEN (X_CHOOSE_THEN `as':l4_vexpr961 list` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `!p g0. l4_vctx_wf966 env uvars (APPEND p g0) ==> l4_vctx_wf966 env uvars g0`
      (fun th -> MATCH_MP_TAC th THEN EXISTS_TAC `as':l4_vexpr961 list` THEN
                 UNDISCH_TAC `l4_vctx_wf966 env uvars
                   (APPEND (l4_erase_c_ctx976 (APPEND prefix g) c (l4_ac_idx976 es' vs))
                           (l4_ac_cbot976 (l4_vc_type961 ci) vs))` THEN
                 ASM_REWRITE_TAC [GSYM APPEND_ASSOC]) THEN
    LIST_INDUCT_TAC THEN REWRITE_TAC [APPEND;l4_vctx_wf966] THEN ASM_MESON_TAC [];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    SUBGOAL_THEN `!p g0 x. MEM x (l4_ctx_c_levels976 g0 c) ==> MEM x (l4_ctx_c_levels976 (APPEND p g0) c)`
      (fun th -> ASM_MESON_TAC [th]) THEN
    LIST_INDUCT_TAC THEN REWRITE_TAC [APPEND;l4_ctx_c_levels976;MEM_APPEND] THEN ASM_MESON_TAC []];
   REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
   RULE_ASSUM_TAC (REWRITE_RULE [l4_erase_c_ctx976;APPEND;l4_vctx_wf966;l4_ctx_c_levels976;
                                 l4_expr_c_levels_vliftN976;MEM_APPEND;l4_vis_type961]) THEN
   SUBGOAL_THEN `l4_vctx_wf966 env1 uvars g /\
                 l4_vctx_wf966 env uvars
                   (APPEND (l4_erase_c_ctx976 g c (l4_ac_idx976 es' vs))
                           (l4_ac_cbot976 (l4_vc_type961 ci) vs)) /\
                 (!x. MEM x (l4_ctx_c_levels976 g c) ==> MEM x vs)` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC [];
    ALL_TAC] THEN
   MP_TAC (SPECL [`n:num`;`k:num`;`g:l4_vexpr961 list`;`g':l4_vexpr961 list`] l4_vctx_liftN_k_le976) THEN
   ASM_REWRITE_TAC [] THEN STRIP_TAC THEN
   SUBGOAL_THEN `l4_vctx_liftN966 n k
                   (APPEND (l4_erase_c_ctx976 g c (l4_ac_idx976 es' vs))
                           (l4_ac_cbot976 (l4_vc_type961 ci) vs))
                   (APPEND (l4_erase_c_ctx976 g' c (l4_ac_idx976 es' vs))
                           (l4_ac_cbot976 (l4_vc_type961 ci) vs))` (LABEL_TAC "W0u") THENL
   [MATCH_MP_TAC l4_erase_c_vctx_liftN976 THEN ASM_REWRITE_TAC []; ALL_TAC] THEN
   SUBGOAL_THEN `?u'. l4_vhas_type961 env uvars
                        (APPEND (l4_erase_c_ctx976 g' c (l4_ac_idx976 es' vs))
                                (l4_ac_cbot976 (l4_vc_type961 ci) vs))
                        (l4_erase_c976 (l4_vliftN961 a n k) c (l4_ac_idx976 es' vs) (LENGTH g'))
                        (L4VSort961 u')`
     (X_CHOOSE_TAC `u':l4_vlevel961`) THENL [ASM_MESON_TAC []; ALL_TAC] THEN
   SUBGOAL_THEN `l4_vhas_type961 env uvars
                   (APPEND (l4_erase_c_ctx976 g c (l4_ac_idx976 es' vs))
                           (l4_ac_cbot976 (l4_vc_type961 ci) vs))
                   (l4_erase_c976 a c (l4_ac_idx976 es' vs) (LENGTH (g:l4_vexpr961 list)))
                   (L4VSort961 u')` (LABEL_TAC "HAu") THENL
   [MP_TAC (SPECL [`env:l4_venv961`;`uvars:num`;`n:num`;`k:num`;
                   `APPEND (l4_erase_c_ctx976 g c (l4_ac_idx976 es' vs))
                           (l4_ac_cbot976 (l4_vc_type961 ci) vs)`;
                   `APPEND (l4_erase_c_ctx976 g' c (l4_ac_idx976 es' vs))
                           (l4_ac_cbot976 (l4_vc_type961 ci) vs)`;
                   `l4_erase_c976 a c (l4_ac_idx976 es' vs) (LENGTH (g:l4_vexpr961 list))`;
                   `L4VSort961 u'`] l4_vhas_type_weakN_iff972) THEN
    ASM_REWRITE_TAC [l4_vliftN961] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC [l4_erase_c_vliftN976] THEN
    SUBGOAL_THEN `n + LENGTH (g:l4_vexpr961 list) = LENGTH (g':l4_vexpr961 list)` SUBST1_TAC THENL
    [ASM_ARITH_TAC; ASM_REWRITE_TAC []];
    ALL_TAC] THEN
   SUBGOAL_THEN `l4_venv_wf966 env1` ASSUME_TAC THENL
   [ASM_MESON_TAC [l4_venv_add_const_wf971]; ALL_TAC] THEN
   SUBGOAL_THEN `?u1. l4_vhas_type961 env1 uvars g' (l4_vliftN961 a n k) (L4VSort961 u1)`
     (X_CHOOSE_TAC `u1:l4_vlevel961`) THENL [ASM_MESON_TAC []; ALL_TAC] THEN
   SUBGOAL_THEN `l4_vclosedN961 a (LENGTH (g:l4_vexpr961 list)) /\ l4_vexpr_level_wf966 uvars a` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
    [MATCH_MP_TAC l4_vclosedN_vliftN_inv976 THEN MAP_EVERY EXISTS_TAC [`n:num`;`k:num`] THEN
     ASM_REWRITE_TAC [] THEN
     SUBGOAL_THEN `l4_vclosedN961 (l4_vliftN961 a n k) (LENGTH (g':l4_vexpr961 list))`
       (fun th -> MP_TAC th THEN ASM_REWRITE_TAC []) THEN
     MP_TAC (SPECL [`env1:l4_venv961`;`uvars:num`;`g':l4_vexpr961 list`;
                    `l4_vliftN961 a n k`;`l4_vliftN961 a n k`;`L4VSort961 u1`] l4_vis_defeq_wf_closedN976) THEN
     ANTS_TAC THENL
     [RULE_ASSUM_TAC (REWRITE_RULE [l4_vhas_type961]) THEN ASM_REWRITE_TAC [];
      SIMP_TAC []];
     ONCE_REWRITE_TAC [GSYM (SPECL [`a:l4_vexpr961`;`uvars:num`;`n:num`;`k:num`] l4_vexpr_level_wf_vliftN966)] THEN
     MP_TAC (SPECL [`env1:l4_venv961`;`uvars:num`;`g':l4_vexpr961 list`;
                    `l4_vliftN961 a n k`;`l4_vliftN961 a n k`;`L4VSort961 u1`] l4_vis_defeq_wf_level_wf976) THEN
     ANTS_TAC THENL
     [RULE_ASSUM_TAC (REWRITE_RULE [l4_vhas_type961]) THEN ASM_REWRITE_TAC [];
      SIMP_TAC []]];
    ALL_TAC] THEN
   SUBGOAL_THEN `l4_vhas_type961 env1 uvars g a (L4VSort961 u')` ASSUME_TAC THENL
   [REWRITE_TAC [l4_vhas_type961] THEN
    SUBGOAL_THEN `L4VSort961 u' = l4_vsubst969 (L4VSort961 u') (l4_ac_subst976 c vs (LENGTH (g:l4_vexpr961 list)))`
      SUBST1_TAC THENL [REWRITE_TAC [l4_vsubst969]; ALL_TAC] THEN
    MATCH_MP_TAC l4_ac_lift_back976 THEN
    MAP_EVERY EXISTS_TAC [`env:l4_venv961`;`ci:l4_vconstant961`;
                          `es':(l4_vlevel961 list # l4_vlevel961 list) list`] THEN
    RULE_ASSUM_TAC (REWRITE_RULE [l4_vhas_type961]) THEN
    ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THEN ASM_MESON_TAC [];
    ALL_TAC] THEN
   ASM_REWRITE_TAC [l4_vctx_wf966;l4_vis_type961;l4_erase_c_ctx976;APPEND;l4_ctx_c_levels976;MEM_APPEND] THEN
   REPEAT CONJ_TAC THENL
   [EXISTS_TAC `u':l4_vlevel961` THEN ASM_REWRITE_TAC [];
    EXISTS_TAC `u':l4_vlevel961` THEN ASM_REWRITE_TAC [];
    ASM_MESON_TAC []]]));;

let l4_defeq_injectivity_add_const976 = prove
 (`!env c ci env1.
   l4_venv_wf966 env /\
   l4_defeq_injectivity972 env /\
   l4_vconstant_wf966 env ci /\
   l4_venv_add_const971 env c ci = SOME env1 ==>
   l4_defeq_injectivity972 env1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `l4_venv_wf966 env1` ASSUME_TAC THENL
  [ASM_MESON_TAC [l4_venv_add_const_wf971]; ALL_TAC] THEN
  REWRITE_TAC [l4_defeq_injectivity972] THEN REPEAT CONJ_TAC THENL
  [(* 1. sort_inv *)
   REPEAT STRIP_TAC THEN
   UNDISCH_TAC `l4_vis_defeq_u961 env1 uvars g (L4VSort961 u) (L4VSort961 v)` THEN
   REWRITE_TAC [l4_vis_defeq_u961] THEN DISCH_THEN (X_CHOOSE_TAC `ty:l4_vexpr961`) THEN
   MP_TAC (SPECL [`g:l4_vexpr961 list`;`env:l4_venv961`;`c:l4_name`;`ci:l4_vconstant961`;
                  `env1:l4_venv961`;`uvars:num`] l4_ac_forward_ctx_exists976) THEN
   ASM_REWRITE_TAC [] THEN
   DISCH_THEN (X_CHOOSE_THEN `es1:(l4_vlevel961 list # l4_vlevel961 list) list` STRIP_ASSUME_TAC) THEN
   MP_TAC (SPECL [`env:l4_venv961`;`c:l4_name`;`ci:l4_vconstant961`;`env1:l4_venv961`;
                  `uvars:num`;`g:l4_vexpr961 list`;`L4VSort961 u`;`L4VSort961 v`;`ty:l4_vexpr961`]
     l4_ac_forward_exists976) THEN
   ASM_REWRITE_TAC [] THEN
   DISCH_THEN (X_CHOOSE_THEN `es2:(l4_vlevel961 list # l4_vlevel961 list) list` STRIP_ASSUME_TAC) THEN
   ABBREV_TAC `es' = APPEND (es1:(l4_vlevel961 list # l4_vlevel961 list) list) es2` THEN
   ABBREV_TAC `vs = l4_edge_endpoints976 es'` THEN
   SUBGOAL_THEN `l4_ac_edges_valid976 uvars (l4_vc_uvars961 ci) es' /\
                 l4_ac_verts_valid976 uvars (l4_vc_uvars961 ci) vs /\
                 (!a b. MEM (a,b) es' ==> MEM a vs /\ MEM b vs)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "vs" THEN EXPAND_TAC "es'" THEN
    REPEAT CONJ_TAC THENL [REPEAT (MATCH_MP_TAC l4_ac_edges_valid_append976 THEN CONJ_TAC) THEN FIRST_ASSUM ACCEPT_TAC; MATCH_MP_TAC l4_ac_verts_valid_endpoints976 THEN REPEAT (MATCH_MP_TAC l4_ac_edges_valid_append976 THEN CONJ_TAC) THEN FIRST_ASSUM ACCEPT_TAC; REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC l4_edge_endpoints_in976];
    ALL_TAC] THEN
   MATCH_MP_TAC l4_vis_defeq_u_sort_inv972 THEN
   MAP_EVERY EXISTS_TAC
     [`env:l4_venv961`;`uvars:num`;
      `APPEND (l4_erase_c_ctx976 g c (l4_ac_idx976 es' vs)) (l4_ac_cbot976 (l4_vc_type961 ci) vs)`] THEN
   ASM_REWRITE_TAC [l4_vis_defeq_u961] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN EXPAND_TAC "es'" THEN SIMP_TAC [MEM_APPEND];
    EXISTS_TAC `l4_erase_c976 ty c (l4_ac_idx976 es' vs) (LENGTH (g:l4_vexpr961 list))` THEN
    RULE_ASSUM_TAC (REWRITE_RULE [l4_erase_c976]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN EXPAND_TAC "es'" THEN SIMP_TAC [MEM_APPEND]];
   (* 2. forallE_inv_stratified *)
   REPEAT GEN_TAC THEN STRIP_TAC THEN
   UNDISCH_TAC `l4_vis_defeq_u961 env1 uvars g (L4VForallE961 dom cod) (L4VForallE961 dom' cod')` THEN
   REWRITE_TAC [l4_vis_defeq_u961] THEN DISCH_THEN (X_CHOOSE_TAC `t_eq:l4_vexpr961`) THEN
   MP_TAC (SPECL [`env1:l4_venv961`;`uvars:num`;`g:l4_vexpr961 list`;
                  `dom:l4_vexpr961`;`cod:l4_vexpr961`;`ty:l4_vexpr961`;`n:num`]
     l4_vhas_type_stratified_forallE_inv976) THEN
   ASM_REWRITE_TAC [] THEN
   DISCH_THEN (X_CHOOSE_THEN `m1:num` (X_CHOOSE_THEN `u1:l4_vlevel961`
     (X_CHOOSE_THEN `v1:l4_vlevel961` STRIP_ASSUME_TAC))) THEN
   MP_TAC (SPECL [`env1:l4_venv961`;`uvars:num`;`g:l4_vexpr961 list`;
                  `dom':l4_vexpr961`;`cod':l4_vexpr961`;`ty':l4_vexpr961`;`n':num`]
     l4_vhas_type_stratified_forallE_inv976) THEN
   ASM_REWRITE_TAC [] THEN
   DISCH_THEN (X_CHOOSE_THEN `m2:num` (X_CHOOSE_THEN `u2:l4_vlevel961`
     (X_CHOOSE_THEN `v2:l4_vlevel961` STRIP_ASSUME_TAC))) THEN
   SUBGOAL_THEN
     `l4_vis_defeq961 env1 uvars g dom dom (L4VSort961 u1) /\
      l4_vis_defeq961 env1 uvars (CONS dom g) cod cod (L4VSort961 v1) /\
      l4_vis_defeq961 env1 uvars g dom' dom' (L4VSort961 u2) /\
      l4_vis_defeq961 env1 uvars (CONS dom' g) cod' cod' (L4VSort961 v2)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC [GSYM l4_vhas_type961] THEN ASM_MESON_TAC [l4_vhas_type_stratified_has_type970];
    ALL_TAC] THEN
   MP_TAC (SPECL [`g:l4_vexpr961 list`;`env:l4_venv961`;`c:l4_name`;`ci:l4_vconstant961`;
                  `env1:l4_venv961`;`uvars:num`] l4_ac_forward_ctx_exists976) THEN
   ASM_REWRITE_TAC [] THEN
   DISCH_THEN (X_CHOOSE_THEN `eg:(l4_vlevel961 list # l4_vlevel961 list) list`
     (CONJUNCTS_THEN2 (LABEL_TAC "Heg") (CONJUNCTS_THEN2 (LABEL_TAC "Hig") (LABEL_TAC "Htrg")))) THEN
   MP_TAC (SPECL [`env:l4_venv961`;`c:l4_name`;`ci:l4_vconstant961`;`env1:l4_venv961`;
                  `uvars:num`;`g:l4_vexpr961 list`;
                  `L4VForallE961 dom cod`;`L4VForallE961 dom' cod'`;`t_eq:l4_vexpr961`]
     l4_ac_forward_exists976) THEN
   ASM_REWRITE_TAC [] THEN
   DISCH_THEN (X_CHOOSE_THEN `eeq:(l4_vlevel961 list # l4_vlevel961 list) list`
     (CONJUNCTS_THEN2 (LABEL_TAC "Heeq") (CONJUNCTS_THEN2 (LABEL_TAC "Hiab")
       (CONJUNCTS_THEN2 (LABEL_TAC "Hiab'") (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "Htreq")))))) THEN
   MP_TAC (SPECL [`env:l4_venv961`;`c:l4_name`;`ci:l4_vconstant961`;`env1:l4_venv961`;
                  `uvars:num`;`g:l4_vexpr961 list`;`dom:l4_vexpr961`;`dom:l4_vexpr961`;`L4VSort961 u1`]
     l4_ac_forward_exists976) THEN
   ASM_REWRITE_TAC [] THEN
   DISCH_THEN (X_CHOOSE_THEN `ea1:(l4_vlevel961 list # l4_vlevel961 list) list`
     (CONJUNCTS_THEN2 (LABEL_TAC "Hea1") (CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "Htra1")))))) THEN
   MP_TAC (SPECL [`env:l4_venv961`;`c:l4_name`;`ci:l4_vconstant961`;`env1:l4_venv961`;
                  `uvars:num`;`CONS (dom:l4_vexpr961) g`;`cod:l4_vexpr961`;`cod:l4_vexpr961`;`L4VSort961 v1`]
     l4_ac_forward_exists976) THEN
   ASM_REWRITE_TAC [] THEN
   DISCH_THEN (X_CHOOSE_THEN `eb1:(l4_vlevel961 list # l4_vlevel961 list) list`
     (CONJUNCTS_THEN2 (LABEL_TAC "Heb1") (CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "Htrb1")))))) THEN
   MP_TAC (SPECL [`env:l4_venv961`;`c:l4_name`;`ci:l4_vconstant961`;`env1:l4_venv961`;
                  `uvars:num`;`g:l4_vexpr961 list`;`dom':l4_vexpr961`;`dom':l4_vexpr961`;`L4VSort961 u2`]
     l4_ac_forward_exists976) THEN
   ASM_REWRITE_TAC [] THEN
   DISCH_THEN (X_CHOOSE_THEN `ea2:(l4_vlevel961 list # l4_vlevel961 list) list`
     (CONJUNCTS_THEN2 (LABEL_TAC "Hea2") (CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "Htra2")))))) THEN
   MP_TAC (SPECL [`env:l4_venv961`;`c:l4_name`;`ci:l4_vconstant961`;`env1:l4_venv961`;
                  `uvars:num`;`CONS (dom':l4_vexpr961) g`;`cod':l4_vexpr961`;`cod':l4_vexpr961`;`L4VSort961 v2`]
     l4_ac_forward_exists976) THEN
   ASM_REWRITE_TAC [] THEN
   DISCH_THEN (X_CHOOSE_THEN `eb2:(l4_vlevel961 list # l4_vlevel961 list) list`
     (CONJUNCTS_THEN2 (LABEL_TAC "Heb2") (CONJUNCTS_THEN2 (K ALL_TAC)
       (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "Htrb2")))))) THEN
   ABBREV_TAC `es' = APPEND (eg:(l4_vlevel961 list # l4_vlevel961 list) list)
                       (APPEND eeq (APPEND ea1 (APPEND eb1 (APPEND ea2 eb2))))` THEN
   ABBREV_TAC `vs = l4_edge_endpoints976 es'` THEN
   ABBREV_TAC `idx = l4_ac_idx976 es' vs` THEN
   ABBREV_TAC `g_u = APPEND (l4_erase_c_ctx976 g c idx) (l4_ac_cbot976 (l4_vc_type961 ci) vs)` THEN
   SUBGOAL_THEN `l4_ac_edges_valid976 uvars (l4_vc_uvars961 ci) es' /\
                 l4_ac_verts_valid976 uvars (l4_vc_uvars961 ci) vs /\
                 (!a b. MEM (a,b) es' ==> MEM a vs /\ MEM b vs)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "vs" THEN EXPAND_TAC "es'" THEN
    REPEAT CONJ_TAC THENL [REPEAT (MATCH_MP_TAC l4_ac_edges_valid_append976 THEN CONJ_TAC) THEN FIRST_ASSUM ACCEPT_TAC; MATCH_MP_TAC l4_ac_verts_valid_endpoints976 THEN REPEAT (MATCH_MP_TAC l4_ac_edges_valid_append976 THEN CONJ_TAC) THEN FIRST_ASSUM ACCEPT_TAC; REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC l4_edge_endpoints_in976];
    ALL_TAC] THEN
   SUBGOAL_THEN `l4_vctx_wf966 env uvars g_u` (LABEL_TAC "HG_u") THENL
   [EXPAND_TAC "g_u" THEN EXPAND_TAC "idx" THEN USE_THEN "Htrg" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC [] THEN EXPAND_TAC "es'" THEN SIMP_TAC [MEM_APPEND];
    ALL_TAC] THEN
   SUBGOAL_THEN `l4_vis_defeq961 env uvars g_u
                   (L4VForallE961 (l4_erase_c976 dom c idx (LENGTH (g:l4_vexpr961 list))) (l4_erase_c976 cod c idx (SUC (LENGTH (g:l4_vexpr961 list)))))
                   (L4VForallE961 (l4_erase_c976 dom' c idx (LENGTH (g:l4_vexpr961 list))) (l4_erase_c976 cod' c idx (SUC (LENGTH (g:l4_vexpr961 list)))))
                   (l4_erase_c976 t_eq c idx (LENGTH (g:l4_vexpr961 list)))` (LABEL_TAC "Heq_u") THENL
   [EXPAND_TAC "g_u" THEN EXPAND_TAC "idx" THEN
    USE_THEN "Htreq" (MP_TAC o SPECL [`es':(l4_vlevel961 list # l4_vlevel961 list) list`;
                                      `vs:(l4_vlevel961 list) list`]) THEN
    REWRITE_TAC [l4_erase_c976] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC [] THEN EXPAND_TAC "es'" THEN SIMP_TAC [MEM_APPEND];
    ALL_TAC] THEN
   SUBGOAL_THEN
     `l4_vis_defeq961 env uvars g_u
        (l4_erase_c976 dom c idx (LENGTH (g:l4_vexpr961 list))) (l4_erase_c976 dom c idx (LENGTH (g:l4_vexpr961 list))) (L4VSort961 u1) /\
      l4_vis_defeq961 env uvars (CONS (l4_erase_c976 dom c idx (LENGTH (g:l4_vexpr961 list))) g_u)
        (l4_erase_c976 cod c idx (SUC (LENGTH (g:l4_vexpr961 list)))) (l4_erase_c976 cod c idx (SUC (LENGTH (g:l4_vexpr961 list)))) (L4VSort961 v1) /\
      l4_vis_defeq961 env uvars g_u
        (l4_erase_c976 dom' c idx (LENGTH (g:l4_vexpr961 list))) (l4_erase_c976 dom' c idx (LENGTH (g:l4_vexpr961 list))) (L4VSort961 u2) /\
      l4_vis_defeq961 env uvars (CONS (l4_erase_c976 dom' c idx (LENGTH (g:l4_vexpr961 list))) g_u)
        (l4_erase_c976 cod' c idx (SUC (LENGTH (g:l4_vexpr961 list)))) (l4_erase_c976 cod' c idx (SUC (LENGTH (g:l4_vexpr961 list)))) (L4VSort961 v2)`
     STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
    [EXPAND_TAC "g_u" THEN EXPAND_TAC "idx" THEN
     USE_THEN "Htra1" (MP_TAC o SPECL [`es':(l4_vlevel961 list # l4_vlevel961 list) list`;
                                       `vs:(l4_vlevel961 list) list`]) THEN
     REWRITE_TAC [l4_erase_c976] THEN DISCH_THEN MATCH_MP_TAC THEN
     ASM_REWRITE_TAC [] THEN EXPAND_TAC "es'" THEN SIMP_TAC [MEM_APPEND];
     EXPAND_TAC "g_u" THEN EXPAND_TAC "idx" THEN
     USE_THEN "Htrb1" (MP_TAC o SPECL [`es':(l4_vlevel961 list # l4_vlevel961 list) list`;
                                       `vs:(l4_vlevel961 list) list`]) THEN
     REWRITE_TAC [l4_erase_c976;l4_erase_c_ctx976;APPEND;LENGTH] THEN DISCH_THEN MATCH_MP_TAC THEN
     ASM_REWRITE_TAC [] THEN EXPAND_TAC "es'" THEN SIMP_TAC [MEM_APPEND];
     EXPAND_TAC "g_u" THEN EXPAND_TAC "idx" THEN
     USE_THEN "Htra2" (MP_TAC o SPECL [`es':(l4_vlevel961 list # l4_vlevel961 list) list`;
                                       `vs:(l4_vlevel961 list) list`]) THEN
     REWRITE_TAC [l4_erase_c976] THEN DISCH_THEN MATCH_MP_TAC THEN
     ASM_REWRITE_TAC [] THEN EXPAND_TAC "es'" THEN SIMP_TAC [MEM_APPEND];
     EXPAND_TAC "g_u" THEN EXPAND_TAC "idx" THEN
     USE_THEN "Htrb2" (MP_TAC o SPECL [`es':(l4_vlevel961 list # l4_vlevel961 list) list`;
                                       `vs:(l4_vlevel961 list) list`]) THEN
     REWRITE_TAC [l4_erase_c976;l4_erase_c_ctx976;APPEND;LENGTH] THEN DISCH_THEN MATCH_MP_TAC THEN
     ASM_REWRITE_TAC [] THEN EXPAND_TAC "es'" THEN SIMP_TAC [MEM_APPEND]];
    ALL_TAC] THEN
   MP_TAC (SPECL [`env:l4_venv961`;`uvars:num`;`g_u:l4_vexpr961 list`;
                  `l4_erase_c976 dom c idx (LENGTH (g:l4_vexpr961 list))`;
                  `l4_erase_c976 cod c idx (SUC (LENGTH (g:l4_vexpr961 list)))`;
                  `l4_erase_c976 dom' c idx (LENGTH (g:l4_vexpr961 list))`;
                  `l4_erase_c976 cod' c idx (SUC (LENGTH (g:l4_vexpr961 list)))`]
     l4_vis_defeq_u_forallE_inv972) THEN
   ANTS_TAC THENL
   [ASM_REWRITE_TAC [l4_vis_defeq_u961] THEN
    EXISTS_TAC `l4_erase_c976 t_eq c idx (LENGTH (g:l4_vexpr961 list))` THEN
    USE_THEN "Heq_u" ACCEPT_TAC;
    ALL_TAC] THEN
   DISCH_THEN (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `u0:l4_vlevel961` (LABEL_TAC "HA0"))
     (X_CHOOSE_THEN `v0:l4_vlevel961` (LABEL_TAC "HB0"))) THEN
   SUBGOAL_THEN `l4_vlevel_equiv961 u0 u1 /\ l4_vlevel_wf961 uvars u0` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
    [MATCH_MP_TAC l4_vis_defeq_u_sort_inv972 THEN
     MAP_EVERY EXISTS_TAC [`env:l4_venv961`;`uvars:num`;`g_u:l4_vexpr961 list`] THEN
     ASM_REWRITE_TAC [l4_vis_defeq_u961] THEN
     MP_TAC (SPECL [`env:l4_venv961`;`uvars:num`;`g_u:l4_vexpr961 list`;
                    `l4_erase_c976 dom c idx (LENGTH (g:l4_vexpr961 list))`;
                    `l4_erase_c976 dom c idx (LENGTH (g:l4_vexpr961 list))`;
                    `l4_erase_c976 dom c idx (LENGTH (g:l4_vexpr961 list))`;
                    `L4VSort961 u0`;`L4VSort961 u1`] l4_vis_defeq_uniq_same972) THEN
     ASM_MESON_TAC [l4_vis_defeq_refl_l_eq976];
     MP_TAC (SPECL [`env:l4_venv961`;`uvars:num`;`g_u:l4_vexpr961 list`;
                    `l4_erase_c976 dom c idx (LENGTH (g:l4_vexpr961 list))`;
                    `l4_erase_c976 dom' c idx (LENGTH (g:l4_vexpr961 list))`;
                    `L4VSort961 u0`] l4_vis_defeq_wf_level_wf976) THEN
     ASM_SIMP_TAC [l4_vctx_wf_level_wf976;l4_vexpr_level_wf966]];
    ALL_TAC] THEN
   SUBGOAL_THEN `l4_vis_defeq961 env uvars g_u
                   (l4_erase_c976 dom c idx (LENGTH (g:l4_vexpr961 list))) (l4_erase_c976 dom' c idx (LENGTH (g:l4_vexpr961 list)))
                   (L4VSort961 u1)` (LABEL_TAC "HA_u1") THENL
   [MATCH_MP_TAC l4_vis_defeq_conv961 THEN
    MAP_EVERY EXISTS_TAC [`L4VSort961 u0`;`L4VLSucc961 u0`] THEN
    ASM_REWRITE_TAC [] THEN MATCH_MP_TAC l4_vis_defeq_sort961 THEN ASM_REWRITE_TAC [];
    ALL_TAC] THEN
   SUBGOAL_THEN `l4_vctx_wf966 env uvars (CONS (l4_erase_c976 dom c idx (LENGTH (g:l4_vexpr961 list))) g_u) /\
                 l4_vctx_wf966 env uvars (CONS (l4_erase_c976 dom' c idx (LENGTH (g:l4_vexpr961 list))) g_u)`
     STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC [l4_vctx_wf966;l4_vis_type961;l4_vhas_type961] THEN ASM_MESON_TAC [];
    ALL_TAC] THEN
   SUBGOAL_THEN `l4_vlevel_equiv961 v0 v1 /\ l4_vlevel_wf961 uvars v0` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
    [MATCH_MP_TAC l4_vis_defeq_u_sort_inv972 THEN
     MAP_EVERY EXISTS_TAC [`env:l4_venv961`;`uvars:num`;
                           `CONS (l4_erase_c976 dom c idx (LENGTH (g:l4_vexpr961 list))) g_u`] THEN
     ASM_REWRITE_TAC [l4_vis_defeq_u961] THEN
     MP_TAC (SPECL [`env:l4_venv961`;`uvars:num`;
                    `CONS (l4_erase_c976 dom c idx (LENGTH (g:l4_vexpr961 list))) g_u`;
                    `l4_erase_c976 cod c idx (SUC (LENGTH (g:l4_vexpr961 list)))`;
                    `l4_erase_c976 cod c idx (SUC (LENGTH (g:l4_vexpr961 list)))`;
                    `l4_erase_c976 cod c idx (SUC (LENGTH (g:l4_vexpr961 list)))`;
                    `L4VSort961 v0`;`L4VSort961 v1`] l4_vis_defeq_uniq_same972) THEN
     ASM_MESON_TAC [l4_vis_defeq_refl_l_eq976];
     MP_TAC (SPECL [`env:l4_venv961`;`uvars:num`;
                    `CONS (l4_erase_c976 dom c idx (LENGTH (g:l4_vexpr961 list))) g_u`;
                    `l4_erase_c976 cod c idx (SUC (LENGTH (g:l4_vexpr961 list)))`;
                    `l4_erase_c976 cod' c idx (SUC (LENGTH (g:l4_vexpr961 list)))`;
                    `L4VSort961 v0`] l4_vis_defeq_wf_level_wf976) THEN
     ASM_SIMP_TAC [l4_vctx_wf_level_wf976;l4_vexpr_level_wf966]];
    ALL_TAC] THEN
   SUBGOAL_THEN `l4_vis_defeq961 env uvars (CONS (l4_erase_c976 dom c idx (LENGTH (g:l4_vexpr961 list))) g_u)
                   (l4_erase_c976 cod c idx (SUC (LENGTH (g:l4_vexpr961 list)))) (l4_erase_c976 cod' c idx (SUC (LENGTH (g:l4_vexpr961 list))))
                   (L4VSort961 v1)` (LABEL_TAC "HB_v1") THENL
   [MATCH_MP_TAC l4_vis_defeq_conv961 THEN
    MAP_EVERY EXISTS_TAC [`L4VSort961 v0`;`L4VLSucc961 v0`] THEN
    ASM_REWRITE_TAC [] THEN MATCH_MP_TAC l4_vis_defeq_sort961 THEN ASM_REWRITE_TAC [];
    ALL_TAC] THEN
   SUBGOAL_THEN `l4_vlevel_equiv961 v1 v2` (LABEL_TAC "Heq_v12") THENL
   [SUBGOAL_THEN `l4_vis_defeq961 env uvars (CONS (l4_erase_c976 dom' c idx (LENGTH (g:l4_vexpr961 list))) g_u)
                    (l4_erase_c976 cod' c idx (SUC (LENGTH (g:l4_vexpr961 list))))
                    (l4_erase_c976 cod' c idx (SUC (LENGTH (g:l4_vexpr961 list)))) (L4VSort961 v1)` ASSUME_TAC THENL
    [MATCH_MP_TAC l4_vis_defeq_defeqDFC966 THEN
     MAP_EVERY EXISTS_TAC [`g_u:l4_vexpr961 list`;
                           `CONS (l4_erase_c976 dom c idx (LENGTH (g:l4_vexpr961 list))) g_u`] THEN
     ASM_SIMP_TAC [l4_venv_wf_closed966] THEN CONJ_TAC THENL
     [MATCH_MP_TAC l4_vis_defeq_ctx_succ966 THEN EXISTS_TAC `u1:l4_vlevel961` THEN
      ASM_REWRITE_TAC [l4_vis_defeq_ctx_zero966];
      ASM_MESON_TAC [l4_vis_defeq_refl_r_eq976]];
     ALL_TAC] THEN
    MATCH_MP_TAC l4_vis_defeq_u_sort_inv972 THEN
    MAP_EVERY EXISTS_TAC [`env:l4_venv961`;`uvars:num`;
                          `CONS (l4_erase_c976 dom' c idx (LENGTH (g:l4_vexpr961 list))) g_u`] THEN
    ASM_REWRITE_TAC [l4_vis_defeq_u961] THEN
    MP_TAC (SPECL [`env:l4_venv961`;`uvars:num`;
                   `CONS (l4_erase_c976 dom' c idx (LENGTH (g:l4_vexpr961 list))) g_u`;
                   `l4_erase_c976 cod' c idx (SUC (LENGTH (g:l4_vexpr961 list)))`;
                   `l4_erase_c976 cod' c idx (SUC (LENGTH (g:l4_vexpr961 list)))`;
                   `l4_erase_c976 cod' c idx (SUC (LENGTH (g:l4_vexpr961 list)))`;
                   `L4VSort961 v1`;`L4VSort961 v2`] l4_vis_defeq_uniq_same972) THEN
    ASM_REWRITE_TAC [] THEN MESON_TAC [];
    ALL_TAC] THEN
   SUBGOAL_THEN
     `(!x. MEM x (l4_ctx_c_levels976 g c) ==> MEM x vs) /\
      (!x. MEM x (l4_expr_c_levels976 dom c) ==> MEM x vs) /\
      (!x. MEM x (l4_expr_c_levels976 cod c) ==> MEM x vs) /\
      (!x. MEM x (l4_expr_c_levels976 dom' c) ==> MEM x vs) /\
      (!x. MEM x (l4_expr_c_levels976 cod' c) ==> MEM x vs)` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `!x. MEM x (l4_edge_endpoints976 eg) \/ MEM x (l4_edge_endpoints976 eeq) ==> MEM x vs`
      ASSUME_TAC THENL
    [EXPAND_TAC "vs" THEN EXPAND_TAC "es'" THEN
     REWRITE_TAC [l4_edge_endpoints_append976;MEM_APPEND] THEN MESON_TAC [];
     ALL_TAC] THEN
    RULE_ASSUM_TAC (REWRITE_RULE [l4_expr_c_levels976;MEM_APPEND]) THEN ASM_MESON_TAC [];
    ALL_TAC] THEN
   SUBGOAL_THEN
     `l4_vclosedN961 dom (LENGTH (g:l4_vexpr961 list)) /\ l4_vclosedN961 cod (SUC (LENGTH (g:l4_vexpr961 list))) /\
      l4_vclosedN961 dom' (LENGTH (g:l4_vexpr961 list)) /\ l4_vclosedN961 cod' (SUC (LENGTH (g:l4_vexpr961 list))) /\
      l4_vexpr_level_wf966 uvars dom /\ l4_vexpr_level_wf966 uvars cod /\
      l4_vexpr_level_wf966 uvars dom' /\ l4_vexpr_level_wf966 uvars cod'` STRIP_ASSUME_TAC THENL
   [MP_TAC (SPECL [`env1:l4_venv961`;`uvars:num`;`g:l4_vexpr961 list`;
                   `L4VForallE961 dom cod`;`L4VForallE961 dom' cod'`;`t_eq:l4_vexpr961`]
      l4_vis_defeq_wf_closedN976) THEN
    MP_TAC (SPECL [`env1:l4_venv961`;`uvars:num`;`g:l4_vexpr961 list`;
                   `L4VForallE961 dom cod`;`L4VForallE961 dom' cod'`;`t_eq:l4_vexpr961`]
      l4_vis_defeq_wf_level_wf976) THEN
    ASM_SIMP_TAC [l4_venv_wf_closed966;l4_vctx_wf_closed976;l4_vctx_wf_level_wf976;
                  l4_vclosedN961;l4_vexpr_level_wf966];
    ALL_TAC] THEN
   SUBGOAL_THEN `l4_vis_defeq961 env1 uvars g dom dom' (L4VSort961 u1)` (LABEL_TAC "HAA'") THENL
   [SUBGOAL_THEN `L4VSort961 u1 = l4_vsubst969 (L4VSort961 u1) (l4_ac_subst976 c vs (LENGTH (g:l4_vexpr961 list)))`
      SUBST1_TAC THENL [REWRITE_TAC [l4_vsubst969]; ALL_TAC] THEN
    MATCH_MP_TAC l4_ac_lift_back976 THEN
    MAP_EVERY EXISTS_TAC [`env:l4_venv961`;`ci:l4_vconstant961`;
                          `es':(l4_vlevel961 list # l4_vlevel961 list) list`] THEN
    ASM_REWRITE_TAC [];
    ALL_TAC] THEN
   SUBGOAL_THEN `l4_vis_defeq961 env1 uvars (CONS dom g) cod cod' (L4VSort961 v1)` (LABEL_TAC "HBB'") THENL
   [SUBGOAL_THEN `L4VSort961 v1 = l4_vsubst969 (L4VSort961 v1) (l4_ac_subst976 c vs (LENGTH (CONS (dom:l4_vexpr961) g)))`
      SUBST1_TAC THENL [REWRITE_TAC [l4_vsubst969]; ALL_TAC] THEN
    MATCH_MP_TAC l4_ac_lift_back976 THEN
    MAP_EVERY EXISTS_TAC [`env:l4_venv961`;`ci:l4_vconstant961`;
                          `es':(l4_vlevel961 list # l4_vlevel961 list) list`] THEN
    ASM_REWRITE_TAC [LENGTH;l4_vctx_wf966;l4_vis_type961;l4_vhas_type961;
                     l4_erase_c_ctx976;APPEND;l4_ctx_c_levels976;MEM_APPEND] THEN
    REPEAT CONJ_TAC THEN ASM_MESON_TAC [];
    ALL_TAC] THEN
   CONJ_TAC THENL
   [EXISTS_TAC `u1:l4_vlevel961` THEN ASM_REWRITE_TAC [] THEN
    MATCH_MP_TAC l4_vhas_type_stratified_mono970 THEN EXISTS_TAC `m1:num` THEN
    ASM_REWRITE_TAC [] THEN ASM_ARITH_TAC;
    EXISTS_TAC `v1:l4_vlevel961` THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL
    [MATCH_MP_TAC l4_vhas_type_stratified_mono970 THEN EXISTS_TAC `m1:num` THEN
     ASM_REWRITE_TAC [] THEN ASM_ARITH_TAC;
     MATCH_MP_TAC l4_vhas_type_stratified_mono970 THEN EXISTS_TAC `SUC m2` THEN
     CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
     MATCH_MP_TAC l4_vhas_type_stratified_defeq970 THEN
     MAP_EVERY EXISTS_TAC [`L4VLSucc961 v2`;`L4VSort961 v2`] THEN
     ASM_REWRITE_TAC [l4_vlevel_wf961] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC l4_vis_defeq_sort961 THEN ASM_MESON_TAC [l4_vlevel_equiv_symm961];
      MATCH_MP_TAC l4_vhas_type_stratified_base970 THEN
      MATCH_MP_TAC l4_vhas_type_stratified_sort970 THEN
      ASM_REWRITE_TAC [l4_vlevel_equiv_refl961];
      MATCH_MP_TAC l4_vhas_type_stratified_base970 THEN
      MATCH_MP_TAC l4_vhas_type_stratified_sort970 THEN
      ASM_REWRITE_TAC []]]];
   (* 3. sort_forallE_inv *)
   REPEAT STRIP_TAC THEN
   UNDISCH_TAC `l4_vis_defeq_u961 env1 uvars g (L4VSort961 u) (L4VForallE961 dom cod)` THEN
   REWRITE_TAC [l4_vis_defeq_u961] THEN DISCH_THEN (X_CHOOSE_TAC `ty:l4_vexpr961`) THEN
   MP_TAC (SPECL [`g:l4_vexpr961 list`;`env:l4_venv961`;`c:l4_name`;`ci:l4_vconstant961`;
                  `env1:l4_venv961`;`uvars:num`] l4_ac_forward_ctx_exists976) THEN
   ASM_REWRITE_TAC [] THEN
   DISCH_THEN (X_CHOOSE_THEN `es1:(l4_vlevel961 list # l4_vlevel961 list) list` STRIP_ASSUME_TAC) THEN
   MP_TAC (SPECL [`env:l4_venv961`;`c:l4_name`;`ci:l4_vconstant961`;`env1:l4_venv961`;
                  `uvars:num`;`g:l4_vexpr961 list`;`L4VSort961 u`;
                  `L4VForallE961 dom cod`;`ty:l4_vexpr961`] l4_ac_forward_exists976) THEN
   ASM_REWRITE_TAC [] THEN
   DISCH_THEN (X_CHOOSE_THEN `es2:(l4_vlevel961 list # l4_vlevel961 list) list` STRIP_ASSUME_TAC) THEN
   ABBREV_TAC `es' = APPEND (es1:(l4_vlevel961 list # l4_vlevel961 list) list) es2` THEN
   ABBREV_TAC `vs = l4_edge_endpoints976 es'` THEN
   SUBGOAL_THEN `l4_ac_edges_valid976 uvars (l4_vc_uvars961 ci) es' /\
                 l4_ac_verts_valid976 uvars (l4_vc_uvars961 ci) vs /\
                 (!a b. MEM (a,b) es' ==> MEM a vs /\ MEM b vs)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "vs" THEN EXPAND_TAC "es'" THEN
    REPEAT CONJ_TAC THENL [REPEAT (MATCH_MP_TAC l4_ac_edges_valid_append976 THEN CONJ_TAC) THEN FIRST_ASSUM ACCEPT_TAC; MATCH_MP_TAC l4_ac_verts_valid_endpoints976 THEN REPEAT (MATCH_MP_TAC l4_ac_edges_valid_append976 THEN CONJ_TAC) THEN FIRST_ASSUM ACCEPT_TAC; REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC l4_edge_endpoints_in976];
    ALL_TAC] THEN
   MP_TAC (SPECL
     [`env:l4_venv961`;`uvars:num`;
      `APPEND (l4_erase_c_ctx976 g c (l4_ac_idx976 es' vs)) (l4_ac_cbot976 (l4_vc_type961 ci) vs)`;
      `u:l4_vlevel961`;
      `l4_erase_c976 dom c (l4_ac_idx976 es' vs) (LENGTH (g:l4_vexpr961 list))`;
      `l4_erase_c976 cod c (l4_ac_idx976 es' vs) (SUC (LENGTH (g:l4_vexpr961 list)))`]
     l4_vis_defeq_u_sort_forallE_inv972) THEN
   ANTS_TAC THENL
   [ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN EXPAND_TAC "es'" THEN SIMP_TAC [MEM_APPEND];
    REWRITE_TAC [l4_vis_defeq_u961] THEN
    EXISTS_TAC `l4_erase_c976 ty c (l4_ac_idx976 es' vs) (LENGTH (g:l4_vexpr961 list))` THEN
    RULE_ASSUM_TAC (REWRITE_RULE [l4_erase_c976]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN EXPAND_TAC "es'" THEN SIMP_TAC [MEM_APPEND]];
   (* 4. weakN_iff *)
   REPEAT STRIP_TAC THEN EQ_TAC THENL
   [REWRITE_TAC [l4_vis_defeq_u961] THEN DISCH_THEN (X_CHOOSE_TAC `ty:l4_vexpr961`) THEN
    MP_TAC (SPECL [`g':l4_vexpr961 list`;`env:l4_venv961`;`c:l4_name`;`ci:l4_vconstant961`;
                   `env1:l4_venv961`;`uvars:num`] l4_ac_forward_ctx_exists976) THEN
    ASM_REWRITE_TAC [] THEN
    DISCH_THEN (X_CHOOSE_THEN `es1:(l4_vlevel961 list # l4_vlevel961 list) list`
      (CONJUNCTS_THEN2 (LABEL_TAC "He1") (CONJUNCTS_THEN2 (LABEL_TAC "Hig'") (LABEL_TAC "Htrg'")))) THEN
    MP_TAC (SPECL [`env:l4_venv961`;`c:l4_name`;`ci:l4_vconstant961`;`env1:l4_venv961`;
                   `uvars:num`;`g':l4_vexpr961 list`;
                   `l4_vliftN961 e1 n k`;`l4_vliftN961 e2 n k`;`ty:l4_vexpr961`]
      l4_ac_forward_exists976) THEN
    ASM_REWRITE_TAC [] THEN
    DISCH_THEN (X_CHOOSE_THEN `es2:(l4_vlevel961 list # l4_vlevel961 list) list`
      (CONJUNCTS_THEN2 (LABEL_TAC "He2") (CONJUNCTS_THEN2 (LABEL_TAC "Hie1")
        (CONJUNCTS_THEN2 (LABEL_TAC "Hie2") (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "Htrh")))))) THEN
    ABBREV_TAC `es' = APPEND (es1:(l4_vlevel961 list # l4_vlevel961 list) list) es2` THEN
    ABBREV_TAC `vs = l4_edge_endpoints976 es'` THEN
    ABBREV_TAC `idx = l4_ac_idx976 es' vs` THEN
    SUBGOAL_THEN `l4_ac_edges_valid976 uvars (l4_vc_uvars961 ci) es' /\
                  l4_ac_verts_valid976 uvars (l4_vc_uvars961 ci) vs /\
                  (!a b. MEM (a,b) es' ==> MEM a vs /\ MEM b vs)` STRIP_ASSUME_TAC THENL
    [EXPAND_TAC "vs" THEN EXPAND_TAC "es'" THEN
     REPEAT CONJ_TAC THENL [REPEAT (MATCH_MP_TAC l4_ac_edges_valid_append976 THEN CONJ_TAC) THEN FIRST_ASSUM ACCEPT_TAC; MATCH_MP_TAC l4_ac_verts_valid_endpoints976 THEN REPEAT (MATCH_MP_TAC l4_ac_edges_valid_append976 THEN CONJ_TAC) THEN FIRST_ASSUM ACCEPT_TAC; REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC l4_edge_endpoints_in976];
     ALL_TAC] THEN
    SUBGOAL_THEN `l4_vctx_wf966 env uvars
                    (APPEND (l4_erase_c_ctx976 g' c idx) (l4_ac_cbot976 (l4_vc_type961 ci) vs))`
      (LABEL_TAC "HG'_u") THENL
    [EXPAND_TAC "idx" THEN USE_THEN "Htrg'" MATCH_MP_TAC THEN
     ASM_REWRITE_TAC [] THEN EXPAND_TAC "es'" THEN SIMP_TAC [MEM_APPEND];
     ALL_TAC] THEN
    SUBGOAL_THEN `l4_vis_defeq961 env uvars
                    (APPEND (l4_erase_c_ctx976 g' c idx) (l4_ac_cbot976 (l4_vc_type961 ci) vs))
                    (l4_erase_c976 (l4_vliftN961 e1 n k) c idx (LENGTH g'))
                    (l4_erase_c976 (l4_vliftN961 e2 n k) c idx (LENGTH g'))
                    (l4_erase_c976 ty c idx (LENGTH g'))` (LABEL_TAC "H_u") THENL
    [EXPAND_TAC "idx" THEN USE_THEN "Htrh" MATCH_MP_TAC THEN
     ASM_REWRITE_TAC [] THEN EXPAND_TAC "es'" THEN SIMP_TAC [MEM_APPEND];
     ALL_TAC] THEN
    SUBGOAL_THEN `(!x. MEM x (l4_ctx_c_levels976 g' c) ==> MEM x vs) /\
                  (!x. MEM x (l4_expr_c_levels976 e1 c) ==> MEM x vs) /\
                  (!x. MEM x (l4_expr_c_levels976 e2 c) ==> MEM x vs)` STRIP_ASSUME_TAC THENL
    [SUBGOAL_THEN `!x. MEM x (l4_edge_endpoints976 es1) \/ MEM x (l4_edge_endpoints976 es2) ==> MEM x vs`
       ASSUME_TAC THENL
     [EXPAND_TAC "vs" THEN EXPAND_TAC "es'" THEN
      REWRITE_TAC [l4_edge_endpoints_append976;MEM_APPEND] THEN MESON_TAC [];
      ALL_TAC] THEN
     RULE_ASSUM_TAC (REWRITE_RULE [l4_expr_c_levels_vliftN976]) THEN ASM_MESON_TAC [];
     ALL_TAC] THEN
    SUBGOAL_THEN `l4_vctx_wf966 env1 uvars g /\
                  l4_vctx_wf966 env uvars
                    (APPEND (l4_erase_c_ctx976 g c idx) (l4_ac_cbot976 (l4_vc_type961 ci) vs)) /\
                  (!x. MEM x (l4_ctx_c_levels976 g c) ==> MEM x vs)` STRIP_ASSUME_TAC THENL
    [EXPAND_TAC "idx" THEN MATCH_MP_TAC l4_ac_weakN_ctx_wf_ind976 THEN
     MAP_EVERY EXISTS_TAC [`n:num`;`k:num`;`g':l4_vexpr961 list`] THEN
     ASM_REWRITE_TAC [];
     ALL_TAC] THEN
    MP_TAC (SPECL [`n:num`;`k:num`;`g:l4_vexpr961 list`;`g':l4_vexpr961 list`] l4_vctx_liftN_k_le976) THEN
    ASM_REWRITE_TAC [] THEN STRIP_TAC THEN
    SUBGOAL_THEN `l4_vctx_liftN966 n k
                    (APPEND (l4_erase_c_ctx976 g c idx) (l4_ac_cbot976 (l4_vc_type961 ci) vs))
                    (APPEND (l4_erase_c_ctx976 g' c idx) (l4_ac_cbot976 (l4_vc_type961 ci) vs))`
      (LABEL_TAC "Wu") THENL
    [MATCH_MP_TAC l4_erase_c_vctx_liftN976 THEN ASM_REWRITE_TAC []; ALL_TAC] THEN
    SUBGOAL_THEN `l4_vis_defeq_u961 env uvars
                    (APPEND (l4_erase_c_ctx976 g c idx) (l4_ac_cbot976 (l4_vc_type961 ci) vs))
                    (l4_erase_c976 e1 c idx (LENGTH (g:l4_vexpr961 list)))
                    (l4_erase_c976 e2 c idx (LENGTH (g:l4_vexpr961 list)))` MP_TAC THENL
    [MP_TAC (SPECL [`env:l4_venv961`;`uvars:num`;`n:num`;`k:num`;
                    `APPEND (l4_erase_c_ctx976 g c idx) (l4_ac_cbot976 (l4_vc_type961 ci) vs)`;
                    `APPEND (l4_erase_c_ctx976 g' c idx) (l4_ac_cbot976 (l4_vc_type961 ci) vs)`;
                    `l4_erase_c976 e1 c idx (LENGTH (g:l4_vexpr961 list))`;
                    `l4_erase_c976 e2 c idx (LENGTH (g:l4_vexpr961 list))`]
       l4_vis_defeq_u_weakN_iff972) THEN
     ASM_REWRITE_TAC [l4_vis_defeq_u961] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN
     EXISTS_TAC `l4_erase_c976 ty c idx (LENGTH (g':l4_vexpr961 list))` THEN
     ASM_SIMP_TAC [l4_erase_c_vliftN976] THEN
     USE_THEN "H_u" (ACCEPT_TAC o REWRITE_RULE [ASSUME `LENGTH (g':l4_vexpr961 list) = n + LENGTH (g:l4_vexpr961 list)`]);
     ALL_TAC] THEN
    REWRITE_TAC [l4_vis_defeq_u961] THEN DISCH_THEN (X_CHOOSE_TAC `tu:l4_vexpr961`) THEN
    SUBGOAL_THEN `l4_vclosedN961 e1 (LENGTH (g:l4_vexpr961 list)) /\ l4_vclosedN961 e2 (LENGTH (g:l4_vexpr961 list)) /\
                  l4_vexpr_level_wf966 uvars e1 /\ l4_vexpr_level_wf966 uvars e2` STRIP_ASSUME_TAC THENL
    [MP_TAC (SPECL [`env1:l4_venv961`;`uvars:num`;`g':l4_vexpr961 list`;
                    `l4_vliftN961 e1 n k`;`l4_vliftN961 e2 n k`;`ty:l4_vexpr961`]
       l4_vis_defeq_wf_closedN976) THEN
     MP_TAC (SPECL [`env1:l4_venv961`;`uvars:num`;`g':l4_vexpr961 list`;
                    `l4_vliftN961 e1 n k`;`l4_vliftN961 e2 n k`;`ty:l4_vexpr961`]
       l4_vis_defeq_wf_level_wf976) THEN
     ASM_SIMP_TAC [l4_venv_wf_closed966;l4_vctx_wf_closed976;l4_vctx_wf_level_wf976;
                   l4_vexpr_level_wf_vliftN966] THEN
     ASM_MESON_TAC [l4_vclosedN_vliftN_inv976];
     ALL_TAC] THEN
    EXISTS_TAC `l4_vsubst969 tu (l4_ac_subst976 c vs (LENGTH (g:l4_vexpr961 list)))` THEN
    MATCH_MP_TAC l4_ac_lift_back976 THEN
    MAP_EVERY EXISTS_TAC [`env:l4_venv961`;`ci:l4_vconstant961`;
                          `es':(l4_vlevel961 list # l4_vlevel961 list) list`] THEN
    ASM_REWRITE_TAC [];
    REWRITE_TAC [l4_vis_defeq_u961] THEN DISCH_THEN (X_CHOOSE_TAC `ty:l4_vexpr961`) THEN
    EXISTS_TAC `l4_vliftN961 ty n k` THEN
    MATCH_MP_TAC l4_vis_defeq_weakN966 THEN EXISTS_TAC `g:l4_vexpr961 list` THEN
    ASM_SIMP_TAC [l4_venv_wf_closed966]]]);;

(* ========================================================================= *)
(* 5. Identity-Quotient Model: Sort Injectivity & Sort/Pi Disjointness for   *)
(*    l4_venv_add_quot971                                                    *)
(* ========================================================================= *)

let l4_q_id_quot976 = new_definition
 `l4_q_id_quot976 =
   L4VLam961 (L4VSort961 (L4VLParam961 0))
     (L4VLam961 l4_rel_vtype971 (L4VBVar961 1))`;;

let l4_q_id_mk976 = new_definition
 `l4_q_id_mk976 =
   L4VLam961 (L4VSort961 (L4VLParam961 0))
     (L4VLam961 l4_rel_vtype971
       (L4VLam961 (L4VBVar961 1) (L4VBVar961 0)))`;;

let l4_q_id_lift976 = new_definition
 `l4_q_id_lift976 =
   L4VLam961 (L4VSort961 (L4VLParam961 0))
     (L4VLam961 l4_rel_vtype971
       (L4VLam961 (L4VSort961 (L4VLParam961 1))
         (L4VLam961 (L4VForallE961 (L4VBVar961 2) (L4VBVar961 1))
           (L4VLam961 l4_quot_sanity_vtype971
             (L4VLam961 (L4VBVar961 4)
               (L4VApp961 (L4VBVar961 2) (L4VBVar961 0)))))))`;;

let l4_q_id_ind976 = new_definition
 `l4_q_id_ind976 =
   L4VLam961 (L4VSort961 (L4VLParam961 0))
     (L4VLam961 l4_rel_vtype971
       (L4VLam961 (L4VForallE961 (L4VBVar961 1) (L4VSort961 L4VLZero961))
         (L4VLam961 (L4VForallE961 (L4VBVar961 2) (L4VApp961 (L4VBVar961 1) (L4VBVar961 0)))
           (L4VLam961 (L4VBVar961 3)
             (L4VApp961 (L4VBVar961 1) (L4VBVar961 0))))))`;;

let l4_q_id_closed976 = prove
 (`l4_vclosedN961 l4_q_id_quot976 0 /\
   l4_vclosedN961 l4_q_id_mk976 0 /\
   l4_vclosedN961 l4_q_id_lift976 0 /\
   l4_vclosedN961 l4_q_id_ind976 0`,
  REWRITE_TAC [l4_q_id_quot976;l4_q_id_mk976;l4_q_id_lift976;l4_q_id_ind976;
               l4_rel_vtype971;l4_quot_sanity_vtype971;l4_vclosedN961] THEN
  ARITH_TAC);;

let l4_quot_names_distinct976 = prove
 (`~(l4_quot_name971 = l4_quot_mk_name971) /\
   ~(l4_quot_name971 = l4_quot_lift_name971) /\
   ~(l4_quot_name971 = l4_quot_ind_name971) /\
   ~(l4_quot_mk_name971 = l4_quot_lift_name971) /\
   ~(l4_quot_mk_name971 = l4_quot_ind_name971) /\
   ~(l4_quot_lift_name971 = l4_quot_ind_name971) /\
   ~(l4_eq_name971 = l4_quot_name971) /\
   ~(l4_eq_name971 = l4_quot_mk_name971) /\
   ~(l4_eq_name971 = l4_quot_lift_name971) /\
   ~(l4_eq_name971 = l4_quot_ind_name971)`,
  REWRITE_TAC [l4_quot_name971;l4_quot_mk_name971;l4_quot_lift_name971;l4_quot_ind_name971;
               l4_eq_name971;distinctness "l4_name";injectivity "l4_name";CONS_11;NOT_CONS_NIL] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let l4_vquot_id_tr976 = new_recursive_definition l4_vexpr_RECURSION961
 `(l4_vquot_id_tr976 (L4VBVar961 i) = L4VBVar961 i) /\
  (l4_vquot_id_tr976 (L4VSort961 u) = L4VSort961 u) /\
  (l4_vquot_id_tr976 (L4VConst961 c ls) =
     if c = l4_quot_name971 then l4_vinstL961 ls l4_q_id_quot976
     else if c = l4_quot_mk_name971 then l4_vinstL961 ls l4_q_id_mk976
     else if c = l4_quot_lift_name971 then l4_vinstL961 ls l4_q_id_lift976
     else if c = l4_quot_ind_name971 then l4_vinstL961 ls l4_q_id_ind976
     else L4VConst961 c ls) /\
  (l4_vquot_id_tr976 (L4VApp961 f a) =
     L4VApp961 (l4_vquot_id_tr976 f) (l4_vquot_id_tr976 a)) /\
  (l4_vquot_id_tr976 (L4VLam961 dom body) =
     L4VLam961 (l4_vquot_id_tr976 dom) (l4_vquot_id_tr976 body)) /\
  (l4_vquot_id_tr976 (L4VForallE961 dom cod) =
     L4VForallE961 (l4_vquot_id_tr976 dom) (l4_vquot_id_tr976 cod))`;;

let l4_vquot_id_tr_no_quot976 = prove
 (`!e.
   l4_vexpr_no_const976 l4_quot_name971 e /\
   l4_vexpr_no_const976 l4_quot_mk_name971 e /\
   l4_vexpr_no_const976 l4_quot_lift_name971 e /\
   l4_vexpr_no_const976 l4_quot_ind_name971 e ==>
   l4_vquot_id_tr976 e = e`,
  MATCH_MP_TAC l4_vexpr_INDUCT961 THEN
  REWRITE_TAC [l4_vexpr_no_const976;l4_vquot_id_tr976] THEN
  REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC []);;

let l4_vquot_id_tr_vliftN976 = prove
 (`!e n k. l4_vliftN961 (l4_vquot_id_tr976 e) n k = l4_vquot_id_tr976 (l4_vliftN961 e n k)`,
  MATCH_MP_TAC l4_vexpr_INDUCT961 THEN
  REWRITE_TAC [l4_vquot_id_tr976;l4_vliftN961] THEN REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
  [REPEAT (COND_CASES_TAC THENL
     [MATCH_MP_TAC l4_vclosedN_vliftN_eq966 THEN MATCH_MP_TAC l4_vclosedN_mono966 THEN
      EXISTS_TAC `0` THEN REWRITE_TAC [LE_0;l4_vinstL_preserves_vclosedN966;l4_q_id_closed976];
      ALL_TAC]) THEN
   REWRITE_TAC [l4_vliftN961];
   ASM_REWRITE_TAC [];
   ASM_REWRITE_TAC [];
   ASM_REWRITE_TAC []]);;

let l4_vquot_id_tr_vlift976 = prove
 (`!e. l4_vlift961 (l4_vquot_id_tr976 e) = l4_vquot_id_tr976 (l4_vlift961 e)`,
  REWRITE_TAC [l4_vlift961;l4_vquot_id_tr_vliftN976]);;

let l4_vquot_id_tr_vinst976 = prove
 (`!e v k.
   l4_vinst961 (l4_vquot_id_tr976 e) (l4_vquot_id_tr976 v) k =
   l4_vquot_id_tr976 (l4_vinst961 e v k)`,
  MATCH_MP_TAC l4_vexpr_INDUCT961 THEN
  REWRITE_TAC [l4_vquot_id_tr976;l4_vinst961;l4_vinst_var961] THEN REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
  [REPEAT (COND_CASES_TAC THEN REWRITE_TAC [l4_vquot_id_tr976]) THEN
   REWRITE_TAC [l4_vquot_id_tr_vliftN976];
   REPEAT (COND_CASES_TAC THENL
     [MATCH_MP_TAC l4_vclosedN_vinst_eq966 THEN MATCH_MP_TAC l4_vclosedN_mono966 THEN
      EXISTS_TAC `0` THEN REWRITE_TAC [LE_0;l4_vinstL_preserves_vclosedN966;l4_q_id_closed976];
      ALL_TAC]) THEN
   REWRITE_TAC [l4_vinst961];
   ASM_REWRITE_TAC [];
   ASM_REWRITE_TAC [];
   ASM_REWRITE_TAC []]);;

let l4_vquot_id_tr_vinst0976 = prove
 (`!e v.
   l4_vinst0961 (l4_vquot_id_tr976 e) (l4_vquot_id_tr976 v) =
   l4_vquot_id_tr976 (l4_vinst0961 e v)`,
  REWRITE_TAC [l4_vinst0961;l4_vquot_id_tr_vinst976]);;

let l4_vquot_id_tr_vinstL976 = prove
 (`!e ls. l4_vquot_id_tr976 (l4_vinstL961 ls e) = l4_vinstL961 ls (l4_vquot_id_tr976 e)`,
  MATCH_MP_TAC l4_vexpr_INDUCT961 THEN
  REWRITE_TAC [l4_vquot_id_tr976;l4_vinstL961] THEN REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
  [REPEAT (COND_CASES_TAC THEN REWRITE_TAC [l4_vinstL961;l4_vinstL_vinstL966]);
   ASM_REWRITE_TAC [];
   ASM_REWRITE_TAC [];
   ASM_REWRITE_TAC []]);;

let l4_aq_nones_cases976 = prove
 (`!env env'.
   l4_venv_add_quot971 env = SOME env' ==>
   ~l4_venv_contains971 env l4_quot_name971 /\
   ~l4_venv_contains971 env l4_quot_mk_name971 /\
   ~l4_venv_contains971 env l4_quot_lift_name971 /\
   ~l4_venv_contains971 env l4_quot_ind_name971 /\
   (!m ci. l4_venv_lookup_const961 env' m ci <=>
     (m = l4_quot_name971 /\ ci = l4_quot_vconst971) \/
     (m = l4_quot_mk_name971 /\ ci = l4_quot_mk_vconst971) \/
     (m = l4_quot_lift_name971 /\ ci = l4_quot_lift_vconst971) \/
     (m = l4_quot_ind_name971 /\ ci = l4_quot_ind_vconst971) \/
     l4_venv_lookup_const961 env m ci) /\
   (!df. l4_venv_has_defeq961 env' df <=>
     df = l4_quot_vdefeq971 \/ l4_venv_has_defeq961 env df)`,
  REPEAT GEN_TAC THEN REWRITE_TAC [l4_venv_add_quot_inv971] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC [l4_venv_add_defeq_lookup971;l4_venv_add_defeq_has_defeq971] THEN
  REPEAT CONJ_TAC THENL
  [ASM_MESON_TAC [l4_venv_add_const_eq_some971];
   ASM_MESON_TAC [l4_venv_add_const_eq_some971;l4_venv_contains971;l4_venv_add_const_lookup971];
   ASM_MESON_TAC [l4_venv_add_const_eq_some971;l4_venv_contains971;l4_venv_add_const_lookup971];
   ASM_MESON_TAC [l4_venv_add_const_eq_some971;l4_venv_contains971;l4_venv_add_const_lookup971];
   ASM_MESON_TAC [l4_venv_add_const_lookup971];
   ASM_MESON_TAC [l4_venv_add_const_has_defeq971]]);;

(* Parallel-substitution beta helper for concrete closed combinator reductions *)
let l4_vbeta_subst_step976 = prove
 (`!env uvars delta s gamma a u body b x.
   l4_venv_wf966 env /\
   l4_vctx_wf966 env uvars delta /\
   l4_vctx_subst_eq969 env uvars delta s s gamma /\
   l4_vhas_type961 env uvars gamma a (L4VSort961 u) /\
   l4_vhas_type961 env uvars (CONS a gamma) body b /\
   l4_vhas_type961 env uvars delta x (l4_vsubst969 a s) ==>
   l4_vis_defeq961 env uvars delta
     (L4VApp961 (L4VLam961 (l4_vsubst969 a s) (l4_vsubst969 body (l4_vsubst_lift969 s))) x)
     (l4_vsubst969 body (l4_vsubst_cons969 s x))
     (l4_vsubst969 b (l4_vsubst_cons969 s x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `l4_vctx_subst_eq969 env uvars (CONS (l4_vsubst969 a s) delta)
                  (l4_vsubst_lift969 s) (l4_vsubst_lift969 s) (CONS a gamma)` ASSUME_TAC THENL
  [MATCH_MP_TAC l4_vctx_subst_eq_lift969 THEN EXISTS_TAC `u:l4_vlevel961` THEN
   ASM_SIMP_TAC [l4_venv_wf_closed966];
   ALL_TAC] THEN
  SUBGOAL_THEN `l4_vhas_type961 env uvars delta (l4_vsubst969 a s) (L4VSort961 u)` ASSUME_TAC THENL
  [MP_TAC (SPECL [`env:l4_venv961`;`uvars:num`;`gamma:l4_vexpr961 list`;`delta:l4_vexpr961 list`;
                  `s:num->l4_vexpr961`;`a:l4_vexpr961`;`L4VSort961 u`] l4_vhas_type_subst970) THEN
   ASM_REWRITE_TAC [l4_vsubst969];
   ALL_TAC] THEN
  SUBGOAL_THEN `l4_vctx_wf966 env uvars (CONS (l4_vsubst969 a s) delta)` ASSUME_TAC THENL
  [ASM_REWRITE_TAC [l4_vctx_wf966;l4_vis_type961] THEN EXISTS_TAC `u:l4_vlevel961` THEN ASM_REWRITE_TAC [];
   ALL_TAC] THEN
  SUBGOAL_THEN `l4_vhas_type961 env uvars (CONS (l4_vsubst969 a s) delta)
                  (l4_vsubst969 body (l4_vsubst_lift969 s)) (l4_vsubst969 b (l4_vsubst_lift969 s))`
    ASSUME_TAC THENL
  [MATCH_MP_TAC l4_vhas_type_subst970 THEN EXISTS_TAC `CONS (a:l4_vexpr961) gamma` THEN ASM_REWRITE_TAC [];
   ALL_TAC] THEN
  REWRITE_TAC [GSYM l4_vinst_vsubst_lift_cons969] THEN
  MATCH_MP_TAC l4_vis_defeq_beta961 THEN
  RULE_ASSUM_TAC (REWRITE_RULE [l4_vhas_type961]) THEN ASM_REWRITE_TAC []);;

(* Concrete beta-reduction helper for l4_q_id_quot976 in concrete contexts via l4_vbeta_subst_step976 *)
let l4_q_id_extra_defs976 =
  l4_quot_extra_defs971 @
  [l4_q_id_quot976;l4_q_id_mk976;l4_q_id_lift976;l4_q_id_ind976;
   l4_vquot_id_tr976;l4_quot_names_distinct976];;

let l4_q_id_eval_conv976 =
  let step =
    REWRITE_CONV
      ([l4_vsubst969;l4_vsubst_id969;l4_vsubst_cons969;l4_vsubst_lift969;
        l4_vsubst_head969;l4_vsubst_tail969;
        l4_vctx_lookup_opt971;l4_opt_map971;
        l4_vinst0961;l4_vinst961;l4_vinst_var961;
        l4_vlift961;l4_vliftN961;l4_vlift_var961;
        l4_vinstL961;l4_vlevel_inst961;l4_vnth_level961;
        l4_vc_uvars961;l4_vc_type961;
        l4_vdf_uvars961;l4_vdf_lhs961;l4_vdf_rhs961;l4_vdf_type961;
        MAP;LENGTH;ALL;l4_vlevel_wf961;ONE;TWO;
        ARITH_RULE `3 = SUC 2`;ARITH_RULE `4 = SUC 3`;ARITH_RULE `5 = SUC 4`;
        ARITH_RULE `6 = SUC 5`;ARITH_RULE `7 = SUC 6`;ARITH_RULE `8 = SUC 7`] @
       l4_q_id_extra_defs976) THENC
    DEPTH_CONV NUM_RED_CONV in
  REPEATC (CHANGED_CONV step);;

(* Helper: prove beta reduction of a concrete closed telescope applied to concrete args *)
let l4_vsubst_cons_step_ok976 = prove
 (`!env uvars delta s gamma a u x.
   l4_vctx_subst_eq969 env uvars delta s s gamma /\
   l4_vhas_type961 env uvars gamma a (L4VSort961 u) /\
   l4_vhas_type961 env uvars delta x (l4_vsubst969 a s) ==>
   l4_vctx_subst_eq969 env uvars delta
     (l4_vsubst_cons969 s x) (l4_vsubst_cons969 s x) (CONS a gamma)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC l4_vctx_subst_eq_cons969 THEN
  EXISTS_TAC `u:l4_vlevel961` THEN
  ASM_REWRITE_TAC [l4_vsubst_cons_tail969;l4_vsubst_cons_head969;GSYM l4_vhas_type961]);;

let l4_df_e1976 th = rand (rator (rator (concl th)));;
let l4_df_e2976 th = rand (rator (concl th));;
let l4_df_ty976 th = rand (concl th);;
let l4_df_e1_conv976 c = RATOR_CONV (RATOR_CONV (RAND_CONV c));;
let l4_df_e2_conv976 c = RATOR_CONV (RAND_CONV c);;
let l4_df_ty_conv976 c = RAND_CONV c;;

(* Automatic kernel-checked n-step beta reduction for a closed concrete lambda telescope *)
let l4_prove_telescope_beta976 env_wf_th ctx_wf_th lks uvars_tm delta_tm lam_tm arg_ths =
  let env_tm = rand (concl env_wf_th) in
  let eval_c = l4_q_id_eval_conv976 in
  let cons_tm = `CONS:l4_vexpr961->l4_vexpr961 list->l4_vexpr961 list` in
  let rec peel_lams g_tm e_tm n =
    if n = 0 then (g_tm, e_tm, [])
    else
      let dom, body =
        match strip_comb e_tm with
        | _, [d; b] -> (d, b)
        | _ -> failwith "peel_lams: expected lambda" in
      let g' = list_mk_comb (cons_tm, [dom; g_tm]) in
      let (gf, bf, steps) = peel_lams g' body (n - 1) in
      (gf, bf, (g_tm, dom, body) :: steps) in
  let lam_norm_eq = eval_c lam_tm in
  let lam_norm = rand (concl lam_norm_eq) in
  let (g_final, body_final, steps) = peel_lams `[]:l4_vexpr961 list` lam_norm (List.length arg_ths) in
  let body_th = l4_synth_vhas_type971 l4_q_id_extra_defs976 lks env_tm uvars_tm g_final body_final in
  (* Build typing derivations bottom-up for every suffix lambda *)
  let rec build_lams steps_l acc_th =
    match steps_l with
    | [] -> [(body_final, acc_th)]
    | (g_tm, dom, body) :: rest ->
        let sub_list = build_lams rest acc_th in
        let (_, b_th) = List.hd sub_list in
        let dom_th = l4_synth_vhas_type971 l4_q_id_extra_defs976 lks env_tm uvars_tm g_tm dom in
        let u = rand (rand (concl dom_th)) in
        let cod = rand (concl b_th) in
        let l_th = MP (SPECL [env_tm; uvars_tm; g_tm; dom; body; u; cod] l4_vhas_type_lam971)
                      (CONJ dom_th b_th) in
        (list_mk_comb (`L4VLam961`, [dom; body]), l_th) :: sub_list in
  let dom_ths = List.map (fun (g_tm, dom, _) ->
    l4_synth_vhas_type971 l4_q_id_extra_defs976 lks env_tm uvars_tm g_tm dom) steps in
  let lam_ths = build_lams steps body_th in
  (* Step forward through arguments *)
  let s0 = `l4_vsubst_id969` in
  let w0 = SPECL [env_tm; uvars_tm; delta_tm; s0; s0] l4_vctx_subst_eq_nil969 in
  let rec apply_args acc_opt s_tm w_th steps_l doms_l lams_l args_l =
    match (steps_l, doms_l, lams_l, args_l) with
    | ([], [], _, []) -> Option.get acc_opt
    | ((g_tm, dom, body) :: rsteps, dom_th :: rdoms, _ :: (_, b_th) :: rlams, arg_th :: rargs) ->
        let u = rand (rand (concl dom_th)) in
        let b_ty = rand (concl b_th) in
        let x_tm = lhand (concl arg_th) in
        let dom_s_eq = eval_c (list_mk_comb (`l4_vsubst969`, [dom; s_tm])) in
        let arg_ty_eq = eval_c (rand (concl arg_th)) in
        let arg_th' = CONV_RULE (RAND_CONV (K (TRANS arg_ty_eq (SYM dom_s_eq)))) arg_th in
        let beta_th =
          MP (SPECL [env_tm; uvars_tm; delta_tm; s_tm; g_tm; dom; u; body; b_ty; x_tm]
                l4_vbeta_subst_step976)
             (end_itlist CONJ [env_wf_th; ctx_wf_th; w_th; dom_th; b_th; arg_th']) in
        let next_acc =
          match acc_opt with
          | None ->
              let lhs_lam = lhand (l4_df_e1976 beta_th) in
              let lhs_eq = TRANS (eval_c lhs_lam) (SYM lam_norm_eq) in
              CONV_RULE (l4_df_e1_conv976 (LAND_CONV (K lhs_eq))) beta_th
          | Some prev_th ->
              let prev_ty_tm = l4_df_ty976 prev_th in
              let target_pi =
                list_mk_comb (`L4VForallE961`,
                  [list_mk_comb (`l4_vsubst969`, [dom; s_tm]);
                   list_mk_comb (`l4_vsubst969`, [b_ty; mk_comb (`l4_vsubst_lift969`, s_tm)])]) in
              let pi_eq = TRANS (eval_c prev_ty_tm) (SYM (eval_c target_pi)) in
              let prev_th' =
                CONV_RULE (l4_df_ty_conv976 (K pi_eq) THENC
                           l4_df_e2_conv976 (ONCE_REWRITE_CONV [l4_vsubst969])) prev_th in
              let arg_df = REWRITE_RULE [l4_vhas_type961] arg_th' in
              let app_th =
                MP (SPECL [env_tm; uvars_tm; delta_tm;
                           l4_df_e1976 prev_th'; l4_df_e2976 prev_th';
                           x_tm; x_tm;
                           list_mk_comb (`l4_vsubst969`, [dom; s_tm]);
                           list_mk_comb (`l4_vsubst969`, [b_ty; mk_comb (`l4_vsubst_lift969`, s_tm)])]
                      l4_vis_defeq_app961)
                   (CONJ prev_th' arg_df) in
              let app_th' =
                CONV_RULE (l4_df_ty_conv976 (K (SPECL [b_ty; s_tm; x_tm] l4_vinst_vsubst_lift_cons969))) app_th in
              MP (SPECL [env_tm; uvars_tm; delta_tm;
                         l4_df_e1976 app_th'; l4_df_e2976 app_th';
                         l4_df_e2976 beta_th; l4_df_ty976 beta_th]
                    l4_vis_defeq_trans961)
                 (CONJ app_th' beta_th) in
        let s' = list_mk_comb (`l4_vsubst_cons969`, [s_tm; x_tm]) in
        let w' =
          MP (SPECL [env_tm; uvars_tm; delta_tm; s_tm; g_tm; dom; u; x_tm] l4_vsubst_cons_step_ok976)
             (end_itlist CONJ [w_th; dom_th; arg_th']) in
        apply_args (Some next_acc) s' w' rsteps rdoms ((body, b_th) :: rlams) rargs
    | _ -> failwith "l4_prove_telescope_beta976: arity mismatch" in
  let raw = apply_args None s0 w0 steps dom_ths lam_ths arg_ths in
  CONV_RULE (l4_df_ty_conv976 eval_c THENC l4_df_e2_conv976 eval_c) raw;;

let l4_vctx_wf_cons_of_has_type976 = prove
 (`!env uvars g a u.
   l4_vctx_wf966 env uvars g /\ l4_vhas_type961 env uvars g a (L4VSort961 u) ==>
   l4_vctx_wf966 env uvars (CONS a g)`,
  REWRITE_TAC [l4_vctx_wf966;l4_vis_type961] THEN MESON_TAC []);;

let l4_synth_ctx_wf976 lks env_tm uvars_tm g_tm =
  let rec go tm =
    if tm = `[]:l4_vexpr961 list` then
      EQT_ELIM (REWRITE_CONV [l4_vctx_wf966]
        (list_mk_comb (`l4_vctx_wf966`, [env_tm; uvars_tm; `[]:l4_vexpr961 list`])))
    else
      let hd, tl =
        match strip_comb tm with
        | _, [h; t] -> (h, t)
        | _ -> failwith "l4_synth_ctx_wf976: expected CONS" in
      let tl_wf = go tl in
      let hd_th = l4_synth_vhas_type971 l4_q_id_extra_defs976 lks env_tm uvars_tm tl hd in
      let u = rand (rand (concl hd_th)) in
      MP (SPECL [env_tm; uvars_tm; tl; hd; u] l4_vctx_wf_cons_of_has_type976)
         (CONJ tl_wf hd_th) in
  go g_tm;;

(* 5.1 Typing of the 4 identity-quotient combinators in env *)
let l4_q_id_quot_typed976 = prove
 (`!env. l4_vhas_type961 env 1 [] l4_q_id_quot976 (l4_vquot_id_tr976 (l4_vc_type961 l4_quot_vconst971))`,
  GEN_TAC THEN
  let th = l4_synth_vhas_type971 l4_q_id_extra_defs976 []
             `env:l4_venv961` `1` `[]:l4_vexpr961 list` `l4_q_id_quot976` in
  let ty_eq = l4_q_id_eval_conv976 `l4_vquot_id_tr976 (l4_vc_type961 l4_quot_vconst971)` in
  let th' = CONV_RULE (RAND_CONV (l4_q_id_eval_conv976 THENC K (SYM ty_eq))) th in
  ACCEPT_TAC th');;

let l4_q_id_mk_typed976 = prove
 (`!env.
   l4_venv_wf966 env ==>
   l4_vhas_type961 env 1 [] l4_q_id_mk976 (l4_vquot_id_tr976 (l4_vc_type961 l4_quot_mk_vconst971))`,
  GEN_TAC THEN DISCH_TAC THEN
  let env_wf = ASSUME `l4_venv_wf966 env` in
  let env_tm = `env:l4_venv961` in
  let u1 = `1` in
  let g0 = `[]:l4_vexpr961 list` in
  let t0 = `L4VSort961 (L4VLParam961 0)` in
  let g1 = `[L4VSort961 (L4VLParam961 0)]` in
  let t1 = `l4_rel_vtype971` in
  let g2 = `[l4_rel_vtype971; L4VSort961 (L4VLParam961 0)]` in
  let t2 = `L4VBVar961 1` in
  let g3 = `[L4VBVar961 1; l4_rel_vtype971; L4VSort961 (L4VLParam961 0)]` in
  let g3_wf = l4_synth_ctx_wf976 [] env_tm u1 g3 in
  let ha3 = l4_synth_vhas_type971 l4_q_id_extra_defs976 [] env_tm u1 g3 `L4VBVar961 2` in
  let hr3 = l4_synth_vhas_type971 l4_q_id_extra_defs976 [] env_tm u1 g3 `L4VBVar961 1` in
  let hq3 = l4_prove_telescope_beta976 env_wf g3_wf [] u1 g3
              `l4_vinstL961 [L4VLParam961 0] l4_q_id_quot976` [ha3; hr3] in
  let hb0 = l4_synth_vhas_type971 l4_q_id_extra_defs976 [] env_tm u1 g3 `L4VBVar961 0` in
  let hb0_conv =
    MP (SPECL [env_tm; u1; g3;
               `L4VBVar961 0`; `L4VBVar961 0`;
               `L4VBVar961 2`; l4_df_e1976 hq3;
               `L4VLParam961 0`] l4_vis_defeq_conv961)
       (CONJ (MATCH_MP l4_vis_defeq_symm961 hq3) (REWRITE_RULE [l4_vhas_type961] hb0)) in
  let hb0_ht = REWRITE_RULE [GSYM l4_vhas_type961] hb0_conv in
  let ht2 = l4_synth_vhas_type971 l4_q_id_extra_defs976 [] env_tm u1 g2 t2 in
  let hl2 = MP (SPECL [env_tm; u1; g2; t2; `L4VBVar961 0`; rand (rand (concl ht2)); rand (concl hb0_ht)]
                  l4_vhas_type_lam971) (CONJ ht2 hb0_ht) in
  let ht1 = l4_synth_vhas_type971 l4_q_id_extra_defs976 [] env_tm u1 g1 t1 in
  let hl1 = MP (SPECL [env_tm; u1; g1; t1; lhand (concl hl2); rand (rand (concl ht1)); rand (concl hl2)]
                  l4_vhas_type_lam971) (CONJ ht1 hl2) in
  let ht0 = l4_synth_vhas_type971 l4_q_id_extra_defs976 [] env_tm u1 g0 t0 in
  let hl0 = MP (SPECL [env_tm; u1; g0; t0; lhand (concl hl1); rand (rand (concl ht0)); rand (concl hl1)]
                  l4_vhas_type_lam971) (CONJ ht0 hl1) in
  let lhs_eq = l4_q_id_eval_conv976 `l4_q_id_mk976` in
  let rhs_eq = l4_q_id_eval_conv976 `l4_vquot_id_tr976 (l4_vc_type961 l4_quot_mk_vconst971)` in
  let th' =
    CONV_RULE
      (LAND_CONV (l4_q_id_eval_conv976 THENC K (SYM lhs_eq)) THENC
       RAND_CONV (l4_q_id_eval_conv976 THENC K (SYM rhs_eq))) hl0 in
  ACCEPT_TAC th');;

let l4_q_id_lift_typed976 = prove
 (`!env.
   l4_venv_wf966 env /\ l4_vquot_ready971 env ==>
   l4_vhas_type961 env 2 [] l4_q_id_lift976 (l4_vquot_id_tr976 (l4_vc_type961 l4_quot_lift_vconst971))`,
  GEN_TAC THEN REWRITE_TAC [l4_vquot_ready971] THEN STRIP_TAC THEN
  let env_wf = ASSUME `l4_venv_wf966 env` in
  let lk_eq = ASSUME `l4_venv_lookup_const961 env l4_eq_name971 l4_eq_vconst971` in
  let lks = [lk_eq] in
  let env_tm = `env:l4_venv961` in
  let u2 = `2` in
  let g0 = `[]:l4_vexpr961 list` in
  let t0 = `L4VSort961 (L4VLParam961 0)` in
  let g1 = `[L4VSort961 (L4VLParam961 0)]` in
  let t1 = `l4_rel_vtype971` in
  let g2 = `[l4_rel_vtype971; L4VSort961 (L4VLParam961 0)]` in
  let t2 = `L4VSort961 (L4VLParam961 1)` in
  let g3 = `[L4VSort961 (L4VLParam961 1); l4_rel_vtype971; L4VSort961 (L4VLParam961 0)]` in
  let t3 = `L4VForallE961 (L4VBVar961 2) (L4VBVar961 1)` in
  let g4 = `[L4VForallE961 (L4VBVar961 2) (L4VBVar961 1);
             L4VSort961 (L4VLParam961 1); l4_rel_vtype971; L4VSort961 (L4VLParam961 0)]` in
  let t4 = `l4_quot_sanity_vtype971` in
  let g5 = `[l4_quot_sanity_vtype971; L4VForallE961 (L4VBVar961 2) (L4VBVar961 1);
             L4VSort961 (L4VLParam961 1); l4_rel_vtype971; L4VSort961 (L4VLParam961 0)]` in
  let g5_wf = l4_synth_ctx_wf976 lks env_tm u2 g5 in
  let ha5 = l4_synth_vhas_type971 l4_q_id_extra_defs976 lks env_tm u2 g5 `L4VBVar961 4` in
  let hr5 = l4_synth_vhas_type971 l4_q_id_extra_defs976 lks env_tm u2 g5 `L4VBVar961 3` in
  let hq5 = l4_prove_telescope_beta976 env_wf g5_wf lks u2 g5
              `l4_vinstL961 [L4VLParam961 0] l4_q_id_quot976` [ha5; hr5] in
  let hbody5 = l4_synth_vhas_type971 l4_q_id_extra_defs976 lks env_tm u2 g5
                 `L4VLam961 (L4VBVar961 4) (L4VApp961 (L4VBVar961 2) (L4VBVar961 0))` in
  let g6 = `CONS (L4VBVar961 4) [l4_quot_sanity_vtype971; L4VForallE961 (L4VBVar961 2) (L4VBVar961 1);
              L4VSort961 (L4VLParam961 1); l4_rel_vtype971; L4VSort961 (L4VLParam961 0)]` in
  let hcod5 = l4_synth_vhas_type971 l4_q_id_extra_defs976 lks env_tm u2 g6 `L4VBVar961 3` in
  let hpi_eq =
    MP (SPECL [env_tm; u2; g5;
               `L4VBVar961 4`; l4_df_e1976 hq5;
               `L4VBVar961 3`; `L4VBVar961 3`;
               `L4VLParam961 0`; `L4VLParam961 1`] l4_vis_defeq_forall961)
       (CONJ (MATCH_MP l4_vis_defeq_symm961 hq5) (REWRITE_RULE [l4_vhas_type961] hcod5)) in
  let hbody5_conv =
    MP (SPECL [env_tm; u2; g5;
               lhand (concl hbody5); lhand (concl hbody5);
               rand (concl hbody5); l4_df_e2976 hpi_eq;
               `L4VLIMax961 (L4VLParam961 0) (L4VLParam961 1)`] l4_vis_defeq_conv961)
       (CONJ hpi_eq (REWRITE_RULE [l4_vhas_type961] hbody5)) in
  let h5_ht = REWRITE_RULE [GSYM l4_vhas_type961] hbody5_conv in
  let wrap g_tm t_tm body_ht =
    let ht = l4_synth_vhas_type971 l4_q_id_extra_defs976 lks env_tm u2 g_tm t_tm in
    MP (SPECL [env_tm; u2; g_tm; t_tm; lhand (concl body_ht);
               rand (rand (concl ht)); rand (concl body_ht)] l4_vhas_type_lam971)
       (CONJ ht body_ht) in
  let hl4 = wrap g4 t4 h5_ht in
  let hl3 = wrap g3 t3 hl4 in
  let hl2 = wrap g2 t2 hl3 in
  let hl1 = wrap g1 t1 hl2 in
  let hl0 = wrap g0 t0 hl1 in
  let lhs_eq = l4_q_id_eval_conv976 `l4_q_id_lift976` in
  let rhs_eq = l4_q_id_eval_conv976 `l4_vquot_id_tr976 (l4_vc_type961 l4_quot_lift_vconst971)` in
  let th' =
    CONV_RULE
      (LAND_CONV (l4_q_id_eval_conv976 THENC K (SYM lhs_eq)) THENC
       RAND_CONV (l4_q_id_eval_conv976 THENC K (SYM rhs_eq))) hl0 in
  ACCEPT_TAC th');;

let l4_q_id_ind_typed976 = prove
 (`!env.
   l4_venv_wf966 env ==>
   l4_vhas_type961 env 1 [] l4_q_id_ind976 (l4_vquot_id_tr976 (l4_vc_type961 l4_quot_ind_vconst971))`,
  GEN_TAC THEN DISCH_TAC THEN
  let env_wf = ASSUME `l4_venv_wf966 env` in
  let env_tm = `env:l4_venv961` in
  let u1 = `1` in
  let g0 = `[]:l4_vexpr961 list` in
  let t0 = `L4VSort961 (L4VLParam961 0)` in
  let g1 = `[L4VSort961 (L4VLParam961 0)]` in
  let t1 = `l4_rel_vtype971` in
  let g2 = `[l4_rel_vtype971; L4VSort961 (L4VLParam961 0)]` in
  let t2 = `L4VForallE961 (L4VBVar961 1) (L4VSort961 L4VLZero961)` in
  let g3 = `[L4VForallE961 (L4VBVar961 1) (L4VSort961 L4VLZero961);
             l4_rel_vtype971; L4VSort961 (L4VLParam961 0)]` in
  let t3 = `L4VForallE961 (L4VBVar961 2) (L4VApp961 (L4VBVar961 1) (L4VBVar961 0))` in
  let g4 = `[L4VForallE961 (L4VBVar961 2) (L4VApp961 (L4VBVar961 1) (L4VBVar961 0));
             L4VForallE961 (L4VBVar961 1) (L4VSort961 L4VLZero961);
             l4_rel_vtype971; L4VSort961 (L4VLParam961 0)]` in
  let g2_wf = l4_synth_ctx_wf976 [] env_tm u1 g2 in
  let g4_wf = l4_synth_ctx_wf976 [] env_tm u1 g4 in
  let g3a = `CONS (L4VBVar961 2) [L4VForallE961 (L4VBVar961 1) (L4VSort961 L4VLZero961);
               l4_rel_vtype971; L4VSort961 (L4VLParam961 0)]` in
  let g3a_wf = l4_synth_ctx_wf976 [] env_tm u1 g3a in
  let g4a = `CONS (L4VBVar961 3) [L4VForallE961 (L4VBVar961 2) (L4VApp961 (L4VBVar961 1) (L4VBVar961 0));
               L4VForallE961 (L4VBVar961 1) (L4VSort961 L4VLZero961);
               l4_rel_vtype971; L4VSort961 (L4VLParam961 0)]` in
  (* 1. In g4: body4 has type ForallE (BVar 3) (App (BVar 2) (BVar 0)) == ForallE (q_id_quot 3 2) (App (BVar 2) (BVar 0)) *)
  let ha4 = l4_synth_vhas_type971 l4_q_id_extra_defs976 [] env_tm u1 g4 `L4VBVar961 3` in
  let hr4 = l4_synth_vhas_type971 l4_q_id_extra_defs976 [] env_tm u1 g4 `L4VBVar961 2` in
  let hq4 = l4_prove_telescope_beta976 env_wf g4_wf [] u1 g4
              `l4_vinstL961 [L4VLParam961 0] l4_q_id_quot976` [ha4; hr4] in
  let hbody4 = l4_synth_vhas_type971 l4_q_id_extra_defs976 [] env_tm u1 g4
                 `L4VLam961 (L4VBVar961 3) (L4VApp961 (L4VBVar961 1) (L4VBVar961 0))` in
  let hcod4 = l4_synth_vhas_type971 l4_q_id_extra_defs976 [] env_tm u1 g4a
                `L4VApp961 (L4VBVar961 2) (L4VBVar961 0)` in
  let hpi4_eq =
    MP (SPECL [env_tm; u1; g4;
               `L4VBVar961 3`; l4_df_e1976 hq4;
               `L4VApp961 (L4VBVar961 2) (L4VBVar961 0)`;
               `L4VApp961 (L4VBVar961 2) (L4VBVar961 0)`;
               `L4VLParam961 0`; `L4VLZero961`] l4_vis_defeq_forall961)
       (CONJ (MATCH_MP l4_vis_defeq_symm961 hq4) (REWRITE_RULE [l4_vhas_type961] hcod4)) in
  let hbody4_c =
    REWRITE_RULE [GSYM l4_vhas_type961]
      (MP (SPECL [env_tm; u1; g4;
                  lhand (concl hbody4); lhand (concl hbody4);
                  rand (concl hbody4); l4_df_e2976 hpi4_eq;
                  `L4VLIMax961 (L4VLParam961 0) L4VLZero961`] l4_vis_defeq_conv961)
          (CONJ hpi4_eq (REWRITE_RULE [l4_vhas_type961] hbody4))) in
  (* 2. In g3: wrap lam t3, then convert domain t3 to ForallE (BVar 2) (App (BVar 1) (q_id_mk 3 2 0)) *)
  let ht3 = l4_synth_vhas_type971 l4_q_id_extra_defs976 [] env_tm u1 g3 t3 in
  let hstep4 =
    MP (SPECL [env_tm; u1; g3; t3; lhand (concl hbody4_c);
               rand (rand (concl ht3)); rand (concl hbody4_c)] l4_vhas_type_lam971)
       (CONJ ht3 hbody4_c) in
  let ha3a = l4_synth_vhas_type971 l4_q_id_extra_defs976 [] env_tm u1 g3a `L4VBVar961 3` in
  let hr3a = l4_synth_vhas_type971 l4_q_id_extra_defs976 [] env_tm u1 g3a `L4VBVar961 2` in
  let hx3a = l4_synth_vhas_type971 l4_q_id_extra_defs976 [] env_tm u1 g3a `L4VBVar961 0` in
  let hmk3a = l4_prove_telescope_beta976 env_wf g3a_wf [] u1 g3a
                `l4_vinstL961 [L4VLParam961 0] l4_q_id_mk976` [ha3a; hr3a; hx3a] in
  let hbf3a = l4_synth_vhas_type971 l4_q_id_extra_defs976 [] env_tm u1 g3a `L4VBVar961 1` in
  let hmk_app =
    CONV_RULE (l4_df_ty_conv976 l4_q_id_eval_conv976)
      (MP (SPECL [env_tm; u1; g3a;
                  `L4VBVar961 1`; `L4VBVar961 1`;
                  `L4VBVar961 0`; l4_df_e1976 hmk3a;
                  `L4VBVar961 3`; `L4VSort961 L4VLZero961`] l4_vis_defeq_app961)
          (CONJ (REWRITE_RULE [l4_vhas_type961] hbf3a) (MATCH_MP l4_vis_defeq_symm961 hmk3a))) in
  let ha3 = l4_synth_vhas_type971 l4_q_id_extra_defs976 [] env_tm u1 g3 `L4VBVar961 2` in
  let hh_dom_eq =
    MP (SPECL [env_tm; u1; g3;
               `L4VBVar961 2`; `L4VBVar961 2`;
               `L4VApp961 (L4VBVar961 1) (L4VBVar961 0)`; l4_df_e2976 hmk_app;
               `L4VLParam961 0`; `L4VLZero961`] l4_vis_defeq_forall961)
       (CONJ (REWRITE_RULE [l4_vhas_type961] ha3) hmk_app) in
  let hpi3_eq =
    MP (SPECL [env_tm; u1; g3;
               l4_df_e1976 hh_dom_eq; l4_df_e2976 hh_dom_eq;
               l4_df_e2976 hpi4_eq; l4_df_e2976 hpi4_eq;
               `L4VLIMax961 (L4VLParam961 0) L4VLZero961`;
               `L4VLIMax961 (L4VLParam961 0) L4VLZero961`] l4_vis_defeq_forall961)
       (CONJ hh_dom_eq (MATCH_MP l4_vis_defeq_refl_r_eq976 hpi4_eq)) in
  let hstep4_c =
    REWRITE_RULE [GSYM l4_vhas_type961]
      (MP (SPECL [env_tm; u1; g3;
                  lhand (concl hstep4); lhand (concl hstep4);
                  rand (concl hstep4); l4_df_e2976 hpi3_eq;
                  rand (l4_df_ty976 hpi3_eq)] l4_vis_defeq_conv961)
          (CONJ hpi3_eq (REWRITE_RULE [l4_vhas_type961] hstep4))) in
  (* 3. In g2: wrap lam t2, then convert domain t2 to ForallE (q_id_quot 1 0) Prop *)
  let ht2 = l4_synth_vhas_type971 l4_q_id_extra_defs976 [] env_tm u1 g2 t2 in
  let hstep3 =
    MP (SPECL [env_tm; u1; g2; t2; lhand (concl hstep4_c);
               rand (rand (concl ht2)); rand (concl hstep4_c)] l4_vhas_type_lam971)
       (CONJ ht2 hstep4_c) in
  let ha2 = l4_synth_vhas_type971 l4_q_id_extra_defs976 [] env_tm u1 g2 `L4VBVar961 1` in
  let hr2 = l4_synth_vhas_type971 l4_q_id_extra_defs976 [] env_tm u1 g2 `L4VBVar961 0` in
  let hq2 = l4_prove_telescope_beta976 env_wf g2_wf [] u1 g2
              `l4_vinstL961 [L4VLParam961 0] l4_q_id_quot976` [ha2; hr2] in
  let hprop3 = l4_synth_vhas_type971 l4_q_id_extra_defs976 [] env_tm u1
                 `CONS (L4VBVar961 1) [l4_rel_vtype971; L4VSort961 (L4VLParam961 0)]`
                 `L4VSort961 L4VLZero961` in
  let hb_dom_eq =
    MP (SPECL [env_tm; u1; g2;
               `L4VBVar961 1`; l4_df_e1976 hq2;
               `L4VSort961 L4VLZero961`; `L4VSort961 L4VLZero961`;
               `L4VLParam961 0`; `L4VLSucc961 L4VLZero961`] l4_vis_defeq_forall961)
       (CONJ (MATCH_MP l4_vis_defeq_symm961 hq2) (REWRITE_RULE [l4_vhas_type961] hprop3)) in
  let hpi2_eq =
    MP (SPECL [env_tm; u1; g2;
               l4_df_e1976 hb_dom_eq; l4_df_e2976 hb_dom_eq;
               l4_df_e2976 hpi3_eq; l4_df_e2976 hpi3_eq;
               rand (l4_df_ty976 hb_dom_eq); rand (l4_df_ty976 hpi3_eq)] l4_vis_defeq_forall961)
       (CONJ hb_dom_eq (MATCH_MP l4_vis_defeq_refl_r_eq976 hpi3_eq)) in
  let hstep3_c =
    REWRITE_RULE [GSYM l4_vhas_type961]
      (MP (SPECL [env_tm; u1; g2;
                  lhand (concl hstep3); lhand (concl hstep3);
                  rand (concl hstep3); l4_df_e2976 hpi2_eq;
                  rand (l4_df_ty976 hpi2_eq)] l4_vis_defeq_conv961)
          (CONJ hpi2_eq (REWRITE_RULE [l4_vhas_type961] hstep3))) in
  (* 4. Wrap outer two lambdas *)
  let ht1 = l4_synth_vhas_type971 l4_q_id_extra_defs976 [] env_tm u1 g1 t1 in
  let hl1 = MP (SPECL [env_tm; u1; g1; t1; lhand (concl hstep3_c);
                       rand (rand (concl ht1)); rand (concl hstep3_c)] l4_vhas_type_lam971)
               (CONJ ht1 hstep3_c) in
  let ht0 = l4_synth_vhas_type971 l4_q_id_extra_defs976 [] env_tm u1 g0 t0 in
  let hl0 = MP (SPECL [env_tm; u1; g0; t0; lhand (concl hl1);
                       rand (rand (concl ht0)); rand (concl hl1)] l4_vhas_type_lam971)
               (CONJ ht0 hl1) in
  let lhs_eq = l4_q_id_eval_conv976 `l4_q_id_ind976` in
  let rhs_eq = l4_q_id_eval_conv976 `l4_vquot_id_tr976 (l4_vc_type961 l4_quot_ind_vconst971)` in
  let th' =
    CONV_RULE
      (LAND_CONV (l4_q_id_eval_conv976 THENC K (SYM lhs_eq)) THENC
       RAND_CONV (l4_q_id_eval_conv976 THENC K (SYM rhs_eq))) hl0 in
  ACCEPT_TAC th');;

(* 5.2 Direct proof that l4_vquot_id_tr976 satisfies l4_quot_vdefeq971 in env at U = 2, G = [] *)
let l4_q_id_quot_defeq976 = prove
 (`!env.
   l4_venv_wf966 env /\ l4_vquot_ready971 env ==>
   l4_vis_defeq961 env 2 []
     (l4_vquot_id_tr976 (l4_vdf_lhs961 l4_quot_vdefeq971))
     (l4_vquot_id_tr976 (l4_vdf_rhs961 l4_quot_vdefeq971))
     (l4_vquot_id_tr976 (l4_vdf_type961 l4_quot_vdefeq971))`,
  GEN_TAC THEN REWRITE_TAC [l4_vquot_ready971] THEN STRIP_TAC THEN
  let env_wf = ASSUME `l4_venv_wf966 env` in
  let lk_eq = ASSUME `l4_venv_lookup_const961 env l4_eq_name971 l4_eq_vconst971` in
  let lks = [lk_eq] in
  let env_tm = `env:l4_venv961` in
  let u2 = `2` in
  let g0 = `[]:l4_vexpr961 list` in
  let t0 = `L4VSort961 (L4VLParam961 0)` in
  let g1 = `[L4VSort961 (L4VLParam961 0)]` in
  let t1 = `l4_rel_vtype971` in
  let g2 = `[l4_rel_vtype971; L4VSort961 (L4VLParam961 0)]` in
  let t2 = `L4VSort961 (L4VLParam961 1)` in
  let g3 = `[L4VSort961 (L4VLParam961 1); l4_rel_vtype971; L4VSort961 (L4VLParam961 0)]` in
  let t3 = `L4VForallE961 (L4VBVar961 2) (L4VBVar961 1)` in
  let g4 = `[L4VForallE961 (L4VBVar961 2) (L4VBVar961 1);
             L4VSort961 (L4VLParam961 1); l4_rel_vtype971; L4VSort961 (L4VLParam961 0)]` in
  let t4 = `l4_quot_sanity_vtype971` in
  let g5 = `[l4_quot_sanity_vtype971; L4VForallE961 (L4VBVar961 2) (L4VBVar961 1);
             L4VSort961 (L4VLParam961 1); l4_rel_vtype971; L4VSort961 (L4VLParam961 0)]` in
  let t5 = `L4VBVar961 4` in
  let g6 = `[L4VBVar961 4; l4_quot_sanity_vtype971; L4VForallE961 (L4VBVar961 2) (L4VBVar961 1);
             L4VSort961 (L4VLParam961 1); l4_rel_vtype971; L4VSort961 (L4VLParam961 0)]` in
  let g6_wf = l4_synth_ctx_wf976 lks env_tm u2 g6 in
  let v5 = l4_synth_vhas_type971 l4_q_id_extra_defs976 lks env_tm u2 g6 `L4VBVar961 5` in
  let v4 = l4_synth_vhas_type971 l4_q_id_extra_defs976 lks env_tm u2 g6 `L4VBVar961 4` in
  let v3 = l4_synth_vhas_type971 l4_q_id_extra_defs976 lks env_tm u2 g6 `L4VBVar961 3` in
  let v2 = l4_synth_vhas_type971 l4_q_id_extra_defs976 lks env_tm u2 g6 `L4VBVar961 2` in
  let v1 = l4_synth_vhas_type971 l4_q_id_extra_defs976 lks env_tm u2 g6 `L4VBVar961 1` in
  let v0 = l4_synth_vhas_type971 l4_q_id_extra_defs976 lks env_tm u2 g6 `L4VBVar961 0` in
  (* Step A: q_id_mk reduces to BVar 0 *)
  let hmk = l4_prove_telescope_beta976 env_wf g6_wf lks u2 g6
              `l4_vinstL961 [L4VLParam961 0] l4_q_id_mk976` [v5; v4; v0] in
  (* Step B: q_id_lift applied to [v5; v4; v3; v2; v1] reduces to Lam (BVar 5) (App (BVar 3) (BVar 0)) *)
  let hlift5 = l4_prove_telescope_beta976 env_wf g6_wf lks u2 g6
                 `l4_vinstL961 [L4VLParam961 0; L4VLParam961 1] l4_q_id_lift976`
                 [v5; v4; v3; v2; v1] in
  (* Step C: apply hlift5 to hmk (congruence) *)
  let happ =
    CONV_RULE (l4_df_ty_conv976 l4_q_id_eval_conv976)
      (MP (SPECL [env_tm; u2; g6;
                  l4_df_e1976 hlift5; l4_df_e2976 hlift5;
                  l4_df_e1976 hmk; l4_df_e2976 hmk;
                  `L4VBVar961 5`; `L4VBVar961 4`] l4_vis_defeq_app961)
          (CONJ hlift5 hmk)) in
  (* Step D: connect happ's RHS (App (Lam (BVar 5) (App (BVar 3) (BVar 0))) (BVar 0)) to App (BVar 2) (BVar 0) *)
  let hbody6_lam = l4_synth_vhas_type971 l4_q_id_extra_defs976 lks env_tm u2
                     `CONS (L4VBVar961 5) [L4VBVar961 4; l4_quot_sanity_vtype971;
                        L4VForallE961 (L4VBVar961 2) (L4VBVar961 1);
                        L4VSort961 (L4VLParam961 1); l4_rel_vtype971; L4VSort961 (L4VLParam961 0)]`
                     `L4VApp961 (L4VBVar961 3) (L4VBVar961 0)` in
  let hbeta6 =
    CONV_RULE (l4_df_ty_conv976 l4_q_id_eval_conv976 THENC l4_df_e2_conv976 l4_q_id_eval_conv976)
      (MP (SPECL [env_tm; u2; g6;
                  `L4VBVar961 5`; `L4VApp961 (L4VBVar961 3) (L4VBVar961 0)`;
                  `L4VBVar961 0`; `L4VBVar961 4`] l4_vis_defeq_beta961)
          (CONJ (REWRITE_RULE [l4_vhas_type961] hbody6_lam) (REWRITE_RULE [l4_vhas_type961] v0))) in
  let hcore =
    MP (SPECL [env_tm; u2; g6;
               l4_df_e1976 happ; l4_df_e2976 happ;
               l4_df_e2976 hbeta6; `L4VBVar961 3`] l4_vis_defeq_trans961)
       (CONJ happ hbeta6) in
  let wrap_df g_tm t_tm df_th =
    let ht = l4_synth_vhas_type971 l4_q_id_extra_defs976 lks env_tm u2 g_tm t_tm in
    MP (SPECL [env_tm; u2; g_tm; t_tm; t_tm;
               l4_df_e1976 df_th; l4_df_e2976 df_th;
               rand (rand (concl ht)); l4_df_ty976 df_th] l4_vis_defeq_lam961)
       (CONJ (REWRITE_RULE [l4_vhas_type961] ht) df_th) in
  let d5 = wrap_df g5 t5 hcore in
  let d4 = wrap_df g4 t4 d5 in
  let d3 = wrap_df g3 t3 d4 in
  let d2 = wrap_df g2 t2 d3 in
  let d1 = wrap_df g1 t1 d2 in
  let d0 = wrap_df g0 t0 d1 in
  let lhs_eq = l4_q_id_eval_conv976 `l4_vquot_id_tr976 (l4_vdf_lhs961 l4_quot_vdefeq971)` in
  let rhs_eq = l4_q_id_eval_conv976 `l4_vquot_id_tr976 (l4_vdf_rhs961 l4_quot_vdefeq971)` in
  let ty_eq = l4_q_id_eval_conv976 `l4_vquot_id_tr976 (l4_vdf_type961 l4_quot_vdefeq971)` in
  let th' =
    CONV_RULE
      (l4_df_e1_conv976 (l4_q_id_eval_conv976 THENC K (SYM lhs_eq)) THENC
       l4_df_e2_conv976 (l4_q_id_eval_conv976 THENC K (SYM rhs_eq)) THENC
       l4_df_ty_conv976 (l4_q_id_eval_conv976 THENC K (SYM ty_eq))) d0 in
  ACCEPT_TAC th');;

(* 5.3 Forward translation: every VIsDefEq in env' translates to env! *)
let l4_vquot_id_tr_forward_ind976 = prove
 (`!env uvars g e1 e2 ty.
   l4_vis_defeq961 env uvars g e1 e2 ty ==>
   (!env0.
      l4_venv_wf966 env0 /\
      l4_vquot_ready971 env0 /\
      l4_venv_add_quot971 env0 = SOME env ==>
      l4_vis_defeq961 env0 uvars (MAP l4_vquot_id_tr976 g)
        (l4_vquot_id_tr976 e1) (l4_vquot_id_tr976 e2) (l4_vquot_id_tr976 ty))`,
  MATCH_MP_TAC l4_vis_defeq_INDUCT961 THEN REPEAT CONJ_TAC THENL
  [(* bvar *)
   REPEAT STRIP_TAC THEN REWRITE_TAC [l4_vquot_id_tr976] THEN
   MATCH_MP_TAC l4_vis_defeq_bvar961 THEN
   MATCH_MP_TAC l4_vlookup_map_f976 THEN ASM_REWRITE_TAC [l4_vquot_id_tr_vlift976];
   (* symm *)
   MESON_TAC [l4_vis_defeq_symm961];
   (* trans *)
   MESON_TAC [l4_vis_defeq_trans961];
   (* sort *)
   REPEAT STRIP_TAC THEN REWRITE_TAC [l4_vquot_id_tr976] THEN
   MATCH_MP_TAC l4_vis_defeq_sort961 THEN ASM_REWRITE_TAC [];
   (* const *)
   REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN STRIP_TAC THEN
   MP_TAC (SPECL [`env0:l4_venv961`;`env:l4_venv961`] l4_aq_nones_cases976) THEN
   ASM_REWRITE_TAC [] THEN STRIP_TAC THEN
   REWRITE_TAC [l4_vquot_id_tr976;l4_vquot_id_tr_vinstL976] THEN
   UNDISCH_TAC `l4_venv_lookup_const961 env c cinfo` THEN ASM_REWRITE_TAC [] THEN
   DISCH_THEN (REPEAT_TCL DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [(* Quot *)
    ASM_REWRITE_TAC [] THEN
    MATCH_MP_TAC l4_vis_defeq_weak0966 THEN ASM_SIMP_TAC [l4_venv_wf_closed966] THEN
    SUBGOAL_THEN `[]:l4_vexpr961 list = MAP (l4_vinstL961 ls1) []` SUBST1_TAC THENL [REWRITE_TAC [MAP]; ALL_TAC] THEN
    MATCH_MP_TAC l4_vis_defeq_instL_r970 THEN EXISTS_TAC `1` THEN
    ASM_REWRITE_TAC [l4_vctx_wf966;GSYM l4_vhas_type961;l4_q_id_quot_typed976];
    (* Quot.mk *)
    ASM_REWRITE_TAC [l4_quot_names_distinct976;GSYM l4_quot_names_distinct976] THEN
    MATCH_MP_TAC l4_vis_defeq_weak0966 THEN ASM_SIMP_TAC [l4_venv_wf_closed966] THEN
    SUBGOAL_THEN `[]:l4_vexpr961 list = MAP (l4_vinstL961 ls1) []` SUBST1_TAC THENL [REWRITE_TAC [MAP]; ALL_TAC] THEN
    MATCH_MP_TAC l4_vis_defeq_instL_r970 THEN EXISTS_TAC `1` THEN
    ASM_SIMP_TAC [l4_vctx_wf966;GSYM l4_vhas_type961;l4_q_id_mk_typed976];
    (* Quot.lift *)
    ASM_REWRITE_TAC [l4_quot_names_distinct976;GSYM l4_quot_names_distinct976] THEN
    MATCH_MP_TAC l4_vis_defeq_weak0966 THEN ASM_SIMP_TAC [l4_venv_wf_closed966] THEN
    SUBGOAL_THEN `[]:l4_vexpr961 list = MAP (l4_vinstL961 ls1) []` SUBST1_TAC THENL [REWRITE_TAC [MAP]; ALL_TAC] THEN
    MATCH_MP_TAC l4_vis_defeq_instL_r970 THEN EXISTS_TAC `2` THEN
    ASM_SIMP_TAC [l4_vctx_wf966;GSYM l4_vhas_type961;l4_q_id_lift_typed976];
    (* Quot.ind *)
    ASM_REWRITE_TAC [l4_quot_names_distinct976;GSYM l4_quot_names_distinct976] THEN
    MATCH_MP_TAC l4_vis_defeq_weak0966 THEN ASM_SIMP_TAC [l4_venv_wf_closed966] THEN
    SUBGOAL_THEN `[]:l4_vexpr961 list = MAP (l4_vinstL961 ls1) []` SUBST1_TAC THENL [REWRITE_TAC [MAP]; ALL_TAC] THEN
    MATCH_MP_TAC l4_vis_defeq_instL_r970 THEN EXISTS_TAC `1` THEN
    ASM_SIMP_TAC [l4_vctx_wf966;GSYM l4_vhas_type961;l4_q_id_ind_typed976];
    (* existing constant *)
    SUBGOAL_THEN `~(c = l4_quot_name971) /\ ~(c = l4_quot_mk_name971) /\
                  ~(c = l4_quot_lift_name971) /\ ~(c = l4_quot_ind_name971)`
      (fun th -> REWRITE_TAC [th]) THENL
    [ASM_MESON_TAC [l4_venv_contains971]; ALL_TAC] THEN
    SUBGOAL_THEN `l4_vquot_id_tr976 (l4_vc_type961 cinfo) = l4_vc_type961 cinfo` SUBST1_TAC THENL
    [MATCH_MP_TAC l4_vquot_id_tr_no_quot976 THEN ASM_MESON_TAC [l4_venv_wf_no_const976];
     MATCH_MP_TAC l4_vis_defeq_const961 THEN ASM_REWRITE_TAC []]];
   (* app *)
   REPEAT STRIP_TAC THEN REWRITE_TAC [l4_vquot_id_tr976;GSYM l4_vquot_id_tr_vinst0976] THEN
   MATCH_MP_TAC l4_vis_defeq_app961 THEN EXISTS_TAC `l4_vquot_id_tr976 dom` THEN
   RULE_ASSUM_TAC (REWRITE_RULE [l4_vquot_id_tr976]) THEN ASM_MESON_TAC [];
   (* lam *)
   REPEAT STRIP_TAC THEN REWRITE_TAC [l4_vquot_id_tr976] THEN
   MATCH_MP_TAC l4_vis_defeq_lam961 THEN EXISTS_TAC `u:l4_vlevel961` THEN
   RULE_ASSUM_TAC (REWRITE_RULE [l4_vquot_id_tr976;MAP]) THEN ASM_MESON_TAC [];
   (* forall *)
   REPEAT STRIP_TAC THEN REWRITE_TAC [l4_vquot_id_tr976] THEN
   MATCH_MP_TAC l4_vis_defeq_forall961 THEN
   RULE_ASSUM_TAC (REWRITE_RULE [l4_vquot_id_tr976;MAP]) THEN ASM_MESON_TAC [];
   (* conv *)
   REWRITE_TAC [l4_vquot_id_tr976] THEN MESON_TAC [l4_vis_defeq_conv961];
   (* beta *)
   REPEAT STRIP_TAC THEN REWRITE_TAC [l4_vquot_id_tr976;GSYM l4_vquot_id_tr_vinst0976] THEN
   MATCH_MP_TAC l4_vis_defeq_beta961 THEN
   RULE_ASSUM_TAC (REWRITE_RULE [l4_vquot_id_tr976;MAP]) THEN ASM_MESON_TAC [];
   (* eta *)
   REPEAT STRIP_TAC THEN REWRITE_TAC [l4_vquot_id_tr976;GSYM l4_vquot_id_tr_vlift976] THEN
   MATCH_MP_TAC l4_vis_defeq_eta961 THEN
   RULE_ASSUM_TAC (REWRITE_RULE [l4_vquot_id_tr976]) THEN ASM_MESON_TAC [];
   (* proofIrrel *)
   REWRITE_TAC [l4_vquot_id_tr976] THEN MESON_TAC [l4_vis_defeq_proof_irrel961];
   (* extra *)
   REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN STRIP_TAC THEN
   MP_TAC (SPECL [`env0:l4_venv961`;`env:l4_venv961`] l4_aq_nones_cases976) THEN
   ASM_REWRITE_TAC [] THEN STRIP_TAC THEN
   REWRITE_TAC [l4_vquot_id_tr_vinstL976] THEN
   UNDISCH_TAC `l4_venv_has_defeq961 env df` THEN ASM_REWRITE_TAC [] THEN
   DISCH_THEN (DISJ_CASES_THEN ASSUME_TAC) THENL
   [ASM_REWRITE_TAC [] THEN
    MATCH_MP_TAC l4_vis_defeq_weak0966 THEN ASM_SIMP_TAC [l4_venv_wf_closed966] THEN
    SUBGOAL_THEN `[]:l4_vexpr961 list = MAP (l4_vinstL961 ls) []` SUBST1_TAC THENL [REWRITE_TAC [MAP]; ALL_TAC] THEN
    MATCH_MP_TAC l4_vis_defeq_instL966 THEN EXISTS_TAC `2` THEN
    ASM_SIMP_TAC [l4_q_id_quot_defeq976;l4_vdf_uvars961;l4_quot_vdefeq971];
    SUBGOAL_THEN
      `l4_vquot_id_tr976 (l4_vdf_lhs961 df) = l4_vdf_lhs961 df /\
       l4_vquot_id_tr976 (l4_vdf_rhs961 df) = l4_vdf_rhs961 df /\
       l4_vquot_id_tr976 (l4_vdf_type961 df) = l4_vdf_type961 df`
      (fun th -> REWRITE_TAC [th]) THENL
    [REPEAT CONJ_TAC THEN MATCH_MP_TAC l4_vquot_id_tr_no_quot976 THEN
     ASM_MESON_TAC [l4_venv_wf_no_const976];
     MATCH_MP_TAC l4_vis_defeq_extra961 THEN ASM_REWRITE_TAC []]]]);;

let l4_vquot_id_tr_forward976 = prove
 (`!env env' uvars g e1 e2 ty.
   l4_venv_wf966 env /\
   l4_vquot_ready971 env /\
   l4_venv_add_quot971 env = SOME env' /\
   l4_vis_defeq961 env' uvars g e1 e2 ty ==>
   l4_vis_defeq961 env uvars (MAP l4_vquot_id_tr976 g)
     (l4_vquot_id_tr976 e1) (l4_vquot_id_tr976 e2) (l4_vquot_id_tr976 ty)`,
  MESON_TAC [l4_vquot_id_tr_forward_ind976]);;

let l4_vquot_id_tr_ctx_wf976 = prove
 (`!g env env' uvars.
   l4_venv_wf966 env /\
   l4_vquot_ready971 env /\
   l4_venv_add_quot971 env = SOME env' /\
   l4_vctx_wf966 env' uvars g ==>
   l4_vctx_wf966 env uvars (MAP l4_vquot_id_tr976 g)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC [MAP;l4_vctx_wf966;l4_vis_type961;l4_vhas_type961] THEN STRIP_TAC THEN CONJ_TAC THENL
  [ASM_MESON_TAC [];
   EXISTS_TAC `u:l4_vlevel961` THEN
   MP_TAC (SPECL [`env:l4_venv961`;`env':l4_venv961`;`uvars:num`;`t:l4_vexpr961 list`;
                  `h:l4_vexpr961`;`h:l4_vexpr961`;`L4VSort961 u`] l4_vquot_id_tr_forward976) THEN
   ASM_REWRITE_TAC [l4_vquot_id_tr976]]);;

let l4_defeq_injectivity_add_quot_sort_inv976 = prove
 (`!env env' uvars g u1 u2.
   l4_venv_wf966 env /\
   l4_vquot_ready971 env /\
   l4_venv_add_quot971 env = SOME env' /\
   l4_defeq_injectivity972 env /\
   l4_vctx_wf966 env' uvars g /\
   l4_vis_defeq_u961 env' uvars g (L4VSort961 u1) (L4VSort961 u2) ==>
   l4_vlevel_equiv961 u1 u2`,
  REPEAT GEN_TAC THEN REWRITE_TAC [l4_vis_defeq_u961] THEN STRIP_TAC THEN
  MATCH_MP_TAC l4_vis_defeq_u_sort_inv972 THEN
  MAP_EVERY EXISTS_TAC [`env:l4_venv961`;`uvars:num`;`MAP l4_vquot_id_tr976 g`] THEN
  ASM_REWRITE_TAC [l4_vis_defeq_u961] THEN CONJ_TAC THENL
  [MATCH_MP_TAC l4_vquot_id_tr_ctx_wf976 THEN EXISTS_TAC `env':l4_venv961` THEN ASM_REWRITE_TAC [];
   EXISTS_TAC `l4_vquot_id_tr976 ty` THEN
   MP_TAC (SPECL [`env:l4_venv961`;`env':l4_venv961`;`uvars:num`;`g:l4_vexpr961 list`;
                  `L4VSort961 u1`;`L4VSort961 u2`;`ty:l4_vexpr961`] l4_vquot_id_tr_forward976) THEN
   ASM_REWRITE_TAC [l4_vquot_id_tr976]]);;

let l4_defeq_injectivity_add_quot_sort_forallE_inv976 = prove
 (`!env env' uvars g u dom cod.
   l4_venv_wf966 env /\
   l4_vquot_ready971 env /\
   l4_venv_add_quot971 env = SOME env' /\
   l4_defeq_injectivity972 env /\
   l4_vctx_wf966 env' uvars g ==>
   ~l4_vis_defeq_u961 env' uvars g (L4VSort961 u) (L4VForallE961 dom cod)`,
  REPEAT GEN_TAC THEN REWRITE_TAC [l4_vis_defeq_u961] THEN STRIP_TAC THEN
  DISCH_THEN (X_CHOOSE_TAC `ty:l4_vexpr961`) THEN
  MP_TAC (SPECL [`env:l4_venv961`;`uvars:num`;`MAP l4_vquot_id_tr976 g`;
                 `u:l4_vlevel961`;`l4_vquot_id_tr976 dom`;`l4_vquot_id_tr976 cod`]
    l4_vis_defeq_u_sort_forallE_inv972) THEN
  ANTS_TAC THENL
  [ASM_REWRITE_TAC [] THEN MATCH_MP_TAC l4_vquot_id_tr_ctx_wf976 THEN
   EXISTS_TAC `env':l4_venv961` THEN ASM_REWRITE_TAC [];
   REWRITE_TAC [l4_vis_defeq_u961] THEN
   EXISTS_TAC `l4_vquot_id_tr976 ty` THEN
   MP_TAC (SPECL [`env:l4_venv961`;`env':l4_venv961`;`uvars:num`;`g:l4_vexpr961 list`;
                  `L4VSort961 u`;`L4VForallE961 dom cod`;`ty:l4_vexpr961`]
     l4_vquot_id_tr_forward976) THEN
   ASM_REWRITE_TAC [l4_vquot_id_tr976]]);;

(* ========================================================================= *)
(* 6. Inductive Pure Environment Reachability -> l4_defeq_injectivity972     *)
(* ========================================================================= *)

let l4_venv_pure_wf_RULES976,l4_venv_pure_wf_INDUCT976,l4_venv_pure_wf_CASES976 =
  new_inductive_definition
 `(l4_venv_pure_wf976 l4_venv_empty961) /\
  (!env c ci env'.
     l4_venv_pure_wf976 env /\
     l4_vconstant_wf966 env ci /\
     l4_venv_add_const971 env c ci = SOME env' ==>
     l4_venv_pure_wf976 env') /\
  (!env dv env1.
     l4_venv_pure_wf976 env /\
     l4_vdef_val_wf971 env dv /\
     l4_venv_add_const971 env (l4_vdv_name971 dv) (l4_vdv_const971 dv) = SOME env1 ==>
     l4_venv_pure_wf976 (l4_venv_add_defeq971 env1 (l4_vdv_to_defeq971 dv)))`;;

let l4_venv_pure_wf_empty976,
    l4_venv_pure_wf_add_const976,
    l4_venv_pure_wf_add_def976 =
  match CONJUNCTS l4_venv_pure_wf_RULES976 with
  | [c1;c2;c3] -> (c1,c2,c3)
  | _ -> failwith "l4_venv_pure_wf_RULES976: unexpected arity";;

let l4_venv_pure_wf_wf976 = prove
 (`!env. l4_venv_pure_wf976 env ==> l4_venv_wf966 env`,
  MATCH_MP_TAC l4_venv_pure_wf_INDUCT976 THEN REPEAT CONJ_TAC THENL
  [REWRITE_TAC [l4_venv_empty_wf966];
   ASM_MESON_TAC [l4_venv_add_const_wf971];
   ASM_MESON_TAC [l4_ad_env2_wf976]]);;

let l4_venv_pure_wf_defeq_injectivity976 = prove
 (`!env.
   l4_venv_pure_wf976 env ==>
   l4_defeq_injectivity972 l4_venv_empty961 ==>
   l4_defeq_injectivity972 env`,
  SUBGOAL_THEN
    `!env. l4_venv_pure_wf976 env ==>
           l4_venv_wf966 env /\
           (l4_defeq_injectivity972 l4_venv_empty961 ==> l4_defeq_injectivity972 env)`
    (fun th -> MESON_TAC [th]) THEN
  MATCH_MP_TAC l4_venv_pure_wf_INDUCT976 THEN CONJ_TAC THENL
  [SIMP_TAC [l4_venv_empty_wf966];
   CONJ_TAC THENL
   [REPEAT STRIP_TAC THENL
    [MP_TAC (SPECL [`env:l4_venv961`;`c:l4_name`;`ci:l4_vconstant961`;`env':l4_venv961`]
       l4_venv_add_const_wf971) THEN ASM_SIMP_TAC [];
     MATCH_MP_TAC l4_defeq_injectivity_add_const976 THEN
     MAP_EVERY EXISTS_TAC [`env:l4_venv961`;`c:l4_name`;`ci:l4_vconstant961`] THEN
     ASM_SIMP_TAC []];
    REPEAT STRIP_TAC THENL
    [MP_TAC (SPECL [`env:l4_venv961`;`dv:l4_vdef_val971`;`env1:l4_venv961`]
       l4_ad_env2_wf976) THEN ASM_SIMP_TAC [];
     MATCH_MP_TAC l4_defeq_injectivity_add_def976 THEN
     EXISTS_TAC `env:l4_venv961` THEN ASM_SIMP_TAC []]]]);;
