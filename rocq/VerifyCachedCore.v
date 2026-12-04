(* SPDX-License-Identifier: Apache-2.0
   Copyright 2026 Fawad Haider.

   Whole-checker formal soundness of the finalized pure-Gallina runtime engine
   (`CachedChecker.v` / `ArenaExtract.v` / `build/rocq-check`) against the
   declarative typing judgment `VIsDefEq` (`DeclarativeTyping.v`) and
   environment soundness invariant `VEnvSound` (`VerifyExpr.v`).

   Proves:
   1. Metadata (`cm_lbr`, `cm_hfv`, `cm_hlp`) and alpha-equivalence DAG
      identity invariants (`c_wf`, `hc_wf`) across `hc_intern`, `hc_of_expr`,
      `c_arena_build_hc`, `cm_lift_id`, `cm_subst_id`, `cm_subst_many_id`,
      `cm_subst_levels_id`, `cm_apps_id`, `cm_beta_id`, `c_alpha`, `c_expr_eqb`,
      and `c_is_prop_level`.
   2. Soundness of `checker_state` caches (`cs_whnf_cache`, `cs_infer_chk_cache`,
      `cs_infer_nochk_cache`, `cs_defeq_cache`, `cs_equiv` with union-by-rank
      and path compression, `cs_decl_cache`, `cs_val_cache`, `cs_lsubst_cache`,
      `cs_ctx_trie`), including `cid = 1%positive` closed-subterm caching via
      `PatternConfluence.VIsDefEqU_weakN_iff` and `VHasType_weakN_iff`.
   3. Master mutual fuel induction `c_checker_mode_sound` for all 6 stateful
      methods of `c_checker_mode`, plus `c_dag_infer_sound`,
      `c_admit_dag_delta_sound`, `admit_batch_cached_sound`,
      `cached_transaction_sound`, and end-to-end stream soundness
      `cached_stream_unified_from_initial_sound` requiring ONLY
      `DefEqInjectivity venv_empty`.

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
  CheckerSoundness InferSoundness VerifyExpr VerifyTypeChecker VerifyEnvironment.
Import ListNotations.
Open Scope nat_scope.
Open Scope list_scope.

Set Implicit Arguments.
Unset Strict Implicit.

(* ========================================================================= *)
(* 1. Alpha-Equivalence (`expr_eqb`) & Exact Metadata Predicates             *)
(* ========================================================================= *)

Lemma literal_eqb_eq a b : literal_eqb a b = true -> a = b.
Proof.
  destruct a, b; simpl; intro H; try discriminate.
  - apply N.eqb_eq in H. now subst.
  - apply String.eqb_eq in H. now subst.
Qed.

Lemma literal_eqb_refl a : literal_eqb a a = true.
Proof. destruct a; simpl; [apply N.eqb_refl | apply String.eqb_refl]. Qed.

Lemma level_eqb_eq u v : level_eqb u v = true -> u = v.
Proof.
  revert v. induction u; destruct v; simpl; intro H; try discriminate; auto.
  - f_equal. auto.
  - apply andb_true_iff in H as [H1 H2]. f_equal; auto.
  - apply andb_true_iff in H as [H1 H2]. f_equal; auto.
  - apply name_eqb_eq in H. now subst.
  - apply name_eqb_eq in H. now subst.
Qed.

Lemma list_level_eqb_eq us vs : list_eqb level_eqb us vs = true -> us = vs.
Proof.
  revert vs. induction us as [|u us IH]; destruct vs as [|v vs]; simpl; intro H;
    try discriminate; [reflexivity |].
  apply andb_true_iff in H as [H1 H2]. f_equal; [apply level_eqb_eq; exact H1 | apply IH; exact H2].
Qed.

Lemma list_level_eqb_refl us : list_eqb level_eqb us us = true.
Proof.
  induction us as [|u us IH]; simpl; [reflexivity |].
  rewrite level_eqb_refl_local, IH. reflexivity.
Qed.

Lemma expr_eqb_refl e : expr_eqb e e = true.
Proof. apply expr_eqb_refl_local. Qed.

Lemma expr_eqb_sym a : forall b, expr_eqb a b = true -> expr_eqb b a = true.
Proof.
  induction a; intros eb; destruct eb; simpl; intro H; try discriminate;
    repeat match goal with
    | H : (_ && _)%bool = true |- _ => apply andb_true_iff in H; destruct H
    end;
    repeat rewrite andb_true_iff;
    repeat match goal with
    | H : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H; subst
    | H : name_eqb _ _ = true |- _ => apply name_eqb_eq in H; subst
    | H : level_eqb _ _ = true |- _ => apply level_eqb_eq in H; subst
    | H : list_eqb level_eqb _ _ = true |- _ => apply list_level_eqb_eq in H; subst
    | H : literal_eqb _ _ = true |- _ => apply literal_eqb_eq in H; subst
    end;
    repeat split;
    try apply Nat.eqb_refl;
    try apply name_eqb_refl;
    try apply level_eqb_refl_local;
    try apply list_level_eqb_refl;
    try apply literal_eqb_refl;
    auto.
Qed.

Lemma expr_eqb_trans a : forall b c,
  expr_eqb a b = true -> expr_eqb b c = true -> expr_eqb a c = true.
Proof.
  induction a; intros eb ec; destruct eb, ec; simpl; intros H1 H2; try discriminate;
    repeat match goal with
    | H : (_ && _)%bool = true |- _ => apply andb_true_iff in H; destruct H
    end;
    repeat rewrite andb_true_iff;
    repeat match goal with
    | H : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H; subst
    | H : name_eqb _ _ = true |- _ => apply name_eqb_eq in H; subst
    | H : level_eqb _ _ = true |- _ => apply level_eqb_eq in H; subst
    | H : list_eqb level_eqb _ _ = true |- _ => apply list_level_eqb_eq in H; subst
    | H : literal_eqb _ _ = true |- _ => apply literal_eqb_eq in H; subst
    end;
    repeat split;
    try apply Nat.eqb_refl;
    try apply name_eqb_refl;
    try apply level_eqb_refl_local;
    try apply list_level_eqb_refl;
    try apply literal_eqb_refl;
    eauto.
Qed.

Lemma expr_eqb_required_depth a : forall b,
  expr_eqb a b = true -> required_depth a = required_depth b.
Proof.
  induction a; intros eb; destruct eb; simpl; intro H; try discriminate;
    repeat match goal with
    | H : (_ && _)%bool = true |- _ => apply andb_true_iff in H; destruct H
    end;
    try reflexivity;
    try (apply Nat.eqb_eq in H; now subst);
    try (erewrite IHa; eauto);
    try (erewrite IHa1 by eauto; erewrite IHa2 by eauto; try erewrite IHa3 by eauto; reflexivity).
Qed.

Fixpoint expr_has_fvar (e : expr) : bool :=
  match e with
  | EFVar _ => true
  | EApp f a | ELam _ _ f a | EPi _ _ f a => expr_has_fvar f || expr_has_fvar a
  | ELet _ t v b _ => expr_has_fvar t || expr_has_fvar v || expr_has_fvar b
  | EProj _ _ a | EMData a => expr_has_fvar a
  | _ => false
  end.

Fixpoint expr_has_lparam (e : expr) : bool :=
  match e with
  | ESort u => c_level_has_param u
  | EConst _ ls => c_levels_have_param ls
  | EApp f a | ELam _ _ f a | EPi _ _ f a => expr_has_lparam f || expr_has_lparam a
  | ELet _ t v b _ => expr_has_lparam t || expr_has_lparam v || expr_has_lparam b
  | EProj _ _ a | EMData a => expr_has_lparam a
  | _ => false
  end.

Lemma expr_eqb_has_fvar a : forall b,
  expr_eqb a b = true -> expr_has_fvar a = expr_has_fvar b.
Proof.
  induction a; intros eb; destruct eb; simpl; intro H; try discriminate;
    repeat match goal with
    | H : (_ && _)%bool = true |- _ => apply andb_true_iff in H; destruct H
    end;
    try reflexivity;
    try (erewrite IHa; eauto);
    try (erewrite IHa1 by eauto; erewrite IHa2 by eauto; try erewrite IHa3 by eauto; reflexivity).
Qed.

Lemma expr_eqb_has_lparam a : forall b,
  expr_eqb a b = true -> expr_has_lparam a = expr_has_lparam b.
Proof.
  induction a; intros eb; destruct eb; simpl; intro H; try discriminate;
    repeat match goal with
    | H : (_ && _)%bool = true |- _ => apply andb_true_iff in H; destruct H
    end;
    try reflexivity;
    try (apply level_eqb_eq in H; now subst);
    try (apply list_level_eqb_eq in H0; now subst);
    try (erewrite IHa; eauto);
    try (erewrite IHa1 by eauto; erewrite IHa2 by eauto; try erewrite IHa3 by eauto; reflexivity).
Qed.

Lemma expr_eqb_lift amount a : forall cutoff b,
  expr_eqb a b = true ->
  expr_eqb (lift amount cutoff a) (lift amount cutoff b) = true.
Proof.
  induction a; intros cutoff eb; destruct eb; intros H; simpl in *; try discriminate;
    repeat match goal with
    | H : (_ && _)%bool = true |- _ => apply andb_true_iff in H; destruct H
    end;
    repeat rewrite andb_true_iff;
    try (apply Nat.eqb_eq in H; subst; apply Nat.eqb_refl);
    try (repeat split; auto).
Qed.

Lemma expr_eqb_subst v1 v2 a : forall idx b,
  expr_eqb v1 v2 = true ->
  expr_eqb a b = true ->
  expr_eqb (subst idx v1 a) (subst idx v2 b) = true.
Proof.
  induction a; intros idx eb; destruct eb; intros Hv H; simpl in *; try discriminate;
    repeat match goal with
    | H : (_ && _)%bool = true |- _ => apply andb_true_iff in H; destruct H
    end;
    repeat rewrite andb_true_iff;
    try (repeat split; auto).
  apply Nat.eqb_eq in H; subst.
  destruct (Nat.eqb n0 idx).
  - destruct idx; [exact Hv | apply expr_eqb_lift; exact Hv].
  - simpl. apply Nat.eqb_refl.
Qed.

Lemma expr_eqb_subst_many vs1 vs2 a : forall idx b,
  Forall2 (fun x y => expr_eqb x y = true) vs1 vs2 ->
  expr_eqb a b = true ->
  expr_eqb (subst_many idx vs1 a) (subst_many idx vs2 b) = true.
Proof.
  induction a; intros idx eb; destruct eb; intros Hvs H; simpl in *; try discriminate;
    repeat match goal with
    | H : (_ && _)%bool = true |- _ => apply andb_true_iff in H; destruct H
    end;
    repeat rewrite andb_true_iff;
    try (repeat split; auto).
  apply Nat.eqb_eq in H; subst.
  destruct (n0 <? idx); [simpl; apply Nat.eqb_refl |].
  assert (Hlen : List.length vs1 = List.length vs2)
    by (clear -Hvs; induction Hvs; simpl; auto).
  rewrite Hlen.
  assert (Hnth : forall k,
    match nth_error vs1 k, nth_error vs2 k with
    | Some x, Some y => expr_eqb x y = true
    | None, None => True
    | _, _ => False
    end).
  { clear -Hvs. induction Hvs as [|x y xs ys Hxy Hrest IH]; intros [|k]; simpl; try exact I; try exact Hxy; try apply IH; auto. }
  specialize (Hnth (n0 - idx)).
  destruct (nth_error vs1 (n0 - idx)) as [x|], (nth_error vs2 (n0 - idx)) as [y|];
    try contradiction.
  - destruct idx; [exact Hnth | apply expr_eqb_lift; exact Hnth].
  - simpl. apply Nat.eqb_refl.
Qed.

Lemma expr_eqb_subst_levels ps us a : forall b,
  expr_eqb a b = true ->
  expr_eqb (subst_levels ps us a) (subst_levels ps us b) = true.
Proof.
  induction a; intros eb; destruct eb; intros H; simpl in *; try discriminate;
    repeat match goal with
    | H : (_ && _)%bool = true |- _ => apply andb_true_iff in H; destruct H
    end;
    repeat rewrite andb_true_iff;
    try (apply level_eqb_eq in H; subst; apply level_eqb_refl_local);
    try (apply name_eqb_eq in H; apply list_level_eqb_eq in H0; subst;
         split; [apply name_eqb_refl | apply list_level_eqb_refl]);
    try (repeat split; auto).
Qed.

Lemma subst_level_noop_no_param ps us u :
  c_level_has_param u = false -> subst_level ps us u = u.
Proof.
  induction u; simpl; intro H; try reflexivity; try discriminate.
  - f_equal. auto.
  - apply orb_false_iff in H as [H1 H2]. f_equal; auto.
  - apply orb_false_iff in H as [H1 H2]. f_equal; auto.
Qed.

Lemma map_subst_level_noop_no_param ps us ls :
  c_levels_have_param ls = false -> map (subst_level ps us) ls = ls.
Proof.
  induction ls as [|u ls IH]; simpl; intro H; [reflexivity |].
  apply orb_false_iff in H as [H1 H2].
  rewrite subst_level_noop_no_param, IH; auto.
Qed.

Lemma subst_levels_noop_no_param ps us e :
  expr_has_lparam e = false -> subst_levels ps us e = e.
Proof.
  induction e; simpl; intro H; try reflexivity;
    repeat match goal with
    | H : (_ || _)%bool = false |- _ => apply orb_false_iff in H; destruct H
    end;
    try (f_equal; apply subst_level_noop_no_param; exact H);
    try (f_equal; apply map_subst_level_noop_no_param; exact H);
    try (f_equal; auto).
Qed.

Lemma lookup_level_params ps us n :
  c_levels_are_params ps us = true ->
  lookup_level ps us n = LParam n.
Proof.
  revert us. induction ps as [|p ps IH]; destruct us as [|u us]; simpl; intro H;
    try reflexivity; try discriminate.
  destruct u; try discriminate.
  apply andb_true_iff in H as [Hpq Hrest].
  destruct (name_eqb p n) eqn:Epn.
  - apply name_eqb_eq in Hpq. apply name_eqb_eq in Epn. subst. reflexivity.
  - apply IH. exact Hrest.
Qed.

Lemma subst_level_params ps us u :
  c_levels_are_params ps us = true ->
  subst_level ps us u = u.
Proof.
  intro Hp. induction u; simpl; try reflexivity;
    try (f_equal; auto).
  apply lookup_level_params; exact Hp.
Qed.

Lemma subst_levels_params ps us e :
  c_levels_are_params ps us = true ->
  subst_levels ps us e = e.
Proof.
  intro Hp. induction e; simpl; try reflexivity;
    try (f_equal; apply subst_level_params; exact Hp);
    try (f_equal; auto).
  f_equal. induction l as [|u ls IH]; simpl; [reflexivity |].
  rewrite subst_level_params, IH; auto.
Qed.

(* ========================================================================= *)
(* 2. Full `cexpr` Well-Formedness & `hc_store` Soundness                    *)
(* ========================================================================= *)

Fixpoint c_hfv_wf (e : cexpr) : Prop :=
  ce_hfv e = expr_has_fvar (c_erase e) /\
  match e with
  | CApp _ f a | CLam _ _ _ f a | CPi _ _ _ f a => c_hfv_wf f /\ c_hfv_wf a
  | CLet _ _ t v b _ => c_hfv_wf t /\ c_hfv_wf v /\ c_hfv_wf b
  | CProj _ _ _ a | CMData _ a => c_hfv_wf a
  | _ => True
  end.

Fixpoint c_hlp_wf (e : cexpr) : Prop :=
  ce_hlp e = expr_has_lparam (c_erase e) /\
  match e with
  | CApp _ f a | CLam _ _ _ f a | CPi _ _ _ f a => c_hlp_wf f /\ c_hlp_wf a
  | CLet _ _ t v b _ => c_hlp_wf t /\ c_hlp_wf v /\ c_hlp_wf b
  | CProj _ _ _ a | CMData _ a => c_hlp_wf a
  | _ => True
  end.

(* Alpha-equivalence DAG invariant: every DAG tag id maps in amap to an
   alpha-equivalent expression (`expr_eqb (c_erase e) e0 = true`). *)
Fixpoint c_dag_alpha_wf (amap : positive -> option expr) (e : cexpr) : Prop :=
  (forall id, ce_dag e = Some id -> exists e0, amap id = Some e0 /\ expr_eqb (c_erase e) e0 = true) /\
  match e with
  | CApp _ f a | CLam _ _ _ f a | CPi _ _ _ f a =>
      c_dag_alpha_wf amap f /\ c_dag_alpha_wf amap a
  | CLet _ _ t v b _ =>
      c_dag_alpha_wf amap t /\ c_dag_alpha_wf amap v /\ c_dag_alpha_wf amap b
  | CProj _ _ _ a | CMData _ a => c_dag_alpha_wf amap a
  | _ => True
  end.

Definition c_wf (amap : positive -> option expr) (e : cexpr) : Prop :=
  c_lbr_wf e /\ c_hfv_wf e /\ c_hlp_wf e /\ c_dag_alpha_wf amap e.

Definition amap_extends (a1 a2 : positive -> option expr) : Prop :=
  forall id e, a1 id = Some e -> a2 id = Some e.

Lemma amap_extends_refl a : amap_extends a a.
Proof. intros id e H; exact H. Qed.

Lemma amap_extends_trans a1 a2 a3 :
  amap_extends a1 a2 -> amap_extends a2 a3 -> amap_extends a1 a3.
Proof. intros H1 H2 id e H; apply H2, H1, H. Qed.

Lemma c_dag_alpha_wf_mono a1 a2 e :
  amap_extends a1 a2 -> c_dag_alpha_wf a1 e -> c_dag_alpha_wf a2 e.
Proof.
  intros Hext. induction e; simpl; intros [Hd Hs]; split;
    try (intros id Hid; destruct (Hd id Hid) as [e0 [Ha Heq]]; exists e0; split; [apply Hext; exact Ha | exact Heq]);
    try exact I;
    try (destruct Hs as [H1 [H2 H3]]; repeat split; auto);
    try (destruct Hs as [H1 H2]; split; auto);
    auto.
Qed.

Lemma c_wf_mono a1 a2 e :
  amap_extends a1 a2 -> c_wf a1 e -> c_wf a2 e.
Proof.
  intros Hext [Hl [Hf [Hp Hd]]].
  repeat split; try assumption. eapply c_dag_alpha_wf_mono; eassumption.
Qed.

Lemma c_erase_tag_dag id e : c_erase (c_tag_dag id e) = c_erase e.
Proof. destruct e; reflexivity. Qed.

Lemma ce_lbr_tag_dag id e : ce_lbr (c_tag_dag id e) = ce_lbr e.
Proof. destruct e; reflexivity. Qed.

Lemma ce_hfv_tag_dag id e : ce_hfv (c_tag_dag id e) = ce_hfv e.
Proof. destruct e; reflexivity. Qed.

Lemma ce_hlp_tag_dag id e : ce_hlp (c_tag_dag id e) = ce_hlp e.
Proof. destruct e; reflexivity. Qed.

Lemma ce_dag_tag_dag id e : ce_dag (c_tag_dag id e) = Some id.
Proof. destruct e; reflexivity. Qed.

Lemma c_lbr_wf_tag_dag id e : c_lbr_wf e -> c_lbr_wf (c_tag_dag id e).
Proof. destruct e; simpl; intros [H1 H2]; split; assumption. Qed.

Lemma c_hfv_wf_tag_dag id e : c_hfv_wf e -> c_hfv_wf (c_tag_dag id e).
Proof. destruct e; simpl; intros [H1 H2]; split; assumption. Qed.

Lemma c_hlp_wf_tag_dag id e : c_hlp_wf e -> c_hlp_wf (c_tag_dag id e).
Proof. destruct e; simpl; intros [H1 H2]; split; assumption. Qed.

Lemma c_dag_alpha_wf_tag_dag amap id e e0 :
  c_dag_alpha_wf amap e ->
  amap id = Some e0 ->
  expr_eqb (c_erase e) e0 = true ->
  c_dag_alpha_wf amap (c_tag_dag id e).
Proof.
  destruct e; simpl; intros [_ Hs] Ha Heq;
    split; try exact Hs; intros id0 Hid0; inversion Hid0; subst; exists e0; split; assumption.
Qed.

Lemma c_wf_tag_dag amap id e e0 :
  c_wf amap e ->
  amap id = Some e0 ->
  expr_eqb (c_erase e) e0 = true ->
  c_wf amap (c_tag_dag id e).
Proof.
  intros [Hl [Hf [Hp Hd]]] Ha Heq.
  repeat split.
  - apply c_lbr_wf_tag_dag; exact Hl.
  - apply c_hfv_wf_tag_dag; exact Hf.
  - apply c_hlp_wf_tag_dag; exact Hp.
  - eapply c_dag_alpha_wf_tag_dag; eassumption.
Qed.

Lemma c_wf_mk_cbvar amap i : c_wf amap (mk_cbvar i).
Proof. repeat split; try reflexivity; try (intros id H; discriminate); exact I. Qed.

Lemma c_wf_mk_cfvar amap n : c_wf amap (mk_cfvar n).
Proof. repeat split; try reflexivity; try (intros id H; discriminate); exact I. Qed.

Lemma c_wf_mk_cmvar amap n : c_wf amap (mk_cmvar n).
Proof. repeat split; try reflexivity; try (intros id H; discriminate); exact I. Qed.

Lemma c_wf_mk_csort amap u : c_wf amap (mk_csort u).
Proof. repeat split; try reflexivity; try (intros id H; discriminate); exact I. Qed.

Lemma c_wf_mk_cconst amap n us : c_wf amap (mk_cconst n us).
Proof. repeat split; try reflexivity; try (intros id H; discriminate); exact I. Qed.

Lemma c_wf_mk_clit amap nr sr l : c_wf amap (mk_clit nr sr l).
Proof. repeat split; try reflexivity; try (intros id H; discriminate); exact I. Qed.

Lemma c_wf_mk_cnat amap n : c_wf amap (mk_cnat n).
Proof. repeat split; try reflexivity; try (intros id H; discriminate); exact I. Qed.

Lemma c_hfv_wf_eq {e} : c_hfv_wf e -> cm_hfv (c_meta e) = expr_has_fvar (c_erase e).
Proof. destruct e; simpl; intros [H _]; exact H. Qed.

Lemma c_hlp_wf_eq {e} : c_hlp_wf e -> cm_hlp (c_meta e) = expr_has_lparam (c_erase e).
Proof. destruct e; simpl; intros [H _]; exact H. Qed.

Lemma c_wf_mk_capp amap f a : c_wf amap f -> c_wf amap a -> c_wf amap (mk_capp f a).
Proof.
  intros [Hl1 [Hf1 [Hp1 Hd1]]] [Hl2 [Hf2 [Hp2 Hd2]]].
  repeat split; try assumption.
  - unfold ce_lbr; simpl. rewrite (c_lbr_wf_eq Hl1), (c_lbr_wf_eq Hl2); reflexivity.
  - unfold ce_hfv; simpl. rewrite (c_hfv_wf_eq Hf1), (c_hfv_wf_eq Hf2); reflexivity.
  - unfold ce_hlp; simpl. rewrite (c_hlp_wf_eq Hp1), (c_hlp_wf_eq Hp2); reflexivity.
  - intros id H; discriminate.
Qed.

Lemma c_wf_mk_clam amap n bi d b : c_wf amap d -> c_wf amap b -> c_wf amap (mk_clam n bi d b).
Proof.
  intros [Hl1 [Hf1 [Hp1 Hd1]]] [Hl2 [Hf2 [Hp2 Hd2]]].
  repeat split; try assumption.
  - unfold ce_lbr; simpl. rewrite (c_lbr_wf_eq Hl1), (c_lbr_wf_eq Hl2); reflexivity.
  - unfold ce_hfv; simpl. rewrite (c_hfv_wf_eq Hf1), (c_hfv_wf_eq Hf2); reflexivity.
  - unfold ce_hlp; simpl. rewrite (c_hlp_wf_eq Hp1), (c_hlp_wf_eq Hp2); reflexivity.
  - intros id H; discriminate.
Qed.

Lemma c_wf_mk_cpi amap n bi d b : c_wf amap d -> c_wf amap b -> c_wf amap (mk_cpi n bi d b).
Proof.
  intros [Hl1 [Hf1 [Hp1 Hd1]]] [Hl2 [Hf2 [Hp2 Hd2]]].
  repeat split; try assumption.
  - unfold ce_lbr; simpl. rewrite (c_lbr_wf_eq Hl1), (c_lbr_wf_eq Hl2); reflexivity.
  - unfold ce_hfv; simpl. rewrite (c_hfv_wf_eq Hf1), (c_hfv_wf_eq Hf2); reflexivity.
  - unfold ce_hlp; simpl. rewrite (c_hlp_wf_eq Hp1), (c_hlp_wf_eq Hp2); reflexivity.
  - intros id H; discriminate.
Qed.

Lemma c_wf_mk_clet amap n t v b nd :
  c_wf amap t -> c_wf amap v -> c_wf amap b -> c_wf amap (mk_clet n t v b nd).
Proof.
  intros [Hl1 [Hf1 [Hp1 Hd1]]] [Hl2 [Hf2 [Hp2 Hd2]]] [Hl3 [Hf3 [Hp3 Hd3]]].
  repeat split; try assumption.
  - unfold ce_lbr; simpl.
    rewrite (c_lbr_wf_eq Hl1), (c_lbr_wf_eq Hl2), (c_lbr_wf_eq Hl3); reflexivity.
  - unfold ce_hfv; simpl.
    rewrite (c_hfv_wf_eq Hf1), (c_hfv_wf_eq Hf2), (c_hfv_wf_eq Hf3); reflexivity.
  - unfold ce_hlp; simpl.
    rewrite (c_hlp_wf_eq Hp1), (c_hlp_wf_eq Hp2), (c_hlp_wf_eq Hp3); reflexivity.
  - intros id H; discriminate.
Qed.

Lemma c_wf_mk_cproj amap n i a : c_wf amap a -> c_wf amap (mk_cproj n i a).
Proof.
  intros [Hl1 [Hf1 [Hp1 Hd1]]].
  repeat split; try assumption.
  - unfold ce_lbr; simpl. rewrite (c_lbr_wf_eq Hl1); reflexivity.
  - unfold ce_hfv; simpl. rewrite (c_hfv_wf_eq Hf1); reflexivity.
  - unfold ce_hlp; simpl. rewrite (c_hlp_wf_eq Hp1); reflexivity.
  - intros id H; discriminate.
Qed.

Lemma c_wf_mk_cmdata amap a : c_wf amap a -> c_wf amap (mk_cmdata a).
Proof.
  intros [Hl1 [Hf1 [Hp1 Hd1]]].
  repeat split; try assumption.
  - unfold ce_lbr; simpl. rewrite (c_lbr_wf_eq Hl1); reflexivity.
  - unfold ce_hfv; simpl. rewrite (c_hfv_wf_eq Hf1); reflexivity.
  - unfold ce_hlp; simpl. rewrite (c_hlp_wf_eq Hp1); reflexivity.
  - intros id H; discriminate.
Qed.

Lemma c_dag_alpha_wf_top amap e :
  c_dag_alpha_wf amap e ->
  forall id, ce_dag e = Some id -> exists e0, amap id = Some e0 /\ expr_eqb (c_erase e) e0 = true.
Proof. destruct e; simpl; intros [H _]; exact H. Qed.

Lemma c_dag_same_alpha amap t s :
  c_dag_alpha_wf amap t -> c_dag_alpha_wf amap s ->
  c_dag_same t s = true ->
  expr_eqb (c_erase t) (c_erase s) = true.
Proof.
  intros Hdt Hds H. unfold c_dag_same in H.
  destruct (ce_dag t) as [id1|] eqn:E1; [|discriminate].
  destruct (ce_dag s) as [id2|] eqn:E2; [|discriminate].
  apply Pos.eqb_eq in H; subst id2.
  destruct (c_dag_alpha_wf_top Hdt E1) as [e1 [Ha1 Heq1]].
  destruct (c_dag_alpha_wf_top Hds E2) as [e2 [Ha2 Heq2]].
  rewrite Ha1 in Ha2. inversion Ha2; subst e2.
  eapply expr_eqb_trans; [exact Heq1 | apply expr_eqb_sym; exact Heq2].
Qed.

Lemma c_alpha_alpha_sound amap t : forall budget s rem,
  c_dag_alpha_wf amap t -> c_dag_alpha_wf amap s ->
  c_alpha budget t s = (true, rem) ->
  expr_eqb (c_erase t) (c_erase s) = true.
Proof.
  induction t; intros budget s rem Hdt Hds H;
    cbn [c_alpha] in H;
    (destruct (c_dag_same _ s) eqn:Edag;
     [eapply c_dag_same_alpha; eauto |]);
    destruct budget as [|budget]; try discriminate;
    destruct s; try discriminate;
    destruct Hdt as [_ Hsubt]; destruct Hds as [_ Hsubs];
    simpl in *;
    repeat match type of H with
    | c_alpha _ _ _ = _ => fail 1
    | context [if (name_eqb ?n ?m && Nat.eqb ?i ?j) then _ else _] =>
        let E := fresh "Ec" in destruct (name_eqb n m && Nat.eqb i j) eqn:E; try discriminate
    | context [c_alpha ?b ?x ?y] =>
        let E := fresh "Ea" in let ok := fresh "ok" in let r := fresh "r" in
        destruct (c_alpha b x y) as [ok r] eqn:E;
        destruct ok; simpl in H; try discriminate
    end;
    repeat match goal with
    | H1 : (_ && _)%bool = true |- _ => apply andb_true_iff in H1; destruct H1
    | H1 : _ /\ _ |- _ => destruct H1
    end;
    try (injection H as H1 _; exact H1);
    try (injection H as H1 _; apply andb_true_iff in H1; destruct H1; rewrite !andb_true_iff; auto);
    try (eapply IHt; eauto);
    try (rewrite !andb_true_iff; repeat split; try assumption; eauto).
Qed.

Lemma c_expr_eqb_alpha_sound amap t : forall s,
  c_dag_alpha_wf amap t -> c_dag_alpha_wf amap s ->
  c_expr_eqb t s = true ->
  expr_eqb (c_erase t) (c_erase s) = true.
Proof.
  induction t; intros s Hdt Hds H;
    cbn [c_expr_eqb] in H;
    (destruct (c_dag_same _ s) eqn:Edag;
     [eapply c_dag_same_alpha; eauto |]);
    destruct s; try discriminate;
    destruct Hdt as [_ Hsubt]; destruct Hds as [_ Hsubs];
    simpl in *;
    repeat match goal with
    | H1 : (_ && _)%bool = true |- _ => apply andb_true_iff in H1; destruct H1
    | H1 : _ /\ _ |- _ => destruct H1
    end;
    try exact H;
    try (rewrite !andb_true_iff; repeat split; try assumption; eauto);
    eauto.
Qed.

Lemma c_shallow_eqb_sound amap t s :
  c_dag_alpha_wf amap t -> c_dag_alpha_wf amap s ->
  c_shallow_eqb t s = true ->
  expr_eqb (c_erase t) (c_erase s) = true.
Proof.
  destruct t, s; simpl; intros [_ Hst] [_ Hss] H; try discriminate;
    repeat match goal with
    | H1 : (_ && _)%bool = true |- _ => apply andb_true_iff in H1; destruct H1
    | H1 : _ /\ _ |- _ => destruct H1
    end;
    try exact H;
    try (eapply c_dag_same_alpha; eauto);
    try (repeat rewrite andb_true_iff; repeat split; try assumption; eapply c_dag_same_alpha; eauto).
Qed.

Lemma c_is_closed_no_fvar_spec amap e :
  c_wf amap e ->
  c_is_closed_no_fvar e = true ->
  expr_has_fvar (c_erase e) = false /\ required_depth (c_erase e) = 0.
Proof.
  intros [Hl [Hf _]] H. unfold c_is_closed_no_fvar in H.
  apply andb_true_iff in H as [H1 H2].
  apply negb_true_iff in H1. apply Nat.eqb_eq in H2.
  pose proof (c_lbr_wf_eq Hl) as Hl'. pose proof (c_hfv_wf_eq Hf) as Hf'.
  unfold ce_hfv, ce_lbr in *. split; congruence.
Qed.

Lemma c_spine_erase e : forall acc,
  let '(h, args) := c_spine e acc in
  core_apps (c_erase h) (map c_erase args) = core_apps (c_erase e) (map c_erase acc).
Proof.
  induction e; intro acc; simpl; try reflexivity.
  specialize (IHe1 (e2 :: acc)). destruct (c_spine e1 (e2 :: acc)) as [h args].
  exact IHe1.
Qed.

Lemma c_spine_wf amap e : forall acc,
  c_wf amap e ->
  Forall (c_wf amap) acc ->
  let '(h, args) := c_spine e acc in
  c_wf amap h /\ Forall (c_wf amap) args.
Proof.
  induction e; intros acc Hw Hacc; simpl; try (split; assumption).
  destruct Hw as [[_ [Hl1 Hl2]] [[_ [Hf1 Hf2]] [[_ [Hp1 Hp2]] [_ [Hd1 Hd2]]]]].
  apply IHe1; [repeat split; assumption | constructor; [repeat split; assumption | exact Hacc]].
Qed.

Lemma c_apps_erase args : forall f,
  c_erase (c_apps f args) = core_apps (c_erase f) (map c_erase args).
Proof.
  induction args as [|a rest IH]; intro f; simpl; [reflexivity |].
  rewrite IH. reflexivity.
Qed.

Lemma c_apps_wf amap args : forall f,
  c_wf amap f -> Forall (c_wf amap) args -> c_wf amap (c_apps f args).
Proof.
  induction args as [|a rest IH]; intros f Hf Hargs; simpl; [exact Hf |].
  inversion Hargs as [|? ? Ha Hrest]; subst.
  apply IH; [apply c_wf_mk_capp; assumption | exact Hrest].
Qed.

Lemma c_level_is_zero_vlevel_sound ps u : forall u' b,
  vlevel_of_level ps u = Some u' ->
  c_level_is_zero u = Some b ->
  forall vals,
    (b = true -> vlevel_eval vals u' = 0) /\
    (b = false -> vlevel_eval vals u' <> 0).
Proof.
  induction u as [|u IH|a IHa b0 IHb|a IHa b0 IHb|n|n]; intros u' res Hu H vals;
    simpl in *; try discriminate.
  - inversion Hu; subst u'. inversion H; subst res.
    simpl. split; intro; [reflexivity | discriminate].
  - destruct (vlevel_of_level ps u) as [vu|] eqn:Evu; [|discriminate].
    inversion Hu; subst u'. inversion H; subst res.
    simpl. split; intro; [discriminate | lia].
  - destruct (vlevel_of_level ps a) as [va|] eqn:Eva; [|discriminate].
    destruct (vlevel_of_level ps b0) as [vb|] eqn:Evb; [|discriminate].
    inversion Hu; subst u'. simpl.
    destruct (c_level_is_zero a) as [[|]|] eqn:Ea;
      destruct (c_level_is_zero b0) as [[|]|] eqn:Eb; try discriminate; inversion H; subst res.
    + specialize (IHa va true eq_refl eq_refl vals).
      specialize (IHb vb true eq_refl eq_refl vals).
      split; intro; [rewrite (proj1 IHa eq_refl), (proj1 IHb eq_refl); reflexivity | discriminate].
    + specialize (IHb vb false eq_refl eq_refl vals).
      split; intro; [discriminate | pose proof (proj2 IHb eq_refl); lia].
    + specialize (IHa va false eq_refl eq_refl vals).
      split; intro; [discriminate | pose proof (proj2 IHa eq_refl); lia].
    + specialize (IHa va false eq_refl eq_refl vals).
      split; intro; [discriminate | pose proof (proj2 IHa eq_refl); lia].
    + specialize (IHa va false eq_refl eq_refl vals).
      split; intro; [discriminate | pose proof (proj2 IHa eq_refl); lia].
    + specialize (IHb vb false eq_refl eq_refl vals).
      split; intro; [discriminate | pose proof (proj2 IHb eq_refl); lia].
  - destruct (vlevel_of_level ps a) as [va|] eqn:Eva; [|discriminate].
    destruct (vlevel_of_level ps b0) as [vb|] eqn:Evb; [|discriminate].
    inversion Hu; subst u'. simpl.
    specialize (IHb vb res eq_refl H vals). unfold vlevel_imax_nat. destruct res.
    + split; intro; [rewrite (proj1 IHb eq_refl); reflexivity | discriminate].
    + split; intro; [discriminate | pose proof (proj2 IHb eq_refl) as Hnz;
        destruct (vlevel_eval vals vb); [contradiction | lia]].
Qed.

Lemma c_is_prop_level_sound fuel ps u u' :
  vlevel_of_level ps u = Some u' ->
  c_is_prop_level fuel u = Accept true ->
  vlevel_equiv u' VLZero.
Proof.
  intros Hu H. unfold c_is_prop_level in H.
  destruct (c_level_is_zero u) as [b|] eqn:Ez.
  - inversion H; subst b.
    intro vals. simpl.
    exact (proj1 (c_level_is_zero_vlevel_sound Hu Ez vals) eq_refl).
  - eapply level_equiv_sound_vlevel with (v := LZero); [exact Hu | reflexivity | exact H].
Qed.

(* Map helper lemmas for PositiveMap *)
Lemma pmap2_find_add_eq {A : Type} (k1 k2 : positive) (v : A) m :
  pmap2_find k1 k2 (pmap2_add k1 k2 v m) = Some v.
Proof.
  unfold pmap2_find, pmap2_add.
  rewrite PositiveMap.gss, PositiveMap.gss. reflexivity.
Qed.

Lemma pmap2_find_add_neq {A : Type} (k1 k2 j1 j2 : positive) (v : A) m :
  (j1 <> k1 \/ j2 <> k2) ->
  pmap2_find j1 j2 (pmap2_add k1 k2 v m) = pmap2_find j1 j2 m.
Proof.
  intros Hneq. unfold pmap2_find, pmap2_add.
  destruct (Pos.eq_dec j1 k1) as [->|H1].
  - rewrite PositiveMap.gss.
    destruct Hneq as [Hc|H2]; [contradiction |].
    rewrite PositiveMap.gso by congruence.
    destruct (PositiveMap.find k1 m); [reflexivity | apply PositiveMap.gempty].
  - rewrite PositiveMap.gso by congruence. reflexivity.
Qed.

Lemma pmap3_find_add_eq {A : Type} (k1 k2 k3 : positive) (v : A) m :
  pmap3_find k1 k2 k3 (pmap3_add k1 k2 k3 v m) = Some v.
Proof.
  unfold pmap3_find, pmap3_add.
  rewrite PositiveMap.gss, pmap2_find_add_eq. reflexivity.
Qed.

Lemma pmap3_find_add_neq {A : Type} (k1 k2 k3 j1 j2 j3 : positive) (v : A) m :
  (j1 <> k1 \/ j2 <> k2 \/ j3 <> k3) ->
  pmap3_find j1 j2 j3 (pmap3_add k1 k2 k3 v m) = pmap3_find j1 j2 j3 m.
Proof.
  intros Hneq. unfold pmap3_find, pmap3_add.
  destruct (Pos.eq_dec j1 k1) as [->|H1].
  - rewrite PositiveMap.gss.
    destruct Hneq as [Hc|H23]; [contradiction |].
    rewrite pmap2_find_add_neq by exact H23.
    destruct (PositiveMap.find k1 m); [reflexivity | unfold pmap2_find; rewrite PositiveMap.gempty; reflexivity].
  - rewrite PositiveMap.gso by congruence. reflexivity.
Qed.

(* ========================================================================= *)
(* 3. Hash-Cons Store Invariant (`hc_wf`) & Allocation Primitives            *)
(* ========================================================================= *)

Ltac split_conj := repeat match goal with |- _ /\ _ => split end.

Lemma Pos_of_succ_nat_inj m : forall n, Pos.of_succ_nat m = Pos.of_succ_nat n -> m = n.
Proof.
  induction m as [|m IH]; intros [|n] H; simpl in *; try reflexivity;
    try (exfalso; lia).
  f_equal. apply IH. apply Pos.succ_inj. exact H.
Qed.

Definition amap_fresh_bound (amap : positive -> option expr) (nid : positive) : Prop :=
  forall id e, amap id = Some e -> Pos.lt id nid.

Definition amap_set (amap : positive -> option expr) (id : positive) (e : expr)
    : positive -> option expr :=
  fun k => if Pos.eqb k id then Some e else amap k.

Lemma amap_set_eq amap id e : amap_set amap id e id = Some e.
Proof. unfold amap_set. rewrite Pos.eqb_refl. reflexivity. Qed.

Lemma amap_set_extends amap id e :
  amap id = None -> amap_extends amap (amap_set amap id e).
Proof.
  intros Hn k v Hk. unfold amap_set.
  destruct (Pos.eqb k id) eqn:E.
  - apply Pos.eqb_eq in E; subst k. rewrite Hk in Hn; discriminate.
  - exact Hk.
Qed.

Lemma amap_fresh_none amap nid :
  amap_fresh_bound amap nid -> amap nid = None.
Proof.
  intros Hf. destruct (amap nid) as [e|] eqn:E; [|reflexivity].
  specialize (Hf nid e E). lia.
Qed.

Lemma amap_fresh_set amap nid e :
  amap_fresh_bound amap nid ->
  amap_fresh_bound (amap_set amap nid e) (Pos.succ nid).
Proof.
  intros Hf id e0 H. unfold amap_set in H.
  destruct (Pos.eqb id nid) eqn:E.
  - apply Pos.eqb_eq in E; subst id. lia.
  - specialize (Hf id e0 H). lia.
Qed.

Lemma amap_fresh_mono amap n1 n2 :
  amap_fresh_bound amap n1 -> Pos.le n1 n2 -> amap_fresh_bound amap n2.
Proof. intros Hf Hle id e H. specialize (Hf id e H). lia. Qed.

Record hc_wf (amap : positive -> option expr) (hc : hc_store) : Prop := {
  hcw_fresh : amap_fresh_bound amap (hc_next_id hc);
  hcw_app : forall idf ida id ec,
    pmap2_find idf ida (hc_app_tbl hc) = Some (id, ec) ->
    exists f0 a0,
      amap idf = Some f0 /\ amap ida = Some a0 /\
      amap id = Some (EApp f0 a0) /\
      ce_dag ec = Some id /\
      expr_eqb (c_erase ec) (EApp f0 a0) = true /\
      c_wf amap ec;
  hcw_lam : forall idd idb id,
    pmap2_find idd idb (hc_lam_tbl hc) = Some id ->
    exists d0 b0,
      amap idd = Some d0 /\ amap idb = Some b0 /\
      amap id = Some (ELam NameAnon BDefault d0 b0);
  hcw_pi : forall idd idb id,
    pmap2_find idd idb (hc_pi_tbl hc) = Some id ->
    exists d0 b0,
      amap idd = Some d0 /\ amap idb = Some b0 /\
      amap id = Some (EPi NameAnon BDefault d0 b0);
  hcw_let : forall idt idv idb id,
    pmap3_find idt idv idb (hc_let_tbl hc) = Some id ->
    exists t0 v0 b0,
      amap idt = Some t0 /\ amap idv = Some v0 /\ amap idb = Some b0 /\
      amap id = Some (ELet NameAnon t0 v0 b0 false);
  hcw_bvar : forall k id ec,
    PositiveMap.find k (hc_bvar_tbl hc) = Some (id, ec) ->
    exists i, k = Pos.of_succ_nat i /\
      amap id = Some (EBVar i) /\
      ce_dag ec = Some id /\
      c_erase ec = EBVar i /\
      c_wf amap ec;
  hcw_other : forall h bucket ec id,
    PositiveMap.find h (hc_other_tbl hc) = Some bucket ->
    In (ec, id) bucket ->
    exists e0,
      amap id = Some e0 /\
      expr_eqb (c_erase ec) e0 = true /\
      c_wf amap ec
}.

Lemma hc_wf_empty : hc_wf (fun _ => None) empty_hc_store.
Proof.
  constructor; simpl.
  - intros id e H; discriminate.
  - intros idf ida id ec H. unfold pmap2_find in H. rewrite PositiveMap.gempty in H; discriminate.
  - intros idd idb id H. unfold pmap2_find in H. rewrite PositiveMap.gempty in H; discriminate.
  - intros idd idb id H. unfold pmap2_find in H. rewrite PositiveMap.gempty in H; discriminate.
  - intros idt idv idb id H. unfold pmap3_find in H. rewrite PositiveMap.gempty in H; discriminate.
  - intros k id ec H. rewrite PositiveMap.gempty in H; discriminate.
  - intros h b ec id H. rewrite PositiveMap.gempty in H; discriminate.
Qed.

Lemma hc_wf_extend_amap amap amap' hc nid' :
  hc_wf amap hc ->
  amap_extends amap amap' ->
  amap_fresh_bound amap' nid' ->
  hc_wf amap' (hc_set_next_id nid' hc).
Proof.
  intros Hw Hext Hfr. constructor; simpl.
  - exact Hfr.
  - intros idf ida id ec H. destruct (hcw_app Hw H) as [f0 [a0 [Hf [Ha [Hid [Hdg [Heq Hc]]]]]]].
    exists f0, a0; split_conj; try assumption; try (apply Hext; assumption).
    eapply c_wf_mono; eassumption.
  - intros idd idb id H. destruct (hcw_lam Hw H) as [d0 [b0 [Hd [Hb Hid]]]].
    exists d0, b0; split_conj; apply Hext; assumption.
  - intros idd idb id H. destruct (hcw_pi Hw H) as [d0 [b0 [Hd [Hb Hid]]]].
    exists d0, b0; split_conj; apply Hext; assumption.
  - intros idt idv idb id H. destruct (hcw_let Hw H) as [t0 [v0 [b0 [Ht [Hv [Hb Hid]]]]]].
    exists t0, v0, b0; split_conj; apply Hext; assumption.
  - intros k id ec H. destruct (hcw_bvar Hw H) as [i [Hk [Hid [Hdg [He Hc]]]]].
    exists i; split_conj; try assumption; [apply Hext; exact Hid | eapply c_wf_mono; eassumption].
  - intros h b ec id H Hin. destruct (hcw_other Hw H Hin) as [e0 [Hid [Heq Hc]]].
    exists e0; split_conj; try assumption; [apply Hext; exact Hid | eapply c_wf_mono; eassumption].
Qed.

Lemma hc_intern_bvar_sound amap hc i :
  hc_wf amap hc ->
  let '(e', id, hc') := hc_intern_bvar i hc in
  exists amap',
    amap_extends amap amap' /\
    hc_wf amap' hc' /\
    amap' id = Some (EBVar i) /\
    ce_dag e' = Some id /\
    c_erase e' = EBVar i /\
    c_wf amap' e'.
Proof.
  intro Hw. unfold hc_intern_bvar.
  destruct (PositiveMap.find (Pos.of_succ_nat i) (hc_bvar_tbl hc)) as [[id ec]|] eqn:Ef.
  - destruct (hcw_bvar Hw Ef) as [i0 [Heqi [Hid [Hdg [He Hc]]]]].
    assert (Hi : i0 = i) by (apply Pos_of_succ_nat_inj; symmetry; exact Heqi).
    subst i0.
    exists amap. split_conj; try assumption; apply amap_extends_refl.
  - set (id := hc_next_id hc).
    set (amap' := amap_set amap id (EBVar i)).
    assert (Hext : amap_extends amap amap') by (apply amap_set_extends, amap_fresh_none, (hcw_fresh Hw)).
    assert (Hfr' : amap_fresh_bound amap' (Pos.succ id)) by (apply amap_fresh_set, (hcw_fresh Hw)).
    assert (Hw_e' : c_wf amap' (c_tag_dag id (mk_cbvar i))).
    { eapply c_wf_tag_dag; [apply c_wf_mk_cbvar | apply amap_set_eq | apply expr_eqb_refl]. }
    exists amap'. split; [exact Hext |].
    split.
    + constructor; simpl.
      * exact Hfr'.
      * intros idf ida id0 ec H. destruct (hcw_app Hw H) as [f0 [a0 [Hf [Ha [Hid [Hdg [Heq Hc]]]]]]].
        exists f0, a0; split_conj; try assumption; try (apply Hext; assumption); eapply c_wf_mono; eassumption.
      * intros idd idb id0 H. destruct (hcw_lam Hw H) as [d0 [b0 [Hd [Hb Hid]]]].
        exists d0, b0; split_conj; apply Hext; assumption.
      * intros idd idb id0 H. destruct (hcw_pi Hw H) as [d0 [b0 [Hd [Hb Hid]]]].
        exists d0, b0; split_conj; apply Hext; assumption.
      * intros idt idv idb id0 H. destruct (hcw_let Hw H) as [t0 [v0 [b0 [Ht [Hv [Hb Hid]]]]]].
        exists t0, v0, b0; split_conj; apply Hext; assumption.
      * intros k id0 ec H. destruct (Pos.eq_dec k (Pos.of_succ_nat i)) as [->|Hne].
        -- rewrite PositiveMap.gss in H. inversion H; subst.
           exists i; split_conj; try reflexivity; [apply amap_set_eq | exact Hw_e'].
        -- rewrite PositiveMap.gso in H by congruence.
           destruct (hcw_bvar Hw H) as [i0 [Hk [Hid [Hdg [He Hc]]]]].
           exists i0; split_conj; try assumption; [apply Hext; exact Hid | eapply c_wf_mono; eassumption].
      * intros h b ec id0 H Hin. destruct (hcw_other Hw H Hin) as [e0 [Hid [Heq Hc]]].
        exists e0; split_conj; try assumption; [apply Hext; exact Hid | eapply c_wf_mono; eassumption].
    + split_conj; [apply amap_set_eq | reflexivity | reflexivity | exact Hw_e'].
Qed.

Lemma hc_find_other_In e xs id :
  hc_find_other e xs = Some id ->
  exists e', In (e', id) xs /\ c_shallow_eqb e e' = true.
Proof.
  induction xs as [|[e' id'] rest IH]; simpl; intro H; [discriminate |].
  destruct (c_shallow_eqb e e') eqn:Es.
  - inversion H; subst. exists e'. split; [left; reflexivity | exact Es].
  - destruct (IH H) as [e0 [Hin Hsh]]. exists e0. split; [right; exact Hin | exact Hsh].
Qed.

Lemma cache_find_eq {A : Type} (h : positive) (m : PositiveMap.t A) :
  cache_find h m = PositiveMap.find h m.
Proof. destruct m; [destruct h; reflexivity | reflexivity]. Qed.

Lemma hc_intern_other_generic_sound amap hc e :
  hc_wf amap hc ->
  c_wf amap e ->
  let h := c_other_hash e in
  let bucket := match cache_find h (hc_other_tbl hc) with Some b => b | None => [] end in
  let '(e', id, hc') :=
    match hc_find_other e bucket with
    | Some id => (c_tag_dag id e, id, hc)
    | None =>
        let id := hc_next_id hc in
        let e' := c_tag_dag id e in
        (e', id,
         {| hc_app_tbl   := hc_app_tbl hc;
            hc_lam_tbl   := hc_lam_tbl hc;
            hc_pi_tbl    := hc_pi_tbl hc;
            hc_let_tbl   := hc_let_tbl hc;
            hc_bvar_tbl  := hc_bvar_tbl hc;
            hc_other_tbl := PositiveMap.add h ((e', id) :: bucket) (hc_other_tbl hc);
            hc_next_id   := Pos.succ id |})
    end in
  exists amap' e0,
    amap_extends amap amap' /\
    hc_wf amap' hc' /\
    amap' id = Some e0 /\
    ce_dag e' = Some id /\
    expr_eqb (c_erase e') (c_erase e) = true /\
    expr_eqb (c_erase e') e0 = true /\
    c_wf amap' e'.
Proof.
  intros Hw Hwe.
  cbv zeta. rewrite cache_find_eq.
  set (h := c_other_hash e).
  destruct (PositiveMap.find h (hc_other_tbl hc)) as [bucket|] eqn:Ef.
  - destruct (hc_find_other e bucket) as [id|] eqn:Efind.
    + destruct (hc_find_other_In Efind) as [ec [Hin Hsh]].
      destruct (hcw_other Hw Ef Hin) as [e0 [Hid [Heq0 Hwec]]].
      assert (Heq_e : expr_eqb (c_erase e) e0 = true)
        by (eapply expr_eqb_trans; [eapply c_shallow_eqb_sound; [exact (proj2 (proj2 (proj2 Hwe))) | exact (proj2 (proj2 (proj2 Hwec))) | exact Hsh] | exact Heq0]).
      cbn beta iota zeta.
      exists amap, e0. split_conj;
        [ apply amap_extends_refl | exact Hw | exact Hid | apply ce_dag_tag_dag
        | rewrite c_erase_tag_dag; apply expr_eqb_refl
        | rewrite c_erase_tag_dag; exact Heq_e
        | eapply c_wf_tag_dag; eassumption ].
    + cbn beta iota zeta.
      set (id := hc_next_id hc).
      set (amap' := amap_set amap id (c_erase e)).
      assert (Hext : amap_extends amap amap') by (apply amap_set_extends, amap_fresh_none, (hcw_fresh Hw)).
      assert (Hfr' : amap_fresh_bound amap' (Pos.succ id)) by (apply amap_fresh_set, (hcw_fresh Hw)).
      assert (Hwe' : c_wf amap' (c_tag_dag id e))
        by (eapply c_wf_tag_dag; [eapply c_wf_mono; eassumption | apply amap_set_eq | apply expr_eqb_refl]).
      exists amap', (c_erase e). split_conj;
        [ exact Hext
        | constructor; simpl;
          [ exact Hfr'
          | intros idf ida id0 ec H; destruct (hcw_app Hw H) as [f0 [a0 [Hf [Ha [Hid [Hdg [Heq Hc]]]]]]];
            exists f0, a0; split_conj; try assumption; try (apply Hext; assumption); eapply c_wf_mono; eassumption
          | intros idd idb id0 H; destruct (hcw_lam Hw H) as [d0 [b0 [Hd [Hb Hid]]]];
            exists d0, b0; split_conj; apply Hext; assumption
          | intros idd idb id0 H; destruct (hcw_pi Hw H) as [d0 [b0 [Hd [Hb Hid]]]];
            exists d0, b0; split_conj; apply Hext; assumption
          | intros idt idv idb id0 H; destruct (hcw_let Hw H) as [t0 [v0 [b0 [Ht [Hv [Hb Hid]]]]]];
            exists t0, v0, b0; split_conj; apply Hext; assumption
          | intros k id0 ec H; destruct (hcw_bvar Hw H) as [i0 [Hk [Hid [Hdg [He0 Hc]]]]];
            exists i0; split_conj; try assumption; [apply Hext; exact Hid | eapply c_wf_mono; eassumption]
          | intros h0 b0 ec id0 H Hin;
            destruct (Pos.eq_dec h0 h) as [->|Hne];
            [ rewrite PositiveMap.gss in H; inversion H; subst b0;
              destruct Hin as [Heq_p|Hin_old];
              [ inversion Heq_p; subst ec id0;
                exists (c_erase e); split_conj; [apply amap_set_eq | rewrite c_erase_tag_dag; apply expr_eqb_refl | exact Hwe']
              | destruct (hcw_other Hw Ef Hin_old) as [e0 [Hid [Heq Hc]]];
                exists e0; split_conj; try assumption; [apply Hext; exact Hid | eapply c_wf_mono; eassumption] ]
            | rewrite PositiveMap.gso in H by congruence;
              destruct (hcw_other Hw H Hin) as [e0 [Hid [Heq Hc]]];
              exists e0; split_conj; try assumption; [apply Hext; exact Hid | eapply c_wf_mono; eassumption] ] ]
        | apply amap_set_eq
        | apply ce_dag_tag_dag
        | rewrite c_erase_tag_dag; apply expr_eqb_refl
        | rewrite c_erase_tag_dag; apply expr_eqb_refl
        | exact Hwe' ].
  - simpl.
    set (id := hc_next_id hc).
    set (amap' := amap_set amap id (c_erase e)).
    assert (Hext : amap_extends amap amap') by (apply amap_set_extends, amap_fresh_none, (hcw_fresh Hw)).
    assert (Hfr' : amap_fresh_bound amap' (Pos.succ id)) by (apply amap_fresh_set, (hcw_fresh Hw)).
    assert (Hwe' : c_wf amap' (c_tag_dag id e))
      by (eapply c_wf_tag_dag; [eapply c_wf_mono; eassumption | apply amap_set_eq | apply expr_eqb_refl]).
    exists amap', (c_erase e). split_conj;
      [ exact Hext
      | constructor; simpl;
        [ exact Hfr'
        | intros idf ida id0 ec H; destruct (hcw_app Hw H) as [f0 [a0 [Hf [Ha [Hid [Hdg [Heq Hc]]]]]]];
          exists f0, a0; split_conj; try assumption; try (apply Hext; assumption); eapply c_wf_mono; eassumption
        | intros idd idb id0 H; destruct (hcw_lam Hw H) as [d0 [b0 [Hd [Hb Hid]]]];
          exists d0, b0; split_conj; apply Hext; assumption
        | intros idd idb id0 H; destruct (hcw_pi Hw H) as [d0 [b0 [Hd [Hb Hid]]]];
          exists d0, b0; split_conj; apply Hext; assumption
        | intros idt idv idb id0 H; destruct (hcw_let Hw H) as [t0 [v0 [b0 [Ht [Hv [Hb Hid]]]]]];
          exists t0, v0, b0; split_conj; apply Hext; assumption
        | intros k id0 ec H; destruct (hcw_bvar Hw H) as [i0 [Hk [Hid [Hdg [He0 Hc]]]]];
          exists i0; split_conj; try assumption; [apply Hext; exact Hid | eapply c_wf_mono; eassumption]
        | intros h0 b0 ec id0 H Hin;
          destruct (Pos.eq_dec h0 h) as [->|Hne];
          [ rewrite PositiveMap.gss in H; inversion H; subst b0;
            destruct Hin as [Heq_p|Hin_old];
            [ inversion Heq_p; subst ec id0;
              exists (c_erase e); split_conj; [apply amap_set_eq | rewrite c_erase_tag_dag; apply expr_eqb_refl | exact Hwe']
            | contradiction ]
          | rewrite PositiveMap.gso in H by congruence;
            destruct (hcw_other Hw H Hin) as [e0 [Hid [Heq Hc]]];
            exists e0; split_conj; try assumption; [apply Hext; exact Hid | eapply c_wf_mono; eassumption] ] ]
      | apply amap_set_eq
      | apply ce_dag_tag_dag
      | rewrite c_erase_tag_dag; apply expr_eqb_refl
      | rewrite c_erase_tag_dag; apply expr_eqb_refl
      | exact Hwe' ].
Qed.

Lemma hc_intern_other_sound amap hc e :
  hc_wf amap hc ->
  c_wf amap e ->
  let '(e', id, hc') := hc_intern_other e hc in
  exists amap' e0,
    amap_extends amap amap' /\
    hc_wf amap' hc' /\
    amap' id = Some e0 /\
    ce_dag e' = Some id /\
    expr_eqb (c_erase e') (c_erase e) = true /\
    expr_eqb (c_erase e') e0 = true /\
    c_wf amap' e'.
Proof.
  intros Hw Hwe. unfold hc_intern_other.
  destruct e as [m i| | | | | | | | | | |].
  - pose proof (hc_intern_bvar_sound i Hw) as Hb.
    destruct (hc_intern_bvar i hc) as [[e' id] hc'].
    destruct Hb as [amap' [Hext [Hw' [Hid [Hdg [He Hwe']]]]]].
    exists amap', (EBVar i). split_conj; try assumption;
      rewrite He; apply expr_eqb_refl.
  - exact (hc_intern_other_generic_sound Hw Hwe).
  - exact (hc_intern_other_generic_sound Hw Hwe).
  - exact (hc_intern_other_generic_sound Hw Hwe).
  - exact (hc_intern_other_generic_sound Hw Hwe).
  - exact (hc_intern_other_generic_sound Hw Hwe).
  - exact (hc_intern_other_generic_sound Hw Hwe).
  - exact (hc_intern_other_generic_sound Hw Hwe).
  - exact (hc_intern_other_generic_sound Hw Hwe).
  - exact (hc_intern_other_generic_sound Hw Hwe).
  - exact (hc_intern_other_generic_sound Hw Hwe).
  - exact (hc_intern_other_generic_sound Hw Hwe).
Qed.

Lemma hc_mk_app_ids_sound amap hc f a idf ida f0 a0 :
  hc_wf amap hc ->
  c_wf amap f -> c_wf amap a ->
  amap idf = Some f0 -> expr_eqb (c_erase f) f0 = true ->
  amap ida = Some a0 -> expr_eqb (c_erase a) a0 = true ->
  let '(e', id, hc') := hc_mk_app_ids f a idf ida hc in
  exists amap',
    amap_extends amap amap' /\
    hc_wf amap' hc' /\
    amap' id = Some (EApp f0 a0) /\
    ce_dag e' = Some id /\
    expr_eqb (c_erase e') (EApp f0 a0) = true /\
    expr_eqb (c_erase e') (EApp (c_erase f) (c_erase a)) = true /\
    c_wf amap' e'.
Proof.
  intros Hw Hwf Hwa Hidf Hfeq Hida Haeq.
  unfold hc_mk_app_ids.
  destruct (pmap2_find idf ida (hc_app_tbl hc)) as [[id ec]|] eqn:Ef.
  - destruct (hcw_app Hw Ef) as [f1 [a1 [Hf1 [Ha1 [Hid [Hdg [Heq Hwec]]]]]]].
    rewrite Hidf in Hf1; inversion Hf1; subst f1.
    rewrite Hida in Ha1; inversion Ha1; subst a1.
    exists amap. split_conj; try assumption; [apply amap_extends_refl |].
    eapply expr_eqb_trans; [exact Heq |].
    simpl; rewrite andb_true_iff; split; apply expr_eqb_sym; assumption.
  - set (id := hc_next_id hc).
    set (amap' := amap_set amap id (EApp f0 a0)).
    assert (Hext : amap_extends amap amap') by (apply amap_set_extends, amap_fresh_none, (hcw_fresh Hw)).
    assert (Hfr' : amap_fresh_bound amap' (Pos.succ id)) by (apply amap_fresh_set, (hcw_fresh Hw)).
    assert (Heq_fa : expr_eqb (EApp (c_erase f) (c_erase a)) (EApp f0 a0) = true)
      by (simpl; rewrite Hfeq, Haeq; reflexivity).
    assert (Hwe' : c_wf amap' (c_tag_dag id (mk_capp f a))).
    { eapply c_wf_tag_dag;
        [ apply c_wf_mk_capp; eapply c_wf_mono; eassumption
        | apply amap_set_eq
        | exact Heq_fa ]. }
    exists amap'. split_conj; try exact Hext; try apply amap_set_eq; try reflexivity; try exact Hwe'.
    + constructor; simpl.
      * exact Hfr'.
      * intros j1 j2 id0 ec H.
        destruct (Pos.eq_dec j1 idf) as [->|H1]; [destruct (Pos.eq_dec j2 ida) as [->|H2] |].
        -- rewrite pmap2_find_add_eq in H. inversion H; subst id0 ec.
           exists f0, a0; split_conj;
             [apply Hext; exact Hidf | apply Hext; exact Hida | apply amap_set_eq | reflexivity | exact Heq_fa | exact Hwe'].
        -- rewrite pmap2_find_add_neq in H by (right; exact H2).
           destruct (hcw_app Hw H) as [f1 [a1 [Hf1 [Ha1 [Hid [Hdg [Heq Hc]]]]]]].
           exists f1, a1; split_conj; try assumption; try (apply Hext; assumption); eapply c_wf_mono; eassumption.
        -- rewrite pmap2_find_add_neq in H by (left; exact H1).
           destruct (hcw_app Hw H) as [f1 [a1 [Hf1 [Ha1 [Hid [Hdg [Heq Hc]]]]]]].
           exists f1, a1; split_conj; try assumption; try (apply Hext; assumption); eapply c_wf_mono; eassumption.
      * intros idd idb id0 H. destruct (hcw_lam Hw H) as [d0 [b0 [Hd [Hb Hid]]]].
        exists d0, b0; split_conj; apply Hext; assumption.
      * intros idd idb id0 H. destruct (hcw_pi Hw H) as [d0 [b0 [Hd [Hb Hid]]]].
        exists d0, b0; split_conj; apply Hext; assumption.
      * intros idt idv idb id0 H. destruct (hcw_let Hw H) as [t0 [v0 [b0 [Ht [Hv [Hb Hid]]]]]].
        exists t0, v0, b0; split_conj; apply Hext; assumption.
      * intros k id0 ec H. destruct (hcw_bvar Hw H) as [i0 [Hk [Hid [Hdg [He0 Hc]]]]].
        exists i0; split_conj; try assumption; [apply Hext; exact Hid | eapply c_wf_mono; eassumption].
      * intros h b ec id0 H Hin. destruct (hcw_other Hw H Hin) as [e0 [Hid [Heq Hc]]].
        exists e0; split_conj; try assumption; [apply Hext; exact Hid | eapply c_wf_mono; eassumption].
    + exact Heq_fa.
    + apply expr_eqb_refl.
Qed.

Lemma hc_mk_lam_ids_sound amap hc n bi d b idd idb d0 b0 :
  hc_wf amap hc ->
  c_wf amap d -> c_wf amap b ->
  amap idd = Some d0 -> expr_eqb (c_erase d) d0 = true ->
  amap idb = Some b0 -> expr_eqb (c_erase b) b0 = true ->
  let '(e', id, hc') := hc_mk_lam_ids n bi d b idd idb hc in
  exists amap',
    amap_extends amap amap' /\
    hc_wf amap' hc' /\
    amap' id = Some (ELam NameAnon BDefault d0 b0) /\
    ce_dag e' = Some id /\
    expr_eqb (c_erase e') (ELam NameAnon BDefault d0 b0) = true /\
    expr_eqb (c_erase e') (ELam n bi (c_erase d) (c_erase b)) = true /\
    c_wf amap' e'.
Proof.
  intros Hw Hwd Hwb Hidd Hdeq Hidb Hbeq.
  unfold hc_mk_lam_ids.
  assert (Heq_db : expr_eqb (ELam n bi (c_erase d) (c_erase b)) (ELam NameAnon BDefault d0 b0) = true)
    by (simpl; rewrite Hdeq, Hbeq; reflexivity).
  destruct (pmap2_find idd idb (hc_lam_tbl hc)) as [id|] eqn:Ef.
  - destruct (hcw_lam Hw Ef) as [d1 [b1 [Hd1 [Hb1 Hid]]]].
    rewrite Hidd in Hd1; inversion Hd1; subst d1.
    rewrite Hidb in Hb1; inversion Hb1; subst b1.
    exists amap. split_conj; try apply amap_extends_refl; try exact Hw; try exact Hid;
      try reflexivity; try exact Heq_db; try apply expr_eqb_refl.
    eapply c_wf_tag_dag; [apply c_wf_mk_clam; assumption | exact Hid | exact Heq_db].
  - set (id := hc_next_id hc).
    set (amap' := amap_set amap id (ELam NameAnon BDefault d0 b0)).
    assert (Hext : amap_extends amap amap') by (apply amap_set_extends, amap_fresh_none, (hcw_fresh Hw)).
    assert (Hfr' : amap_fresh_bound amap' (Pos.succ id)) by (apply amap_fresh_set, (hcw_fresh Hw)).
    assert (Hwe' : c_wf amap' (c_tag_dag id (mk_clam n bi d b))).
    { eapply c_wf_tag_dag; [apply c_wf_mk_clam; eapply c_wf_mono; eassumption | apply amap_set_eq | exact Heq_db]. }
    exists amap'. split_conj; try exact Hext; try apply amap_set_eq; try reflexivity;
      try exact Heq_db; try apply expr_eqb_refl; try exact Hwe'.
    constructor; simpl.
    + exact Hfr'.
    + intros idf ida id0 ec H. destruct (hcw_app Hw H) as [f0 [a0 [Hf [Ha [Hid [Hdg [Heq Hc]]]]]]].
      exists f0, a0; split_conj; try assumption; try (apply Hext; assumption); eapply c_wf_mono; eassumption.
    + intros j1 j2 id0 H.
      destruct (Pos.eq_dec j1 idd) as [->|H1]; [destruct (Pos.eq_dec j2 idb) as [->|H2] |].
      * rewrite pmap2_find_add_eq in H; inversion H; subst id0.
        exists d0, b0; split_conj; [apply Hext; exact Hidd | apply Hext; exact Hidb | apply amap_set_eq].
      * rewrite pmap2_find_add_neq in H by (right; exact H2).
        destruct (hcw_lam Hw H) as [d1 [b1 [Hd1 [Hb1 Hid]]]].
        exists d1, b1; split_conj; apply Hext; assumption.
      * rewrite pmap2_find_add_neq in H by (left; exact H1).
        destruct (hcw_lam Hw H) as [d1 [b1 [Hd1 [Hb1 Hid]]]].
        exists d1, b1; split_conj; apply Hext; assumption.
    + intros j1 j2 id0 H. destruct (hcw_pi Hw H) as [d1 [b1 [Hd1 [Hb1 Hid]]]].
      exists d1, b1; split_conj; apply Hext; assumption.
    + intros j1 j2 j3 id0 H. destruct (hcw_let Hw H) as [t1 [v1 [b1 [Ht1 [Hv1 [Hb1 Hid]]]]]].
      exists t1, v1, b1; split_conj; apply Hext; assumption.
    + intros k id0 ec H. destruct (hcw_bvar Hw H) as [i0 [Hk [Hid [Hdg [He0 Hc]]]]].
      exists i0; split_conj; try assumption; [apply Hext; exact Hid | eapply c_wf_mono; eassumption].
    + intros h b1 ec id0 H Hin. destruct (hcw_other Hw H Hin) as [e0 [Hid [Heq Hc]]].
      exists e0; split_conj; try assumption; [apply Hext; exact Hid | eapply c_wf_mono; eassumption].
Qed.

Lemma hc_mk_pi_ids_sound amap hc n bi d b idd idb d0 b0 :
  hc_wf amap hc ->
  c_wf amap d -> c_wf amap b ->
  amap idd = Some d0 -> expr_eqb (c_erase d) d0 = true ->
  amap idb = Some b0 -> expr_eqb (c_erase b) b0 = true ->
  let '(e', id, hc') := hc_mk_pi_ids n bi d b idd idb hc in
  exists amap',
    amap_extends amap amap' /\
    hc_wf amap' hc' /\
    amap' id = Some (EPi NameAnon BDefault d0 b0) /\
    ce_dag e' = Some id /\
    expr_eqb (c_erase e') (EPi NameAnon BDefault d0 b0) = true /\
    expr_eqb (c_erase e') (EPi n bi (c_erase d) (c_erase b)) = true /\
    c_wf amap' e'.
Proof.
  intros Hw Hwd Hwb Hidd Hdeq Hidb Hbeq.
  unfold hc_mk_pi_ids.
  assert (Heq_db : expr_eqb (EPi n bi (c_erase d) (c_erase b)) (EPi NameAnon BDefault d0 b0) = true)
    by (simpl; rewrite Hdeq, Hbeq; reflexivity).
  destruct (pmap2_find idd idb (hc_pi_tbl hc)) as [id|] eqn:Ef.
  - destruct (hcw_pi Hw Ef) as [d1 [b1 [Hd1 [Hb1 Hid]]]].
    rewrite Hidd in Hd1; inversion Hd1; subst d1.
    rewrite Hidb in Hb1; inversion Hb1; subst b1.
    exists amap. split_conj; try apply amap_extends_refl; try exact Hw; try exact Hid;
      try reflexivity; try exact Heq_db; try apply expr_eqb_refl.
    eapply c_wf_tag_dag; [apply c_wf_mk_cpi; assumption | exact Hid | exact Heq_db].
  - set (id := hc_next_id hc).
    set (amap' := amap_set amap id (EPi NameAnon BDefault d0 b0)).
    assert (Hext : amap_extends amap amap') by (apply amap_set_extends, amap_fresh_none, (hcw_fresh Hw)).
    assert (Hfr' : amap_fresh_bound amap' (Pos.succ id)) by (apply amap_fresh_set, (hcw_fresh Hw)).
    assert (Hwe' : c_wf amap' (c_tag_dag id (mk_cpi n bi d b))).
    { eapply c_wf_tag_dag; [apply c_wf_mk_cpi; eapply c_wf_mono; eassumption | apply amap_set_eq | exact Heq_db]. }
    exists amap'. split_conj; try exact Hext; try apply amap_set_eq; try reflexivity;
      try exact Heq_db; try apply expr_eqb_refl; try exact Hwe'.
    constructor; simpl.
    + exact Hfr'.
    + intros idf ida id0 ec H. destruct (hcw_app Hw H) as [f0 [a0 [Hf [Ha [Hid [Hdg [Heq Hc]]]]]]].
      exists f0, a0; split_conj; try assumption; try (apply Hext; assumption); eapply c_wf_mono; eassumption.
    + intros j1 j2 id0 H. destruct (hcw_lam Hw H) as [d1 [b1 [Hd1 [Hb1 Hid]]]].
      exists d1, b1; split_conj; apply Hext; assumption.
    + intros j1 j2 id0 H.
      destruct (Pos.eq_dec j1 idd) as [->|H1]; [destruct (Pos.eq_dec j2 idb) as [->|H2] |].
      * rewrite pmap2_find_add_eq in H; inversion H; subst id0.
        exists d0, b0; split_conj; [apply Hext; exact Hidd | apply Hext; exact Hidb | apply amap_set_eq].
      * rewrite pmap2_find_add_neq in H by (right; exact H2).
        destruct (hcw_pi Hw H) as [d1 [b1 [Hd1 [Hb1 Hid]]]].
        exists d1, b1; split_conj; apply Hext; assumption.
      * rewrite pmap2_find_add_neq in H by (left; exact H1).
        destruct (hcw_pi Hw H) as [d1 [b1 [Hd1 [Hb1 Hid]]]].
        exists d1, b1; split_conj; apply Hext; assumption.
    + intros j1 j2 j3 id0 H. destruct (hcw_let Hw H) as [t1 [v1 [b1 [Ht1 [Hv1 [Hb1 Hid]]]]]].
      exists t1, v1, b1; split_conj; apply Hext; assumption.
    + intros k id0 ec H. destruct (hcw_bvar Hw H) as [i0 [Hk [Hid [Hdg [He0 Hc]]]]].
      exists i0; split_conj; try assumption; [apply Hext; exact Hid | eapply c_wf_mono; eassumption].
    + intros h b1 ec id0 H Hin. destruct (hcw_other Hw H Hin) as [e0 [Hid [Heq Hc]]].
      exists e0; split_conj; try assumption; [apply Hext; exact Hid | eapply c_wf_mono; eassumption].
Qed.

Lemma hc_mk_let_ids_sound amap hc n t v b nd idt idv idb t0 v0 b0 :
  hc_wf amap hc ->
  c_wf amap t -> c_wf amap v -> c_wf amap b ->
  amap idt = Some t0 -> expr_eqb (c_erase t) t0 = true ->
  amap idv = Some v0 -> expr_eqb (c_erase v) v0 = true ->
  amap idb = Some b0 -> expr_eqb (c_erase b) b0 = true ->
  let '(e', id, hc') := hc_mk_let_ids n t v b nd idt idv idb hc in
  exists amap',
    amap_extends amap amap' /\
    hc_wf amap' hc' /\
    amap' id = Some (ELet NameAnon t0 v0 b0 false) /\
    ce_dag e' = Some id /\
    expr_eqb (c_erase e') (ELet NameAnon t0 v0 b0 false) = true /\
    expr_eqb (c_erase e') (ELet n (c_erase t) (c_erase v) (c_erase b) nd) = true /\
    c_wf amap' e'.
Proof.
  intros Hw Hwt Hwv Hwb Hidt Hteq Hidv Hveq Hidb Hbeq.
  unfold hc_mk_let_ids.
  assert (Heq_l : expr_eqb (ELet n (c_erase t) (c_erase v) (c_erase b) nd)
                           (ELet NameAnon t0 v0 b0 false) = true)
    by (simpl; rewrite Hteq, Hveq, Hbeq; reflexivity).
  destruct (pmap3_find idt idv idb (hc_let_tbl hc)) as [id|] eqn:Ef.
  - destruct (hcw_let Hw Ef) as [t1 [v1 [b1 [Ht1 [Hv1 [Hb1 Hid]]]]]].
    rewrite Hidt in Ht1; inversion Ht1; subst t1.
    rewrite Hidv in Hv1; inversion Hv1; subst v1.
    rewrite Hidb in Hb1; inversion Hb1; subst b1.
    exists amap. split_conj; try apply amap_extends_refl; try exact Hw; try exact Hid;
      try reflexivity; try exact Heq_l; try apply expr_eqb_refl.
    eapply c_wf_tag_dag; [apply c_wf_mk_clet; assumption | exact Hid | exact Heq_l].
  - set (id := hc_next_id hc).
    set (amap' := amap_set amap id (ELet NameAnon t0 v0 b0 false)).
    assert (Hext : amap_extends amap amap') by (apply amap_set_extends, amap_fresh_none, (hcw_fresh Hw)).
    assert (Hfr' : amap_fresh_bound amap' (Pos.succ id)) by (apply amap_fresh_set, (hcw_fresh Hw)).
    assert (Hwe' : c_wf amap' (c_tag_dag id (mk_clet n t v b nd))).
    { eapply c_wf_tag_dag; [apply c_wf_mk_clet; eapply c_wf_mono; eassumption | apply amap_set_eq | exact Heq_l]. }
    exists amap'. split_conj; try exact Hext; try apply amap_set_eq; try reflexivity;
      try exact Heq_l; try apply expr_eqb_refl; try exact Hwe'.
    constructor; simpl.
    + exact Hfr'.
    + intros idf ida id0 ec H. destruct (hcw_app Hw H) as [f0 [a0 [Hf [Ha [Hid [Hdg [Heq Hc]]]]]]].
      exists f0, a0; split_conj; try assumption; try (apply Hext; assumption); eapply c_wf_mono; eassumption.
    + intros j1 j2 id0 H. destruct (hcw_lam Hw H) as [d1 [b1 [Hd1 [Hb1 Hid]]]].
      exists d1, b1; split_conj; apply Hext; assumption.
    + intros j1 j2 id0 H. destruct (hcw_pi Hw H) as [d1 [b1 [Hd1 [Hb1 Hid]]]].
      exists d1, b1; split_conj; apply Hext; assumption.
    + intros j1 j2 j3 id0 H.
      destruct (Pos.eq_dec j1 idt) as [->|H1];
        [destruct (Pos.eq_dec j2 idv) as [->|H2]; [destruct (Pos.eq_dec j3 idb) as [->|H3] |] |].
      * rewrite pmap3_find_add_eq in H; inversion H; subst id0.
        exists t0, v0, b0; split_conj; [apply Hext; exact Hidt | apply Hext; exact Hidv | apply Hext; exact Hidb | apply amap_set_eq].
      * rewrite pmap3_find_add_neq in H by (right; right; exact H3).
        destruct (hcw_let Hw H) as [t1 [v1 [b1 [Ht1 [Hv1 [Hb1 Hid]]]]]].
        exists t1, v1, b1; split_conj; apply Hext; assumption.
      * rewrite pmap3_find_add_neq in H by (right; left; exact H2).
        destruct (hcw_let Hw H) as [t1 [v1 [b1 [Ht1 [Hv1 [Hb1 Hid]]]]]].
        exists t1, v1, b1; split_conj; apply Hext; assumption.
      * rewrite pmap3_find_add_neq in H by (left; exact H1).
        destruct (hcw_let Hw H) as [t1 [v1 [b1 [Ht1 [Hv1 [Hb1 Hid]]]]]].
        exists t1, v1, b1; split_conj; apply Hext; assumption.
    + intros k id0 ec H. destruct (hcw_bvar Hw H) as [i0 [Hk [Hid [Hdg [He0 Hc]]]]].
      exists i0; split_conj; try assumption; [apply Hext; exact Hid | eapply c_wf_mono; eassumption].
    + intros h b1 ec id0 H Hin. destruct (hcw_other Hw H Hin) as [e0 [Hid [Heq Hc]]].
      exists e0; split_conj; try assumption; [apply Hext; exact Hid | eapply c_wf_mono; eassumption].
Qed.

Lemma hc_intern_sound e : forall amap hc,
  hc_wf amap hc ->
  c_wf amap e ->
  let '(e', id, hc') := hc_intern e hc in
  exists amap' e0,
    amap_extends amap amap' /\
    hc_wf amap' hc' /\
    amap' id = Some e0 /\
    ce_dag e' = Some id /\
    expr_eqb (c_erase e') (c_erase e) = true /\
    expr_eqb (c_erase e') e0 = true /\
    c_wf amap' e'.
Proof.
  induction e; intros amap hc Hw Hwe; cbn [hc_intern];
    destruct (ce_dag _) as [id|] eqn:Edag;
    try (destruct (proj1 (proj2 (proj2 (proj2 Hwe))) id Edag) as [e0 [Hid Heq0]];
         exists amap, e0; split_conj;
         [apply amap_extends_refl | exact Hw | exact Hid | exact Edag | apply expr_eqb_refl | exact Heq0 | exact Hwe]).
  - (* CBVar *)
    pose proof (hc_intern_bvar_sound n Hw) as Hb.
    destruct (hc_intern_bvar n hc) as [[e' id] hc'].
    destruct Hb as [amap' [Hext [Hw' [Hid [Hdg [He Hwe']]]]]].
    exists amap', (EBVar n); split_conj; try assumption; rewrite He; apply expr_eqb_refl.
  - (* CFVar *) exact (hc_intern_other_sound Hw Hwe).
  - (* CMVar *) exact (hc_intern_other_sound Hw Hwe).
  - (* CSort *) exact (hc_intern_other_sound Hw Hwe).
  - (* CConst *) exact (hc_intern_other_sound Hw Hwe).
  - (* CApp *)
    destruct Hwe as [[_ [Hl1 Hl2]] [[_ [Hf1 Hf2]] [[_ [Hp1 Hp2]] [_ [Hd1 Hd2]]]]].
    assert (Hw1 : c_wf amap e1) by (repeat split; assumption).
    assert (Hw2 : c_wf amap e2) by (repeat split; assumption).
    specialize (IHe1 amap hc Hw Hw1).
    destruct (hc_intern e1 hc) as [[f' idf] hc1].
    destruct IHe1 as [a1 [f0 [Hext1 [Hhc1 [Hidf [Hdf [Hfeq1 [Hfeq0 Hwf']]]]]]]].
    specialize (IHe2 a1 hc1 Hhc1 (c_wf_mono Hext1 Hw2)).
    destruct (hc_intern e2 hc1) as [[a' ida] hc2].
    destruct IHe2 as [a2 [a0 [Hext2 [Hhc2 [Hida [Hda [Haeq1 [Haeq0 Hwa']]]]]]]].
    pose proof (hc_mk_app_ids_sound Hhc2 (c_wf_mono Hext2 Hwf') Hwa'
                  (Hext2 _ _ Hidf) Hfeq0 Hida Haeq0) as Happ.
    destruct (hc_mk_app_ids f' a' idf ida hc2) as [[e' id] hc3].
    destruct Happ as [a3 [Hext3 [Hhc3 [Hid [Hde [He0 [Hefa Hwe']]]]]]].
    exists a3, (EApp f0 a0). split_conj;
      [ eapply amap_extends_trans; [exact Hext1 | eapply amap_extends_trans; eassumption]
      | exact Hhc3 | exact Hid | exact Hde
      | eapply expr_eqb_trans; [exact Hefa | simpl; rewrite Hfeq1, Haeq1; reflexivity]
      | exact He0 | exact Hwe' ].
  - (* CLam *)
    destruct Hwe as [[_ [Hl1 Hl2]] [[_ [Hf1 Hf2]] [[_ [Hp1 Hp2]] [_ [Hd1 Hd2]]]]].
    assert (Hw1 : c_wf amap e1) by (repeat split; assumption).
    assert (Hw2 : c_wf amap e2) by (repeat split; assumption).
    specialize (IHe1 amap hc Hw Hw1).
    destruct (hc_intern e1 hc) as [[d' idd] hc1].
    destruct IHe1 as [a1 [d0 [Hext1 [Hhc1 [Hidd [Hdd [Hdeq1 [Hdeq0 Hwd']]]]]]]].
    specialize (IHe2 a1 hc1 Hhc1 (c_wf_mono Hext1 Hw2)).
    destruct (hc_intern e2 hc1) as [[b' idb] hc2].
    destruct IHe2 as [a2 [b0 [Hext2 [Hhc2 [Hidb [Hdb [Hbeq1 [Hbeq0 Hwb']]]]]]]].
    pose proof (hc_mk_lam_ids_sound n b Hhc2 (c_wf_mono Hext2 Hwd') Hwb'
                  (Hext2 _ _ Hidd) Hdeq0 Hidb Hbeq0) as Hlam.
    destruct (hc_mk_lam_ids n b d' b' idd idb hc2) as [[e' id] hc3].
    destruct Hlam as [a3 [Hext3 [Hhc3 [Hid [Hde [He0 [Hed Hwe']]]]]]].
    exists a3, (ELam NameAnon BDefault d0 b0). split_conj;
      [ eapply amap_extends_trans; [exact Hext1 | eapply amap_extends_trans; eassumption]
      | exact Hhc3 | exact Hid | exact Hde
      | eapply expr_eqb_trans; [exact Hed | simpl; rewrite Hdeq1, Hbeq1; reflexivity]
      | exact He0 | exact Hwe' ].
  - (* CPi *)
    destruct Hwe as [[_ [Hl1 Hl2]] [[_ [Hf1 Hf2]] [[_ [Hp1 Hp2]] [_ [Hd1 Hd2]]]]].
    assert (Hw1 : c_wf amap e1) by (repeat split; assumption).
    assert (Hw2 : c_wf amap e2) by (repeat split; assumption).
    specialize (IHe1 amap hc Hw Hw1).
    destruct (hc_intern e1 hc) as [[d' idd] hc1].
    destruct IHe1 as [a1 [d0 [Hext1 [Hhc1 [Hidd [Hdd [Hdeq1 [Hdeq0 Hwd']]]]]]]].
    specialize (IHe2 a1 hc1 Hhc1 (c_wf_mono Hext1 Hw2)).
    destruct (hc_intern e2 hc1) as [[b' idb] hc2].
    destruct IHe2 as [a2 [b0 [Hext2 [Hhc2 [Hidb [Hdb [Hbeq1 [Hbeq0 Hwb']]]]]]]].
    pose proof (hc_mk_pi_ids_sound n b Hhc2 (c_wf_mono Hext2 Hwd') Hwb'
                  (Hext2 _ _ Hidd) Hdeq0 Hidb Hbeq0) as Hpi.
    destruct (hc_mk_pi_ids n b d' b' idd idb hc2) as [[e' id] hc3].
    destruct Hpi as [a3 [Hext3 [Hhc3 [Hid [Hde [He0 [Hed Hwe']]]]]]].
    exists a3, (EPi NameAnon BDefault d0 b0). split_conj;
      [ eapply amap_extends_trans; [exact Hext1 | eapply amap_extends_trans; eassumption]
      | exact Hhc3 | exact Hid | exact Hde
      | eapply expr_eqb_trans; [exact Hed | simpl; rewrite Hdeq1, Hbeq1; reflexivity]
      | exact He0 | exact Hwe' ].
  - (* CLet *)
    destruct Hwe as [[_ [Hl1 [Hl2 Hl3]]] [[_ [Hf1 [Hf2 Hf3]]] [[_ [Hp1 [Hp2 Hp3]]] [_ [Hd1 [Hd2 Hd3]]]]]].
    assert (Hw1 : c_wf amap e1) by (repeat split; assumption).
    assert (Hw2 : c_wf amap e2) by (repeat split; assumption).
    assert (Hw3 : c_wf amap e3) by (repeat split; assumption).
    specialize (IHe1 amap hc Hw Hw1).
    destruct (hc_intern e1 hc) as [[t' idt] hc1].
    destruct IHe1 as [a1 [t0 [Hext1 [Hhc1 [Hidt [Hdt [Hteq1 [Hteq0 Hwt']]]]]]]].
    specialize (IHe2 a1 hc1 Hhc1 (c_wf_mono Hext1 Hw2)).
    destruct (hc_intern e2 hc1) as [[v' idv] hc2].
    destruct IHe2 as [a2 [v0 [Hext2 [Hhc2 [Hidv [Hdv [Hveq1 [Hveq0 Hwv']]]]]]]].
    specialize (IHe3 a2 hc2 Hhc2 (c_wf_mono (amap_extends_trans Hext1 Hext2) Hw3)).
    destruct (hc_intern e3 hc2) as [[b' idb] hc3].
    destruct IHe3 as [a3 [b0 [Hext3 [Hhc3 [Hidb [Hdb [Hbeq1 [Hbeq0 Hwb']]]]]]]].
    pose proof (hc_mk_let_ids_sound n b Hhc3
                  (c_wf_mono (amap_extends_trans Hext2 Hext3) Hwt')
                  (c_wf_mono Hext3 Hwv') Hwb'
                  (Hext3 _ _ (Hext2 _ _ Hidt)) Hteq0
                  (Hext3 _ _ Hidv) Hveq0 Hidb Hbeq0) as Hlet.
    destruct (hc_mk_let_ids n t' v' b' b idt idv idb hc3) as [[e' id] hc4].
    destruct Hlet as [a4 [Hext4 [Hhc4 [Hid [Hde [He0 [Hel Hwe']]]]]]].
    exists a4, (ELet NameAnon t0 v0 b0 false). split_conj;
      [ eapply amap_extends_trans; [exact Hext1 | eapply amap_extends_trans; [exact Hext2 | eapply amap_extends_trans; eassumption]]
      | exact Hhc4 | exact Hid | exact Hde
      | eapply expr_eqb_trans; [exact Hel | simpl; rewrite Hteq1, Hveq1, Hbeq1; reflexivity]
      | exact He0 | exact Hwe' ].
  - (* CProj *)
    destruct Hwe as [[_ Hl1] [[_ Hf1] [[_ Hp1] [_ Hd1]]]].
    assert (Hw1 : c_wf amap e) by (repeat split; assumption).
    specialize (IHe amap hc Hw Hw1).
    destruct (hc_intern e hc) as [[a' ida] hc1].
    destruct IHe as [a1 [a0 [Hext1 [Hhc1 [Hida [Hda [Haeq1 [Haeq0 Hwa']]]]]]]].
    pose proof (hc_intern_other_sound Hhc1 (c_wf_mk_cproj n n0 Hwa')) as Ho.
    destruct (hc_intern_other (mk_cproj n n0 a') hc1) as [[e' id] hc2].
    destruct Ho as [a2 [e0 [Hext2 [Hhc2 [Hid [Hde [Heq1 [Heq0 Hwe']]]]]]]].
    exists a2, e0. split_conj;
      [ eapply amap_extends_trans; eassumption
      | exact Hhc2 | exact Hid | exact Hde
      | eapply expr_eqb_trans; [exact Heq1 | simpl; rewrite name_eqb_refl, Nat.eqb_refl, Haeq1; reflexivity]
      | exact Heq0 | exact Hwe' ].
  - (* CMData *)
    destruct Hwe as [[_ Hl1] [[_ Hf1] [[_ Hp1] [_ Hd1]]]].
    assert (Hw1 : c_wf amap e) by (repeat split; assumption).
    specialize (IHe amap hc Hw Hw1).
    destruct (hc_intern e hc) as [[a' ida] hc1].
    destruct IHe as [a1 [a0 [Hext1 [Hhc1 [Hida [Hda [Haeq1 [Haeq0 Hwa']]]]]]]].
    pose proof (hc_intern_other_sound Hhc1 (c_wf_mk_cmdata Hwa')) as Ho.
    destruct (hc_intern_other (mk_cmdata a') hc1) as [[e' id] hc2].
    destruct Ho as [a2 [e0 [Hext2 [Hhc2 [Hid [Hde [Heq1 [Heq0 Hwe']]]]]]]].
    exists a2, e0. split_conj;
      [ eapply amap_extends_trans; eassumption
      | exact Hhc2 | exact Hid | exact Hde
      | eapply expr_eqb_trans; [exact Heq1 | simpl; exact Haeq1]
      | exact Heq0 | exact Hwe' ].
  - (* CLit *) exact (hc_intern_other_sound Hw Hwe).
Qed.

Lemma hc_of_expr_sound nat_r str_r e : forall amap hc,
  hc_wf amap hc ->
  let '(ce, hc') := hc_of_expr nat_r str_r e hc in
  exists amap',
    amap_extends amap amap' /\
    hc_wf amap' hc' /\
    expr_eqb (c_erase ce) e = true /\
    c_wf amap' ce.
Proof.
  induction e; intros amap hc Hw; simpl.
  - pose proof (hc_intern_bvar_sound n Hw) as Hb.
    destruct (hc_intern_bvar n hc) as [[r id] hc'].
    destruct Hb as [a1 [Hext [Hhc [Hid [Hdg [He Hwr]]]]]].
    exists a1; split_conj; try assumption; rewrite He; apply expr_eqb_refl.
  - unfold hc_leaf. pose proof (hc_intern_other_sound Hw (c_wf_mk_cfvar amap n)) as Ho.
    destruct (hc_intern_other (mk_cfvar n) hc) as [[r id] hc'].
    destruct Ho as [a1 [e0 [Hext [Hhc [_ [_ [Heq [_ Hwr]]]]]]]].
    exists a1; split_conj; assumption.
  - unfold hc_leaf. pose proof (hc_intern_other_sound Hw (c_wf_mk_cmvar amap n)) as Ho.
    destruct (hc_intern_other (mk_cmvar n) hc) as [[r id] hc'].
    destruct Ho as [a1 [e0 [Hext [Hhc [_ [_ [Heq [_ Hwr]]]]]]]].
    exists a1; split_conj; assumption.
  - unfold hc_leaf. pose proof (hc_intern_other_sound Hw (c_wf_mk_csort amap l)) as Ho.
    destruct (hc_intern_other (mk_csort l) hc) as [[r id] hc'].
    destruct Ho as [a1 [e0 [Hext [Hhc [_ [_ [Heq [_ Hwr]]]]]]]].
    exists a1; split_conj; assumption.
  - unfold hc_leaf. pose proof (hc_intern_other_sound Hw (c_wf_mk_cconst amap n l)) as Ho.
    destruct (hc_intern_other (mk_cconst n l) hc) as [[r id] hc'].
    destruct Ho as [a1 [e0 [Hext [Hhc [_ [_ [Heq [_ Hwr]]]]]]]].
    exists a1; split_conj; assumption.
  - specialize (IHe1 amap hc Hw). destruct (hc_of_expr nat_r str_r e1 hc) as [f' hc1].
    destruct IHe1 as [a1 [Hext1 [Hhc1 [Hfeq Hwf']]]].
    specialize (IHe2 a1 hc1 Hhc1). destruct (hc_of_expr nat_r str_r e2 hc1) as [a' hc2].
    destruct IHe2 as [a2 [Hext2 [Hhc2 [Haeq Hwa']]]].
    unfold hc_app.
    pose proof (hc_intern_sound Hhc2 (c_wf_mono Hext2 Hwf')) as Hi1.
    destruct (hc_intern f' hc2) as [[f'' idf] hc3].
    destruct Hi1 as [a3 [f0 [Hext3 [Hhc3 [Hidf [_ [Hf1 [Hf0 Hwf'']]]]]]]].
    pose proof (hc_intern_sound Hhc3 (c_wf_mono Hext3 Hwa')) as Hi2.
    destruct (hc_intern a' hc3) as [[a'' ida] hc4].
    destruct Hi2 as [a4 [a0 [Hext4 [Hhc4 [Hida [_ [Ha1 [Ha0 Hwa'']]]]]]]].
    pose proof (hc_mk_app_ids_sound Hhc4 (c_wf_mono Hext4 Hwf'') Hwa''
                  (Hext4 _ _ Hidf) Hf0 Hida Ha0) as Happ.
    destruct (hc_mk_app_ids f'' a'' idf ida hc4) as [[r id] hc5].
    destruct Happ as [a5 [Hext5 [Hhc5 [_ [_ [_ [Hreq Hwr]]]]]]].
    exists a5. split_conj;
      [ eapply amap_extends_trans; [exact Hext1 | eapply amap_extends_trans; [exact Hext2 | eapply amap_extends_trans; [exact Hext3 | eapply amap_extends_trans; eassumption]]]
      | exact Hhc5
      | eapply expr_eqb_trans; [exact Hreq | simpl; rewrite andb_true_iff; split; [eapply expr_eqb_trans; [exact Hf1 | exact Hfeq] | eapply expr_eqb_trans; [exact Ha1 | exact Haeq]]]
      | exact Hwr ].
  - specialize (IHe1 amap hc Hw). destruct (hc_of_expr nat_r str_r e1 hc) as [d' hc1].
    destruct IHe1 as [a1 [Hext1 [Hhc1 [Hdeq Hwd']]]].
    specialize (IHe2 a1 hc1 Hhc1). destruct (hc_of_expr nat_r str_r e2 hc1) as [b' hc2].
    destruct IHe2 as [a2 [Hext2 [Hhc2 [Hbeq Hwb']]]].
    unfold hc_lam.
    pose proof (hc_intern_sound Hhc2 (c_wf_mono Hext2 Hwd')) as Hi1.
    destruct (hc_intern d' hc2) as [[d'' idd] hc3].
    destruct Hi1 as [a3 [d0 [Hext3 [Hhc3 [Hidd [_ [Hd1 [Hd0 Hwd'']]]]]]]].
    pose proof (hc_intern_sound Hhc3 (c_wf_mono Hext3 Hwb')) as Hi2.
    destruct (hc_intern b' hc3) as [[b'' idb] hc4].
    destruct Hi2 as [a4 [b0 [Hext4 [Hhc4 [Hidb [_ [Hb1 [Hb0 Hwb'']]]]]]]].
    pose proof (hc_mk_lam_ids_sound n b Hhc4 (c_wf_mono Hext4 Hwd'') Hwb''
                  (Hext4 _ _ Hidd) Hd0 Hidb Hb0) as Hlam.
    destruct (hc_mk_lam_ids n b d'' b'' idd idb hc4) as [[r id] hc5].
    destruct Hlam as [a5 [Hext5 [Hhc5 [_ [_ [_ [Hreq Hwr]]]]]]].
    exists a5. split_conj;
      [ eapply amap_extends_trans; [exact Hext1 | eapply amap_extends_trans; [exact Hext2 | eapply amap_extends_trans; [exact Hext3 | eapply amap_extends_trans; eassumption]]]
      | exact Hhc5
      | eapply expr_eqb_trans; [exact Hreq | simpl; rewrite andb_true_iff; split; [eapply expr_eqb_trans; [exact Hd1 | exact Hdeq] | eapply expr_eqb_trans; [exact Hb1 | exact Hbeq]]]
      | exact Hwr ].
  - specialize (IHe1 amap hc Hw). destruct (hc_of_expr nat_r str_r e1 hc) as [d' hc1].
    destruct IHe1 as [a1 [Hext1 [Hhc1 [Hdeq Hwd']]]].
    specialize (IHe2 a1 hc1 Hhc1). destruct (hc_of_expr nat_r str_r e2 hc1) as [b' hc2].
    destruct IHe2 as [a2 [Hext2 [Hhc2 [Hbeq Hwb']]]].
    unfold hc_pi.
    pose proof (hc_intern_sound Hhc2 (c_wf_mono Hext2 Hwd')) as Hi1.
    destruct (hc_intern d' hc2) as [[d'' idd] hc3].
    destruct Hi1 as [a3 [d0 [Hext3 [Hhc3 [Hidd [_ [Hd1 [Hd0 Hwd'']]]]]]]].
    pose proof (hc_intern_sound Hhc3 (c_wf_mono Hext3 Hwb')) as Hi2.
    destruct (hc_intern b' hc3) as [[b'' idb] hc4].
    destruct Hi2 as [a4 [b0 [Hext4 [Hhc4 [Hidb [_ [Hb1 [Hb0 Hwb'']]]]]]]].
    pose proof (hc_mk_pi_ids_sound n b Hhc4 (c_wf_mono Hext4 Hwd'') Hwb''
                  (Hext4 _ _ Hidd) Hd0 Hidb Hb0) as Hpi.
    destruct (hc_mk_pi_ids n b d'' b'' idd idb hc4) as [[r id] hc5].
    destruct Hpi as [a5 [Hext5 [Hhc5 [_ [_ [_ [Hreq Hwr]]]]]]].
    exists a5. split_conj;
      [ eapply amap_extends_trans; [exact Hext1 | eapply amap_extends_trans; [exact Hext2 | eapply amap_extends_trans; [exact Hext3 | eapply amap_extends_trans; eassumption]]]
      | exact Hhc5
      | eapply expr_eqb_trans; [exact Hreq | simpl; rewrite andb_true_iff; split; [eapply expr_eqb_trans; [exact Hd1 | exact Hdeq] | eapply expr_eqb_trans; [exact Hb1 | exact Hbeq]]]
      | exact Hwr ].
  - specialize (IHe1 amap hc Hw). destruct (hc_of_expr nat_r str_r e1 hc) as [t' hc1].
    destruct IHe1 as [a1 [Hext1 [Hhc1 [Hteq Hwt']]]].
    specialize (IHe2 a1 hc1 Hhc1). destruct (hc_of_expr nat_r str_r e2 hc1) as [v' hc2].
    destruct IHe2 as [a2 [Hext2 [Hhc2 [Hveq Hwv']]]].
    specialize (IHe3 a2 hc2 Hhc2). destruct (hc_of_expr nat_r str_r e3 hc2) as [b' hc3].
    destruct IHe3 as [a3 [Hext3 [Hhc3 [Hbeq Hwb']]]].
    unfold hc_let.
    pose proof (hc_intern_sound Hhc3 (c_wf_mono (amap_extends_trans Hext2 Hext3) Hwt')) as Hi1.
    destruct (hc_intern t' hc3) as [[t'' idt] hc4].
    destruct Hi1 as [a4 [t0 [Hext4 [Hhc4 [Hidt [_ [Ht1 [Ht0 Hwt'']]]]]]]].
    pose proof (hc_intern_sound Hhc4 (c_wf_mono (amap_extends_trans Hext3 Hext4) Hwv')) as Hi2.
    destruct (hc_intern v' hc4) as [[v'' idv] hc5].
    destruct Hi2 as [a5 [v0 [Hext5 [Hhc5 [Hidv [_ [Hv1 [Hv0 Hwv'']]]]]]]].
    pose proof (hc_intern_sound Hhc5 (c_wf_mono (amap_extends_trans Hext4 Hext5) Hwb')) as Hi3.
    destruct (hc_intern b' hc5) as [[b'' idb] hc6].
    destruct Hi3 as [a6 [b0 [Hext6 [Hhc6 [Hidb [_ [Hb1 [Hb0 Hwb'']]]]]]]].
    pose proof (hc_mk_let_ids_sound n b Hhc6
                  (c_wf_mono (amap_extends_trans Hext5 Hext6) Hwt'')
                  (c_wf_mono Hext6 Hwv'') Hwb''
                  (Hext6 _ _ (Hext5 _ _ Hidt)) Ht0
                  (Hext6 _ _ Hidv) Hv0 Hidb Hb0) as Hlet.
    destruct (hc_mk_let_ids n t'' v'' b'' b idt idv idb hc6) as [[r id] hc7].
    destruct Hlet as [a7 [Hext7 [Hhc7 [_ [_ [_ [Hreq Hwr]]]]]]].
    exists a7. split_conj;
      [ eapply amap_extends_trans; [exact Hext1 | eapply amap_extends_trans; [exact Hext2 | eapply amap_extends_trans; [exact Hext3 | eapply amap_extends_trans; [exact Hext4 | eapply amap_extends_trans; [exact Hext5 | eapply amap_extends_trans; eassumption]]]]]
      | exact Hhc7
      | eapply expr_eqb_trans; [exact Hreq | simpl; rewrite !andb_true_iff; split_conj; [eapply expr_eqb_trans; [exact Ht1 | exact Hteq] | eapply expr_eqb_trans; [exact Hv1 | exact Hveq] | eapply expr_eqb_trans; [exact Hb1 | exact Hbeq]]]
      | exact Hwr ].
  - unfold hc_leaf. pose proof (hc_intern_other_sound Hw (c_wf_mk_clit amap nat_r str_r l)) as Ho.
    destruct (hc_intern_other (mk_clit nat_r str_r l) hc) as [[r id] hc'].
    destruct Ho as [a1 [e0 [Hext [Hhc [_ [_ [Heq [_ Hwr]]]]]]]].
    exists a1; split_conj; assumption.
  - specialize (IHe amap hc Hw). destruct (hc_of_expr nat_r str_r e hc) as [a' hc1].
    destruct IHe as [a1 [Hext1 [Hhc1 [Haeq Hwa']]]].
    unfold hc_proj.
    pose proof (hc_intern_sound Hhc1 Hwa') as Hi.
    destruct (hc_intern a' hc1) as [[a'' ida] hc2].
    destruct Hi as [a2 [a0 [Hext2 [Hhc2 [_ [_ [Ha1 [_ Hwa'']]]]]]]].
    pose proof (hc_intern_other_sound Hhc2 (c_wf_mk_cproj n n0 Hwa'')) as Ho.
    destruct (hc_intern_other (mk_cproj n n0 a'') hc2) as [[r id] hc3].
    destruct Ho as [a3 [e0 [Hext3 [Hhc3 [_ [_ [Hreq [_ Hwr]]]]]]]].
    exists a3. split_conj;
      [ eapply amap_extends_trans; [exact Hext1 | eapply amap_extends_trans; eassumption]
      | exact Hhc3
      | eapply expr_eqb_trans; [exact Hreq | simpl; rewrite name_eqb_refl, Nat.eqb_refl; eapply expr_eqb_trans; [exact Ha1 | exact Haeq]]
      | exact Hwr ].
  - specialize (IHe amap hc Hw). destruct (hc_of_expr nat_r str_r e hc) as [a' hc1].
    destruct IHe as [a1 [Hext1 [Hhc1 [Haeq Hwa']]]].
    unfold hc_mdata.
    pose proof (hc_intern_sound Hhc1 Hwa') as Hi.
    destruct (hc_intern a' hc1) as [[a'' ida] hc2].
    destruct Hi as [a2 [a0 [Hext2 [Hhc2 [_ [_ [Ha1 [_ Hwa'']]]]]]]].
    pose proof (hc_intern_other_sound Hhc2 (c_wf_mk_cmdata Hwa'')) as Ho.
    destruct (hc_intern_other (mk_cmdata a'') hc2) as [[r id] hc3].
    destruct Ho as [a3 [e0 [Hext3 [Hhc3 [_ [_ [Hreq [_ Hwr]]]]]]]].
    exists a3. split_conj;
      [ eapply amap_extends_trans; [exact Hext1 | eapply amap_extends_trans; eassumption]
      | exact Hhc3
      | eapply expr_eqb_trans; [exact Hreq | simpl; eapply expr_eqb_trans; [exact Ha1 | exact Haeq]]
      | exact Hwr ].
Qed.

(* Arena correspondence: every id in carena matches arena_scope up to expr_eqb *)
Definition carena_matches (amap : positive -> option expr)
    (arena : dag_arena) (carena : c_arena_table) : Prop :=
  forall id ce,
    PositiveMap.find id carena = Some ce ->
    c_wf amap ce /\
    exists se,
      scope_ref (arena_scope arena) id = Accept se /\
      expr_eqb (c_erase ce) (scope_expr se) = true.

Lemma carena_matches_mono a1 a2 ar1 ar2 carena :
  amap_extends a1 a2 ->
  scope_extends (arena_scope ar1) (arena_scope ar2) ->
  carena_matches a1 ar1 carena ->
  carena_matches a2 ar2 carena.
Proof.
  intros Hext Hse Hm id ce Hf.
  destruct (Hm id ce Hf) as [Hwc [se [Hsr Heq]]].
  split; [eapply c_wf_mono; eassumption |].
  exists se. split; [eapply scope_ref_extends; eassumption | exact Heq].
Qed.

(* ========================================================================= *)
(* 4. Soundness of DAG-Memoized Lift / Subst / SubstMany / SubstLevels / Beta*)
(* ========================================================================= *)

Definition lift_memo_wf (amount : nat) (amap : positive -> option expr) (memo : c_dmemo2) : Prop :=
  forall ck eid v,
    pmap2_find ck eid memo = Some v ->
    c_wf amap v /\
    exists cutoff e0,
      ck = Pos.of_succ_nat cutoff /\
      amap eid = Some e0 /\
      expr_eqb (c_erase v) (lift amount cutoff e0) = true.

Lemma lift_memo_wf_mono amount a1 a2 memo :
  amap_extends a1 a2 -> lift_memo_wf amount a1 memo -> lift_memo_wf amount a2 memo.
Proof.
  intros Hext Hm ck eid v Hf.
  destruct (Hm ck eid v Hf) as [Hw [c [e0 [Hck [Ha Heq]]]]].
  split; [eapply c_wf_mono; eassumption |].
  exists c, e0; split_conj; [exact Hck | apply Hext; exact Ha | exact Heq].
Qed.

Lemma lift_memo_wf_add amount amap memo cutoff eid e0 v :
  lift_memo_wf amount amap memo ->
  c_wf amap v ->
  amap eid = Some e0 ->
  expr_eqb (c_erase v) (lift amount cutoff e0) = true ->
  lift_memo_wf amount amap (pmap2_add (Pos.of_succ_nat cutoff) eid v memo).
Proof.
  intros Hm Hwv Ha Heq ck j w Hf.
  destruct (Pos.eq_dec ck (Pos.of_succ_nat cutoff)) as [->|H1];
    [destruct (Pos.eq_dec j eid) as [->|H2] |].
  - rewrite pmap2_find_add_eq in Hf. inversion Hf; subst w.
    split; [exact Hwv | exists cutoff, e0; split_conj; try reflexivity; assumption].
  - rewrite pmap2_find_add_neq in Hf by (right; exact H2). apply Hm; exact Hf.
  - rewrite pmap2_find_add_neq in Hf by (left; exact H1). apply Hm; exact Hf.
Qed.

Lemma Pos_succ_of_succ_nat n : Pos.succ (Pos.of_succ_nat n) = Pos.of_succ_nat (S n).
Proof. reflexivity. Qed.

Lemma cm_lift_go_sound amount e : forall cutoff memo nid amap,
  amap_fresh_bound amap nid ->
  c_wf amap e ->
  lift_memo_wf amount amap memo ->
  let '(r, memo', nid') := cm_lift_go amount cutoff (Pos.of_succ_nat cutoff) e memo nid in
  exists amap',
    amap_extends amap amap' /\
    amap_fresh_bound amap' nid' /\
    Pos.le nid nid' /\
    c_wf amap' r /\
    lift_memo_wf amount amap' memo' /\
    expr_eqb (c_erase r) (lift amount cutoff (c_erase e)) = true.
Proof.
  induction e; intros cutoff memo nid amap Hfr Hwe Hm;
    cbn [cm_lift_go];
    destruct (ce_lbr _ <=? cutoff) eqn:Hle;
    try (apply Nat.leb_le in Hle; pose proof (c_lbr_wf_eq (proj1 Hwe)) as Hl;
         unfold ce_lbr in Hle; rewrite Hl in Hle;
         rewrite lift_noop_when_scoped by exact Hle;
         exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia; apply expr_eqb_refl).
  - (* CBVar *)
    destruct (cutoff <=? n) eqn:Hc; exists amap; split_conj; try assumption;
      try apply amap_extends_refl; try lia;
      try (apply c_wf_mk_cbvar); simpl; rewrite Hc; apply Nat.eqb_refl.
  - (* CFVar *) exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia; apply expr_eqb_refl.
  - (* CMVar *) exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia; apply expr_eqb_refl.
  - (* CSort *) exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia; apply expr_eqb_refl.
  - (* CConst *) exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia; apply expr_eqb_refl.
  - (* CApp *)
    pose proof Hwe as [[_ [Hl1 Hl2]] [[_ [Hf1 Hf2]] [[_ [Hp1 Hp2]] [Hd [Hd1 Hd2]]]]].
    assert (Hw1 : c_wf amap e1) by (repeat split; assumption).
    assert (Hw2 : c_wf amap e2) by (repeat split; assumption).
    assert (Hstep :
      let '(r, m', nid') :=
        let '(f', m1, n1) := cm_lift_go amount cutoff (Pos.of_succ_nat cutoff) e1 memo nid in
        let '(a', m2, n2) := cm_lift_go amount cutoff (Pos.of_succ_nat cutoff) e2 m1 n1 in
        if c_dag_same f' e1 && c_dag_same a' e2 then (CApp c e1 e2, m2, n2)
        else (c_tag_dag n2 (mk_capp f' a'), m2, Pos.succ n2) in
      exists amap',
        amap_extends amap amap' /\ amap_fresh_bound amap' nid' /\ Pos.le nid nid' /\
        c_wf amap' r /\ lift_memo_wf amount amap' m' /\
        expr_eqb (c_erase r) (EApp (lift amount cutoff (c_erase e1)) (lift amount cutoff (c_erase e2))) = true).
    { specialize (IHe1 cutoff memo nid amap Hfr Hw1 Hm).
      destruct (cm_lift_go amount cutoff (Pos.of_succ_nat cutoff) e1 memo nid) as [[f' m1] n1].
      destruct IHe1 as [a1 [Hext1 [Hfr1 [Hle1 [Hwf' [Hm1 Hfeq]]]]]].
      specialize (IHe2 cutoff m1 n1 a1 Hfr1 (c_wf_mono Hext1 Hw2) Hm1).
      destruct (cm_lift_go amount cutoff (Pos.of_succ_nat cutoff) e2 m1 n1) as [[a' m2] n2].
      destruct IHe2 as [a2 [Hext2 [Hfr2 [Hle2 [Hwa' [Hm2 Haeq]]]]]].
      destruct (c_dag_same f' e1 && c_dag_same a' e2) eqn:Esame.
      - apply andb_true_iff in Esame as [Es1 Es2].
        pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 (c_wf_mono Hext2 Hwf'))))
                      (proj2 (proj2 (proj2 (c_wf_mono (amap_extends_trans Hext1 Hext2) Hw1)))) Es1) as Ef.
        pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 Hwa')))
                      (proj2 (proj2 (proj2 (c_wf_mono (amap_extends_trans Hext1 Hext2) Hw2)))) Es2) as Ea.
        exists a2. split_conj;
          [ eapply amap_extends_trans; eassumption | exact Hfr2 | lia
          | eapply c_wf_mono; [exact (amap_extends_trans Hext1 Hext2) | exact Hwe]
          | exact Hm2
          | simpl; rewrite andb_true_iff; split; [eapply expr_eqb_trans; [apply expr_eqb_sym; exact Ef | exact Hfeq]
                                                 | eapply expr_eqb_trans; [apply expr_eqb_sym; exact Ea | exact Haeq]] ].
      - set (a3 := amap_set a2 n2 (EApp (c_erase f') (c_erase a'))).
        assert (Hext3 : amap_extends a2 a3) by (apply amap_set_extends, amap_fresh_none, Hfr2).
        exists a3. split_conj;
          [ eapply amap_extends_trans; [exact Hext1 | eapply amap_extends_trans; eassumption]
          | apply amap_fresh_set; exact Hfr2
          | lia
          | eapply c_wf_tag_dag; [apply c_wf_mk_capp; [eapply c_wf_mono; [exact (amap_extends_trans Hext2 Hext3) | exact Hwf'] | eapply c_wf_mono; eassumption] | apply amap_set_eq | apply expr_eqb_refl]
          | eapply lift_memo_wf_mono; eassumption
          | simpl; rewrite Hfeq, Haeq; reflexivity ]. }
    unfold ce_dag in *; cbn [c_meta] in *; destruct (cm_dag c) as [eid|] eqn:Edag; [| exact Hstep].
    destruct (pmap2_find (Pos.of_succ_nat cutoff) eid memo) as [v|] eqn:Efind.
    + destruct (Hm _ _ _ Efind) as [Hwv [c0 [e0 [Hck [Ha0 Heq0]]]]].
      assert (Hc0 : c0 = cutoff) by (apply Pos_of_succ_nat_inj; symmetry; exact Hck); subst c0.
      destruct (Hd eid eq_refl) as [e1' [Ha1 Heq1]].
      rewrite Ha0 in Ha1; inversion Ha1; subst e1'.
      exists amap. split_conj; try assumption; try apply amap_extends_refl; try lia.
      eapply expr_eqb_trans; [exact Heq0 | apply expr_eqb_lift, expr_eqb_sym; exact Heq1].
    + match type of Hstep with match ?X with _ => _ end => destruct X as [[r m'] nid'] end.
      destruct Hstep as [a3 [Hext3 [Hfr3 [Hle3 [Hwr [Hm3 Hreq]]]]]].
      destruct (Hd eid eq_refl) as [e0 [Ha0 Heq0]].
      exists a3. split_conj; try assumption.
      eapply lift_memo_wf_add; [exact Hm3 | exact Hwr | apply Hext3; exact Ha0 |].
      eapply expr_eqb_trans; [exact Hreq | exact (expr_eqb_lift amount cutoff Heq0)].
  - (* CLam *)
    pose proof Hwe as [[_ [Hl1 Hl2]] [[_ [Hf1 Hf2]] [[_ [Hp1 Hp2]] [Hd [Hd1 Hd2]]]]].
    assert (Hw1 : c_wf amap e1) by (repeat split; assumption).
    assert (Hw2 : c_wf amap e2) by (repeat split; assumption).
    rewrite Pos_succ_of_succ_nat.
    assert (Hstep :
      let '(r, m', nid') :=
        let '(d', m1, n1) := cm_lift_go amount cutoff (Pos.of_succ_nat cutoff) e1 memo nid in
        let '(b', m2, n2) := cm_lift_go amount (S cutoff) (Pos.of_succ_nat (S cutoff)) e2 m1 n1 in
        if c_dag_same d' e1 && c_dag_same b' e2 then (CLam c n b e1 e2, m2, n2)
        else (c_tag_dag n2 (mk_clam n b d' b'), m2, Pos.succ n2) in
      exists amap',
        amap_extends amap amap' /\ amap_fresh_bound amap' nid' /\ Pos.le nid nid' /\
        c_wf amap' r /\ lift_memo_wf amount amap' m' /\
        expr_eqb (c_erase r) (ELam n b (lift amount cutoff (c_erase e1)) (lift amount (S cutoff) (c_erase e2))) = true).
    { specialize (IHe1 cutoff memo nid amap Hfr Hw1 Hm).
      destruct (cm_lift_go amount cutoff (Pos.of_succ_nat cutoff) e1 memo nid) as [[d' m1] n1].
      destruct IHe1 as [a1 [Hext1 [Hfr1 [Hle1 [Hwd' [Hm1 Hdeq]]]]]].
      specialize (IHe2 (S cutoff) m1 n1 a1 Hfr1 (c_wf_mono Hext1 Hw2) Hm1).
      destruct (cm_lift_go amount (S cutoff) (Pos.of_succ_nat (S cutoff)) e2 m1 n1) as [[b' m2] n2].
      destruct IHe2 as [a2 [Hext2 [Hfr2 [Hle2 [Hwb' [Hm2 Hbeq]]]]]].
      destruct (c_dag_same d' e1 && c_dag_same b' e2) eqn:Esame.
      - apply andb_true_iff in Esame as [Es1 Es2].
        pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 (c_wf_mono Hext2 Hwd'))))
                      (proj2 (proj2 (proj2 (c_wf_mono (amap_extends_trans Hext1 Hext2) Hw1)))) Es1) as Ed.
        pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 Hwb')))
                      (proj2 (proj2 (proj2 (c_wf_mono (amap_extends_trans Hext1 Hext2) Hw2)))) Es2) as Eb.
        exists a2. split_conj;
          [ eapply amap_extends_trans; eassumption | exact Hfr2 | lia
          | eapply c_wf_mono; [exact (amap_extends_trans Hext1 Hext2) | exact Hwe]
          | exact Hm2
          | simpl; rewrite andb_true_iff; split; [eapply expr_eqb_trans; [apply expr_eqb_sym; exact Ed | exact Hdeq]
                                                 | eapply expr_eqb_trans; [apply expr_eqb_sym; exact Eb | exact Hbeq]] ].
      - set (a3 := amap_set a2 n2 (ELam n b (c_erase d') (c_erase b'))).
        assert (Hext3 : amap_extends a2 a3) by (apply amap_set_extends, amap_fresh_none, Hfr2).
        exists a3. split_conj;
          [ eapply amap_extends_trans; [exact Hext1 | eapply amap_extends_trans; eassumption]
          | apply amap_fresh_set; exact Hfr2 | lia
          | eapply c_wf_tag_dag; [apply c_wf_mk_clam; [eapply c_wf_mono; [exact (amap_extends_trans Hext2 Hext3) | exact Hwd'] | eapply c_wf_mono; eassumption] | apply amap_set_eq | apply expr_eqb_refl]
          | eapply lift_memo_wf_mono; eassumption
          | simpl; rewrite Hdeq, Hbeq; reflexivity ]. }
    unfold ce_dag in *; cbn [c_meta] in *; destruct (cm_dag c) as [eid|] eqn:Edag; [| exact Hstep].
    destruct (pmap2_find (Pos.of_succ_nat cutoff) eid memo) as [v|] eqn:Efind.
    + destruct (Hm _ _ _ Efind) as [Hwv [c0 [e0 [Hck [Ha0 Heq0]]]]].
      assert (Hc0 : c0 = cutoff) by (apply Pos_of_succ_nat_inj; symmetry; exact Hck); subst c0.
      destruct (Hd eid eq_refl) as [e1' [Ha1 Heq1]].
      rewrite Ha0 in Ha1; inversion Ha1; subst e1'.
      exists amap. split_conj; try assumption; try apply amap_extends_refl; try lia.
      eapply expr_eqb_trans; [exact Heq0 | apply expr_eqb_lift, expr_eqb_sym; exact Heq1].
    + match type of Hstep with match ?X with _ => _ end => destruct X as [[r m'] nid'] end.
      destruct Hstep as [a3 [Hext3 [Hfr3 [Hle3 [Hwr [Hm3 Hreq]]]]]].
      destruct (Hd eid eq_refl) as [e0 [Ha0 Heq0]].
      exists a3. split_conj; try assumption.
      eapply lift_memo_wf_add; [exact Hm3 | exact Hwr | apply Hext3; exact Ha0 |].
      eapply expr_eqb_trans; [exact Hreq | exact (expr_eqb_lift amount cutoff Heq0)].
  - (* CPi *)
    pose proof Hwe as [[_ [Hl1 Hl2]] [[_ [Hf1 Hf2]] [[_ [Hp1 Hp2]] [Hd [Hd1 Hd2]]]]].
    assert (Hw1 : c_wf amap e1) by (repeat split; assumption).
    assert (Hw2 : c_wf amap e2) by (repeat split; assumption).
    rewrite Pos_succ_of_succ_nat.
    assert (Hstep :
      let '(r, m', nid') :=
        let '(d', m1, n1) := cm_lift_go amount cutoff (Pos.of_succ_nat cutoff) e1 memo nid in
        let '(b', m2, n2) := cm_lift_go amount (S cutoff) (Pos.of_succ_nat (S cutoff)) e2 m1 n1 in
        if c_dag_same d' e1 && c_dag_same b' e2 then (CPi c n b e1 e2, m2, n2)
        else (c_tag_dag n2 (mk_cpi n b d' b'), m2, Pos.succ n2) in
      exists amap',
        amap_extends amap amap' /\ amap_fresh_bound amap' nid' /\ Pos.le nid nid' /\
        c_wf amap' r /\ lift_memo_wf amount amap' m' /\
        expr_eqb (c_erase r) (EPi n b (lift amount cutoff (c_erase e1)) (lift amount (S cutoff) (c_erase e2))) = true).
    { specialize (IHe1 cutoff memo nid amap Hfr Hw1 Hm).
      destruct (cm_lift_go amount cutoff (Pos.of_succ_nat cutoff) e1 memo nid) as [[d' m1] n1].
      destruct IHe1 as [a1 [Hext1 [Hfr1 [Hle1 [Hwd' [Hm1 Hdeq]]]]]].
      specialize (IHe2 (S cutoff) m1 n1 a1 Hfr1 (c_wf_mono Hext1 Hw2) Hm1).
      destruct (cm_lift_go amount (S cutoff) (Pos.of_succ_nat (S cutoff)) e2 m1 n1) as [[b' m2] n2].
      destruct IHe2 as [a2 [Hext2 [Hfr2 [Hle2 [Hwb' [Hm2 Hbeq]]]]]].
      destruct (c_dag_same d' e1 && c_dag_same b' e2) eqn:Esame.
      - apply andb_true_iff in Esame as [Es1 Es2].
        pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 (c_wf_mono Hext2 Hwd'))))
                      (proj2 (proj2 (proj2 (c_wf_mono (amap_extends_trans Hext1 Hext2) Hw1)))) Es1) as Ed.
        pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 Hwb')))
                      (proj2 (proj2 (proj2 (c_wf_mono (amap_extends_trans Hext1 Hext2) Hw2)))) Es2) as Eb.
        exists a2. split_conj;
          [ eapply amap_extends_trans; eassumption | exact Hfr2 | lia
          | eapply c_wf_mono; [exact (amap_extends_trans Hext1 Hext2) | exact Hwe]
          | exact Hm2
          | simpl; rewrite andb_true_iff; split; [eapply expr_eqb_trans; [apply expr_eqb_sym; exact Ed | exact Hdeq]
                                                 | eapply expr_eqb_trans; [apply expr_eqb_sym; exact Eb | exact Hbeq]] ].
      - set (a3 := amap_set a2 n2 (EPi n b (c_erase d') (c_erase b'))).
        assert (Hext3 : amap_extends a2 a3) by (apply amap_set_extends, amap_fresh_none, Hfr2).
        exists a3. split_conj;
          [ eapply amap_extends_trans; [exact Hext1 | eapply amap_extends_trans; eassumption]
          | apply amap_fresh_set; exact Hfr2 | lia
          | eapply c_wf_tag_dag; [apply c_wf_mk_cpi; [eapply c_wf_mono; [exact (amap_extends_trans Hext2 Hext3) | exact Hwd'] | eapply c_wf_mono; eassumption] | apply amap_set_eq | apply expr_eqb_refl]
          | eapply lift_memo_wf_mono; eassumption
          | simpl; rewrite Hdeq, Hbeq; reflexivity ]. }
    unfold ce_dag in *; cbn [c_meta] in *; destruct (cm_dag c) as [eid|] eqn:Edag; [| exact Hstep].
    destruct (pmap2_find (Pos.of_succ_nat cutoff) eid memo) as [v|] eqn:Efind.
    + destruct (Hm _ _ _ Efind) as [Hwv [c0 [e0 [Hck [Ha0 Heq0]]]]].
      assert (Hc0 : c0 = cutoff) by (apply Pos_of_succ_nat_inj; symmetry; exact Hck); subst c0.
      destruct (Hd eid eq_refl) as [e1' [Ha1 Heq1]].
      rewrite Ha0 in Ha1; inversion Ha1; subst e1'.
      exists amap. split_conj; try assumption; try apply amap_extends_refl; try lia.
      eapply expr_eqb_trans; [exact Heq0 | apply expr_eqb_lift, expr_eqb_sym; exact Heq1].
    + match type of Hstep with match ?X with _ => _ end => destruct X as [[r m'] nid'] end.
      destruct Hstep as [a3 [Hext3 [Hfr3 [Hle3 [Hwr [Hm3 Hreq]]]]]].
      destruct (Hd eid eq_refl) as [e0 [Ha0 Heq0]].
      exists a3. split_conj; try assumption.
      eapply lift_memo_wf_add; [exact Hm3 | exact Hwr | apply Hext3; exact Ha0 |].
      eapply expr_eqb_trans; [exact Hreq | exact (expr_eqb_lift amount cutoff Heq0)].
  - (* CLet *)
    pose proof Hwe as [[_ [Hl1 [Hl2 Hl3]]] [[_ [Hf1 [Hf2 Hf3]]] [[_ [Hp1 [Hp2 Hp3]]] [Hd [Hd1 [Hd2 Hd3]]]]]].
    assert (Hw1 : c_wf amap e1) by (repeat split; assumption).
    assert (Hw2 : c_wf amap e2) by (repeat split; assumption).
    assert (Hw3 : c_wf amap e3) by (repeat split; assumption).
    rewrite Pos_succ_of_succ_nat.
    assert (Hstep :
      let '(r, m', nid') :=
        let '(t', m1, n1) := cm_lift_go amount cutoff (Pos.of_succ_nat cutoff) e1 memo nid in
        let '(v', m2, n2) := cm_lift_go amount cutoff (Pos.of_succ_nat cutoff) e2 m1 n1 in
        let '(b', m3, n3) := cm_lift_go amount (S cutoff) (Pos.of_succ_nat (S cutoff)) e3 m2 n2 in
        if c_dag_same t' e1 && c_dag_same v' e2 && c_dag_same b' e3 then (CLet c n e1 e2 e3 b, m3, n3)
        else (c_tag_dag n3 (mk_clet n t' v' b' b), m3, Pos.succ n3) in
      exists amap',
        amap_extends amap amap' /\ amap_fresh_bound amap' nid' /\ Pos.le nid nid' /\
        c_wf amap' r /\ lift_memo_wf amount amap' m' /\
        expr_eqb (c_erase r) (ELet n (lift amount cutoff (c_erase e1)) (lift amount cutoff (c_erase e2)) (lift amount (S cutoff) (c_erase e3)) b) = true).
    { specialize (IHe1 cutoff memo nid amap Hfr Hw1 Hm).
      destruct (cm_lift_go amount cutoff (Pos.of_succ_nat cutoff) e1 memo nid) as [[t' m1] n1].
      destruct IHe1 as [a1 [Hext1 [Hfr1 [Hle1 [Hwt' [Hm1 Hteq]]]]]].
      specialize (IHe2 cutoff m1 n1 a1 Hfr1 (c_wf_mono Hext1 Hw2) Hm1).
      destruct (cm_lift_go amount cutoff (Pos.of_succ_nat cutoff) e2 m1 n1) as [[v' m2] n2].
      destruct IHe2 as [a2 [Hext2 [Hfr2 [Hle2 [Hwv' [Hm2 Hveq]]]]]].
      specialize (IHe3 (S cutoff) m2 n2 a2 Hfr2 (c_wf_mono (amap_extends_trans Hext1 Hext2) Hw3) Hm2).
      destruct (cm_lift_go amount (S cutoff) (Pos.of_succ_nat (S cutoff)) e3 m2 n2) as [[b' m3] n3].
      destruct IHe3 as [a3 [Hext3 [Hfr3 [Hle3 [Hwb' [Hm3 Hbeq]]]]]].
      destruct (c_dag_same t' e1 && c_dag_same v' e2 && c_dag_same b' e3) eqn:Esame.
      - apply andb_true_iff in Esame as [Es12 Es3]. apply andb_true_iff in Es12 as [Es1 Es2].
        assert (H123 : amap_extends amap a3) by (eapply amap_extends_trans; [exact Hext1 | eapply amap_extends_trans; eassumption]).
        pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 (c_wf_mono (amap_extends_trans Hext2 Hext3) Hwt'))))
                      (proj2 (proj2 (proj2 (c_wf_mono H123 Hw1)))) Es1) as Et.
        pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 (c_wf_mono Hext3 Hwv'))))
                      (proj2 (proj2 (proj2 (c_wf_mono H123 Hw2)))) Es2) as Ev.
        pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 Hwb')))
                      (proj2 (proj2 (proj2 (c_wf_mono H123 Hw3)))) Es3) as Eb.
        exists a3. split_conj;
          [ exact H123 | exact Hfr3 | lia
          | eapply c_wf_mono; [exact H123 | exact Hwe]
          | exact Hm3
          | simpl; rewrite !andb_true_iff; split_conj;
            [ eapply expr_eqb_trans; [apply expr_eqb_sym; exact Et | exact Hteq]
            | eapply expr_eqb_trans; [apply expr_eqb_sym; exact Ev | exact Hveq]
            | eapply expr_eqb_trans; [apply expr_eqb_sym; exact Eb | exact Hbeq] ] ].
      - set (a4 := amap_set a3 n3 (ELet n (c_erase t') (c_erase v') (c_erase b') b)).
        assert (Hext4 : amap_extends a3 a4) by (apply amap_set_extends, amap_fresh_none, Hfr3).
        exists a4. split_conj;
          [ eapply amap_extends_trans; [exact Hext1 | eapply amap_extends_trans; [exact Hext2 | eapply amap_extends_trans; eassumption]]
          | apply amap_fresh_set; exact Hfr3 | lia
          | eapply c_wf_tag_dag;
            [ apply c_wf_mk_clet;
              [ eapply c_wf_mono; [exact (amap_extends_trans Hext2 (amap_extends_trans Hext3 Hext4)) | exact Hwt']
              | eapply c_wf_mono; [exact (amap_extends_trans Hext3 Hext4) | exact Hwv']
              | eapply c_wf_mono; eassumption ]
            | apply amap_set_eq | apply expr_eqb_refl ]
          | eapply lift_memo_wf_mono; eassumption
          | simpl; rewrite Hteq, Hveq, Hbeq; reflexivity ]. }
    unfold ce_dag in *; cbn [c_meta] in *; destruct (cm_dag c) as [eid|] eqn:Edag; [| exact Hstep].
    destruct (pmap2_find (Pos.of_succ_nat cutoff) eid memo) as [v|] eqn:Efind.
    + destruct (Hm _ _ _ Efind) as [Hwv [c0 [e0 [Hck [Ha0 Heq0]]]]].
      assert (Hc0 : c0 = cutoff) by (apply Pos_of_succ_nat_inj; symmetry; exact Hck); subst c0.
      destruct (Hd eid eq_refl) as [e1' [Ha1 Heq1]].
      rewrite Ha0 in Ha1; inversion Ha1; subst e1'.
      exists amap. split_conj; try assumption; try apply amap_extends_refl; try lia.
      eapply expr_eqb_trans; [exact Heq0 | apply expr_eqb_lift, expr_eqb_sym; exact Heq1].
    + match type of Hstep with match ?X with _ => _ end => destruct X as [[r m'] nid'] end.
      destruct Hstep as [a4 [Hext4 [Hfr4 [Hle4 [Hwr [Hm4 Hreq]]]]]].
      destruct (Hd eid eq_refl) as [e0 [Ha0 Heq0]].
      exists a4. split_conj; try assumption.
      eapply lift_memo_wf_add; [exact Hm4 | exact Hwr | apply Hext4; exact Ha0 |].
      eapply expr_eqb_trans; [exact Hreq | exact (expr_eqb_lift amount cutoff Heq0)].
  - (* CProj *)
    pose proof Hwe as [[_ Hl1] [[_ Hf1] [[_ Hp1] [Hd Hd1]]]].
    assert (Hw1 : c_wf amap e) by (repeat split; assumption).
    assert (Hstep :
      let '(r, m', nid') :=
        let '(a', m1, n1) := cm_lift_go amount cutoff (Pos.of_succ_nat cutoff) e memo nid in
        if c_dag_same a' e then (CProj c n n0 e, m1, n1)
        else (c_tag_dag n1 (mk_cproj n n0 a'), m1, Pos.succ n1) in
      exists amap',
        amap_extends amap amap' /\ amap_fresh_bound amap' nid' /\ Pos.le nid nid' /\
        c_wf amap' r /\ lift_memo_wf amount amap' m' /\
        expr_eqb (c_erase r) (EProj n n0 (lift amount cutoff (c_erase e))) = true).
    { specialize (IHe cutoff memo nid amap Hfr Hw1 Hm).
      destruct (cm_lift_go amount cutoff (Pos.of_succ_nat cutoff) e memo nid) as [[a' m1] n1].
      destruct IHe as [a1 [Hext1 [Hfr1 [Hle1 [Hwa' [Hm1 Haeq]]]]]].
      destruct (c_dag_same a' e) eqn:Esame.
      - pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 Hwa')))
                      (proj2 (proj2 (proj2 (c_wf_mono Hext1 Hw1)))) Esame) as Ea.
        exists a1. split_conj;
          [ exact Hext1 | exact Hfr1 | exact Hle1
          | eapply c_wf_mono; [exact Hext1 | exact Hwe]
          | exact Hm1
          | simpl; rewrite name_eqb_refl, Nat.eqb_refl; eapply expr_eqb_trans; [apply expr_eqb_sym; exact Ea | exact Haeq] ].
      - set (a2 := amap_set a1 n1 (EProj n n0 (c_erase a'))).
        assert (Hext2 : amap_extends a1 a2) by (apply amap_set_extends, amap_fresh_none, Hfr1).
        exists a2. split_conj;
          [ eapply amap_extends_trans; eassumption | apply amap_fresh_set; exact Hfr1 | lia
          | eapply c_wf_tag_dag; [apply c_wf_mk_cproj; eapply c_wf_mono; eassumption | apply amap_set_eq | apply expr_eqb_refl]
          | eapply lift_memo_wf_mono; eassumption
          | simpl; rewrite name_eqb_refl, Nat.eqb_refl, Haeq; reflexivity ]. }
    unfold ce_dag in *; cbn [c_meta] in *; destruct (cm_dag c) as [eid|] eqn:Edag; [| exact Hstep].
    destruct (pmap2_find (Pos.of_succ_nat cutoff) eid memo) as [v|] eqn:Efind.
    + destruct (Hm _ _ _ Efind) as [Hwv [c0 [e0 [Hck [Ha0 Heq0]]]]].
      assert (Hc0 : c0 = cutoff) by (apply Pos_of_succ_nat_inj; symmetry; exact Hck); subst c0.
      destruct (Hd eid eq_refl) as [e1' [Ha1 Heq1]].
      rewrite Ha0 in Ha1; inversion Ha1; subst e1'.
      exists amap. split_conj; try assumption; try apply amap_extends_refl; try lia.
      eapply expr_eqb_trans; [exact Heq0 | apply expr_eqb_lift, expr_eqb_sym; exact Heq1].
    + match type of Hstep with match ?X with _ => _ end => destruct X as [[r m'] nid'] end.
      destruct Hstep as [a2 [Hext2 [Hfr2 [Hle2 [Hwr [Hm2 Hreq]]]]]].
      destruct (Hd eid eq_refl) as [e0 [Ha0 Heq0]].
      exists a2. split_conj; try assumption.
      eapply lift_memo_wf_add; [exact Hm2 | exact Hwr | apply Hext2; exact Ha0 |].
      eapply expr_eqb_trans; [exact Hreq | exact (expr_eqb_lift amount cutoff Heq0)].
  - (* CMData *)
    pose proof Hwe as [[_ Hl1] [[_ Hf1] [[_ Hp1] [Hd Hd1]]]].
    assert (Hw1 : c_wf amap e) by (repeat split; assumption).
    assert (Hstep :
      let '(r, m', nid') :=
        let '(a', m1, n1) := cm_lift_go amount cutoff (Pos.of_succ_nat cutoff) e memo nid in
        if c_dag_same a' e then (CMData c e, m1, n1)
        else (c_tag_dag n1 (mk_cmdata a'), m1, Pos.succ n1) in
      exists amap',
        amap_extends amap amap' /\ amap_fresh_bound amap' nid' /\ Pos.le nid nid' /\
        c_wf amap' r /\ lift_memo_wf amount amap' m' /\
        expr_eqb (c_erase r) (EMData (lift amount cutoff (c_erase e))) = true).
    { specialize (IHe cutoff memo nid amap Hfr Hw1 Hm).
      destruct (cm_lift_go amount cutoff (Pos.of_succ_nat cutoff) e memo nid) as [[a' m1] n1].
      destruct IHe as [a1 [Hext1 [Hfr1 [Hle1 [Hwa' [Hm1 Haeq]]]]]].
      destruct (c_dag_same a' e) eqn:Esame.
      - pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 Hwa')))
                      (proj2 (proj2 (proj2 (c_wf_mono Hext1 Hw1)))) Esame) as Ea.
        exists a1. split_conj;
          [ exact Hext1 | exact Hfr1 | exact Hle1
          | eapply c_wf_mono; [exact Hext1 | exact Hwe]
          | exact Hm1
          | simpl; eapply expr_eqb_trans; [apply expr_eqb_sym; exact Ea | exact Haeq] ].
      - set (a2 := amap_set a1 n1 (EMData (c_erase a'))).
        assert (Hext2 : amap_extends a1 a2) by (apply amap_set_extends, amap_fresh_none, Hfr1).
        exists a2. split_conj;
          [ eapply amap_extends_trans; eassumption | apply amap_fresh_set; exact Hfr1 | lia
          | eapply c_wf_tag_dag; [apply c_wf_mk_cmdata; eapply c_wf_mono; eassumption | apply amap_set_eq | apply expr_eqb_refl]
          | eapply lift_memo_wf_mono; eassumption
          | simpl; exact Haeq ]. }
    unfold ce_dag in *; cbn [c_meta] in *; destruct (cm_dag c) as [eid|] eqn:Edag; [| exact Hstep].
    destruct (pmap2_find (Pos.of_succ_nat cutoff) eid memo) as [v|] eqn:Efind.
    + destruct (Hm _ _ _ Efind) as [Hwv [c0 [e0 [Hck [Ha0 Heq0]]]]].
      assert (Hc0 : c0 = cutoff) by (apply Pos_of_succ_nat_inj; symmetry; exact Hck); subst c0.
      destruct (Hd eid eq_refl) as [e1' [Ha1 Heq1]].
      rewrite Ha0 in Ha1; inversion Ha1; subst e1'.
      exists amap. split_conj; try assumption; try apply amap_extends_refl; try lia.
      eapply expr_eqb_trans; [exact Heq0 | apply expr_eqb_lift, expr_eqb_sym; exact Heq1].
    + match type of Hstep with match ?X with _ => _ end => destruct X as [[r m'] nid'] end.
      destruct Hstep as [a2 [Hext2 [Hfr2 [Hle2 [Hwr [Hm2 Hreq]]]]]].
      destruct (Hd eid eq_refl) as [e0 [Ha0 Heq0]].
      exists a2. split_conj; try assumption.
      eapply lift_memo_wf_add; [exact Hm2 | exact Hwr | apply Hext2; exact Ha0 |].
      eapply expr_eqb_trans; [exact Hreq | exact (expr_eqb_lift amount cutoff Heq0)].
  - (* CLit *) exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia; apply expr_eqb_refl.
Qed.

Lemma lift_zero_eq e : forall cutoff, lift 0 cutoff e = e.
Proof.
  induction e; intro c; simpl; try reflexivity;
    try (destruct (c <=? n); reflexivity);
    try (rewrite IHe1, IHe2; reflexivity);
    try (rewrite IHe1, IHe2, IHe3; reflexivity);
    try (rewrite IHe; reflexivity).
Qed.

Lemma cm_lift_id_sound amount cutoff e nid amap :
  amap_fresh_bound amap nid ->
  c_wf amap e ->
  let '(r, nid') := cm_lift_id amount cutoff e nid in
  exists amap',
    amap_extends amap amap' /\
    amap_fresh_bound amap' nid' /\
    Pos.le nid nid' /\
    c_wf amap' r /\
    expr_eqb (c_erase r) (lift amount cutoff (c_erase e)) = true.
Proof.
  intros Hfr Hwe. unfold cm_lift_id.
  destruct amount as [|amount].
  - exists amap. rewrite lift_zero_eq. split_conj; try assumption; try apply amap_extends_refl; try lia; apply expr_eqb_refl.
  - destruct (ce_lbr e <=? cutoff) eqn:Hle.
    + apply Nat.leb_le in Hle. pose proof (c_lbr_wf_eq (proj1 Hwe)) as Hl.
      unfold ce_lbr in Hle. rewrite Hl in Hle.
      rewrite lift_noop_when_scoped by exact Hle.
      exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia; apply expr_eqb_refl.
    + assert (Hemp : lift_memo_wf (S amount) amap (PositiveMap.empty _)).
      { intros ck eid v Hf. unfold pmap2_find in Hf. rewrite PositiveMap.gempty in Hf; discriminate. }
      pose proof (cm_lift_go_sound cutoff Hfr Hwe Hemp) as Hg.
      destruct (cm_lift_go (S amount) cutoff (Pos.of_succ_nat cutoff) e (PositiveMap.empty _) nid) as [[r m'] nid'].
      destruct Hg as [a' [Hext [Hfr' [Hle' [Hwr [_ Heq]]]]]].
      exists a'; split_conj; assumption.
Qed.

(* ========================================================================= *)
(* 4b. Hash-Consing Smart Constructors, DAG Arena Compilation, Subst, Beta   *)
(* ========================================================================= *)

Lemma hc_leaf_sound amap hc e :
  hc_wf amap hc -> c_wf amap e ->
  let '(r, hc') := hc_leaf e hc in
  exists amap',
    amap_extends amap amap' /\ hc_wf amap' hc' /\
    expr_eqb (c_erase r) (c_erase e) = true /\ c_wf amap' r.
Proof.
  intros Hw Hwe. unfold hc_leaf.
  pose proof (hc_intern_other_sound Hw Hwe) as Ho.
  destruct (hc_intern_other e hc) as [[r id] hc'].
  destruct Ho as [a1 [e0 [Hext [Hhc [_ [_ [Heq [_ Hwr]]]]]]]].
  exists a1; split_conj; assumption.
Qed.

Lemma hc_app_sound amap hc f a :
  hc_wf amap hc -> c_wf amap f -> c_wf amap a ->
  let '(r, hc') := hc_app f a hc in
  exists amap',
    amap_extends amap amap' /\ hc_wf amap' hc' /\
    expr_eqb (c_erase r) (EApp (c_erase f) (c_erase a)) = true /\ c_wf amap' r.
Proof.
  intros Hw Hwf Hwa. unfold hc_app.
  pose proof (hc_intern_sound Hw Hwf) as H1.
  destruct (hc_intern f hc) as [[f' idf] hc1].
  destruct H1 as [a1 [f0 [Hext1 [Hhc1 [Hidf [_ [Hf1 [Hf0 Hwf']]]]]]]].
  pose proof (hc_intern_sound Hhc1 (c_wf_mono Hext1 Hwa)) as H2.
  destruct (hc_intern a hc1) as [[a' ida] hc2].
  destruct H2 as [a2 [a0 [Hext2 [Hhc2 [Hida [_ [Ha1 [Ha0 Hwa']]]]]]]].
  pose proof (hc_mk_app_ids_sound Hhc2 (c_wf_mono Hext2 Hwf') Hwa'
                (Hext2 _ _ Hidf) Hf0 Hida Ha0) as H3.
  destruct (hc_mk_app_ids f' a' idf ida hc2) as [[r id] hc3].
  destruct H3 as [a3 [Hext3 [Hhc3 [_ [_ [_ [Hreq Hwr]]]]]]].
  exists a3; split_conj;
    [ eapply amap_extends_trans; [exact Hext1 | eapply amap_extends_trans; eassumption]
    | exact Hhc3
    | eapply expr_eqb_trans; [exact Hreq | simpl; rewrite Hf1, Ha1; reflexivity]
    | exact Hwr ].
Qed.

Lemma hc_lam_sound amap hc n bi d b :
  hc_wf amap hc -> c_wf amap d -> c_wf amap b ->
  let '(r, hc') := hc_lam n bi d b hc in
  exists amap',
    amap_extends amap amap' /\ hc_wf amap' hc' /\
    expr_eqb (c_erase r) (ELam n bi (c_erase d) (c_erase b)) = true /\ c_wf amap' r.
Proof.
  intros Hw Hwd Hwb. unfold hc_lam.
  pose proof (hc_intern_sound Hw Hwd) as H1.
  destruct (hc_intern d hc) as [[d' idd] hc1].
  destruct H1 as [a1 [d0 [Hext1 [Hhc1 [Hidd [_ [Hd1 [Hd0 Hwd']]]]]]]].
  pose proof (hc_intern_sound Hhc1 (c_wf_mono Hext1 Hwb)) as H2.
  destruct (hc_intern b hc1) as [[b' idb] hc2].
  destruct H2 as [a2 [b0 [Hext2 [Hhc2 [Hidb [_ [Hb1 [Hb0 Hwb']]]]]]]].
  pose proof (hc_mk_lam_ids_sound n bi Hhc2 (c_wf_mono Hext2 Hwd') Hwb'
                (Hext2 _ _ Hidd) Hd0 Hidb Hb0) as H3.
  destruct (hc_mk_lam_ids n bi d' b' idd idb hc2) as [[r id] hc3].
  destruct H3 as [a3 [Hext3 [Hhc3 [_ [_ [_ [Hreq Hwr]]]]]]].
  exists a3; split_conj;
    [ eapply amap_extends_trans; [exact Hext1 | eapply amap_extends_trans; eassumption]
    | exact Hhc3
    | eapply expr_eqb_trans; [exact Hreq | simpl; rewrite Hd1, Hb1; reflexivity]
    | exact Hwr ].
Qed.

Lemma hc_pi_sound amap hc n bi d b :
  hc_wf amap hc -> c_wf amap d -> c_wf amap b ->
  let '(r, hc') := hc_pi n bi d b hc in
  exists amap',
    amap_extends amap amap' /\ hc_wf amap' hc' /\
    expr_eqb (c_erase r) (EPi n bi (c_erase d) (c_erase b)) = true /\ c_wf amap' r.
Proof.
  intros Hw Hwd Hwb. unfold hc_pi.
  pose proof (hc_intern_sound Hw Hwd) as H1.
  destruct (hc_intern d hc) as [[d' idd] hc1].
  destruct H1 as [a1 [d0 [Hext1 [Hhc1 [Hidd [_ [Hd1 [Hd0 Hwd']]]]]]]].
  pose proof (hc_intern_sound Hhc1 (c_wf_mono Hext1 Hwb)) as H2.
  destruct (hc_intern b hc1) as [[b' idb] hc2].
  destruct H2 as [a2 [b0 [Hext2 [Hhc2 [Hidb [_ [Hb1 [Hb0 Hwb']]]]]]]].
  pose proof (hc_mk_pi_ids_sound n bi Hhc2 (c_wf_mono Hext2 Hwd') Hwb'
                (Hext2 _ _ Hidd) Hd0 Hidb Hb0) as H3.
  destruct (hc_mk_pi_ids n bi d' b' idd idb hc2) as [[r id] hc3].
  destruct H3 as [a3 [Hext3 [Hhc3 [_ [_ [_ [Hreq Hwr]]]]]]].
  exists a3; split_conj;
    [ eapply amap_extends_trans; [exact Hext1 | eapply amap_extends_trans; eassumption]
    | exact Hhc3
    | eapply expr_eqb_trans; [exact Hreq | simpl; rewrite Hd1, Hb1; reflexivity]
    | exact Hwr ].
Qed.

Lemma hc_let_sound amap hc n t v b nd :
  hc_wf amap hc -> c_wf amap t -> c_wf amap v -> c_wf amap b ->
  let '(r, hc') := hc_let n t v b nd hc in
  exists amap',
    amap_extends amap amap' /\ hc_wf amap' hc' /\
    expr_eqb (c_erase r) (ELet n (c_erase t) (c_erase v) (c_erase b) nd) = true /\ c_wf amap' r.
Proof.
  intros Hw Hwt Hwv Hwb. unfold hc_let.
  pose proof (hc_intern_sound Hw Hwt) as H1.
  destruct (hc_intern t hc) as [[t' idt] hc1].
  destruct H1 as [a1 [t0 [Hext1 [Hhc1 [Hidt [_ [Ht1 [Ht0 Hwt']]]]]]]].
  pose proof (hc_intern_sound Hhc1 (c_wf_mono Hext1 Hwv)) as H2.
  destruct (hc_intern v hc1) as [[v' idv] hc2].
  destruct H2 as [a2 [v0 [Hext2 [Hhc2 [Hidv [_ [Hv1 [Hv0 Hwv']]]]]]]].
  pose proof (hc_intern_sound Hhc2 (c_wf_mono (amap_extends_trans Hext1 Hext2) Hwb)) as H3.
  destruct (hc_intern b hc2) as [[b' idb] hc3].
  destruct H3 as [a3 [b0 [Hext3 [Hhc3 [Hidb [_ [Hb1 [Hb0 Hwb']]]]]]]].
  pose proof (hc_mk_let_ids_sound n nd Hhc3
                (c_wf_mono (amap_extends_trans Hext2 Hext3) Hwt')
                (c_wf_mono Hext3 Hwv') Hwb'
                (Hext3 _ _ (Hext2 _ _ Hidt)) Ht0
                (Hext3 _ _ Hidv) Hv0 Hidb Hb0) as H4.
  destruct (hc_mk_let_ids n t' v' b' nd idt idv idb hc3) as [[r id] hc4].
  destruct H4 as [a4 [Hext4 [Hhc4 [_ [_ [_ [Hreq Hwr]]]]]]].
  exists a4; split_conj;
    [ eapply amap_extends_trans; [exact Hext1 | eapply amap_extends_trans; [exact Hext2 | eapply amap_extends_trans; eassumption]]
    | exact Hhc4
    | eapply expr_eqb_trans; [exact Hreq | simpl; rewrite Ht1, Hv1, Hb1; reflexivity]
    | exact Hwr ].
Qed.

Lemma hc_proj_sound amap hc n i a :
  hc_wf amap hc -> c_wf amap a ->
  let '(r, hc') := hc_proj n i a hc in
  exists amap',
    amap_extends amap amap' /\ hc_wf amap' hc' /\
    expr_eqb (c_erase r) (EProj n i (c_erase a)) = true /\ c_wf amap' r.
Proof.
  intros Hw Hwa. unfold hc_proj.
  pose proof (hc_intern_sound Hw Hwa) as H1.
  destruct (hc_intern a hc) as [[a' ida] hc1].
  destruct H1 as [a1 [a0 [Hext1 [Hhc1 [_ [_ [Ha1 [_ Hwa']]]]]]]].
  pose proof (hc_intern_other_sound Hhc1 (c_wf_mk_cproj n i Hwa')) as H2.
  destruct (hc_intern_other (mk_cproj n i a') hc1) as [[r id] hc2].
  destruct H2 as [a2 [e0 [Hext2 [Hhc2 [_ [_ [Hreq [_ Hwr]]]]]]]].
  exists a2; split_conj;
    [ eapply amap_extends_trans; eassumption
    | exact Hhc2
    | eapply expr_eqb_trans; [exact Hreq | simpl; rewrite name_eqb_refl, Nat.eqb_refl, Ha1; reflexivity]
    | exact Hwr ].
Qed.

Lemma hc_mdata_sound amap hc a :
  hc_wf amap hc -> c_wf amap a ->
  let '(r, hc') := hc_mdata a hc in
  exists amap',
    amap_extends amap amap' /\ hc_wf amap' hc' /\
    expr_eqb (c_erase r) (EMData (c_erase a)) = true /\ c_wf amap' r.
Proof.
  intros Hw Hwa. unfold hc_mdata.
  pose proof (hc_intern_sound Hw Hwa) as H1.
  destruct (hc_intern a hc) as [[a' ida] hc1].
  destruct H1 as [a1 [a0 [Hext1 [Hhc1 [_ [_ [Ha1 [_ Hwa']]]]]]]].
  pose proof (hc_intern_other_sound Hhc1 (c_wf_mk_cmdata Hwa')) as H2.
  destruct (hc_intern_other (mk_cmdata a') hc1) as [[r id] hc2].
  destruct H2 as [a2 [e0 [Hext2 [Hhc2 [_ [_ [Hreq [_ Hwr]]]]]]]].
  exists a2; split_conj;
    [ eapply amap_extends_trans; eassumption
    | exact Hhc2
    | eapply expr_eqb_trans; [exact Hreq | simpl; exact Ha1]
    | exact Hwr ].
Qed.

Lemma c_arena_compile_node_hc_sound nat_r str_r amap arena tbl node hc se ce hc' :
  hc_wf amap hc ->
  carena_matches amap arena tbl ->
  scope_node (arena_scope arena) node = Accept se ->
  c_arena_compile_node_hc nat_r str_r tbl node hc = Accept (ce, hc') ->
  exists amap',
    amap_extends amap amap' /\
    hc_wf amap' hc' /\
    c_wf amap' ce /\
    expr_eqb (c_erase ce) (scope_expr se) = true.
Proof.
  intros Hhc Hmat Hsn Hcn.
  destruct node; simpl in Hsn, Hcn.
  - inversion Hsn; subst se. inversion Hcn as [H0].
    pose proof (hc_leaf_sound Hhc (c_wf_mk_cbvar amap n)) as Hl.
    rewrite H0 in Hl. destruct Hl as [a1 [Hext [Hhc' [Heq Hwc]]]].
    exists a1; split_conj; assumption.
  - inversion Hsn; subst se. inversion Hcn as [H0].
    pose proof (hc_leaf_sound Hhc (c_wf_mk_cfvar amap n)) as Hl.
    rewrite H0 in Hl. destruct Hl as [a1 [Hext [Hhc' [Heq Hwc]]]].
    exists a1; split_conj; assumption.
  - inversion Hsn; subst se. inversion Hcn as [H0].
    pose proof (hc_leaf_sound Hhc (c_wf_mk_cmvar amap n)) as Hl.
    rewrite H0 in Hl. destruct Hl as [a1 [Hext [Hhc' [Heq Hwc]]]].
    exists a1; split_conj; assumption.
  - inversion Hsn; subst se. inversion Hcn as [H0].
    pose proof (hc_leaf_sound Hhc (c_wf_mk_csort amap l)) as Hl.
    rewrite H0 in Hl. destruct Hl as [a1 [Hext [Hhc' [Heq Hwc]]]].
    exists a1; split_conj; assumption.
  - inversion Hsn; subst se. inversion Hcn as [H0].
    pose proof (hc_leaf_sound Hhc (c_wf_mk_cconst amap n l)) as Hl.
    rewrite H0 in Hl. destruct Hl as [a1 [Hext [Hhc' [Heq Hwc]]]].
    exists a1; split_conj; assumption.
  - unfold c_arena_ref in Hcn.
    destruct (PositiveMap.find p tbl) as [fe|] eqn:Ef; [|discriminate].
    destruct (PositiveMap.find p0 tbl) as [ae|] eqn:Ea; [|discriminate].
    simpl in Hcn. inversion Hcn as [H0].
    destruct (Hmat _ _ Ef) as [Hwf [sf [Hsrf Hfeq]]].
    destruct (Hmat _ _ Ea) as [Hwa [sa [Hsra Haeq]]].
    rewrite Hsrf, Hsra in Hsn; simpl in Hsn; inversion Hsn; subst se; simpl.
    pose proof (hc_app_sound Hhc Hwf Hwa) as Hp.
    rewrite H0 in Hp. destruct Hp as [a1 [Hext [Hhc' [Heq Hwc]]]].
    exists a1; split_conj; try assumption.
    eapply expr_eqb_trans; [exact Heq | simpl; rewrite Hfeq, Haeq; reflexivity].
  - unfold c_arena_ref in Hcn.
    destruct (PositiveMap.find p tbl) as [de|] eqn:Ed; [|discriminate].
    destruct (PositiveMap.find p0 tbl) as [be|] eqn:Eb; [|discriminate].
    simpl in Hcn. inversion Hcn as [H0].
    destruct (Hmat _ _ Ed) as [Hwd [sd [Hsrd Hdeq]]].
    destruct (Hmat _ _ Eb) as [Hwb [sb [Hsrb Hbeq]]].
    rewrite Hsrd, Hsrb in Hsn; simpl in Hsn; inversion Hsn; subst se; simpl.
    pose proof (hc_lam_sound n b Hhc Hwd Hwb) as Hp.
    rewrite H0 in Hp. destruct Hp as [a1 [Hext [Hhc' [Heq Hwc]]]].
    exists a1; split_conj; try assumption.
    eapply expr_eqb_trans; [exact Heq | simpl; rewrite Hdeq, Hbeq; reflexivity].
  - unfold c_arena_ref in Hcn.
    destruct (PositiveMap.find p tbl) as [de|] eqn:Ed; [|discriminate].
    destruct (PositiveMap.find p0 tbl) as [be|] eqn:Eb; [|discriminate].
    simpl in Hcn. inversion Hcn as [H0].
    destruct (Hmat _ _ Ed) as [Hwd [sd [Hsrd Hdeq]]].
    destruct (Hmat _ _ Eb) as [Hwb [sb [Hsrb Hbeq]]].
    rewrite Hsrd, Hsrb in Hsn; simpl in Hsn; inversion Hsn; subst se; simpl.
    pose proof (hc_pi_sound n b Hhc Hwd Hwb) as Hp.
    rewrite H0 in Hp. destruct Hp as [a1 [Hext [Hhc' [Heq Hwc]]]].
    exists a1; split_conj; try assumption.
    eapply expr_eqb_trans; [exact Heq | simpl; rewrite Hdeq, Hbeq; reflexivity].
  - unfold c_arena_ref in Hcn.
    destruct (PositiveMap.find p tbl) as [te|] eqn:Et; [|discriminate].
    destruct (PositiveMap.find p0 tbl) as [ve|] eqn:Ev; [|discriminate].
    destruct (PositiveMap.find p1 tbl) as [be|] eqn:Eb; [|discriminate].
    simpl in Hcn. inversion Hcn as [H0].
    destruct (Hmat _ _ Et) as [Hwt [st0 [Hsrt Hteq]]].
    destruct (Hmat _ _ Ev) as [Hwv [sv0 [Hsrv Hveq]]].
    destruct (Hmat _ _ Eb) as [Hwb [sb0 [Hsrb Hbeq]]].
    rewrite Hsrt, Hsrv, Hsrb in Hsn; simpl in Hsn; inversion Hsn; subst se; simpl.
    pose proof (hc_let_sound n b Hhc Hwt Hwv Hwb) as Hp.
    rewrite H0 in Hp. destruct Hp as [a1 [Hext [Hhc' [Heq Hwc]]]].
    exists a1; split_conj; try assumption.
    eapply expr_eqb_trans; [exact Heq | simpl; rewrite Hteq, Hveq, Hbeq; reflexivity].
  - inversion Hsn; subst se. inversion Hcn as [H0].
    pose proof (hc_leaf_sound Hhc (c_wf_mk_clit amap nat_r str_r l)) as Hl.
    rewrite H0 in Hl. destruct Hl as [a1 [Hext [Hhc' [Heq Hwc]]]].
    exists a1; split_conj; assumption.
  - unfold c_arena_ref in Hcn.
    destruct (PositiveMap.find p tbl) as [ae|] eqn:Ea; [|discriminate].
    simpl in Hcn. inversion Hcn as [H0].
    destruct (Hmat _ _ Ea) as [Hwa [sa [Hsra Haeq]]].
    rewrite Hsra in Hsn; simpl in Hsn; inversion Hsn; subst se; simpl.
    pose proof (hc_proj_sound n n0 Hhc Hwa) as Hp.
    rewrite H0 in Hp. destruct Hp as [a1 [Hext [Hhc' [Heq Hwc]]]].
    exists a1; split_conj; try assumption.
    eapply expr_eqb_trans; [exact Heq | simpl; rewrite name_eqb_refl, Nat.eqb_refl, Haeq; reflexivity].
  - unfold c_arena_ref in Hcn.
    destruct (PositiveMap.find p tbl) as [ae|] eqn:Ea; [|discriminate].
    simpl in Hcn. inversion Hcn as [H0].
    destruct (Hmat _ _ Ea) as [Hwa [sa [Hsra Haeq]]].
    rewrite Hsra in Hsn; simpl in Hsn; inversion Hsn; subst se; simpl.
    pose proof (hc_mdata_sound Hhc Hwa) as Hp.
    rewrite H0 in Hp. destruct Hp as [a1 [Hext [Hhc' [Heq Hwc]]]].
    exists a1; split_conj; try assumption.
    eapply expr_eqb_trans; [exact Heq | simpl; exact Haeq].
Qed.

Lemma c_arena_build_hc_sound nat_r str_r rows :
  forall amap ar0 ar1 tbl0 tbl1 hc0 hc1,
    hc_wf amap hc0 ->
    carena_matches amap ar0 tbl0 ->
    arena_build ar0 rows = Accept ar1 ->
    c_arena_build_hc nat_r str_r tbl0 rows hc0 = Accept (tbl1, hc1) ->
    exists amap',
      amap_extends amap amap' /\
      hc_wf amap' hc1 /\
      carena_matches amap' ar1 tbl1.
Proof.
  induction rows as [|[id node] rest IH]; intros amap ar0 ar1 tbl0 tbl1 hc0 hc1 Hhc Hmat Har Hcr;
    cbn [arena_build c_arena_build_hc] in *.
  - inversion Har; subst ar1. inversion Hcr; subst tbl1 hc1.
    exists amap; split_conj; [apply amap_extends_refl | exact Hhc | exact Hmat].
  - unfold arena_add in Har.
    destruct (PositiveMap.find id (arena_scope ar0)) eqn:Hfresh; [discriminate |].
    destruct (scope_node (arena_scope ar0) node) as [se| | ] eqn:Hsn;
      cbn [bind] in Har; try discriminate.
    destruct (c_arena_compile_node_hc nat_r str_r tbl0 node hc0) as [[ce hcm]| | ] eqn:Hcn;
      cbn [bind] in Hcr; try discriminate.
    pose proof (c_arena_compile_node_hc_sound Hhc Hmat Hsn Hcn) as [a1 [Hext1 [Hhc1 [Hwce Heqce]]]].
    set (ar_mid := {| arena_scope := PositiveMap.add id se (arena_scope ar0);
                      arena_nodes := PositiveMap.add id node (arena_nodes ar0) |}).
    assert (Hsext : scope_extends (arena_scope ar0) (arena_scope ar_mid)).
    { apply fresh_scope_extends. exact Hfresh. }
    assert (Hmat1 : carena_matches a1 ar_mid (PositiveMap.add id ce tbl0)).
    { intros j cj Hf. destruct (Pos.eq_dec j id) as [->|Hne].
      - rewrite PositiveMap.gss in Hf. inversion Hf; subst cj.
        split; [exact Hwce |].
        exists se. split; [unfold scope_ref, ar_mid; simpl; rewrite PositiveMap.gss; reflexivity | exact Heqce].
      - rewrite PositiveMap.gso in Hf by congruence.
        eapply (carena_matches_mono Hext1 Hsext Hmat); exact Hf. }
    destruct (IH a1 ar_mid ar1 (PositiveMap.add id ce tbl0) tbl1 hcm hc1 Hhc1 Hmat1 Har Hcr)
      as [a2 [Hext2 [Hhc2 Hmat2]]].
    exists a2; split_conj; [eapply amap_extends_trans; eassumption | exact Hhc2 | exact Hmat2].
Qed.

(* --- Soundness of cm_subst_go & cm_subst_id --- *)

Definition subst_memo_wf (value : cexpr) (amap : positive -> option expr) (memo : c_dmemo2) : Prop :=
  forall ik eid v,
    pmap2_find ik eid memo = Some v ->
    c_wf amap v /\
    exists idx e0,
      ik = Pos.of_succ_nat idx /\
      amap eid = Some e0 /\
      expr_eqb (c_erase v) (subst idx (c_erase value) e0) = true.

Definition subst_lmemo_wf (value : cexpr) (amap : positive -> option expr) (lmemo : c_lmemo) : Prop :=
  forall ik v,
    PositiveMap.find ik lmemo = Some v ->
    c_wf amap v /\
    exists idx,
      ik = Pos.of_succ_nat idx /\
      expr_eqb (c_erase v) (lift idx 0 (c_erase value)) = true.

Lemma subst_memo_wf_mono value a1 a2 memo :
  amap_extends a1 a2 -> subst_memo_wf value a1 memo -> subst_memo_wf value a2 memo.
Proof.
  intros Hext Hm ik eid v Hf.
  destruct (Hm ik eid v Hf) as [Hw [idx [e0 [Hik [Ha Heq]]]]].
  split; [eapply c_wf_mono; eassumption |].
  exists idx, e0; split_conj; [exact Hik | apply Hext; exact Ha | exact Heq].
Qed.

Lemma subst_lmemo_wf_mono value a1 a2 lmemo :
  amap_extends a1 a2 -> subst_lmemo_wf value a1 lmemo -> subst_lmemo_wf value a2 lmemo.
Proof.
  intros Hext Hl ik v Hf.
  destruct (Hl ik v Hf) as [Hw [idx [Hik Heq]]].
  split; [eapply c_wf_mono; eassumption |].
  exists idx; split; assumption.
Qed.

Lemma subst_memo_wf_add value amap memo idx eid e0 v :
  subst_memo_wf value amap memo ->
  c_wf amap v ->
  amap eid = Some e0 ->
  expr_eqb (c_erase v) (subst idx (c_erase value) e0) = true ->
  subst_memo_wf value amap (pmap2_add (Pos.of_succ_nat idx) eid v memo).
Proof.
  intros Hm Hwv Ha Heq ik j w Hf.
  destruct (Pos.eq_dec ik (Pos.of_succ_nat idx)) as [->|H1];
    [destruct (Pos.eq_dec j eid) as [->|H2] |].
  - rewrite pmap2_find_add_eq in Hf. inversion Hf; subst w.
    split; [exact Hwv | exists idx, e0; split_conj; try reflexivity; assumption].
  - rewrite pmap2_find_add_neq in Hf by (right; exact H2). apply Hm; exact Hf.
  - rewrite pmap2_find_add_neq in Hf by (left; exact H1). apply Hm; exact Hf.
Qed.

Lemma subst_lmemo_wf_add value amap lmemo idx v :
  subst_lmemo_wf value amap lmemo ->
  c_wf amap v ->
  expr_eqb (c_erase v) (lift idx 0 (c_erase value)) = true ->
  subst_lmemo_wf value amap (PositiveMap.add (Pos.of_succ_nat idx) v lmemo).
Proof.
  intros Hl Hwv Heq ik w Hf.
  destruct (Pos.eq_dec ik (Pos.of_succ_nat idx)) as [->|H1].
  - rewrite PositiveMap.gss in Hf. inversion Hf; subst w.
    split; [exact Hwv | exists idx; split; [reflexivity | exact Heq]].
  - rewrite PositiveMap.gso in Hf by congruence. apply Hl; exact Hf.
Qed.

Lemma cm_subst_go_sound value e : forall index memo lmemo nid amap,
  amap_fresh_bound amap nid ->
  c_wf amap value ->
  c_wf amap e ->
  subst_memo_wf value amap memo ->
  subst_lmemo_wf value amap lmemo ->
  let '(r, memo', lmemo', nid') :=
    cm_subst_go index (Pos.of_succ_nat index) value e memo lmemo nid in
  exists amap',
    amap_extends amap amap' /\
    amap_fresh_bound amap' nid' /\
    Pos.le nid nid' /\
    c_wf amap' r /\
    subst_memo_wf value amap' memo' /\
    subst_lmemo_wf value amap' lmemo' /\
    expr_eqb (c_erase r) (subst index (c_erase value) (c_erase e)) = true.
Proof.
  induction e; intros index memo lmemo nid amap Hfr Hwval Hwe Hm Hl;
    cbn [cm_subst_go];
    destruct (ce_lbr _ <=? index) eqn:Hle;
    try (apply Nat.leb_le in Hle; pose proof (c_lbr_wf_eq (proj1 Hwe)) as Hlb;
         unfold ce_lbr in Hle; rewrite Hlb in Hle;
         rewrite subst_noop_when_scoped by exact Hle;
         exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia; apply expr_eqb_refl).
  - (* CBVar *)
    destruct (Nat.eqb n index) eqn:Heq.
    + destruct index as [|idx].
      * exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia.
        simpl. rewrite Heq. apply expr_eqb_refl.
      * destruct (Nat.eqb (ce_lbr value) 0) eqn:Hv0.
        -- apply Nat.eqb_eq in Hv0. pose proof (c_lbr_wf_eq (proj1 Hwval)) as Hvl.
           unfold ce_lbr in Hv0; rewrite Hvl in Hv0.
           exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia.
           simpl. rewrite Heq. rewrite lift_noop_when_scoped by lia. apply expr_eqb_refl.
        -- destruct (PositiveMap.find (Pos.of_succ_nat (S idx)) lmemo) as [v'|] eqn:Efind.
           ++ destruct (Hl _ _ Efind) as [Hwv' [i0 [Hi0 Heqv']]].
              assert (Hi : i0 = S idx) by (apply Pos_of_succ_nat_inj; symmetry; exact Hi0); subst i0.
              exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia.
              simpl. rewrite Heq. exact Heqv'.
           ++ pose proof (cm_lift_id_sound (S idx) 0 Hfr Hwval) as Hlf.
              destruct (cm_lift_id (S idx) 0 value nid) as [v' nid'].
              destruct Hlf as [a1 [Hext1 [Hfr1 [Hle1 [Hwv' Heqv']]]]].
              exists a1; split_conj; try assumption;
                [ eapply subst_memo_wf_mono; eassumption
                | eapply subst_lmemo_wf_add; [eapply subst_lmemo_wf_mono; eassumption | exact Hwv' | exact Heqv']
                | simpl; rewrite Heq; exact Heqv' ].
    + destruct (index <? n) eqn:Hlt.
      * exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia;
          [apply c_wf_mk_cbvar | simpl; rewrite Heq, Hlt; apply Nat.eqb_refl].
      * exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia.
        simpl. rewrite Heq, Hlt. apply Nat.eqb_refl.
  - (* CFVar *) exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia; apply expr_eqb_refl.
  - (* CMVar *) exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia; apply expr_eqb_refl.
  - (* CSort *) exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia; apply expr_eqb_refl.
  - (* CConst *) exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia; apply expr_eqb_refl.
  - (* CApp *)
    pose proof Hwe as [[_ [Hl1 Hl2]] [[_ [Hf1 Hf2]] [[_ [Hp1 Hp2]] [Hd [Hd1 Hd2]]]]].
    assert (Hw1 : c_wf amap e1) by (repeat split; assumption).
    assert (Hw2 : c_wf amap e2) by (repeat split; assumption).
    assert (Hstep :
      let '(r, m', l', nid') :=
        let '(f', m1, l1, n1) := cm_subst_go index (Pos.of_succ_nat index) value e1 memo lmemo nid in
        let '(a', m2, l2, n2) := cm_subst_go index (Pos.of_succ_nat index) value e2 m1 l1 n1 in
        if c_dag_same f' e1 && c_dag_same a' e2 then (CApp c e1 e2, m2, l2, n2)
        else (c_tag_dag n2 (mk_capp f' a'), m2, l2, Pos.succ n2) in
      exists amap',
        amap_extends amap amap' /\ amap_fresh_bound amap' nid' /\ Pos.le nid nid' /\
        c_wf amap' r /\ subst_memo_wf value amap' m' /\ subst_lmemo_wf value amap' l' /\
        expr_eqb (c_erase r) (EApp (subst index (c_erase value) (c_erase e1)) (subst index (c_erase value) (c_erase e2))) = true).
    { specialize (IHe1 index memo lmemo nid amap Hfr Hwval Hw1 Hm Hl).
      destruct (cm_subst_go index (Pos.of_succ_nat index) value e1 memo lmemo nid) as [[[f' m1] l1] n1].
      destruct IHe1 as [a1 [Hext1 [Hfr1 [Hle1 [Hwf' [Hm1 [Hl1' Hfeq]]]]]]].
      specialize (IHe2 index m1 l1 n1 a1 Hfr1 (c_wf_mono Hext1 Hwval) (c_wf_mono Hext1 Hw2) Hm1 Hl1').
      destruct (cm_subst_go index (Pos.of_succ_nat index) value e2 m1 l1 n1) as [[[a' m2] l2] n2].
      destruct IHe2 as [a2 [Hext2 [Hfr2 [Hle2 [Hwa' [Hm2 [Hl2' Haeq]]]]]]].
      destruct (c_dag_same f' e1 && c_dag_same a' e2) eqn:Esame.
      - apply andb_true_iff in Esame as [Es1 Es2].
        pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 (c_wf_mono Hext2 Hwf'))))
                      (proj2 (proj2 (proj2 (c_wf_mono (amap_extends_trans Hext1 Hext2) Hw1)))) Es1) as Ef.
        pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 Hwa')))
                      (proj2 (proj2 (proj2 (c_wf_mono (amap_extends_trans Hext1 Hext2) Hw2)))) Es2) as Ea.
        exists a2; split_conj;
          [ eapply amap_extends_trans; eassumption | exact Hfr2 | lia
          | eapply c_wf_mono; [exact (amap_extends_trans Hext1 Hext2) | exact Hwe]
          | exact Hm2 | exact Hl2'
          | simpl; rewrite andb_true_iff; split; [eapply expr_eqb_trans; [apply expr_eqb_sym; exact Ef | exact Hfeq]
                                                 | eapply expr_eqb_trans; [apply expr_eqb_sym; exact Ea | exact Haeq]] ].
      - set (a3 := amap_set a2 n2 (EApp (c_erase f') (c_erase a'))).
        assert (Hext3 : amap_extends a2 a3) by (apply amap_set_extends, amap_fresh_none, Hfr2).
        exists a3; split_conj;
          [ eapply amap_extends_trans; [exact Hext1 | eapply amap_extends_trans; eassumption]
          | apply amap_fresh_set; exact Hfr2 | lia
          | eapply c_wf_tag_dag; [apply c_wf_mk_capp; [eapply c_wf_mono; [exact (amap_extends_trans Hext2 Hext3) | exact Hwf'] | eapply c_wf_mono; eassumption] | apply amap_set_eq | apply expr_eqb_refl]
          | eapply subst_memo_wf_mono; eassumption
          | eapply subst_lmemo_wf_mono; eassumption
          | simpl; rewrite Hfeq, Haeq; reflexivity ]. }
    unfold ce_dag in *; cbn [c_meta] in *; destruct (cm_dag c) as [eid|] eqn:Edag; [| exact Hstep].
    destruct (pmap2_find (Pos.of_succ_nat index) eid memo) as [v|] eqn:Efind.
    + destruct (Hm _ _ _ Efind) as [Hwv [i0 [e0 [Hik [Ha0 Heq0]]]]].
      assert (Hi0 : i0 = index) by (apply Pos_of_succ_nat_inj; symmetry; exact Hik); subst i0.
      destruct (Hd eid eq_refl) as [e1' [Ha1 Heq1]].
      rewrite Ha0 in Ha1; inversion Ha1; subst e1'.
      exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia.
      eapply expr_eqb_trans; [exact Heq0 | apply expr_eqb_subst; [apply expr_eqb_refl | apply expr_eqb_sym; exact Heq1]].
    + match type of Hstep with match ?X with _ => _ end => destruct X as [[[r m'] l'] nid'] end.
      destruct Hstep as [a3 [Hext3 [Hfr3 [Hle3 [Hwr [Hm3 [Hl3 Hreq]]]]]]].
      destruct (Hd eid eq_refl) as [e0 [Ha0 Heq0]].
      exists a3; split_conj; try assumption.
      eapply subst_memo_wf_add; [exact Hm3 | exact Hwr | apply Hext3; exact Ha0 |].
      eapply expr_eqb_trans; [exact Hreq | exact (expr_eqb_subst index (expr_eqb_refl (c_erase value)) Heq0)].
  - (* CLam *)
    pose proof Hwe as [[_ [Hl1 Hl2]] [[_ [Hf1 Hf2]] [[_ [Hp1 Hp2]] [Hd [Hd1 Hd2]]]]].
    assert (Hw1 : c_wf amap e1) by (repeat split; assumption).
    assert (Hw2 : c_wf amap e2) by (repeat split; assumption).
    rewrite Pos_succ_of_succ_nat.
    assert (Hstep :
      let '(r, m', l', nid') :=
        let '(d', m1, l1, n1) := cm_subst_go index (Pos.of_succ_nat index) value e1 memo lmemo nid in
        let '(b', m2, l2, n2) := cm_subst_go (S index) (Pos.of_succ_nat (S index)) value e2 m1 l1 n1 in
        if c_dag_same d' e1 && c_dag_same b' e2 then (CLam c n b e1 e2, m2, l2, n2)
        else (c_tag_dag n2 (mk_clam n b d' b'), m2, l2, Pos.succ n2) in
      exists amap',
        amap_extends amap amap' /\ amap_fresh_bound amap' nid' /\ Pos.le nid nid' /\
        c_wf amap' r /\ subst_memo_wf value amap' m' /\ subst_lmemo_wf value amap' l' /\
        expr_eqb (c_erase r) (ELam n b (subst index (c_erase value) (c_erase e1)) (subst (S index) (c_erase value) (c_erase e2))) = true).
    { specialize (IHe1 index memo lmemo nid amap Hfr Hwval Hw1 Hm Hl).
      destruct (cm_subst_go index (Pos.of_succ_nat index) value e1 memo lmemo nid) as [[[d' m1] l1] n1].
      destruct IHe1 as [a1 [Hext1 [Hfr1 [Hle1 [Hwd' [Hm1 [Hl1' Hdeq]]]]]]].
      specialize (IHe2 (S index) m1 l1 n1 a1 Hfr1 (c_wf_mono Hext1 Hwval) (c_wf_mono Hext1 Hw2) Hm1 Hl1').
      destruct (cm_subst_go (S index) (Pos.of_succ_nat (S index)) value e2 m1 l1 n1) as [[[b' m2] l2] n2].
      destruct IHe2 as [a2 [Hext2 [Hfr2 [Hle2 [Hwb' [Hm2 [Hl2' Hbeq]]]]]]].
      destruct (c_dag_same d' e1 && c_dag_same b' e2) eqn:Esame.
      - apply andb_true_iff in Esame as [Es1 Es2].
        pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 (c_wf_mono Hext2 Hwd'))))
                      (proj2 (proj2 (proj2 (c_wf_mono (amap_extends_trans Hext1 Hext2) Hw1)))) Es1) as Ed.
        pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 Hwb')))
                      (proj2 (proj2 (proj2 (c_wf_mono (amap_extends_trans Hext1 Hext2) Hw2)))) Es2) as Eb.
        exists a2; split_conj;
          [ eapply amap_extends_trans; eassumption | exact Hfr2 | lia
          | eapply c_wf_mono; [exact (amap_extends_trans Hext1 Hext2) | exact Hwe]
          | exact Hm2 | exact Hl2'
          | simpl; rewrite andb_true_iff; split; [eapply expr_eqb_trans; [apply expr_eqb_sym; exact Ed | exact Hdeq]
                                                 | eapply expr_eqb_trans; [apply expr_eqb_sym; exact Eb | exact Hbeq]] ].
      - set (a3 := amap_set a2 n2 (ELam n b (c_erase d') (c_erase b'))).
        assert (Hext3 : amap_extends a2 a3) by (apply amap_set_extends, amap_fresh_none, Hfr2).
        exists a3; split_conj;
          [ eapply amap_extends_trans; [exact Hext1 | eapply amap_extends_trans; eassumption]
          | apply amap_fresh_set; exact Hfr2 | lia
          | eapply c_wf_tag_dag; [apply c_wf_mk_clam; [eapply c_wf_mono; [exact (amap_extends_trans Hext2 Hext3) | exact Hwd'] | eapply c_wf_mono; eassumption] | apply amap_set_eq | apply expr_eqb_refl]
          | eapply subst_memo_wf_mono; eassumption
          | eapply subst_lmemo_wf_mono; eassumption
          | simpl; rewrite Hdeq, Hbeq; reflexivity ]. }
    unfold ce_dag in *; cbn [c_meta] in *; destruct (cm_dag c) as [eid|] eqn:Edag; [| exact Hstep].
    destruct (pmap2_find (Pos.of_succ_nat index) eid memo) as [v|] eqn:Efind.
    + destruct (Hm _ _ _ Efind) as [Hwv [i0 [e0 [Hik [Ha0 Heq0]]]]].
      assert (Hi0 : i0 = index) by (apply Pos_of_succ_nat_inj; symmetry; exact Hik); subst i0.
      destruct (Hd eid eq_refl) as [e1' [Ha1 Heq1]].
      rewrite Ha0 in Ha1; inversion Ha1; subst e1'.
      exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia.
      eapply expr_eqb_trans; [exact Heq0 | apply expr_eqb_subst; [apply expr_eqb_refl | apply expr_eqb_sym; exact Heq1]].
    + match type of Hstep with match ?X with _ => _ end => destruct X as [[[r m'] l'] nid'] end.
      destruct Hstep as [a3 [Hext3 [Hfr3 [Hle3 [Hwr [Hm3 [Hl3 Hreq]]]]]]].
      destruct (Hd eid eq_refl) as [e0 [Ha0 Heq0]].
      exists a3; split_conj; try assumption.
      eapply subst_memo_wf_add; [exact Hm3 | exact Hwr | apply Hext3; exact Ha0 |].
      eapply expr_eqb_trans; [exact Hreq | exact (expr_eqb_subst index (expr_eqb_refl (c_erase value)) Heq0)].
  - (* CPi *)
    pose proof Hwe as [[_ [Hl1 Hl2]] [[_ [Hf1 Hf2]] [[_ [Hp1 Hp2]] [Hd [Hd1 Hd2]]]]].
    assert (Hw1 : c_wf amap e1) by (repeat split; assumption).
    assert (Hw2 : c_wf amap e2) by (repeat split; assumption).
    rewrite Pos_succ_of_succ_nat.
    assert (Hstep :
      let '(r, m', l', nid') :=
        let '(d', m1, l1, n1) := cm_subst_go index (Pos.of_succ_nat index) value e1 memo lmemo nid in
        let '(b', m2, l2, n2) := cm_subst_go (S index) (Pos.of_succ_nat (S index)) value e2 m1 l1 n1 in
        if c_dag_same d' e1 && c_dag_same b' e2 then (CPi c n b e1 e2, m2, l2, n2)
        else (c_tag_dag n2 (mk_cpi n b d' b'), m2, l2, Pos.succ n2) in
      exists amap',
        amap_extends amap amap' /\ amap_fresh_bound amap' nid' /\ Pos.le nid nid' /\
        c_wf amap' r /\ subst_memo_wf value amap' m' /\ subst_lmemo_wf value amap' l' /\
        expr_eqb (c_erase r) (EPi n b (subst index (c_erase value) (c_erase e1)) (subst (S index) (c_erase value) (c_erase e2))) = true).
    { specialize (IHe1 index memo lmemo nid amap Hfr Hwval Hw1 Hm Hl).
      destruct (cm_subst_go index (Pos.of_succ_nat index) value e1 memo lmemo nid) as [[[d' m1] l1] n1].
      destruct IHe1 as [a1 [Hext1 [Hfr1 [Hle1 [Hwd' [Hm1 [Hl1' Hdeq]]]]]]].
      specialize (IHe2 (S index) m1 l1 n1 a1 Hfr1 (c_wf_mono Hext1 Hwval) (c_wf_mono Hext1 Hw2) Hm1 Hl1').
      destruct (cm_subst_go (S index) (Pos.of_succ_nat (S index)) value e2 m1 l1 n1) as [[[b' m2] l2] n2].
      destruct IHe2 as [a2 [Hext2 [Hfr2 [Hle2 [Hwb' [Hm2 [Hl2' Hbeq]]]]]]].
      destruct (c_dag_same d' e1 && c_dag_same b' e2) eqn:Esame.
      - apply andb_true_iff in Esame as [Es1 Es2].
        pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 (c_wf_mono Hext2 Hwd'))))
                      (proj2 (proj2 (proj2 (c_wf_mono (amap_extends_trans Hext1 Hext2) Hw1)))) Es1) as Ed.
        pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 Hwb')))
                      (proj2 (proj2 (proj2 (c_wf_mono (amap_extends_trans Hext1 Hext2) Hw2)))) Es2) as Eb.
        exists a2; split_conj;
          [ eapply amap_extends_trans; eassumption | exact Hfr2 | lia
          | eapply c_wf_mono; [exact (amap_extends_trans Hext1 Hext2) | exact Hwe]
          | exact Hm2 | exact Hl2'
          | simpl; rewrite andb_true_iff; split; [eapply expr_eqb_trans; [apply expr_eqb_sym; exact Ed | exact Hdeq]
                                                 | eapply expr_eqb_trans; [apply expr_eqb_sym; exact Eb | exact Hbeq]] ].
      - set (a3 := amap_set a2 n2 (EPi n b (c_erase d') (c_erase b'))).
        assert (Hext3 : amap_extends a2 a3) by (apply amap_set_extends, amap_fresh_none, Hfr2).
        exists a3; split_conj;
          [ eapply amap_extends_trans; [exact Hext1 | eapply amap_extends_trans; eassumption]
          | apply amap_fresh_set; exact Hfr2 | lia
          | eapply c_wf_tag_dag; [apply c_wf_mk_cpi; [eapply c_wf_mono; [exact (amap_extends_trans Hext2 Hext3) | exact Hwd'] | eapply c_wf_mono; eassumption] | apply amap_set_eq | apply expr_eqb_refl]
          | eapply subst_memo_wf_mono; eassumption
          | eapply subst_lmemo_wf_mono; eassumption
          | simpl; rewrite Hdeq, Hbeq; reflexivity ]. }
    unfold ce_dag in *; cbn [c_meta] in *; destruct (cm_dag c) as [eid|] eqn:Edag; [| exact Hstep].
    destruct (pmap2_find (Pos.of_succ_nat index) eid memo) as [v|] eqn:Efind.
    + destruct (Hm _ _ _ Efind) as [Hwv [i0 [e0 [Hik [Ha0 Heq0]]]]].
      assert (Hi0 : i0 = index) by (apply Pos_of_succ_nat_inj; symmetry; exact Hik); subst i0.
      destruct (Hd eid eq_refl) as [e1' [Ha1 Heq1]].
      rewrite Ha0 in Ha1; inversion Ha1; subst e1'.
      exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia.
      eapply expr_eqb_trans; [exact Heq0 | apply expr_eqb_subst; [apply expr_eqb_refl | apply expr_eqb_sym; exact Heq1]].
    + match type of Hstep with match ?X with _ => _ end => destruct X as [[[r m'] l'] nid'] end.
      destruct Hstep as [a3 [Hext3 [Hfr3 [Hle3 [Hwr [Hm3 [Hl3 Hreq]]]]]]].
      destruct (Hd eid eq_refl) as [e0 [Ha0 Heq0]].
      exists a3; split_conj; try assumption.
      eapply subst_memo_wf_add; [exact Hm3 | exact Hwr | apply Hext3; exact Ha0 |].
      eapply expr_eqb_trans; [exact Hreq | exact (expr_eqb_subst index (expr_eqb_refl (c_erase value)) Heq0)].
  - (* CLet *)
    pose proof Hwe as [[_ [Hl1 [Hl2 Hl3]]] [[_ [Hf1 [Hf2 Hf3]]] [[_ [Hp1 [Hp2 Hp3]]] [Hd [Hd1 [Hd2 Hd3]]]]]].
    assert (Hw1 : c_wf amap e1) by (repeat split; assumption).
    assert (Hw2 : c_wf amap e2) by (repeat split; assumption).
    assert (Hw3 : c_wf amap e3) by (repeat split; assumption).
    rewrite Pos_succ_of_succ_nat.
    assert (Hstep :
      let '(r, m', l', nid') :=
        let '(t', m1, l1, n1) := cm_subst_go index (Pos.of_succ_nat index) value e1 memo lmemo nid in
        let '(v', m2, l2, n2) := cm_subst_go index (Pos.of_succ_nat index) value e2 m1 l1 n1 in
        let '(b', m3, l3, n3) := cm_subst_go (S index) (Pos.of_succ_nat (S index)) value e3 m2 l2 n2 in
        if c_dag_same t' e1 && c_dag_same v' e2 && c_dag_same b' e3 then (CLet c n e1 e2 e3 b, m3, l3, n3)
        else (c_tag_dag n3 (mk_clet n t' v' b' b), m3, l3, Pos.succ n3) in
      exists amap',
        amap_extends amap amap' /\ amap_fresh_bound amap' nid' /\ Pos.le nid nid' /\
        c_wf amap' r /\ subst_memo_wf value amap' m' /\ subst_lmemo_wf value amap' l' /\
        expr_eqb (c_erase r) (ELet n (subst index (c_erase value) (c_erase e1)) (subst index (c_erase value) (c_erase e2)) (subst (S index) (c_erase value) (c_erase e3)) b) = true).
    { specialize (IHe1 index memo lmemo nid amap Hfr Hwval Hw1 Hm Hl).
      destruct (cm_subst_go index (Pos.of_succ_nat index) value e1 memo lmemo nid) as [[[t' m1] l1] n1].
      destruct IHe1 as [a1 [Hext1 [Hfr1 [Hle1 [Hwt' [Hm1 [Hl1' Hteq]]]]]]].
      specialize (IHe2 index m1 l1 n1 a1 Hfr1 (c_wf_mono Hext1 Hwval) (c_wf_mono Hext1 Hw2) Hm1 Hl1').
      destruct (cm_subst_go index (Pos.of_succ_nat index) value e2 m1 l1 n1) as [[[v' m2] l2] n2].
      destruct IHe2 as [a2 [Hext2 [Hfr2 [Hle2 [Hwv' [Hm2 [Hl2' Hveq]]]]]]].
      specialize (IHe3 (S index) m2 l2 n2 a2 Hfr2 (c_wf_mono (amap_extends_trans Hext1 Hext2) Hwval)
                   (c_wf_mono (amap_extends_trans Hext1 Hext2) Hw3) Hm2 Hl2').
      destruct (cm_subst_go (S index) (Pos.of_succ_nat (S index)) value e3 m2 l2 n2) as [[[b' m3] l3] n3].
      destruct IHe3 as [a3 [Hext3 [Hfr3 [Hle3 [Hwb' [Hm3 [Hl3' Hbeq]]]]]]].
      destruct (c_dag_same t' e1 && c_dag_same v' e2 && c_dag_same b' e3) eqn:Esame.
      - apply andb_true_iff in Esame as [Es12 Es3]. apply andb_true_iff in Es12 as [Es1 Es2].
        assert (H123 : amap_extends amap a3) by (eapply amap_extends_trans; [exact Hext1 | eapply amap_extends_trans; eassumption]).
        pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 (c_wf_mono (amap_extends_trans Hext2 Hext3) Hwt'))))
                      (proj2 (proj2 (proj2 (c_wf_mono H123 Hw1)))) Es1) as Et.
        pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 (c_wf_mono Hext3 Hwv'))))
                      (proj2 (proj2 (proj2 (c_wf_mono H123 Hw2)))) Es2) as Ev.
        pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 Hwb')))
                      (proj2 (proj2 (proj2 (c_wf_mono H123 Hw3)))) Es3) as Eb.
        exists a3; split_conj;
          [ exact H123 | exact Hfr3 | lia
          | eapply c_wf_mono; [exact H123 | exact Hwe]
          | exact Hm3 | exact Hl3'
          | simpl; rewrite !andb_true_iff; split_conj;
            [ eapply expr_eqb_trans; [apply expr_eqb_sym; exact Et | exact Hteq]
            | eapply expr_eqb_trans; [apply expr_eqb_sym; exact Ev | exact Hveq]
            | eapply expr_eqb_trans; [apply expr_eqb_sym; exact Eb | exact Hbeq] ] ].
      - set (a4 := amap_set a3 n3 (ELet n (c_erase t') (c_erase v') (c_erase b') b)).
        assert (Hext4 : amap_extends a3 a4) by (apply amap_set_extends, amap_fresh_none, Hfr3).
        exists a4; split_conj;
          [ eapply amap_extends_trans; [exact Hext1 | eapply amap_extends_trans; [exact Hext2 | eapply amap_extends_trans; eassumption]]
          | apply amap_fresh_set; exact Hfr3 | lia
          | eapply c_wf_tag_dag;
            [ apply c_wf_mk_clet;
              [ eapply c_wf_mono; [exact (amap_extends_trans Hext2 (amap_extends_trans Hext3 Hext4)) | exact Hwt']
              | eapply c_wf_mono; [exact (amap_extends_trans Hext3 Hext4) | exact Hwv']
              | eapply c_wf_mono; eassumption ]
            | apply amap_set_eq | apply expr_eqb_refl ]
          | eapply subst_memo_wf_mono; eassumption
          | eapply subst_lmemo_wf_mono; eassumption
          | simpl; rewrite Hteq, Hveq, Hbeq; reflexivity ]. }
    unfold ce_dag in *; cbn [c_meta] in *; destruct (cm_dag c) as [eid|] eqn:Edag; [| exact Hstep].
    destruct (pmap2_find (Pos.of_succ_nat index) eid memo) as [v|] eqn:Efind.
    + destruct (Hm _ _ _ Efind) as [Hwv [i0 [e0 [Hik [Ha0 Heq0]]]]].
      assert (Hi0 : i0 = index) by (apply Pos_of_succ_nat_inj; symmetry; exact Hik); subst i0.
      destruct (Hd eid eq_refl) as [e1' [Ha1 Heq1]].
      rewrite Ha0 in Ha1; inversion Ha1; subst e1'.
      exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia.
      eapply expr_eqb_trans; [exact Heq0 | apply expr_eqb_subst; [apply expr_eqb_refl | apply expr_eqb_sym; exact Heq1]].
    + match type of Hstep with match ?X with _ => _ end => destruct X as [[[r m'] l'] nid'] end.
      destruct Hstep as [a4 [Hext4 [Hfr4 [Hle4 [Hwr [Hm4 [Hl4 Hreq]]]]]]].
      destruct (Hd eid eq_refl) as [e0 [Ha0 Heq0]].
      exists a4; split_conj; try assumption.
      eapply subst_memo_wf_add; [exact Hm4 | exact Hwr | apply Hext4; exact Ha0 |].
      eapply expr_eqb_trans; [exact Hreq | exact (expr_eqb_subst index (expr_eqb_refl (c_erase value)) Heq0)].
  - (* CProj *)
    pose proof Hwe as [[_ Hl1] [[_ Hf1] [[_ Hp1] [Hd Hd1]]]].
    assert (Hw1 : c_wf amap e) by (repeat split; assumption).
    assert (Hstep :
      let '(r, m', l', nid') :=
        let '(a', m1, l1, n1) := cm_subst_go index (Pos.of_succ_nat index) value e memo lmemo nid in
        if c_dag_same a' e then (CProj c n n0 e, m1, l1, n1)
        else (c_tag_dag n1 (mk_cproj n n0 a'), m1, l1, Pos.succ n1) in
      exists amap',
        amap_extends amap amap' /\ amap_fresh_bound amap' nid' /\ Pos.le nid nid' /\
        c_wf amap' r /\ subst_memo_wf value amap' m' /\ subst_lmemo_wf value amap' l' /\
        expr_eqb (c_erase r) (EProj n n0 (subst index (c_erase value) (c_erase e))) = true).
    { specialize (IHe index memo lmemo nid amap Hfr Hwval Hw1 Hm Hl).
      destruct (cm_subst_go index (Pos.of_succ_nat index) value e memo lmemo nid) as [[[a' m1] l1] n1].
      destruct IHe as [a1 [Hext1 [Hfr1 [Hle1 [Hwa' [Hm1 [Hl1' Haeq]]]]]]].
      destruct (c_dag_same a' e) eqn:Esame.
      - pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 Hwa')))
                      (proj2 (proj2 (proj2 (c_wf_mono Hext1 Hw1)))) Esame) as Ea.
        exists a1; split_conj;
          [ exact Hext1 | exact Hfr1 | exact Hle1
          | eapply c_wf_mono; [exact Hext1 | exact Hwe]
          | exact Hm1 | exact Hl1'
          | simpl; rewrite name_eqb_refl, Nat.eqb_refl; eapply expr_eqb_trans; [apply expr_eqb_sym; exact Ea | exact Haeq] ].
      - set (a2 := amap_set a1 n1 (EProj n n0 (c_erase a'))).
        assert (Hext2 : amap_extends a1 a2) by (apply amap_set_extends, amap_fresh_none, Hfr1).
        exists a2; split_conj;
          [ eapply amap_extends_trans; eassumption | apply amap_fresh_set; exact Hfr1 | lia
          | eapply c_wf_tag_dag; [apply c_wf_mk_cproj; eapply c_wf_mono; eassumption | apply amap_set_eq | apply expr_eqb_refl]
          | eapply subst_memo_wf_mono; eassumption
          | eapply subst_lmemo_wf_mono; eassumption
          | simpl; rewrite name_eqb_refl, Nat.eqb_refl, Haeq; reflexivity ]. }
    unfold ce_dag in *; cbn [c_meta] in *; destruct (cm_dag c) as [eid|] eqn:Edag; [| exact Hstep].
    destruct (pmap2_find (Pos.of_succ_nat index) eid memo) as [v|] eqn:Efind.
    + destruct (Hm _ _ _ Efind) as [Hwv [i0 [e0 [Hik [Ha0 Heq0]]]]].
      assert (Hi0 : i0 = index) by (apply Pos_of_succ_nat_inj; symmetry; exact Hik); subst i0.
      destruct (Hd eid eq_refl) as [e1' [Ha1 Heq1]].
      rewrite Ha0 in Ha1; inversion Ha1; subst e1'.
      exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia.
      eapply expr_eqb_trans; [exact Heq0 | apply expr_eqb_subst; [apply expr_eqb_refl | apply expr_eqb_sym; exact Heq1]].
    + match type of Hstep with match ?X with _ => _ end => destruct X as [[[r m'] l'] nid'] end.
      destruct Hstep as [a2 [Hext2 [Hfr2 [Hle2 [Hwr [Hm2 [Hl2 Hreq]]]]]]].
      destruct (Hd eid eq_refl) as [e0 [Ha0 Heq0]].
      exists a2; split_conj; try assumption.
      eapply subst_memo_wf_add; [exact Hm2 | exact Hwr | apply Hext2; exact Ha0 |].
      eapply expr_eqb_trans; [exact Hreq | exact (expr_eqb_subst index (expr_eqb_refl (c_erase value)) Heq0)].
  - (* CMData *)
    pose proof Hwe as [[_ Hl1] [[_ Hf1] [[_ Hp1] [Hd Hd1]]]].
    assert (Hw1 : c_wf amap e) by (repeat split; assumption).
    assert (Hstep :
      let '(r, m', l', nid') :=
        let '(a', m1, l1, n1) := cm_subst_go index (Pos.of_succ_nat index) value e memo lmemo nid in
        if c_dag_same a' e then (CMData c e, m1, l1, n1)
        else (c_tag_dag n1 (mk_cmdata a'), m1, l1, Pos.succ n1) in
      exists amap',
        amap_extends amap amap' /\ amap_fresh_bound amap' nid' /\ Pos.le nid nid' /\
        c_wf amap' r /\ subst_memo_wf value amap' m' /\ subst_lmemo_wf value amap' l' /\
        expr_eqb (c_erase r) (EMData (subst index (c_erase value) (c_erase e))) = true).
    { specialize (IHe index memo lmemo nid amap Hfr Hwval Hw1 Hm Hl).
      destruct (cm_subst_go index (Pos.of_succ_nat index) value e memo lmemo nid) as [[[a' m1] l1] n1].
      destruct IHe as [a1 [Hext1 [Hfr1 [Hle1 [Hwa' [Hm1 [Hl1' Haeq]]]]]]].
      destruct (c_dag_same a' e) eqn:Esame.
      - pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 Hwa')))
                      (proj2 (proj2 (proj2 (c_wf_mono Hext1 Hw1)))) Esame) as Ea.
        exists a1; split_conj;
          [ exact Hext1 | exact Hfr1 | exact Hle1
          | eapply c_wf_mono; [exact Hext1 | exact Hwe]
          | exact Hm1 | exact Hl1'
          | simpl; eapply expr_eqb_trans; [apply expr_eqb_sym; exact Ea | exact Haeq] ].
      - set (a2 := amap_set a1 n1 (EMData (c_erase a'))).
        assert (Hext2 : amap_extends a1 a2) by (apply amap_set_extends, amap_fresh_none, Hfr1).
        exists a2; split_conj;
          [ eapply amap_extends_trans; eassumption | apply amap_fresh_set; exact Hfr1 | lia
          | eapply c_wf_tag_dag; [apply c_wf_mk_cmdata; eapply c_wf_mono; eassumption | apply amap_set_eq | apply expr_eqb_refl]
          | eapply subst_memo_wf_mono; eassumption
          | eapply subst_lmemo_wf_mono; eassumption
          | simpl; exact Haeq ]. }
    unfold ce_dag in *; cbn [c_meta] in *; destruct (cm_dag c) as [eid|] eqn:Edag; [| exact Hstep].
    destruct (pmap2_find (Pos.of_succ_nat index) eid memo) as [v|] eqn:Efind.
    + destruct (Hm _ _ _ Efind) as [Hwv [i0 [e0 [Hik [Ha0 Heq0]]]]].
      assert (Hi0 : i0 = index) by (apply Pos_of_succ_nat_inj; symmetry; exact Hik); subst i0.
      destruct (Hd eid eq_refl) as [e1' [Ha1 Heq1]].
      rewrite Ha0 in Ha1; inversion Ha1; subst e1'.
      exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia.
      eapply expr_eqb_trans; [exact Heq0 | apply expr_eqb_subst; [apply expr_eqb_refl | apply expr_eqb_sym; exact Heq1]].
    + match type of Hstep with match ?X with _ => _ end => destruct X as [[[r m'] l'] nid'] end.
      destruct Hstep as [a2 [Hext2 [Hfr2 [Hle2 [Hwr [Hm2 [Hl2 Hreq]]]]]]].
      destruct (Hd eid eq_refl) as [e0 [Ha0 Heq0]].
      exists a2; split_conj; try assumption.
      eapply subst_memo_wf_add; [exact Hm2 | exact Hwr | apply Hext2; exact Ha0 |].
      eapply expr_eqb_trans; [exact Hreq | exact (expr_eqb_subst index (expr_eqb_refl (c_erase value)) Heq0)].
  - (* CLit *) exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia; apply expr_eqb_refl.
Qed.

Lemma cm_subst_id_sound index value e nid amap :
  amap_fresh_bound amap nid ->
  c_wf amap value ->
  c_wf amap e ->
  let '(r, nid') := cm_subst_id index value e nid in
  exists amap',
    amap_extends amap amap' /\
    amap_fresh_bound amap' nid' /\
    Pos.le nid nid' /\
    c_wf amap' r /\
    expr_eqb (c_erase r) (subst index (c_erase value) (c_erase e)) = true.
Proof.
  intros Hfr Hwv Hwe. unfold cm_subst_id.
  destruct (ce_lbr e <=? index) eqn:Hle.
  - apply Nat.leb_le in Hle. pose proof (c_lbr_wf_eq (proj1 Hwe)) as Hl.
    unfold ce_lbr in Hle; rewrite Hl in Hle.
    rewrite subst_noop_when_scoped by exact Hle.
    exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia; apply expr_eqb_refl.
  - assert (Hm0 : subst_memo_wf value amap (PositiveMap.empty _)).
    { intros ik eid v Hf. unfold pmap2_find in Hf. rewrite PositiveMap.gempty in Hf; discriminate. }
    assert (Hl0 : subst_lmemo_wf value amap (PositiveMap.empty _)).
    { intros ik v Hf. rewrite PositiveMap.gempty in Hf; discriminate. }
    pose proof (cm_subst_go_sound index Hfr Hwv Hwe Hm0 Hl0) as Hg.
    destruct (cm_subst_go index (Pos.of_succ_nat index) value e (PositiveMap.empty _) (PositiveMap.empty _) nid) as [[[r m'] l'] nid'].
    destruct Hg as [a' [Hext [Hfr' [Hle' [Hwr [_ [_ Heq]]]]]]].
    exists a'; split_conj; assumption.
Qed.

Lemma cm_instantiate_id_sound body value nid amap :
  amap_fresh_bound amap nid ->
  c_wf amap value ->
  c_wf amap body ->
  let '(r, nid') := cm_instantiate_id body value nid in
  exists amap',
    amap_extends amap amap' /\
    amap_fresh_bound amap' nid' /\
    Pos.le nid nid' /\
    c_wf amap' r /\
    expr_eqb (c_erase r) (instantiate (c_erase body) (c_erase value)) = true.
Proof. exact (cm_subst_id_sound 0 (value := value) (e := body) (nid := nid) (amap := amap)). Qed.

(* --- Soundness of cm_subst_many_go & cm_subst_many_id --- *)

Lemma subst_many_nil e : forall idx, subst_many idx [] e = e.
Proof.
  induction e; intro idx; simpl; try reflexivity;
    try (rewrite IHe1, IHe2; reflexivity);
    try (rewrite IHe1, IHe2, IHe3; reflexivity);
    try (rewrite IHe; reflexivity).
  destruct (n <? idx); [reflexivity |].
  destruct (n - idx); simpl; rewrite Nat.sub_0_r; reflexivity.
Qed.

Lemma subst_many_singleton v e : forall idx, subst_many idx [v] e = subst idx v e.
Proof.
  induction e; intro idx; simpl; try reflexivity;
    try (rewrite IHe1, IHe2; reflexivity);
    try (rewrite IHe1, IHe2, IHe3; reflexivity);
    try (rewrite IHe; reflexivity).
  destruct (n <? idx) eqn:Hlt.
  - apply Nat.ltb_lt in Hlt.
    destruct (Nat.eqb n idx) eqn:Heq; [apply Nat.eqb_eq in Heq; lia |].
    destruct (idx <? n) eqn:Hgt; [apply Nat.ltb_lt in Hgt; lia | reflexivity].
  - apply Nat.ltb_ge in Hlt.
    destruct (n - idx) as [|k] eqn:Hsub.
    + assert (Hn : n = idx) by lia. subst n. rewrite Nat.eqb_refl. reflexivity.
    + assert (Hne : Nat.eqb n idx = false) by (apply Nat.eqb_neq; lia).
      assert (Hgt : (idx <? n) = true) by (apply Nat.ltb_lt; lia).
      rewrite Hne, Hgt. destruct k; simpl; f_equal; lia.
Qed.

Definition subst_many_memo_wf (values : list cexpr) (amap : positive -> option expr) (memo : c_dmemo2) : Prop :=
  forall ik eid v,
    pmap2_find ik eid memo = Some v ->
    c_wf amap v /\
    exists idx e0,
      ik = Pos.of_succ_nat idx /\
      amap eid = Some e0 /\
      expr_eqb (c_erase v) (subst_many idx (map c_erase values) e0) = true.

Definition subst_many_lmemo_wf (values : list cexpr) (amap : positive -> option expr) (lmemo : c_dmemo2) : Prop :=
  forall ik pk v,
    pmap2_find ik pk lmemo = Some v ->
    c_wf amap v /\
    exists idx pos val,
      ik = Pos.of_succ_nat idx /\
      pk = Pos.of_succ_nat pos /\
      nth_error values pos = Some val /\
      expr_eqb (c_erase v) (lift idx 0 (c_erase val)) = true.

Lemma subst_many_memo_wf_mono values a1 a2 memo :
  amap_extends a1 a2 -> subst_many_memo_wf values a1 memo -> subst_many_memo_wf values a2 memo.
Proof.
  intros Hext Hm ik eid v Hf.
  destruct (Hm ik eid v Hf) as [Hw [idx [e0 [Hik [Ha Heq]]]]].
  split; [eapply c_wf_mono; eassumption |].
  exists idx, e0; split_conj; [exact Hik | apply Hext; exact Ha | exact Heq].
Qed.

Lemma subst_many_lmemo_wf_mono values a1 a2 lmemo :
  amap_extends a1 a2 -> subst_many_lmemo_wf values a1 lmemo -> subst_many_lmemo_wf values a2 lmemo.
Proof.
  intros Hext Hl ik pk v Hf.
  destruct (Hl ik pk v Hf) as [Hw [idx [pos [val [Hik [Hpk [Hnth Heq]]]]]]].
  split; [eapply c_wf_mono; eassumption |].
  exists idx, pos, val; split_conj; assumption.
Qed.

Lemma subst_many_memo_wf_add values amap memo idx eid e0 v :
  subst_many_memo_wf values amap memo ->
  c_wf amap v ->
  amap eid = Some e0 ->
  expr_eqb (c_erase v) (subst_many idx (map c_erase values) e0) = true ->
  subst_many_memo_wf values amap (pmap2_add (Pos.of_succ_nat idx) eid v memo).
Proof.
  intros Hm Hwv Ha Heq ik j w Hf.
  destruct (Pos.eq_dec ik (Pos.of_succ_nat idx)) as [->|H1];
    [destruct (Pos.eq_dec j eid) as [->|H2] |].
  - rewrite pmap2_find_add_eq in Hf. inversion Hf; subst w.
    split; [exact Hwv | exists idx, e0; split_conj; try reflexivity; assumption].
  - rewrite pmap2_find_add_neq in Hf by (right; exact H2). apply Hm; exact Hf.
  - rewrite pmap2_find_add_neq in Hf by (left; exact H1). apply Hm; exact Hf.
Qed.

Lemma subst_many_lmemo_wf_add values amap lmemo idx pos val v :
  subst_many_lmemo_wf values amap lmemo ->
  c_wf amap v ->
  nth_error values pos = Some val ->
  expr_eqb (c_erase v) (lift idx 0 (c_erase val)) = true ->
  subst_many_lmemo_wf values amap (pmap2_add (Pos.of_succ_nat idx) (Pos.of_succ_nat pos) v lmemo).
Proof.
  intros Hl Hwv Hnth Heq ik pk w Hf.
  destruct (Pos.eq_dec ik (Pos.of_succ_nat idx)) as [->|H1];
    [destruct (Pos.eq_dec pk (Pos.of_succ_nat pos)) as [->|H2] |].
  - rewrite pmap2_find_add_eq in Hf. inversion Hf; subst w.
    split; [exact Hwv | exists idx, pos, val; split_conj; try reflexivity; assumption].
  - rewrite pmap2_find_add_neq in Hf by (right; exact H2). apply Hl; exact Hf.
  - rewrite pmap2_find_add_neq in Hf by (left; exact H1). apply Hl; exact Hf.
Qed.

Lemma Forall_c_wf_mono a1 a2 xs :
  amap_extends a1 a2 -> Forall (c_wf a1) xs -> Forall (c_wf a2) xs.
Proof. intros Hext H. eapply Forall_impl; [intros x Hx; eapply c_wf_mono; eassumption | exact H]. Qed.

Lemma Forall_nth_error {A : Type} (P : A -> Prop) xs k x :
  Forall P xs -> nth_error xs k = Some x -> P x.
Proof.
  intros HF. revert k. induction HF as [|a rest Ha Hrest IH]; intros [|k] H; simpl in *; try discriminate.
  - inversion H; subst; exact Ha.
  - apply (IH k); exact H.
Qed.

Lemma expr_eqb_Forall2_refl xs : Forall2 (fun x y => expr_eqb x y = true) xs xs.
Proof. induction xs; constructor; [apply expr_eqb_refl | exact IHxs]. Qed.

Lemma cm_subst_many_go_sound values e : forall index memo lmemo nid amap,
  amap_fresh_bound amap nid ->
  Forall (c_wf amap) values ->
  c_wf amap e ->
  subst_many_memo_wf values amap memo ->
  subst_many_lmemo_wf values amap lmemo ->
  let '(r, memo', lmemo', nid') :=
    cm_subst_many_go index (Pos.of_succ_nat index) (List.length values) values e memo lmemo nid in
  exists amap',
    amap_extends amap amap' /\
    amap_fresh_bound amap' nid' /\
    Pos.le nid nid' /\
    c_wf amap' r /\
    subst_many_memo_wf values amap' memo' /\
    subst_many_lmemo_wf values amap' lmemo' /\
    expr_eqb (c_erase r) (subst_many index (map c_erase values) (c_erase e)) = true.
Proof.
  induction e; intros index memo lmemo nid amap Hfr Hwvals Hwe Hm Hl;
    cbn [cm_subst_many_go];
    destruct (ce_lbr _ <=? index) eqn:Hle;
    try (apply Nat.leb_le in Hle; pose proof (c_lbr_wf_eq (proj1 Hwe)) as Hlb;
         unfold ce_lbr in Hle; rewrite Hlb in Hle;
         rewrite subst_many_noop_when_scoped by exact Hle;
         exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia; apply expr_eqb_refl).
  - (* CBVar *)
    destruct (n <? index) eqn:Hlt.
    + exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia.
      simpl. rewrite Hlt. apply Nat.eqb_refl.
    + destruct (nth_error values (n - index)) as [val|] eqn:Enth.
      * assert (Hmap : nth_error (map c_erase values) (n - index) = Some (c_erase val))
          by (rewrite nth_error_map, Enth; reflexivity).
        assert (Hwval : c_wf amap val) by (eapply Forall_nth_error; eassumption).
        destruct index as [|idx].
        -- exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia.
           simpl. rewrite Hmap. apply expr_eqb_refl.
        -- destruct (Nat.eqb (ce_lbr val) 0) eqn:Hv0.
           ++ apply Nat.eqb_eq in Hv0. pose proof (c_lbr_wf_eq (proj1 Hwval)) as Hvl.
              unfold ce_lbr in Hv0; rewrite Hvl in Hv0.
              exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia.
              simpl. rewrite Hlt, Hmap. rewrite lift_noop_when_scoped by lia. apply expr_eqb_refl.
           ++ destruct (pmap2_find (Pos.of_succ_nat (S idx)) (Pos.of_succ_nat (n - S idx)) lmemo) as [v'|] eqn:Efind.
              ** destruct (Hl _ _ _ Efind) as [Hwv' [i0 [p0 [val0 [Hi0 [Hp0 [Hnth0 Heqv']]]]]]].
                 assert (Hi : i0 = S idx) by (apply Pos_of_succ_nat_inj; symmetry; exact Hi0); subst i0.
                 assert (Hp : p0 = n - S idx) by (apply Pos_of_succ_nat_inj; symmetry; exact Hp0); subst p0.
                 rewrite Enth in Hnth0; inversion Hnth0; subst val0.
                 exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia.
                 simpl. rewrite Hlt, Hmap. exact Heqv'.
              ** pose proof (cm_lift_id_sound (S idx) 0 Hfr Hwval) as Hlf.
                 destruct (cm_lift_id (S idx) 0 val nid) as [v' nid'].
                 destruct Hlf as [a1 [Hext1 [Hfr1 [Hle1 [Hwv' Heqv']]]]].
                 exists a1; split_conj; try assumption;
                   [ eapply subst_many_memo_wf_mono; eassumption
                   | eapply subst_many_lmemo_wf_add; [eapply subst_many_lmemo_wf_mono; eassumption | exact Hwv' | exact Enth | exact Heqv']
                   | simpl; rewrite Hlt, Hmap; exact Heqv' ].
      * assert (Hmap : nth_error (map c_erase values) (n - index) = None)
          by (rewrite nth_error_map, Enth; reflexivity).
        exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia;
          [apply c_wf_mk_cbvar | simpl; rewrite Hlt, Hmap, length_map; apply Nat.eqb_refl].
  - (* CFVar *) exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia; apply expr_eqb_refl.
  - (* CMVar *) exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia; apply expr_eqb_refl.
  - (* CSort *) exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia; apply expr_eqb_refl.
  - (* CConst *) exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia; apply expr_eqb_refl.
  - (* CApp *)
    pose proof Hwe as [[_ [Hl1 Hl2]] [[_ [Hf1 Hf2]] [[_ [Hp1 Hp2]] [Hd [Hd1 Hd2]]]]].
    assert (Hw1 : c_wf amap e1) by (repeat split; assumption).
    assert (Hw2 : c_wf amap e2) by (repeat split; assumption).
    assert (Hstep :
      let '(r, m', l', nid') :=
        let '(f', m1, l1, n1) := cm_subst_many_go index (Pos.of_succ_nat index) (List.length values) values e1 memo lmemo nid in
        let '(a', m2, l2, n2) := cm_subst_many_go index (Pos.of_succ_nat index) (List.length values) values e2 m1 l1 n1 in
        if c_dag_same f' e1 && c_dag_same a' e2 then (CApp c e1 e2, m2, l2, n2)
        else (c_tag_dag n2 (mk_capp f' a'), m2, l2, Pos.succ n2) in
      exists amap',
        amap_extends amap amap' /\ amap_fresh_bound amap' nid' /\ Pos.le nid nid' /\
        c_wf amap' r /\ subst_many_memo_wf values amap' m' /\ subst_many_lmemo_wf values amap' l' /\
        expr_eqb (c_erase r) (EApp (subst_many index (map c_erase values) (c_erase e1)) (subst_many index (map c_erase values) (c_erase e2))) = true).
    { specialize (IHe1 index memo lmemo nid amap Hfr Hwvals Hw1 Hm Hl).
      destruct (cm_subst_many_go index (Pos.of_succ_nat index) (List.length values) values e1 memo lmemo nid) as [[[f' m1] l1] n1].
      destruct IHe1 as [a1 [Hext1 [Hfr1 [Hle1 [Hwf' [Hm1 [Hl1' Hfeq]]]]]]].
      specialize (IHe2 index m1 l1 n1 a1 Hfr1 (Forall_c_wf_mono Hext1 Hwvals) (c_wf_mono Hext1 Hw2) Hm1 Hl1').
      destruct (cm_subst_many_go index (Pos.of_succ_nat index) (List.length values) values e2 m1 l1 n1) as [[[a' m2] l2] n2].
      destruct IHe2 as [a2 [Hext2 [Hfr2 [Hle2 [Hwa' [Hm2 [Hl2' Haeq]]]]]]].
      destruct (c_dag_same f' e1 && c_dag_same a' e2) eqn:Esame.
      - apply andb_true_iff in Esame as [Es1 Es2].
        pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 (c_wf_mono Hext2 Hwf'))))
                      (proj2 (proj2 (proj2 (c_wf_mono (amap_extends_trans Hext1 Hext2) Hw1)))) Es1) as Ef.
        pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 Hwa')))
                      (proj2 (proj2 (proj2 (c_wf_mono (amap_extends_trans Hext1 Hext2) Hw2)))) Es2) as Ea.
        exists a2; split_conj;
          [ eapply amap_extends_trans; eassumption | exact Hfr2 | lia
          | eapply c_wf_mono; [exact (amap_extends_trans Hext1 Hext2) | exact Hwe]
          | exact Hm2 | exact Hl2'
          | simpl; rewrite andb_true_iff; split; [eapply expr_eqb_trans; [apply expr_eqb_sym; exact Ef | exact Hfeq]
                                                 | eapply expr_eqb_trans; [apply expr_eqb_sym; exact Ea | exact Haeq]] ].
      - set (a3 := amap_set a2 n2 (EApp (c_erase f') (c_erase a'))).
        assert (Hext3 : amap_extends a2 a3) by (apply amap_set_extends, amap_fresh_none, Hfr2).
        exists a3; split_conj;
          [ eapply amap_extends_trans; [exact Hext1 | eapply amap_extends_trans; eassumption]
          | apply amap_fresh_set; exact Hfr2 | lia
          | eapply c_wf_tag_dag; [apply c_wf_mk_capp; [eapply c_wf_mono; [exact (amap_extends_trans Hext2 Hext3) | exact Hwf'] | eapply c_wf_mono; eassumption] | apply amap_set_eq | apply expr_eqb_refl]
          | eapply subst_many_memo_wf_mono; eassumption
          | eapply subst_many_lmemo_wf_mono; eassumption
          | simpl; rewrite Hfeq, Haeq; reflexivity ]. }
    unfold ce_dag in *; cbn [c_meta] in *; destruct (cm_dag c) as [eid|] eqn:Edag; [| exact Hstep].
    destruct (pmap2_find (Pos.of_succ_nat index) eid memo) as [v|] eqn:Efind.
    + destruct (Hm _ _ _ Efind) as [Hwv [i0 [e0 [Hik [Ha0 Heq0]]]]].
      assert (Hi0 : i0 = index) by (apply Pos_of_succ_nat_inj; symmetry; exact Hik); subst i0.
      destruct (Hd eid eq_refl) as [e1' [Ha1 Heq1]].
      rewrite Ha0 in Ha1; inversion Ha1; subst e1'.
      exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia.
      eapply expr_eqb_trans; [exact Heq0 | apply expr_eqb_subst_many; [apply expr_eqb_Forall2_refl | apply expr_eqb_sym; exact Heq1]].
    + match type of Hstep with match ?X with _ => _ end => destruct X as [[[r m'] l'] nid'] end.
      destruct Hstep as [a3 [Hext3 [Hfr3 [Hle3 [Hwr [Hm3 [Hl3 Hreq]]]]]]].
      destruct (Hd eid eq_refl) as [e0 [Ha0 Heq0]].
      exists a3; split_conj; try assumption.
      eapply subst_many_memo_wf_add; [exact Hm3 | exact Hwr | apply Hext3; exact Ha0 |].
      eapply expr_eqb_trans; [exact Hreq | exact (expr_eqb_subst_many index (expr_eqb_Forall2_refl (map c_erase values)) Heq0)].
  - (* CLam *)
    pose proof Hwe as [[_ [Hl1 Hl2]] [[_ [Hf1 Hf2]] [[_ [Hp1 Hp2]] [Hd [Hd1 Hd2]]]]].
    assert (Hw1 : c_wf amap e1) by (repeat split; assumption).
    assert (Hw2 : c_wf amap e2) by (repeat split; assumption).
    rewrite Pos_succ_of_succ_nat.
    assert (Hstep :
      let '(r, m', l', nid') :=
        let '(d', m1, l1, n1) := cm_subst_many_go index (Pos.of_succ_nat index) (List.length values) values e1 memo lmemo nid in
        let '(b', m2, l2, n2) := cm_subst_many_go (S index) (Pos.of_succ_nat (S index)) (List.length values) values e2 m1 l1 n1 in
        if c_dag_same d' e1 && c_dag_same b' e2 then (CLam c n b e1 e2, m2, l2, n2)
        else (c_tag_dag n2 (mk_clam n b d' b'), m2, l2, Pos.succ n2) in
      exists amap',
        amap_extends amap amap' /\ amap_fresh_bound amap' nid' /\ Pos.le nid nid' /\
        c_wf amap' r /\ subst_many_memo_wf values amap' m' /\ subst_many_lmemo_wf values amap' l' /\
        expr_eqb (c_erase r) (ELam n b (subst_many index (map c_erase values) (c_erase e1)) (subst_many (S index) (map c_erase values) (c_erase e2))) = true).
    { specialize (IHe1 index memo lmemo nid amap Hfr Hwvals Hw1 Hm Hl).
      destruct (cm_subst_many_go index (Pos.of_succ_nat index) (List.length values) values e1 memo lmemo nid) as [[[d' m1] l1] n1].
      destruct IHe1 as [a1 [Hext1 [Hfr1 [Hle1 [Hwd' [Hm1 [Hl1' Hdeq]]]]]]].
      specialize (IHe2 (S index) m1 l1 n1 a1 Hfr1 (Forall_c_wf_mono Hext1 Hwvals) (c_wf_mono Hext1 Hw2) Hm1 Hl1').
      destruct (cm_subst_many_go (S index) (Pos.of_succ_nat (S index)) (List.length values) values e2 m1 l1 n1) as [[[b' m2] l2] n2].
      destruct IHe2 as [a2 [Hext2 [Hfr2 [Hle2 [Hwb' [Hm2 [Hl2' Hbeq]]]]]]].
      destruct (c_dag_same d' e1 && c_dag_same b' e2) eqn:Esame.
      - apply andb_true_iff in Esame as [Es1 Es2].
        pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 (c_wf_mono Hext2 Hwd'))))
                      (proj2 (proj2 (proj2 (c_wf_mono (amap_extends_trans Hext1 Hext2) Hw1)))) Es1) as Ed.
        pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 Hwb')))
                      (proj2 (proj2 (proj2 (c_wf_mono (amap_extends_trans Hext1 Hext2) Hw2)))) Es2) as Eb.
        exists a2; split_conj;
          [ eapply amap_extends_trans; eassumption | exact Hfr2 | lia
          | eapply c_wf_mono; [exact (amap_extends_trans Hext1 Hext2) | exact Hwe]
          | exact Hm2 | exact Hl2'
          | simpl; rewrite andb_true_iff; split; [eapply expr_eqb_trans; [apply expr_eqb_sym; exact Ed | exact Hdeq]
                                                 | eapply expr_eqb_trans; [apply expr_eqb_sym; exact Eb | exact Hbeq]] ].
      - set (a3 := amap_set a2 n2 (ELam n b (c_erase d') (c_erase b'))).
        assert (Hext3 : amap_extends a2 a3) by (apply amap_set_extends, amap_fresh_none, Hfr2).
        exists a3; split_conj;
          [ eapply amap_extends_trans; [exact Hext1 | eapply amap_extends_trans; eassumption]
          | apply amap_fresh_set; exact Hfr2 | lia
          | eapply c_wf_tag_dag; [apply c_wf_mk_clam; [eapply c_wf_mono; [exact (amap_extends_trans Hext2 Hext3) | exact Hwd'] | eapply c_wf_mono; eassumption] | apply amap_set_eq | apply expr_eqb_refl]
          | eapply subst_many_memo_wf_mono; eassumption
          | eapply subst_many_lmemo_wf_mono; eassumption
          | simpl; rewrite Hdeq, Hbeq; reflexivity ]. }
    unfold ce_dag in *; cbn [c_meta] in *; destruct (cm_dag c) as [eid|] eqn:Edag; [| exact Hstep].
    destruct (pmap2_find (Pos.of_succ_nat index) eid memo) as [v|] eqn:Efind.
    + destruct (Hm _ _ _ Efind) as [Hwv [i0 [e0 [Hik [Ha0 Heq0]]]]].
      assert (Hi0 : i0 = index) by (apply Pos_of_succ_nat_inj; symmetry; exact Hik); subst i0.
      destruct (Hd eid eq_refl) as [e1' [Ha1 Heq1]].
      rewrite Ha0 in Ha1; inversion Ha1; subst e1'.
      exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia.
      eapply expr_eqb_trans; [exact Heq0 | apply expr_eqb_subst_many; [apply expr_eqb_Forall2_refl | apply expr_eqb_sym; exact Heq1]].
    + match type of Hstep with match ?X with _ => _ end => destruct X as [[[r m'] l'] nid'] end.
      destruct Hstep as [a3 [Hext3 [Hfr3 [Hle3 [Hwr [Hm3 [Hl3 Hreq]]]]]]].
      destruct (Hd eid eq_refl) as [e0 [Ha0 Heq0]].
      exists a3; split_conj; try assumption.
      eapply subst_many_memo_wf_add; [exact Hm3 | exact Hwr | apply Hext3; exact Ha0 |].
      eapply expr_eqb_trans; [exact Hreq | exact (expr_eqb_subst_many index (expr_eqb_Forall2_refl (map c_erase values)) Heq0)].
  - (* CPi *)
    pose proof Hwe as [[_ [Hl1 Hl2]] [[_ [Hf1 Hf2]] [[_ [Hp1 Hp2]] [Hd [Hd1 Hd2]]]]].
    assert (Hw1 : c_wf amap e1) by (repeat split; assumption).
    assert (Hw2 : c_wf amap e2) by (repeat split; assumption).
    rewrite Pos_succ_of_succ_nat.
    assert (Hstep :
      let '(r, m', l', nid') :=
        let '(d', m1, l1, n1) := cm_subst_many_go index (Pos.of_succ_nat index) (List.length values) values e1 memo lmemo nid in
        let '(b', m2, l2, n2) := cm_subst_many_go (S index) (Pos.of_succ_nat (S index)) (List.length values) values e2 m1 l1 n1 in
        if c_dag_same d' e1 && c_dag_same b' e2 then (CPi c n b e1 e2, m2, l2, n2)
        else (c_tag_dag n2 (mk_cpi n b d' b'), m2, l2, Pos.succ n2) in
      exists amap',
        amap_extends amap amap' /\ amap_fresh_bound amap' nid' /\ Pos.le nid nid' /\
        c_wf amap' r /\ subst_many_memo_wf values amap' m' /\ subst_many_lmemo_wf values amap' l' /\
        expr_eqb (c_erase r) (EPi n b (subst_many index (map c_erase values) (c_erase e1)) (subst_many (S index) (map c_erase values) (c_erase e2))) = true).
    { specialize (IHe1 index memo lmemo nid amap Hfr Hwvals Hw1 Hm Hl).
      destruct (cm_subst_many_go index (Pos.of_succ_nat index) (List.length values) values e1 memo lmemo nid) as [[[d' m1] l1] n1].
      destruct IHe1 as [a1 [Hext1 [Hfr1 [Hle1 [Hwd' [Hm1 [Hl1' Hdeq]]]]]]].
      specialize (IHe2 (S index) m1 l1 n1 a1 Hfr1 (Forall_c_wf_mono Hext1 Hwvals) (c_wf_mono Hext1 Hw2) Hm1 Hl1').
      destruct (cm_subst_many_go (S index) (Pos.of_succ_nat (S index)) (List.length values) values e2 m1 l1 n1) as [[[b' m2] l2] n2].
      destruct IHe2 as [a2 [Hext2 [Hfr2 [Hle2 [Hwb' [Hm2 [Hl2' Hbeq]]]]]]].
      destruct (c_dag_same d' e1 && c_dag_same b' e2) eqn:Esame.
      - apply andb_true_iff in Esame as [Es1 Es2].
        pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 (c_wf_mono Hext2 Hwd'))))
                      (proj2 (proj2 (proj2 (c_wf_mono (amap_extends_trans Hext1 Hext2) Hw1)))) Es1) as Ed.
        pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 Hwb')))
                      (proj2 (proj2 (proj2 (c_wf_mono (amap_extends_trans Hext1 Hext2) Hw2)))) Es2) as Eb.
        exists a2; split_conj;
          [ eapply amap_extends_trans; eassumption | exact Hfr2 | lia
          | eapply c_wf_mono; [exact (amap_extends_trans Hext1 Hext2) | exact Hwe]
          | exact Hm2 | exact Hl2'
          | simpl; rewrite andb_true_iff; split; [eapply expr_eqb_trans; [apply expr_eqb_sym; exact Ed | exact Hdeq]
                                                 | eapply expr_eqb_trans; [apply expr_eqb_sym; exact Eb | exact Hbeq]] ].
      - set (a3 := amap_set a2 n2 (EPi n b (c_erase d') (c_erase b'))).
        assert (Hext3 : amap_extends a2 a3) by (apply amap_set_extends, amap_fresh_none, Hfr2).
        exists a3; split_conj;
          [ eapply amap_extends_trans; [exact Hext1 | eapply amap_extends_trans; eassumption]
          | apply amap_fresh_set; exact Hfr2 | lia
          | eapply c_wf_tag_dag; [apply c_wf_mk_cpi; [eapply c_wf_mono; [exact (amap_extends_trans Hext2 Hext3) | exact Hwd'] | eapply c_wf_mono; eassumption] | apply amap_set_eq | apply expr_eqb_refl]
          | eapply subst_many_memo_wf_mono; eassumption
          | eapply subst_many_lmemo_wf_mono; eassumption
          | simpl; rewrite Hdeq, Hbeq; reflexivity ]. }
    unfold ce_dag in *; cbn [c_meta] in *; destruct (cm_dag c) as [eid|] eqn:Edag; [| exact Hstep].
    destruct (pmap2_find (Pos.of_succ_nat index) eid memo) as [v|] eqn:Efind.
    + destruct (Hm _ _ _ Efind) as [Hwv [i0 [e0 [Hik [Ha0 Heq0]]]]].
      assert (Hi0 : i0 = index) by (apply Pos_of_succ_nat_inj; symmetry; exact Hik); subst i0.
      destruct (Hd eid eq_refl) as [e1' [Ha1 Heq1]].
      rewrite Ha0 in Ha1; inversion Ha1; subst e1'.
      exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia.
      eapply expr_eqb_trans; [exact Heq0 | apply expr_eqb_subst_many; [apply expr_eqb_Forall2_refl | apply expr_eqb_sym; exact Heq1]].
    + match type of Hstep with match ?X with _ => _ end => destruct X as [[[r m'] l'] nid'] end.
      destruct Hstep as [a3 [Hext3 [Hfr3 [Hle3 [Hwr [Hm3 [Hl3 Hreq]]]]]]].
      destruct (Hd eid eq_refl) as [e0 [Ha0 Heq0]].
      exists a3; split_conj; try assumption.
      eapply subst_many_memo_wf_add; [exact Hm3 | exact Hwr | apply Hext3; exact Ha0 |].
      eapply expr_eqb_trans; [exact Hreq | exact (expr_eqb_subst_many index (expr_eqb_Forall2_refl (map c_erase values)) Heq0)].
  - (* CLet *)
    pose proof Hwe as [[_ [Hl1 [Hl2 Hl3]]] [[_ [Hf1 [Hf2 Hf3]]] [[_ [Hp1 [Hp2 Hp3]]] [Hd [Hd1 [Hd2 Hd3]]]]]].
    assert (Hw1 : c_wf amap e1) by (repeat split; assumption).
    assert (Hw2 : c_wf amap e2) by (repeat split; assumption).
    assert (Hw3 : c_wf amap e3) by (repeat split; assumption).
    rewrite Pos_succ_of_succ_nat.
    assert (Hstep :
      let '(r, m', l', nid') :=
        let '(t', m1, l1, n1) := cm_subst_many_go index (Pos.of_succ_nat index) (List.length values) values e1 memo lmemo nid in
        let '(v', m2, l2, n2) := cm_subst_many_go index (Pos.of_succ_nat index) (List.length values) values e2 m1 l1 n1 in
        let '(b', m3, l3, n3) := cm_subst_many_go (S index) (Pos.of_succ_nat (S index)) (List.length values) values e3 m2 l2 n2 in
        if c_dag_same t' e1 && c_dag_same v' e2 && c_dag_same b' e3 then (CLet c n e1 e2 e3 b, m3, l3, n3)
        else (c_tag_dag n3 (mk_clet n t' v' b' b), m3, l3, Pos.succ n3) in
      exists amap',
        amap_extends amap amap' /\ amap_fresh_bound amap' nid' /\ Pos.le nid nid' /\
        c_wf amap' r /\ subst_many_memo_wf values amap' m' /\ subst_many_lmemo_wf values amap' l' /\
        expr_eqb (c_erase r) (ELet n (subst_many index (map c_erase values) (c_erase e1)) (subst_many index (map c_erase values) (c_erase e2)) (subst_many (S index) (map c_erase values) (c_erase e3)) b) = true).
    { specialize (IHe1 index memo lmemo nid amap Hfr Hwvals Hw1 Hm Hl).
      destruct (cm_subst_many_go index (Pos.of_succ_nat index) (List.length values) values e1 memo lmemo nid) as [[[t' m1] l1] n1].
      destruct IHe1 as [a1 [Hext1 [Hfr1 [Hle1 [Hwt' [Hm1 [Hl1' Hteq]]]]]]].
      specialize (IHe2 index m1 l1 n1 a1 Hfr1 (Forall_c_wf_mono Hext1 Hwvals) (c_wf_mono Hext1 Hw2) Hm1 Hl1').
      destruct (cm_subst_many_go index (Pos.of_succ_nat index) (List.length values) values e2 m1 l1 n1) as [[[v' m2] l2] n2].
      destruct IHe2 as [a2 [Hext2 [Hfr2 [Hle2 [Hwv' [Hm2 [Hl2' Hveq]]]]]]].
      specialize (IHe3 (S index) m2 l2 n2 a2 Hfr2 (Forall_c_wf_mono (amap_extends_trans Hext1 Hext2) Hwvals)
                   (c_wf_mono (amap_extends_trans Hext1 Hext2) Hw3) Hm2 Hl2').
      destruct (cm_subst_many_go (S index) (Pos.of_succ_nat (S index)) (List.length values) values e3 m2 l2 n2) as [[[b' m3] l3] n3].
      destruct IHe3 as [a3 [Hext3 [Hfr3 [Hle3 [Hwb' [Hm3 [Hl3' Hbeq]]]]]]].
      destruct (c_dag_same t' e1 && c_dag_same v' e2 && c_dag_same b' e3) eqn:Esame.
      - apply andb_true_iff in Esame as [Es12 Es3]. apply andb_true_iff in Es12 as [Es1 Es2].
        assert (H123 : amap_extends amap a3) by (eapply amap_extends_trans; [exact Hext1 | eapply amap_extends_trans; eassumption]).
        pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 (c_wf_mono (amap_extends_trans Hext2 Hext3) Hwt'))))
                      (proj2 (proj2 (proj2 (c_wf_mono H123 Hw1)))) Es1) as Et.
        pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 (c_wf_mono Hext3 Hwv'))))
                      (proj2 (proj2 (proj2 (c_wf_mono H123 Hw2)))) Es2) as Ev.
        pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 Hwb')))
                      (proj2 (proj2 (proj2 (c_wf_mono H123 Hw3)))) Es3) as Eb.
        exists a3; split_conj;
          [ exact H123 | exact Hfr3 | lia
          | eapply c_wf_mono; [exact H123 | exact Hwe]
          | exact Hm3 | exact Hl3'
          | simpl; rewrite !andb_true_iff; split_conj;
            [ eapply expr_eqb_trans; [apply expr_eqb_sym; exact Et | exact Hteq]
            | eapply expr_eqb_trans; [apply expr_eqb_sym; exact Ev | exact Hveq]
            | eapply expr_eqb_trans; [apply expr_eqb_sym; exact Eb | exact Hbeq] ] ].
      - set (a4 := amap_set a3 n3 (ELet n (c_erase t') (c_erase v') (c_erase b') b)).
        assert (Hext4 : amap_extends a3 a4) by (apply amap_set_extends, amap_fresh_none, Hfr3).
        exists a4; split_conj;
          [ eapply amap_extends_trans; [exact Hext1 | eapply amap_extends_trans; [exact Hext2 | eapply amap_extends_trans; eassumption]]
          | apply amap_fresh_set; exact Hfr3 | lia
          | eapply c_wf_tag_dag;
            [ apply c_wf_mk_clet;
              [ eapply c_wf_mono; [exact (amap_extends_trans Hext2 (amap_extends_trans Hext3 Hext4)) | exact Hwt']
              | eapply c_wf_mono; [exact (amap_extends_trans Hext3 Hext4) | exact Hwv']
              | eapply c_wf_mono; eassumption ]
            | apply amap_set_eq | apply expr_eqb_refl ]
          | eapply subst_many_memo_wf_mono; eassumption
          | eapply subst_many_lmemo_wf_mono; eassumption
          | simpl; rewrite Hteq, Hveq, Hbeq; reflexivity ]. }
    unfold ce_dag in *; cbn [c_meta] in *; destruct (cm_dag c) as [eid|] eqn:Edag; [| exact Hstep].
    destruct (pmap2_find (Pos.of_succ_nat index) eid memo) as [v|] eqn:Efind.
    + destruct (Hm _ _ _ Efind) as [Hwv [i0 [e0 [Hik [Ha0 Heq0]]]]].
      assert (Hi0 : i0 = index) by (apply Pos_of_succ_nat_inj; symmetry; exact Hik); subst i0.
      destruct (Hd eid eq_refl) as [e1' [Ha1 Heq1]].
      rewrite Ha0 in Ha1; inversion Ha1; subst e1'.
      exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia.
      eapply expr_eqb_trans; [exact Heq0 | apply expr_eqb_subst_many; [apply expr_eqb_Forall2_refl | apply expr_eqb_sym; exact Heq1]].
    + match type of Hstep with match ?X with _ => _ end => destruct X as [[[r m'] l'] nid'] end.
      destruct Hstep as [a4 [Hext4 [Hfr4 [Hle4 [Hwr [Hm4 [Hl4 Hreq]]]]]]].
      destruct (Hd eid eq_refl) as [e0 [Ha0 Heq0]].
      exists a4; split_conj; try assumption.
      eapply subst_many_memo_wf_add; [exact Hm4 | exact Hwr | apply Hext4; exact Ha0 |].
      eapply expr_eqb_trans; [exact Hreq | exact (expr_eqb_subst_many index (expr_eqb_Forall2_refl (map c_erase values)) Heq0)].
  - (* CProj *)
    pose proof Hwe as [[_ Hl1] [[_ Hf1] [[_ Hp1] [Hd Hd1]]]].
    assert (Hw1 : c_wf amap e) by (repeat split; assumption).
    assert (Hstep :
      let '(r, m', l', nid') :=
        let '(a', m1, l1, n1) := cm_subst_many_go index (Pos.of_succ_nat index) (List.length values) values e memo lmemo nid in
        if c_dag_same a' e then (CProj c n n0 e, m1, l1, n1)
        else (c_tag_dag n1 (mk_cproj n n0 a'), m1, l1, Pos.succ n1) in
      exists amap',
        amap_extends amap amap' /\ amap_fresh_bound amap' nid' /\ Pos.le nid nid' /\
        c_wf amap' r /\ subst_many_memo_wf values amap' m' /\ subst_many_lmemo_wf values amap' l' /\
        expr_eqb (c_erase r) (EProj n n0 (subst_many index (map c_erase values) (c_erase e))) = true).
    { specialize (IHe index memo lmemo nid amap Hfr Hwvals Hw1 Hm Hl).
      destruct (cm_subst_many_go index (Pos.of_succ_nat index) (List.length values) values e memo lmemo nid) as [[[a' m1] l1] n1].
      destruct IHe as [a1 [Hext1 [Hfr1 [Hle1 [Hwa' [Hm1 [Hl1' Haeq]]]]]]].
      destruct (c_dag_same a' e) eqn:Esame.
      - pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 Hwa')))
                      (proj2 (proj2 (proj2 (c_wf_mono Hext1 Hw1)))) Esame) as Ea.
        exists a1; split_conj;
          [ exact Hext1 | exact Hfr1 | exact Hle1
          | eapply c_wf_mono; [exact Hext1 | exact Hwe]
          | exact Hm1 | exact Hl1'
          | simpl; rewrite name_eqb_refl, Nat.eqb_refl; eapply expr_eqb_trans; [apply expr_eqb_sym; exact Ea | exact Haeq] ].
      - set (a2 := amap_set a1 n1 (EProj n n0 (c_erase a'))).
        assert (Hext2 : amap_extends a1 a2) by (apply amap_set_extends, amap_fresh_none, Hfr1).
        exists a2; split_conj;
          [ eapply amap_extends_trans; eassumption | apply amap_fresh_set; exact Hfr1 | lia
          | eapply c_wf_tag_dag; [apply c_wf_mk_cproj; eapply c_wf_mono; eassumption | apply amap_set_eq | apply expr_eqb_refl]
          | eapply subst_many_memo_wf_mono; eassumption
          | eapply subst_many_lmemo_wf_mono; eassumption
          | simpl; rewrite name_eqb_refl, Nat.eqb_refl, Haeq; reflexivity ]. }
    unfold ce_dag in *; cbn [c_meta] in *; destruct (cm_dag c) as [eid|] eqn:Edag; [| exact Hstep].
    destruct (pmap2_find (Pos.of_succ_nat index) eid memo) as [v|] eqn:Efind.
    + destruct (Hm _ _ _ Efind) as [Hwv [i0 [e0 [Hik [Ha0 Heq0]]]]].
      assert (Hi0 : i0 = index) by (apply Pos_of_succ_nat_inj; symmetry; exact Hik); subst i0.
      destruct (Hd eid eq_refl) as [e1' [Ha1 Heq1]].
      rewrite Ha0 in Ha1; inversion Ha1; subst e1'.
      exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia.
      eapply expr_eqb_trans; [exact Heq0 | apply expr_eqb_subst_many; [apply expr_eqb_Forall2_refl | apply expr_eqb_sym; exact Heq1]].
    + match type of Hstep with match ?X with _ => _ end => destruct X as [[[r m'] l'] nid'] end.
      destruct Hstep as [a2 [Hext2 [Hfr2 [Hle2 [Hwr [Hm2 [Hl2 Hreq]]]]]]].
      destruct (Hd eid eq_refl) as [e0 [Ha0 Heq0]].
      exists a2; split_conj; try assumption.
      eapply subst_many_memo_wf_add; [exact Hm2 | exact Hwr | apply Hext2; exact Ha0 |].
      eapply expr_eqb_trans; [exact Hreq | exact (expr_eqb_subst_many index (expr_eqb_Forall2_refl (map c_erase values)) Heq0)].
  - (* CMData *)
    pose proof Hwe as [[_ Hl1] [[_ Hf1] [[_ Hp1] [Hd Hd1]]]].
    assert (Hw1 : c_wf amap e) by (repeat split; assumption).
    assert (Hstep :
      let '(r, m', l', nid') :=
        let '(a', m1, l1, n1) := cm_subst_many_go index (Pos.of_succ_nat index) (List.length values) values e memo lmemo nid in
        if c_dag_same a' e then (CMData c e, m1, l1, n1)
        else (c_tag_dag n1 (mk_cmdata a'), m1, l1, Pos.succ n1) in
      exists amap',
        amap_extends amap amap' /\ amap_fresh_bound amap' nid' /\ Pos.le nid nid' /\
        c_wf amap' r /\ subst_many_memo_wf values amap' m' /\ subst_many_lmemo_wf values amap' l' /\
        expr_eqb (c_erase r) (EMData (subst_many index (map c_erase values) (c_erase e))) = true).
    { specialize (IHe index memo lmemo nid amap Hfr Hwvals Hw1 Hm Hl).
      destruct (cm_subst_many_go index (Pos.of_succ_nat index) (List.length values) values e memo lmemo nid) as [[[a' m1] l1] n1].
      destruct IHe as [a1 [Hext1 [Hfr1 [Hle1 [Hwa' [Hm1 [Hl1' Haeq]]]]]]].
      destruct (c_dag_same a' e) eqn:Esame.
      - pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 Hwa')))
                      (proj2 (proj2 (proj2 (c_wf_mono Hext1 Hw1)))) Esame) as Ea.
        exists a1; split_conj;
          [ exact Hext1 | exact Hfr1 | exact Hle1
          | eapply c_wf_mono; [exact Hext1 | exact Hwe]
          | exact Hm1 | exact Hl1'
          | simpl; eapply expr_eqb_trans; [apply expr_eqb_sym; exact Ea | exact Haeq] ].
      - set (a2 := amap_set a1 n1 (EMData (c_erase a'))).
        assert (Hext2 : amap_extends a1 a2) by (apply amap_set_extends, amap_fresh_none, Hfr1).
        exists a2; split_conj;
          [ eapply amap_extends_trans; eassumption | apply amap_fresh_set; exact Hfr1 | lia
          | eapply c_wf_tag_dag; [apply c_wf_mk_cmdata; eapply c_wf_mono; eassumption | apply amap_set_eq | apply expr_eqb_refl]
          | eapply subst_many_memo_wf_mono; eassumption
          | eapply subst_many_lmemo_wf_mono; eassumption
          | simpl; exact Haeq ]. }
    unfold ce_dag in *; cbn [c_meta] in *; destruct (cm_dag c) as [eid|] eqn:Edag; [| exact Hstep].
    destruct (pmap2_find (Pos.of_succ_nat index) eid memo) as [v|] eqn:Efind.
    + destruct (Hm _ _ _ Efind) as [Hwv [i0 [e0 [Hik [Ha0 Heq0]]]]].
      assert (Hi0 : i0 = index) by (apply Pos_of_succ_nat_inj; symmetry; exact Hik); subst i0.
      destruct (Hd eid eq_refl) as [e1' [Ha1 Heq1]].
      rewrite Ha0 in Ha1; inversion Ha1; subst e1'.
      exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia.
      eapply expr_eqb_trans; [exact Heq0 | apply expr_eqb_subst_many; [apply expr_eqb_Forall2_refl | apply expr_eqb_sym; exact Heq1]].
    + match type of Hstep with match ?X with _ => _ end => destruct X as [[[r m'] l'] nid'] end.
      destruct Hstep as [a2 [Hext2 [Hfr2 [Hle2 [Hwr [Hm2 [Hl2 Hreq]]]]]]].
      destruct (Hd eid eq_refl) as [e0 [Ha0 Heq0]].
      exists a2; split_conj; try assumption.
      eapply subst_many_memo_wf_add; [exact Hm2 | exact Hwr | apply Hext2; exact Ha0 |].
      eapply expr_eqb_trans; [exact Hreq | exact (expr_eqb_subst_many index (expr_eqb_Forall2_refl (map c_erase values)) Heq0)].
  - (* CLit *) exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia; apply expr_eqb_refl.
Qed.

Lemma cm_subst_many_id_sound index values e nid amap :
  amap_fresh_bound amap nid ->
  Forall (c_wf amap) values ->
  c_wf amap e ->
  let '(r, nid') := cm_subst_many_id index values e nid in
  exists amap',
    amap_extends amap amap' /\
    amap_fresh_bound amap' nid' /\
    Pos.le nid nid' /\
    c_wf amap' r /\
    expr_eqb (c_erase r) (subst_many index (map c_erase values) (c_erase e)) = true.
Proof.
  intros Hfr Hwvs Hwe. unfold cm_subst_many_id.
  destruct values as [|v1 [|v2 rest]].
  - simpl. rewrite subst_many_nil.
    exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia; apply expr_eqb_refl.
  - simpl. rewrite subst_many_singleton.
    inversion Hwvs as [|? ? Hv1 _]; subst.
    exact (cm_subst_id_sound index Hfr Hv1 Hwe).
  - destruct (ce_lbr e <=? index) eqn:Hle.
    + apply Nat.leb_le in Hle. pose proof (c_lbr_wf_eq (proj1 Hwe)) as Hl.
      unfold ce_lbr in Hle; rewrite Hl in Hle.
      rewrite subst_many_noop_when_scoped by exact Hle.
      exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia; apply expr_eqb_refl.
    + assert (Hm0 : subst_many_memo_wf (v1 :: v2 :: rest) amap (PositiveMap.empty _)).
      { intros ik eid v Hf. unfold pmap2_find in Hf. rewrite PositiveMap.gempty in Hf; discriminate. }
      assert (Hl0 : subst_many_lmemo_wf (v1 :: v2 :: rest) amap (PositiveMap.empty _)).
      { intros ik pk v Hf. unfold pmap2_find in Hf. rewrite PositiveMap.gempty in Hf; discriminate. }
      pose proof (cm_subst_many_go_sound index Hfr Hwvs Hwe Hm0 Hl0) as Hg.
      destruct (cm_subst_many_go index (Pos.of_succ_nat index) (List.length (v1 :: v2 :: rest))
                  (v1 :: v2 :: rest) e (PositiveMap.empty _) (PositiveMap.empty _) nid) as [[[r m'] l'] nid'].
      destruct Hg as [a' [Hext [Hfr' [Hle' [Hwr [_ [_ Heq]]]]]]].
      exists a'; split_conj; assumption.
Qed.

Lemma cm_instantiate_many_id_sound body values nid amap :
  amap_fresh_bound amap nid ->
  Forall (c_wf amap) values ->
  c_wf amap body ->
  let '(r, nid') := cm_instantiate_many_id body values nid in
  exists amap',
    amap_extends amap amap' /\
    amap_fresh_bound amap' nid' /\
    Pos.le nid nid' /\
    c_wf amap' r /\
    expr_eqb (c_erase r) (instantiate_many (c_erase body) (map c_erase values)) = true.
Proof.
  unfold cm_instantiate_many_id, instantiate_many.
  destruct values as [|v rest]; simpl.
  - intros Hfr _ Hwb. exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia; apply expr_eqb_refl.
  - exact (cm_subst_many_id_sound 0 (values := v :: rest) (e := body) (nid := nid) (amap := amap)).
Qed.

(* --- Soundness of cm_subst_levels_go & cm_subst_levels_id --- *)

Lemma subst_level_nil_ps us u : subst_level [] us u = u.
Proof. induction u; simpl; try reflexivity; try (f_equal; assumption). Qed.

Lemma map_subst_level_nil_ps us ls : map (subst_level [] us) ls = ls.
Proof. induction ls; simpl; [reflexivity | rewrite subst_level_nil_ps, IHls; reflexivity]. Qed.

Lemma subst_levels_nil_ps us e : subst_levels [] us e = e.
Proof.
  induction e; simpl; try reflexivity;
    try (rewrite subst_level_nil_ps; reflexivity);
    try (rewrite map_subst_level_nil_ps; reflexivity);
    try (rewrite IHe1, IHe2; reflexivity);
    try (rewrite IHe1, IHe2, IHe3; reflexivity);
    try (rewrite IHe; reflexivity).
Qed.

Lemma lookup_level_are_params ps : forall us n,
  c_levels_are_params ps us = true -> lookup_level ps us n = LParam n.
Proof.
  induction ps as [|p ps IH]; intros [|u us] n H; simpl in *; try reflexivity; try discriminate.
  destruct u; try discriminate.
  apply andb_true_iff in H as [Hpq Hrest].
  apply name_eqb_eq in Hpq; subst n0.
  destruct (name_eqb p n) eqn:Hpn.
  - apply name_eqb_eq in Hpn; subst; reflexivity.
  - apply IH; exact Hrest.
Qed.

Lemma subst_level_are_params ps us u :
  c_levels_are_params ps us = true -> subst_level ps us u = u.
Proof.
  intro H. induction u; simpl; try reflexivity;
    try (f_equal; assumption).
  apply lookup_level_are_params; exact H.
Qed.

Lemma map_subst_level_are_params ps us ls :
  c_levels_are_params ps us = true -> map (subst_level ps us) ls = ls.
Proof.
  intro H. induction ls; simpl; [reflexivity | rewrite subst_level_are_params, IHls by exact H; reflexivity].
Qed.

Lemma subst_levels_are_params ps us e :
  c_levels_are_params ps us = true -> subst_levels ps us e = e.
Proof.
  intro H. induction e; simpl; try reflexivity;
    try (rewrite subst_level_are_params by exact H; reflexivity);
    try (rewrite map_subst_level_are_params by exact H; reflexivity);
    try (rewrite IHe1, IHe2; reflexivity);
    try (rewrite IHe1, IHe2, IHe3; reflexivity);
    try (rewrite IHe; reflexivity).
Qed.

Definition lsubst_memo_wf (ps : list name) (us : list level)
    (amap : positive -> option expr) (memo : PositiveMap.t cexpr) : Prop :=
  forall eid v,
    PositiveMap.find eid memo = Some v ->
    c_wf amap v /\
    exists e0,
      amap eid = Some e0 /\
      expr_eqb (c_erase v) (subst_levels ps us e0) = true.

Lemma lsubst_memo_wf_mono ps us a1 a2 memo :
  amap_extends a1 a2 -> lsubst_memo_wf ps us a1 memo -> lsubst_memo_wf ps us a2 memo.
Proof.
  intros Hext Hm eid v Hf.
  destruct (Hm eid v Hf) as [Hw [e0 [Ha Heq]]].
  split; [eapply c_wf_mono; eassumption | exists e0; split; [apply Hext; exact Ha | exact Heq]].
Qed.

Lemma lsubst_memo_wf_add ps us amap memo eid e0 v :
  lsubst_memo_wf ps us amap memo ->
  c_wf amap v ->
  amap eid = Some e0 ->
  expr_eqb (c_erase v) (subst_levels ps us e0) = true ->
  lsubst_memo_wf ps us amap (PositiveMap.add eid v memo).
Proof.
  intros Hm Hwv Ha Heq j w Hf.
  destruct (Pos.eq_dec j eid) as [->|Hne].
  - rewrite PositiveMap.gss in Hf. inversion Hf; subst w.
    split; [exact Hwv | exists e0; split; assumption].
  - rewrite PositiveMap.gso in Hf by congruence. apply Hm; exact Hf.
Qed.

Lemma cm_subst_levels_go_sound ps us e : forall memo nid amap,
  amap_fresh_bound amap nid ->
  c_wf amap e ->
  lsubst_memo_wf ps us amap memo ->
  let '(r, memo', nid') := cm_subst_levels_go ps us e memo nid in
  exists amap',
    amap_extends amap amap' /\
    amap_fresh_bound amap' nid' /\
    Pos.le nid nid' /\
    c_wf amap' r /\
    lsubst_memo_wf ps us amap' memo' /\
    expr_eqb (c_erase r) (subst_levels ps us (c_erase e)) = true.
Proof.
  induction e; intros memo nid amap Hfr Hwe Hm;
    cbn [cm_subst_levels_go];
    destruct (negb (ce_hlp _)) eqn:Hnp;
    try (apply negb_true_iff in Hnp; pose proof (c_hlp_wf_eq (proj1 (proj2 (proj2 Hwe)))) as Hhp;
         unfold ce_hlp in Hnp; rewrite Hhp in Hnp;
         rewrite subst_levels_noop_no_param by exact Hnp;
         exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia; apply expr_eqb_refl).
  - (* CBVar *) exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia; apply expr_eqb_refl.
  - (* CFVar *) exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia; apply expr_eqb_refl.
  - (* CMVar *) exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia; apply expr_eqb_refl.
  - (* CSort *)
    destruct (level_eqb (subst_level ps us l) l) eqn:Heq.
    + apply level_eqb_eq in Heq. exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia.
      simpl. rewrite Heq. apply level_eqb_refl_local.
    + exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia;
        [apply c_wf_mk_csort | simpl; apply level_eqb_refl_local].
  - (* CConst *)
    destruct l as [|u ls].
    + exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia; apply expr_eqb_refl.
    + cbv zeta. destruct (list_eqb level_eqb (map (subst_level ps us) (u :: ls)) (u :: ls)) eqn:Heq.
      * apply list_level_eqb_eq in Heq.
        exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia.
        simpl. rewrite name_eqb_refl. simpl in Heq. injection Heq as H1 H2.
        rewrite H1, H2, level_eqb_refl_local, list_level_eqb_refl. reflexivity.
      * exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia;
          [apply c_wf_mk_cconst | simpl; rewrite name_eqb_refl, level_eqb_refl_local, list_level_eqb_refl; reflexivity].
  - (* CApp *)
    pose proof Hwe as [[_ [Hl1 Hl2]] [[_ [Hf1 Hf2]] [[_ [Hp1 Hp2]] [Hd [Hd1 Hd2]]]]].
    assert (Hw1 : c_wf amap e1) by (repeat split; assumption).
    assert (Hw2 : c_wf amap e2) by (repeat split; assumption).
    assert (Hstep :
      let '(r, m', nid') :=
        let '(f', m1, n1) := cm_subst_levels_go ps us e1 memo nid in
        let '(a', m2, n2) := cm_subst_levels_go ps us e2 m1 n1 in
        if c_dag_same f' e1 && c_dag_same a' e2 then (CApp c e1 e2, m2, n2)
        else (c_tag_dag n2 (mk_capp f' a'), m2, Pos.succ n2) in
      exists amap',
        amap_extends amap amap' /\ amap_fresh_bound amap' nid' /\ Pos.le nid nid' /\
        c_wf amap' r /\ lsubst_memo_wf ps us amap' m' /\
        expr_eqb (c_erase r) (EApp (subst_levels ps us (c_erase e1)) (subst_levels ps us (c_erase e2))) = true).
    { specialize (IHe1 memo nid amap Hfr Hw1 Hm).
      destruct (cm_subst_levels_go ps us e1 memo nid) as [[f' m1] n1].
      destruct IHe1 as [a1 [Hext1 [Hfr1 [Hle1 [Hwf' [Hm1 Hfeq]]]]]].
      specialize (IHe2 m1 n1 a1 Hfr1 (c_wf_mono Hext1 Hw2) Hm1).
      destruct (cm_subst_levels_go ps us e2 m1 n1) as [[a' m2] n2].
      destruct IHe2 as [a2 [Hext2 [Hfr2 [Hle2 [Hwa' [Hm2 Haeq]]]]]].
      destruct (c_dag_same f' e1 && c_dag_same a' e2) eqn:Esame.
      - apply andb_true_iff in Esame as [Es1 Es2].
        pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 (c_wf_mono Hext2 Hwf'))))
                      (proj2 (proj2 (proj2 (c_wf_mono (amap_extends_trans Hext1 Hext2) Hw1)))) Es1) as Ef.
        pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 Hwa')))
                      (proj2 (proj2 (proj2 (c_wf_mono (amap_extends_trans Hext1 Hext2) Hw2)))) Es2) as Ea.
        exists a2; split_conj;
          [ eapply amap_extends_trans; eassumption | exact Hfr2 | lia
          | eapply c_wf_mono; [exact (amap_extends_trans Hext1 Hext2) | exact Hwe]
          | exact Hm2
          | simpl; rewrite andb_true_iff; split; [eapply expr_eqb_trans; [apply expr_eqb_sym; exact Ef | exact Hfeq]
                                                 | eapply expr_eqb_trans; [apply expr_eqb_sym; exact Ea | exact Haeq]] ].
      - set (a3 := amap_set a2 n2 (EApp (c_erase f') (c_erase a'))).
        assert (Hext3 : amap_extends a2 a3) by (apply amap_set_extends, amap_fresh_none, Hfr2).
        exists a3; split_conj;
          [ eapply amap_extends_trans; [exact Hext1 | eapply amap_extends_trans; eassumption]
          | apply amap_fresh_set; exact Hfr2 | lia
          | eapply c_wf_tag_dag; [apply c_wf_mk_capp; [eapply c_wf_mono; [exact (amap_extends_trans Hext2 Hext3) | exact Hwf'] | eapply c_wf_mono; eassumption] | apply amap_set_eq | apply expr_eqb_refl]
          | eapply lsubst_memo_wf_mono; eassumption
          | simpl; rewrite Hfeq, Haeq; reflexivity ]. }
    unfold ce_dag in *; cbn [c_meta] in *; destruct (cm_dag c) as [eid|] eqn:Edag; [| exact Hstep].
    destruct (PositiveMap.find eid memo) as [v|] eqn:Efind.
    + destruct (Hm _ _ Efind) as [Hwv [e0 [Ha0 Heq0]]].
      destruct (Hd eid eq_refl) as [e1' [Ha1 Heq1]].
      rewrite Ha0 in Ha1; inversion Ha1; subst e1'.
      exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia.
      eapply expr_eqb_trans; [exact Heq0 | apply expr_eqb_subst_levels, expr_eqb_sym; exact Heq1].
    + match type of Hstep with match ?X with _ => _ end => destruct X as [[r m'] nid'] end.
      destruct Hstep as [a3 [Hext3 [Hfr3 [Hle3 [Hwr [Hm3 Hreq]]]]]].
      destruct (Hd eid eq_refl) as [e0 [Ha0 Heq0]].
      exists a3; split_conj; try assumption.
      eapply lsubst_memo_wf_add; [exact Hm3 | exact Hwr | apply Hext3; exact Ha0 |].
      eapply expr_eqb_trans; [exact Hreq | exact (expr_eqb_subst_levels ps us Heq0)].
  - (* CLam *)
    pose proof Hwe as [[_ [Hl1 Hl2]] [[_ [Hf1 Hf2]] [[_ [Hp1 Hp2]] [Hd [Hd1 Hd2]]]]].
    assert (Hw1 : c_wf amap e1) by (repeat split; assumption).
    assert (Hw2 : c_wf amap e2) by (repeat split; assumption).
    assert (Hstep :
      let '(r, m', nid') :=
        let '(d', m1, n1) := cm_subst_levels_go ps us e1 memo nid in
        let '(b', m2, n2) := cm_subst_levels_go ps us e2 m1 n1 in
        if c_dag_same d' e1 && c_dag_same b' e2 then (CLam c n b e1 e2, m2, n2)
        else (c_tag_dag n2 (mk_clam n b d' b'), m2, Pos.succ n2) in
      exists amap',
        amap_extends amap amap' /\ amap_fresh_bound amap' nid' /\ Pos.le nid nid' /\
        c_wf amap' r /\ lsubst_memo_wf ps us amap' m' /\
        expr_eqb (c_erase r) (ELam n b (subst_levels ps us (c_erase e1)) (subst_levels ps us (c_erase e2))) = true).
    { specialize (IHe1 memo nid amap Hfr Hw1 Hm).
      destruct (cm_subst_levels_go ps us e1 memo nid) as [[d' m1] n1].
      destruct IHe1 as [a1 [Hext1 [Hfr1 [Hle1 [Hwd' [Hm1 Hdeq]]]]]].
      specialize (IHe2 m1 n1 a1 Hfr1 (c_wf_mono Hext1 Hw2) Hm1).
      destruct (cm_subst_levels_go ps us e2 m1 n1) as [[b' m2] n2].
      destruct IHe2 as [a2 [Hext2 [Hfr2 [Hle2 [Hwb' [Hm2 Hbeq]]]]]].
      destruct (c_dag_same d' e1 && c_dag_same b' e2) eqn:Esame.
      - apply andb_true_iff in Esame as [Es1 Es2].
        pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 (c_wf_mono Hext2 Hwd'))))
                      (proj2 (proj2 (proj2 (c_wf_mono (amap_extends_trans Hext1 Hext2) Hw1)))) Es1) as Ed.
        pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 Hwb')))
                      (proj2 (proj2 (proj2 (c_wf_mono (amap_extends_trans Hext1 Hext2) Hw2)))) Es2) as Eb.
        exists a2; split_conj;
          [ eapply amap_extends_trans; eassumption | exact Hfr2 | lia
          | eapply c_wf_mono; [exact (amap_extends_trans Hext1 Hext2) | exact Hwe]
          | exact Hm2
          | simpl; rewrite andb_true_iff; split; [eapply expr_eqb_trans; [apply expr_eqb_sym; exact Ed | exact Hdeq]
                                                 | eapply expr_eqb_trans; [apply expr_eqb_sym; exact Eb | exact Hbeq]] ].
      - set (a3 := amap_set a2 n2 (ELam n b (c_erase d') (c_erase b'))).
        assert (Hext3 : amap_extends a2 a3) by (apply amap_set_extends, amap_fresh_none, Hfr2).
        exists a3; split_conj;
          [ eapply amap_extends_trans; [exact Hext1 | eapply amap_extends_trans; eassumption]
          | apply amap_fresh_set; exact Hfr2 | lia
          | eapply c_wf_tag_dag; [apply c_wf_mk_clam; [eapply c_wf_mono; [exact (amap_extends_trans Hext2 Hext3) | exact Hwd'] | eapply c_wf_mono; eassumption] | apply amap_set_eq | apply expr_eqb_refl]
          | eapply lsubst_memo_wf_mono; eassumption
          | simpl; rewrite Hdeq, Hbeq; reflexivity ]. }
    unfold ce_dag in *; cbn [c_meta] in *; destruct (cm_dag c) as [eid|] eqn:Edag; [| exact Hstep].
    destruct (PositiveMap.find eid memo) as [v|] eqn:Efind.
    + destruct (Hm _ _ Efind) as [Hwv [e0 [Ha0 Heq0]]].
      destruct (Hd eid eq_refl) as [e1' [Ha1 Heq1]].
      rewrite Ha0 in Ha1; inversion Ha1; subst e1'.
      exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia.
      eapply expr_eqb_trans; [exact Heq0 | apply expr_eqb_subst_levels, expr_eqb_sym; exact Heq1].
    + match type of Hstep with match ?X with _ => _ end => destruct X as [[r m'] nid'] end.
      destruct Hstep as [a3 [Hext3 [Hfr3 [Hle3 [Hwr [Hm3 Hreq]]]]]].
      destruct (Hd eid eq_refl) as [e0 [Ha0 Heq0]].
      exists a3; split_conj; try assumption.
      eapply lsubst_memo_wf_add; [exact Hm3 | exact Hwr | apply Hext3; exact Ha0 |].
      eapply expr_eqb_trans; [exact Hreq | exact (expr_eqb_subst_levels ps us Heq0)].
  - (* CPi *)
    pose proof Hwe as [[_ [Hl1 Hl2]] [[_ [Hf1 Hf2]] [[_ [Hp1 Hp2]] [Hd [Hd1 Hd2]]]]].
    assert (Hw1 : c_wf amap e1) by (repeat split; assumption).
    assert (Hw2 : c_wf amap e2) by (repeat split; assumption).
    assert (Hstep :
      let '(r, m', nid') :=
        let '(d', m1, n1) := cm_subst_levels_go ps us e1 memo nid in
        let '(b', m2, n2) := cm_subst_levels_go ps us e2 m1 n1 in
        if c_dag_same d' e1 && c_dag_same b' e2 then (CPi c n b e1 e2, m2, n2)
        else (c_tag_dag n2 (mk_cpi n b d' b'), m2, Pos.succ n2) in
      exists amap',
        amap_extends amap amap' /\ amap_fresh_bound amap' nid' /\ Pos.le nid nid' /\
        c_wf amap' r /\ lsubst_memo_wf ps us amap' m' /\
        expr_eqb (c_erase r) (EPi n b (subst_levels ps us (c_erase e1)) (subst_levels ps us (c_erase e2))) = true).
    { specialize (IHe1 memo nid amap Hfr Hw1 Hm).
      destruct (cm_subst_levels_go ps us e1 memo nid) as [[d' m1] n1].
      destruct IHe1 as [a1 [Hext1 [Hfr1 [Hle1 [Hwd' [Hm1 Hdeq]]]]]].
      specialize (IHe2 m1 n1 a1 Hfr1 (c_wf_mono Hext1 Hw2) Hm1).
      destruct (cm_subst_levels_go ps us e2 m1 n1) as [[b' m2] n2].
      destruct IHe2 as [a2 [Hext2 [Hfr2 [Hle2 [Hwb' [Hm2 Hbeq]]]]]].
      destruct (c_dag_same d' e1 && c_dag_same b' e2) eqn:Esame.
      - apply andb_true_iff in Esame as [Es1 Es2].
        pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 (c_wf_mono Hext2 Hwd'))))
                      (proj2 (proj2 (proj2 (c_wf_mono (amap_extends_trans Hext1 Hext2) Hw1)))) Es1) as Ed.
        pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 Hwb')))
                      (proj2 (proj2 (proj2 (c_wf_mono (amap_extends_trans Hext1 Hext2) Hw2)))) Es2) as Eb.
        exists a2; split_conj;
          [ eapply amap_extends_trans; eassumption | exact Hfr2 | lia
          | eapply c_wf_mono; [exact (amap_extends_trans Hext1 Hext2) | exact Hwe]
          | exact Hm2
          | simpl; rewrite andb_true_iff; split; [eapply expr_eqb_trans; [apply expr_eqb_sym; exact Ed | exact Hdeq]
                                                 | eapply expr_eqb_trans; [apply expr_eqb_sym; exact Eb | exact Hbeq]] ].
      - set (a3 := amap_set a2 n2 (EPi n b (c_erase d') (c_erase b'))).
        assert (Hext3 : amap_extends a2 a3) by (apply amap_set_extends, amap_fresh_none, Hfr2).
        exists a3; split_conj;
          [ eapply amap_extends_trans; [exact Hext1 | eapply amap_extends_trans; eassumption]
          | apply amap_fresh_set; exact Hfr2 | lia
          | eapply c_wf_tag_dag; [apply c_wf_mk_cpi; [eapply c_wf_mono; [exact (amap_extends_trans Hext2 Hext3) | exact Hwd'] | eapply c_wf_mono; eassumption] | apply amap_set_eq | apply expr_eqb_refl]
          | eapply lsubst_memo_wf_mono; eassumption
          | simpl; rewrite Hdeq, Hbeq; reflexivity ]. }
    unfold ce_dag in *; cbn [c_meta] in *; destruct (cm_dag c) as [eid|] eqn:Edag; [| exact Hstep].
    destruct (PositiveMap.find eid memo) as [v|] eqn:Efind.
    + destruct (Hm _ _ Efind) as [Hwv [e0 [Ha0 Heq0]]].
      destruct (Hd eid eq_refl) as [e1' [Ha1 Heq1]].
      rewrite Ha0 in Ha1; inversion Ha1; subst e1'.
      exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia.
      eapply expr_eqb_trans; [exact Heq0 | apply expr_eqb_subst_levels, expr_eqb_sym; exact Heq1].
    + match type of Hstep with match ?X with _ => _ end => destruct X as [[r m'] nid'] end.
      destruct Hstep as [a3 [Hext3 [Hfr3 [Hle3 [Hwr [Hm3 Hreq]]]]]].
      destruct (Hd eid eq_refl) as [e0 [Ha0 Heq0]].
      exists a3; split_conj; try assumption.
      eapply lsubst_memo_wf_add; [exact Hm3 | exact Hwr | apply Hext3; exact Ha0 |].
      eapply expr_eqb_trans; [exact Hreq | exact (expr_eqb_subst_levels ps us Heq0)].
  - (* CLet *)
    pose proof Hwe as [[_ [Hl1 [Hl2 Hl3]]] [[_ [Hf1 [Hf2 Hf3]]] [[_ [Hp1 [Hp2 Hp3]]] [Hd [Hd1 [Hd2 Hd3]]]]]].
    assert (Hw1 : c_wf amap e1) by (repeat split; assumption).
    assert (Hw2 : c_wf amap e2) by (repeat split; assumption).
    assert (Hw3 : c_wf amap e3) by (repeat split; assumption).
    assert (Hstep :
      let '(r, m', nid') :=
        let '(t', m1, n1) := cm_subst_levels_go ps us e1 memo nid in
        let '(v', m2, n2) := cm_subst_levels_go ps us e2 m1 n1 in
        let '(b', m3, n3) := cm_subst_levels_go ps us e3 m2 n2 in
        if c_dag_same t' e1 && c_dag_same v' e2 && c_dag_same b' e3 then (CLet c n e1 e2 e3 b, m3, n3)
        else (c_tag_dag n3 (mk_clet n t' v' b' b), m3, Pos.succ n3) in
      exists amap',
        amap_extends amap amap' /\ amap_fresh_bound amap' nid' /\ Pos.le nid nid' /\
        c_wf amap' r /\ lsubst_memo_wf ps us amap' m' /\
        expr_eqb (c_erase r) (ELet n (subst_levels ps us (c_erase e1)) (subst_levels ps us (c_erase e2)) (subst_levels ps us (c_erase e3)) b) = true).
    { specialize (IHe1 memo nid amap Hfr Hw1 Hm).
      destruct (cm_subst_levels_go ps us e1 memo nid) as [[t' m1] n1].
      destruct IHe1 as [a1 [Hext1 [Hfr1 [Hle1 [Hwt' [Hm1 Hteq]]]]]].
      specialize (IHe2 m1 n1 a1 Hfr1 (c_wf_mono Hext1 Hw2) Hm1).
      destruct (cm_subst_levels_go ps us e2 m1 n1) as [[v' m2] n2].
      destruct IHe2 as [a2 [Hext2 [Hfr2 [Hle2 [Hwv' [Hm2 Hveq]]]]]].
      specialize (IHe3 m2 n2 a2 Hfr2 (c_wf_mono (amap_extends_trans Hext1 Hext2) Hw3) Hm2).
      destruct (cm_subst_levels_go ps us e3 m2 n2) as [[b' m3] n3].
      destruct IHe3 as [a3 [Hext3 [Hfr3 [Hle3 [Hwb' [Hm3 Hbeq]]]]]].
      destruct (c_dag_same t' e1 && c_dag_same v' e2 && c_dag_same b' e3) eqn:Esame.
      - apply andb_true_iff in Esame as [Es12 Es3]. apply andb_true_iff in Es12 as [Es1 Es2].
        assert (H123 : amap_extends amap a3) by (eapply amap_extends_trans; [exact Hext1 | eapply amap_extends_trans; eassumption]).
        pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 (c_wf_mono (amap_extends_trans Hext2 Hext3) Hwt'))))
                      (proj2 (proj2 (proj2 (c_wf_mono H123 Hw1)))) Es1) as Et.
        pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 (c_wf_mono Hext3 Hwv'))))
                      (proj2 (proj2 (proj2 (c_wf_mono H123 Hw2)))) Es2) as Ev.
        pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 Hwb')))
                      (proj2 (proj2 (proj2 (c_wf_mono H123 Hw3)))) Es3) as Eb.
        exists a3; split_conj;
          [ exact H123 | exact Hfr3 | lia
          | eapply c_wf_mono; [exact H123 | exact Hwe]
          | exact Hm3
          | simpl; rewrite !andb_true_iff; split_conj;
            [ eapply expr_eqb_trans; [apply expr_eqb_sym; exact Et | exact Hteq]
            | eapply expr_eqb_trans; [apply expr_eqb_sym; exact Ev | exact Hveq]
            | eapply expr_eqb_trans; [apply expr_eqb_sym; exact Eb | exact Hbeq] ] ].
      - set (a4 := amap_set a3 n3 (ELet n (c_erase t') (c_erase v') (c_erase b') b)).
        assert (Hext4 : amap_extends a3 a4) by (apply amap_set_extends, amap_fresh_none, Hfr3).
        exists a4; split_conj;
          [ eapply amap_extends_trans; [exact Hext1 | eapply amap_extends_trans; [exact Hext2 | eapply amap_extends_trans; eassumption]]
          | apply amap_fresh_set; exact Hfr3 | lia
          | eapply c_wf_tag_dag;
            [ apply c_wf_mk_clet;
              [ eapply c_wf_mono; [exact (amap_extends_trans Hext2 (amap_extends_trans Hext3 Hext4)) | exact Hwt']
              | eapply c_wf_mono; [exact (amap_extends_trans Hext3 Hext4) | exact Hwv']
              | eapply c_wf_mono; eassumption ]
            | apply amap_set_eq | apply expr_eqb_refl ]
          | eapply lsubst_memo_wf_mono; eassumption
          | simpl; rewrite Hteq, Hveq, Hbeq; reflexivity ]. }
    unfold ce_dag in *; cbn [c_meta] in *; destruct (cm_dag c) as [eid|] eqn:Edag; [| exact Hstep].
    destruct (PositiveMap.find eid memo) as [v|] eqn:Efind.
    + destruct (Hm _ _ Efind) as [Hwv [e0 [Ha0 Heq0]]].
      destruct (Hd eid eq_refl) as [e1' [Ha1 Heq1]].
      rewrite Ha0 in Ha1; inversion Ha1; subst e1'.
      exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia.
      eapply expr_eqb_trans; [exact Heq0 | apply expr_eqb_subst_levels, expr_eqb_sym; exact Heq1].
    + match type of Hstep with match ?X with _ => _ end => destruct X as [[r m'] nid'] end.
      destruct Hstep as [a4 [Hext4 [Hfr4 [Hle4 [Hwr [Hm4 Hreq]]]]]].
      destruct (Hd eid eq_refl) as [e0 [Ha0 Heq0]].
      exists a4; split_conj; try assumption.
      eapply lsubst_memo_wf_add; [exact Hm4 | exact Hwr | apply Hext4; exact Ha0 |].
      eapply expr_eqb_trans; [exact Hreq | exact (expr_eqb_subst_levels ps us Heq0)].
  - (* CProj *)
    pose proof Hwe as [[_ Hl1] [[_ Hf1] [[_ Hp1] [Hd Hd1]]]].
    assert (Hw1 : c_wf amap e) by (repeat split; assumption).
    assert (Hstep :
      let '(r, m', nid') :=
        let '(a', m1, n1) := cm_subst_levels_go ps us e memo nid in
        if c_dag_same a' e then (CProj c n n0 e, m1, n1)
        else (c_tag_dag n1 (mk_cproj n n0 a'), m1, Pos.succ n1) in
      exists amap',
        amap_extends amap amap' /\ amap_fresh_bound amap' nid' /\ Pos.le nid nid' /\
        c_wf amap' r /\ lsubst_memo_wf ps us amap' m' /\
        expr_eqb (c_erase r) (EProj n n0 (subst_levels ps us (c_erase e))) = true).
    { specialize (IHe memo nid amap Hfr Hw1 Hm).
      destruct (cm_subst_levels_go ps us e memo nid) as [[a' m1] n1].
      destruct IHe as [a1 [Hext1 [Hfr1 [Hle1 [Hwa' [Hm1 Haeq]]]]]].
      destruct (c_dag_same a' e) eqn:Esame.
      - pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 Hwa')))
                      (proj2 (proj2 (proj2 (c_wf_mono Hext1 Hw1)))) Esame) as Ea.
        exists a1; split_conj;
          [ exact Hext1 | exact Hfr1 | exact Hle1
          | eapply c_wf_mono; [exact Hext1 | exact Hwe]
          | exact Hm1
          | simpl; rewrite name_eqb_refl, Nat.eqb_refl; eapply expr_eqb_trans; [apply expr_eqb_sym; exact Ea | exact Haeq] ].
      - set (a2 := amap_set a1 n1 (EProj n n0 (c_erase a'))).
        assert (Hext2 : amap_extends a1 a2) by (apply amap_set_extends, amap_fresh_none, Hfr1).
        exists a2; split_conj;
          [ eapply amap_extends_trans; eassumption | apply amap_fresh_set; exact Hfr1 | lia
          | eapply c_wf_tag_dag; [apply c_wf_mk_cproj; eapply c_wf_mono; eassumption | apply amap_set_eq | apply expr_eqb_refl]
          | eapply lsubst_memo_wf_mono; eassumption
          | simpl; rewrite name_eqb_refl, Nat.eqb_refl, Haeq; reflexivity ]. }
    unfold ce_dag in *; cbn [c_meta] in *; destruct (cm_dag c) as [eid|] eqn:Edag; [| exact Hstep].
    destruct (PositiveMap.find eid memo) as [v|] eqn:Efind.
    + destruct (Hm _ _ Efind) as [Hwv [e0 [Ha0 Heq0]]].
      destruct (Hd eid eq_refl) as [e1' [Ha1 Heq1]].
      rewrite Ha0 in Ha1; inversion Ha1; subst e1'.
      exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia.
      eapply expr_eqb_trans; [exact Heq0 | apply expr_eqb_subst_levels, expr_eqb_sym; exact Heq1].
    + match type of Hstep with match ?X with _ => _ end => destruct X as [[r m'] nid'] end.
      destruct Hstep as [a2 [Hext2 [Hfr2 [Hle2 [Hwr [Hm2 Hreq]]]]]].
      destruct (Hd eid eq_refl) as [e0 [Ha0 Heq0]].
      exists a2; split_conj; try assumption.
      eapply lsubst_memo_wf_add; [exact Hm2 | exact Hwr | apply Hext2; exact Ha0 |].
      eapply expr_eqb_trans; [exact Hreq | exact (expr_eqb_subst_levels ps us Heq0)].
  - (* CMData *)
    pose proof Hwe as [[_ Hl1] [[_ Hf1] [[_ Hp1] [Hd Hd1]]]].
    assert (Hw1 : c_wf amap e) by (repeat split; assumption).
    assert (Hstep :
      let '(r, m', nid') :=
        let '(a', m1, n1) := cm_subst_levels_go ps us e memo nid in
        if c_dag_same a' e then (CMData c e, m1, n1)
        else (c_tag_dag n1 (mk_cmdata a'), m1, Pos.succ n1) in
      exists amap',
        amap_extends amap amap' /\ amap_fresh_bound amap' nid' /\ Pos.le nid nid' /\
        c_wf amap' r /\ lsubst_memo_wf ps us amap' m' /\
        expr_eqb (c_erase r) (EMData (subst_levels ps us (c_erase e))) = true).
    { specialize (IHe memo nid amap Hfr Hw1 Hm).
      destruct (cm_subst_levels_go ps us e memo nid) as [[a' m1] n1].
      destruct IHe as [a1 [Hext1 [Hfr1 [Hle1 [Hwa' [Hm1 Haeq]]]]]].
      destruct (c_dag_same a' e) eqn:Esame.
      - pose proof (c_dag_same_alpha (proj2 (proj2 (proj2 Hwa')))
                      (proj2 (proj2 (proj2 (c_wf_mono Hext1 Hw1)))) Esame) as Ea.
        exists a1; split_conj;
          [ exact Hext1 | exact Hfr1 | exact Hle1
          | eapply c_wf_mono; [exact Hext1 | exact Hwe]
          | exact Hm1
          | simpl; eapply expr_eqb_trans; [apply expr_eqb_sym; exact Ea | exact Haeq] ].
      - set (a2 := amap_set a1 n1 (EMData (c_erase a'))).
        assert (Hext2 : amap_extends a1 a2) by (apply amap_set_extends, amap_fresh_none, Hfr1).
        exists a2; split_conj;
          [ eapply amap_extends_trans; eassumption | apply amap_fresh_set; exact Hfr1 | lia
          | eapply c_wf_tag_dag; [apply c_wf_mk_cmdata; eapply c_wf_mono; eassumption | apply amap_set_eq | apply expr_eqb_refl]
          | eapply lsubst_memo_wf_mono; eassumption
          | simpl; exact Haeq ]. }
    unfold ce_dag in *; cbn [c_meta] in *; destruct (cm_dag c) as [eid|] eqn:Edag; [| exact Hstep].
    destruct (PositiveMap.find eid memo) as [v|] eqn:Efind.
    + destruct (Hm _ _ Efind) as [Hwv [e0 [Ha0 Heq0]]].
      destruct (Hd eid eq_refl) as [e1' [Ha1 Heq1]].
      rewrite Ha0 in Ha1; inversion Ha1; subst e1'.
      exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia.
      eapply expr_eqb_trans; [exact Heq0 | apply expr_eqb_subst_levels, expr_eqb_sym; exact Heq1].
    + match type of Hstep with match ?X with _ => _ end => destruct X as [[r m'] nid'] end.
      destruct Hstep as [a2 [Hext2 [Hfr2 [Hle2 [Hwr [Hm2 Hreq]]]]]].
      destruct (Hd eid eq_refl) as [e0 [Ha0 Heq0]].
      exists a2; split_conj; try assumption.
      eapply lsubst_memo_wf_add; [exact Hm2 | exact Hwr | apply Hext2; exact Ha0 |].
      eapply expr_eqb_trans; [exact Hreq | exact (expr_eqb_subst_levels ps us Heq0)].
  - (* CLit *) exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia; apply expr_eqb_refl.
Qed.

Lemma cm_subst_levels_id_sound ps us e nid amap :
  amap_fresh_bound amap nid ->
  c_wf amap e ->
  let '(r, nid') := cm_subst_levels_id ps us e nid in
  exists amap',
    amap_extends amap amap' /\
    amap_fresh_bound amap' nid' /\
    Pos.le nid nid' /\
    c_wf amap' r /\
    expr_eqb (c_erase r) (subst_levels ps us (c_erase e)) = true.
Proof.
  intros Hfr Hwe. unfold cm_subst_levels_id.
  destruct ps as [|p ps'].
  - rewrite subst_levels_nil_ps.
    exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia; apply expr_eqb_refl.
  - destruct (negb (ce_hlp e) || c_levels_are_params (p :: ps') us) eqn:Hsk.
    + apply orb_true_iff in Hsk as [Hnp|Hpar].
      * apply negb_true_iff in Hnp. pose proof (c_hlp_wf_eq (proj1 (proj2 (proj2 Hwe)))) as Hhp.
        unfold ce_hlp in Hnp; rewrite Hhp in Hnp.
        rewrite subst_levels_noop_no_param by exact Hnp.
        exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia; apply expr_eqb_refl.
      * rewrite subst_levels_are_params by exact Hpar.
        exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia; apply expr_eqb_refl.
    + assert (Hm0 : lsubst_memo_wf (p :: ps') us amap (PositiveMap.empty _)).
      { intros eid v Hf. rewrite PositiveMap.gempty in Hf; discriminate. }
      pose proof (cm_subst_levels_go_sound Hfr Hwe Hm0) as Hg.
      destruct (cm_subst_levels_go (p :: ps') us e (PositiveMap.empty _) nid) as [[r m'] nid'].
      destruct Hg as [a' [Hext [Hfr' [Hle' [Hwr [_ Heq]]]]]].
      exists a'; split_conj; assumption.
Qed.

(* --- Soundness of cm_apps_id & cm_beta_id --- *)

Lemma expr_eqb_core_apps args f1 f2 :
  expr_eqb f1 f2 = true ->
  expr_eqb (Checker.core_apps f1 args) (Checker.core_apps f2 args) = true.
Proof.
  revert f1 f2. induction args as [|a rest IH]; intros f1 f2 H; simpl; [exact H |].
  apply IH. simpl. rewrite H, expr_eqb_refl. reflexivity.
Qed.

Lemma cm_apps_id_sound args : forall head nid amap,
  amap_fresh_bound amap nid ->
  c_wf amap head ->
  Forall (c_wf amap) args ->
  let '(r, nid') := cm_apps_id head args nid in
  exists amap',
    amap_extends amap amap' /\
    amap_fresh_bound amap' nid' /\
    Pos.le nid nid' /\
    c_wf amap' r /\
    expr_eqb (c_erase r) (Checker.core_apps (c_erase head) (map c_erase args)) = true.
Proof.
  induction args as [|a rest IH]; intros head nid amap Hfr Hwh Hwargs; cbn [cm_apps_id Checker.core_apps map].
  - exists amap; split_conj; try assumption; try apply amap_extends_refl; try lia; apply expr_eqb_refl.
  - inversion Hwargs as [|? ? Hwa Hwrest]; subst.
    set (a1 := amap_set amap nid (EApp (c_erase head) (c_erase a))).
    assert (Hext1 : amap_extends amap a1) by (apply amap_set_extends, amap_fresh_none, Hfr).
    assert (Hfr1 : amap_fresh_bound a1 (Pos.succ nid)) by (apply amap_fresh_set, Hfr).
    assert (Hw1 : c_wf a1 (c_tag_dag nid (mk_capp head a))).
    { eapply c_wf_tag_dag;
        [ apply c_wf_mk_capp; eapply c_wf_mono; eassumption
        | apply amap_set_eq | apply expr_eqb_refl ]. }
    specialize (IH (c_tag_dag nid (mk_capp head a)) (Pos.succ nid) a1 Hfr1 Hw1 (Forall_c_wf_mono Hext1 Hwrest)).
    destruct (cm_apps_id (c_tag_dag nid (mk_capp head a)) rest (Pos.succ nid)) as [r nid'].
    destruct IH as [a2 [Hext2 [Hfr2 [Hle2 [Hwr Heq]]]]].
    exists a2; split_conj;
      [ eapply amap_extends_trans; eassumption
      | exact Hfr2 | lia | exact Hwr
      | rewrite c_erase_tag_dag in Heq; exact Heq ].
Qed.

Lemma cm_beta_collect_id_sound args : forall head values nid amap,
  amap_fresh_bound amap nid ->
  c_wf amap head ->
  Forall (c_wf amap) args ->
  Forall (c_wf amap) values ->
  let '(r, nid') := cm_beta_collect_id head args values nid in
  exists amap',
    amap_extends amap amap' /\
    amap_fresh_bound amap' nid' /\
    Pos.le nid nid' /\
    c_wf amap' r /\
    expr_eqb (c_erase r) (Checker.core_beta_collect (c_erase head) (map c_erase args) (map c_erase values)) = true.
Proof.
  induction args as [|a rest IH]; intros head values nid amap Hfr Hwh Hwargs Hwvals.
  - destruct head; exact (cm_instantiate_many_id_sound Hfr Hwvals Hwh).
  - inversion Hwargs as [|? ? Hwa Hwrest]; subst.
    assert (Hnonlam : forall head0,
      c_wf amap head0 ->
      let '(r, nid') :=
        let '(h', n1) := cm_instantiate_many_id head0 values nid in
        cm_apps_id h' (a :: rest) n1 in
      exists amap',
        amap_extends amap amap' /\ amap_fresh_bound amap' nid' /\ Pos.le nid nid' /\
        c_wf amap' r /\
        expr_eqb (c_erase r) (Checker.core_apps (instantiate_many (c_erase head0) (map c_erase values))
                                (c_erase a :: map c_erase rest)) = true).
    { intros head0 Hwh0.
      pose proof (cm_instantiate_many_id_sound Hfr Hwvals Hwh0) as Hi.
      destruct (cm_instantiate_many_id head0 values nid) as [h' n1].
      destruct Hi as [a1 [Hext1 [Hfr1 [Hle1 [Hwh' Heq1]]]]].
      pose proof (cm_apps_id_sound Hfr1 Hwh' (Forall_c_wf_mono Hext1 Hwargs)) as Ha.
      destruct (cm_apps_id h' (a :: rest) n1) as [r nid'].
      destruct Ha as [a2 [Hext2 [Hfr2 [Hle2 [Hwr Heq2]]]]].
      exists a2; split_conj;
        [ eapply amap_extends_trans; eassumption | exact Hfr2 | lia | exact Hwr
        | eapply expr_eqb_trans; [exact Heq2 |] ].
      cbn [map]. apply expr_eqb_core_apps. exact Heq1. }
    destruct head; cbn [cm_beta_collect_id map Checker.core_beta_collect c_erase];
      try exact (Hnonlam _ Hwh).
    (* CLam *)
    destruct Hwh as [Hl [Hf [Hp Hd]]]; simpl in Hl, Hf, Hp, Hd.
    destruct Hl as [_ [_ Hl2]], Hf as [_ [_ Hf2]], Hp as [_ [_ Hp2]], Hd as [_ [_ Hd2]].
    assert (Hwb : c_wf amap head2) by (repeat split; assumption).
    exact (IH head2 (a :: values) nid amap Hfr Hwb Hwrest (Forall_cons a Hwa Hwvals)).
Qed.

Lemma cm_beta_id_sound head args nid amap :
  amap_fresh_bound amap nid ->
  c_wf amap head ->
  Forall (c_wf amap) args ->
  let '(r, nid') := cm_beta_id head args nid in
  exists amap',
    amap_extends amap amap' /\
    amap_fresh_bound amap' nid' /\
    Pos.le nid nid' /\
    c_wf amap' r /\
    expr_eqb (c_erase r) (Checker.core_beta (c_erase head) (map c_erase args)) = true.
Proof.
  intros Hfr Hwh Hwa. unfold cm_beta_id, Checker.core_beta.
  exact (cm_beta_collect_id_sound (values := []) Hfr Hwh Hwa (Forall_nil _)).
Qed.

(* ========================================================================= *)
(* 3. Context Erasure, Alpha-Equality, Scoping, & `scoped_defeq_transfer`    *)
(* ========================================================================= *)

Definition c_binding_erase (b : c_binding) : binding :=
  {| binding_type := c_erase (cb_type b);
     binding_value := option_map c_erase (cb_value b) |}.

Definition c_ctx_erase (g : c_context) : context :=
  {| bound_context := map c_binding_erase (cc_bound g);
     free_context  := map (fun '(n, b) => (n, c_binding_erase b)) (cc_free g) |}.

Definition opt_expr_eqb (o1 o2 : option expr) : bool :=
  match o1, o2 with
  | None, None => true
  | Some e1, Some e2 => expr_eqb e1 e2
  | _, _ => false
  end.

Lemma opt_expr_eqb_refl o : opt_expr_eqb o o = true.
Proof. destruct o; simpl; [apply expr_eqb_refl | reflexivity]. Qed.

Lemma opt_expr_eqb_sym o1 o2 : opt_expr_eqb o1 o2 = true -> opt_expr_eqb o2 o1 = true.
Proof. destruct o1, o2; simpl; try discriminate; try reflexivity; apply expr_eqb_sym. Qed.

Lemma opt_expr_eqb_trans o1 o2 o3 :
  opt_expr_eqb o1 o2 = true -> opt_expr_eqb o2 o3 = true -> opt_expr_eqb o1 o3 = true.
Proof. destruct o1, o2, o3; simpl; try discriminate; try reflexivity; apply expr_eqb_trans. Qed.

Definition binding_alpha_eqb (b1 b2 : binding) : bool :=
  expr_eqb (binding_type b1) (binding_type b2) &&
  opt_expr_eqb (binding_value b1) (binding_value b2).

Lemma binding_alpha_eqb_refl b : binding_alpha_eqb b b = true.
Proof. unfold binding_alpha_eqb. rewrite expr_eqb_refl, opt_expr_eqb_refl. reflexivity. Qed.

Lemma Forall2_binding_alpha_refl bs :
  Forall2 (fun b1 b2 => binding_alpha_eqb b1 b2 = true) bs bs.
Proof. induction bs as [|b bs IH]; [constructor | constructor; [apply binding_alpha_eqb_refl | exact IH]]. Qed.

Lemma binding_alpha_eqb_sym b1 b2 :
  binding_alpha_eqb b1 b2 = true -> binding_alpha_eqb b2 b1 = true.
Proof.
  unfold binding_alpha_eqb. intros H.
  apply andb_true_iff in H as [H1 H2].
  apply andb_true_iff; split; [apply expr_eqb_sym | apply opt_expr_eqb_sym]; assumption.
Qed.

Lemma binding_alpha_eqb_trans b1 b2 b3 :
  binding_alpha_eqb b1 b2 = true -> binding_alpha_eqb b2 b3 = true ->
  binding_alpha_eqb b1 b3 = true.
Proof.
  unfold binding_alpha_eqb. intros H1 H2.
  apply andb_true_iff in H1 as [H1t H1v].
  apply andb_true_iff in H2 as [H2t H2v].
  apply andb_true_iff; split;
    [eapply expr_eqb_trans | eapply opt_expr_eqb_trans]; eassumption.
Qed.

Definition ctx_alpha_eq (g1 g2 : context) : Prop :=
  Forall2 (fun b1 b2 => binding_alpha_eqb b1 b2 = true) (bound_context g1) (bound_context g2) /\
  free_context g1 = [] /\
  free_context g2 = [].

Definition ctx_alpha_eqb (g1 g2 : context) : bool :=
  match free_context g1, free_context g2 with
  | [], [] => list_eqb binding_alpha_eqb (bound_context g1) (bound_context g2)
  | _, _ => false
  end.

Lemma list_eqb_Forall2 {A} (f : A -> A -> bool) xs : forall ys,
  list_eqb f xs ys = true <-> Forall2 (fun x y => f x y = true) xs ys.
Proof.
  induction xs as [|x xs IH]; intros [|y ys]; simpl; split; intro H;
    try discriminate; try reflexivity.
  - constructor.
  - inversion H.
  - inversion H.
  - apply andb_true_iff in H as [Hxy Hrest]. constructor; [exact Hxy | apply IH; exact Hrest].
  - inversion H as [|? ? ? ? Hxy Hrest]; subst.
    apply andb_true_iff; split; [exact Hxy | apply IH; exact Hrest].
Qed.

Lemma ctx_alpha_eqb_iff g1 g2 : ctx_alpha_eqb g1 g2 = true <-> ctx_alpha_eq g1 g2.
Proof.
  unfold ctx_alpha_eqb, ctx_alpha_eq.
  destruct (free_context g1), (free_context g2); simpl;
    try (split; [intro H; discriminate | intros [_ [H1 H2]]; discriminate]).
  rewrite list_eqb_Forall2. split; [intro H; auto | intros [H _]; exact H].
Qed.

Lemma ctx_alpha_eq_refl g : free_context g = [] -> ctx_alpha_eq g g.
Proof.
  intro Hf. split; [|split; exact Hf].
  induction (bound_context g) as [|b bs IH]; constructor; [apply binding_alpha_eqb_refl | exact IH].
Qed.

Lemma ctx_alpha_eq_sym g1 g2 : ctx_alpha_eq g1 g2 -> ctx_alpha_eq g2 g1.
Proof.
  intros [Hb [Hf1 Hf2]]. split; [|split; assumption].
  induction Hb; constructor; [apply binding_alpha_eqb_sym; assumption | assumption].
Qed.

Lemma ctx_alpha_eq_trans g1 g2 g3 :
  ctx_alpha_eq g1 g2 -> ctx_alpha_eq g2 g3 -> ctx_alpha_eq g1 g3.
Proof.
  intros [H1 [Hf1 _]] [H2 [_ Hf3]]. split; [|split; assumption].
  revert H2. generalize (bound_context g3).
  induction H1 as [|x y xs ys Hxy Hrest IH]; intros zs H2; inversion H2; subst; constructor.
  - eapply binding_alpha_eqb_trans; eassumption.
  - apply IH; assumption.
Qed.

Lemma VTrExpr_expr_eqb_transfer env venv ps L e1 e2 e' :
  expr_eqb e1 e2 = true ->
  VTrExpr env venv ps L e1 e' ->
  VTrExpr env venv ps L e2 e'.
Proof.
  intros Heq [e0 [Htr Hd]].
  exists e0. split; [eapply VTrExprS_expr_eqb; eassumption | exact Hd].
Qed.

Lemma VTrBoundCtx_alpha_eq env venv ps fs' bs1 : forall bs2 Lbs,
  Forall2 (fun b1 b2 => binding_alpha_eqb b1 b2 = true) bs1 bs2 ->
  VTrBoundCtx env venv ps fs' bs1 Lbs ->
  VTrBoundCtx env venv ps fs' bs2 Lbs.
Proof.
  induction bs1 as [|b1 r1 IH]; intros [|b2 r2] Lbs Hfa Htr; inversion Hfa; subst.
  - exact Htr.
  - unfold binding_alpha_eqb in H2. apply andb_true_iff in H2 as [Ht Hv].
    destruct b1 as [t1 v1], b2 as [t2 v2]; simpl in *.
    destruct v1 as [v1|], v2 as [v2|]; simpl in Hv; try discriminate.
    + inversion Htr; subst.
      eapply VTrBoundCtx_let;
        [ eapply IH; eassumption
        | eapply VTrExpr_expr_eqb_transfer; eassumption
        | eapply VTrExpr_expr_eqb_transfer; eassumption
        | assumption ].
    + inversion Htr; subst.
      eapply VTrBoundCtx_lam;
        [ eapply IH; eassumption
        | eapply VTrExpr_expr_eqb_transfer; eassumption
        | assumption ].
Qed.

Lemma VTrCtx_alpha_eq env venv ps g1 g2 L :
  ctx_alpha_eq g1 g2 ->
  VTrCtx env venv ps g1 L ->
  VTrCtx env venv ps g2 L.
Proof.
  intros [Hb [Hf1 Hf2]] [Htf Htb].
  split.
  - rewrite Hf1 in Htf; rewrite Hf2; exact Htf.
  - eapply VTrBoundCtx_alpha_eq; eassumption.
Qed.

Lemma VTrBoundCtx_length env venv ps fs' bs Lbs :
  VTrBoundCtx env venv ps fs' bs Lbs -> List.length bs = List.length Lbs.
Proof. induction 1; simpl; auto. Qed.

Lemma VTrBoundCtx_app_inv env venv ps fs' top : forall bot Lbs,
  VTrBoundCtx env venv ps fs' (top ++ bot) Lbs ->
  exists bs_top bs_bot,
    Lbs = bs_top ++ bs_bot /\
    List.length bs_top = List.length top /\
    VTrBoundCtx env venv ps fs' bot bs_bot.
Proof.
  induction top as [|b top IH]; intros bot Lbs Htr; simpl in *.
  - exists [], Lbs. repeat split; assumption.
  - destruct b as [t [v|]].
    + inversion Htr as [| |? ? ? ty' val' bs' Hrest _ _ _]; subst.
      destruct (IH bot bs' Hrest) as [bt [bb [Heq [Hlen Hbot]]]]; subst.
      exists (VLLet ty' val' :: bt), bb. repeat split; simpl; auto.
    + inversion Htr as [|? ? ty' bs' Hrest _ _|]; subst.
      destruct (IH bot bs' Hrest) as [bt [bb [Heq [Hlen Hbot]]]]; subst.
      exists (VLLam ty' :: bt), bb. repeat split; simpl; auto.
Qed.

Lemma VTrBoundCtx_prefix_defeq env venv ps :
  VEnvSound env venv ->
  forall top g1 g2 bs1 bs2 base1 base2,
    List.length bs1 = List.length top ->
    List.length bs2 = List.length top ->
    VLCtxEntriesDefEq venv (List.length ps) [] [] base1 base2 ->
    VTrBoundCtx env venv ps [] (top ++ g1) (bs1 ++ base1) ->
    VTrBoundCtx env venv ps [] (top ++ g2) (bs2 ++ base2) ->
    VLCtxEntriesDefEq venv (List.length ps) [] [] (bs1 ++ base1) (bs2 ++ base2).
Proof.
  intros Hves.
  pose proof (ves_wf Hves) as Hwf.
  pose proof (ves_inj Hves) as Hinj.
  induction top as [|b top IH]; intros g1 g2 bs1 bs2 base1 base2 Hl1 Hl2 Hbase Htr1 Htr2; simpl in *.
  - destruct bs1; [|discriminate]. destruct bs2; [|discriminate]. exact Hbase.
  - destruct bs1 as [|e1 bs1]; [discriminate|].
    destruct bs2 as [|e2 bs2]; [discriminate|].
    simpl in *.
    destruct b as [t [v|]].
    + inversion Htr1 as [| |? ? ? ty1 val1 ? Hr1 Hty1 Hv1 Hhas1]; subst.
      inversion Htr2 as [| |? ? ? ty2 val2 ? Hr2 Hty2 Hv2 Hhas2]; subst.
      assert (Hrest : VLCtxEntriesDefEq venv (List.length ps) [] [] (bs1 ++ base1) (bs2 ++ base2))
        by (eapply IH; [lia | lia | exact Hbase | exact Hr1 | exact Hr2]).
      set (L1 := {| vl_free := []; vl_bound := bs1 ++ base1 |}).
      set (L2 := {| vl_free := []; vl_bound := bs2 ++ base2 |}).
      assert (Hwf1 : VLCtxWF venv (List.length ps) L1)
        by (split; [constructor | eapply VTrBoundCtx_to_VLCtxEntriesWF; exact Hr1]).
      assert (Hwf2 : VLCtxWF venv (List.length ps) L2)
        by (split; [constructor | eapply VTrBoundCtx_to_VLCtxEntriesWF; exact Hr2]).
      assert (Hceq : VLCtxDefEq venv (List.length ps) L1 L2)
        by (repeat split; [constructor | exact Hrest]).
      assert (HG1 : VCtxWF venv (List.length ps) (vl_ctx L1)) by (apply VLCtxWF_to_VCtxWF; exact Hwf1).
      pose proof (VTrExpr_defeq_ctx Hves Hwf2 Hwf1 (VLCtxDefEq_symm (VEnvWF_closed Hwf) Hceq) Hty2) as Ht2_1.
      pose proof (VTrExpr_defeq_ctx Hves Hwf2 Hwf1 (VLCtxDefEq_symm (VEnvWF_closed Hwf) Hceq) Hv2) as Hv2_1.
      pose proof (VTrExpr_uniq Hves Hwf1 Hty1 Ht2_1) as [TA Heqt].
      pose proof (VTrExpr_uniq Hves Hwf1 Hv1 Hv2_1) as [Tv Heqv].
      destruct (VIsDefEq_isType Hwf HG1 Hhas1) as [u Hu].
      destruct (VIsDefEq_uniq_same Hwf Hinj HG1 Hu (VIsDefEq_refl_l Heqt)) as [uA HcA].
      assert (Heqt' : VIsDefEq venv (List.length ps) (vl_ctx L1) ty1 ty2 (VSort u))
        by (eapply VDF_defeqDF; [exact (VDF_symm HcA) | exact Heqt]).
      destruct (VIsDefEq_uniq_same Hwf Hinj HG1 Hhas1 (VIsDefEq_refl_l Heqv)) as [uv Hcv].
      assert (Heqv' : VIsDefEq venv (List.length ps) (vl_ctx L1) val1 val2 ty1)
        by (eapply VDF_defeqDF; [exact (VDF_symm Hcv) | exact Heqv]).
      eapply VLCtxEntriesDefEq_let; [exact Hrest | exact Heqt' | exact Heqv'].
    + inversion Htr1 as [|? ? ty1 ? Hr1 Hty1 His1|]; subst.
      inversion Htr2 as [|? ? ty2 ? Hr2 Hty2 His2|]; subst.
      assert (Hrest : VLCtxEntriesDefEq venv (List.length ps) [] [] (bs1 ++ base1) (bs2 ++ base2))
        by (eapply IH; [lia | lia | exact Hbase | exact Hr1 | exact Hr2]).
      set (L1 := {| vl_free := []; vl_bound := bs1 ++ base1 |}).
      set (L2 := {| vl_free := []; vl_bound := bs2 ++ base2 |}).
      assert (Hwf1 : VLCtxWF venv (List.length ps) L1)
        by (split; [constructor | eapply VTrBoundCtx_to_VLCtxEntriesWF; exact Hr1]).
      assert (Hwf2 : VLCtxWF venv (List.length ps) L2)
        by (split; [constructor | eapply VTrBoundCtx_to_VLCtxEntriesWF; exact Hr2]).
      assert (Hceq : VLCtxDefEq venv (List.length ps) L1 L2)
        by (repeat split; [constructor | exact Hrest]).
      assert (HG1 : VCtxWF venv (List.length ps) (vl_ctx L1)) by (apply VLCtxWF_to_VCtxWF; exact Hwf1).
      pose proof (VTrExpr_defeq_ctx Hves Hwf2 Hwf1 (VLCtxDefEq_symm (VEnvWF_closed Hwf) Hceq) Hty2) as Ht2_1.
      pose proof (VTrExpr_uniq Hves Hwf1 Hty1 Ht2_1) as [TA Heqt].
      destruct His1 as [u Hu].
      destruct (VIsDefEq_uniq_same Hwf Hinj HG1 Hu (VIsDefEq_refl_l Heqt)) as [uA HcA].
      assert (Heqt' : VIsDefEq venv (List.length ps) (vl_ctx L1) ty1 ty2 (VSort u))
        by (eapply VDF_defeqDF; [exact (VDF_symm HcA) | exact Heqt]).
      eapply VLCtxEntriesDefEq_lam; [exact Hrest | exact Heqt'].
Qed.

Lemma VTrCtx_uniq env venv ps g L1 L2 :
  VEnvSound env venv ->
  free_context g = [] ->
  VTrCtx env venv ps g L1 ->
  VTrCtx env venv ps g L2 ->
  VLCtxDefEq venv (List.length ps) L1 L2.
Proof.
  intros Hves Hfg [Hf1 Hb1] [Hf2 Hb2].
  rewrite Hfg in Hf1, Hf2.
  inversion Hf1 as [Heq1| |]; inversion Hf2 as [Heq2| |]; subst.
  destruct L1 as [lf1 lb1], L2 as [lf2 lb2]; simpl in *; subst lf1 lf2.
  repeat split; try reflexivity; try constructor.
  pose proof (VTrBoundCtx_length Hb1) as Hl1.
  pose proof (VTrBoundCtx_length Hb2) as Hl2.
  rewrite <- (app_nil_r lb1), <- (app_nil_r lb2).
  eapply VTrBoundCtx_prefix_defeq with (top := bound_context g) (g1 := []) (g2 := []);
    [ exact Hves | lia | lia | constructor
    | rewrite app_nil_r, app_nil_r; exact Hb1
    | rewrite app_nil_r, app_nil_r; exact Hb2 ].
Qed.

(* --- Scoping (`expr_scoped`, `ctx_top_closed`, `VTrTopCtx`) --- *)

Definition expr_scoped (k : nat) (e : expr) : Prop :=
  required_depth e <= k /\ expr_has_fvar e = false.

Lemma expr_scoped_mono k1 k2 e :
  k1 <= k2 -> expr_scoped k1 e -> expr_scoped k2 e.
Proof. intros Hle [Hr Hf]. split; [lia | exact Hf]. Qed.

Lemma expr_scoped_expr_eqb k e1 e2 :
  expr_eqb e1 e2 = true -> expr_scoped k e1 -> expr_scoped k e2.
Proof.
  intros Heq [Hr Hf]. split.
  - rewrite <- (expr_eqb_required_depth Heq); exact Hr.
  - rewrite <- (expr_eqb_has_fvar Heq); exact Hf.
Qed.

Lemma expr_scoped_of_c_is_closed_no_fvar amap e :
  c_wf amap e ->
  c_is_closed_no_fvar e = true ->
  expr_scoped 0 (c_erase e).
Proof.
  intros Hwf Hcl.
  pose proof (c_is_closed_no_fvar_spec Hwf Hcl) as [Hf Hr].
  split; [lia | exact Hf].
Qed.

Lemma required_depth_lift amount e : forall cutoff k,
  required_depth e <= k ->
  cutoff <= k ->
  required_depth (lift amount cutoff e) <= k + amount.
Proof.
  induction e; intros cutoff k Hr Hc; simpl in *; try lia.
  - destruct (cutoff <=? n) eqn:Hle; simpl; lia.
  - pose proof (IHe1 cutoff k ltac:(lia) Hc). pose proof (IHe2 cutoff k ltac:(lia) Hc). lia.
  - pose proof (IHe1 cutoff k ltac:(lia) Hc). pose proof (IHe2 (S cutoff) (S k) ltac:(lia) ltac:(lia)). lia.
  - pose proof (IHe1 cutoff k ltac:(lia) Hc). pose proof (IHe2 (S cutoff) (S k) ltac:(lia) ltac:(lia)). lia.
  - pose proof (IHe1 cutoff k ltac:(lia) Hc). pose proof (IHe2 cutoff k ltac:(lia) Hc).
    pose proof (IHe3 (S cutoff) (S k) ltac:(lia) ltac:(lia)). lia.
  - apply IHe; assumption.
  - apply IHe; assumption.
Qed.

Lemma expr_has_fvar_lift amount e : forall cutoff,
  expr_has_fvar (lift amount cutoff e) = expr_has_fvar e.
Proof.
  induction e; intro cutoff; simpl; try reflexivity;
    try (destruct (cutoff <=? n); reflexivity);
    try (rewrite IHe1, IHe2; try rewrite IHe3; reflexivity);
    apply IHe.
Qed.

Lemma expr_scoped_lift amount cutoff k e :
  cutoff <= k ->
  expr_scoped k e ->
  expr_scoped (k + amount) (lift amount cutoff e).
Proof.
  intros Hc [Hr Hf]. split.
  - apply required_depth_lift; assumption.
  - rewrite expr_has_fvar_lift; exact Hf.
Qed.

(* Precise depth bound for subst: v has depth <= k - idx *)
Lemma required_depth_subst v e : forall idx k,
  idx <= k ->
  required_depth v <= k - idx ->
  required_depth e <= S k ->
  required_depth (subst idx v e) <= k.
Proof.
  induction e; intros idx k Hi Hv He; simpl in *; try lia.
  - destruct (Nat.eqb n idx) eqn:Eq.
    + destruct idx; [lia |].
      pose proof (required_depth_lift (S idx) (cutoff := 0) Hv ltac:(lia)). lia.
    + destruct (idx <? n) eqn:Hlt; simpl; [apply Nat.ltb_lt in Hlt; lia | apply Nat.eqb_neq in Eq; apply Nat.ltb_ge in Hlt; lia].
  - pose proof (IHe1 idx k Hi Hv ltac:(lia)). pose proof (IHe2 idx k Hi Hv ltac:(lia)). lia.
  - pose proof (IHe1 idx k Hi Hv ltac:(lia)).
    pose proof (IHe2 (S idx) (S k) ltac:(lia) ltac:(lia) ltac:(lia)). lia.
  - pose proof (IHe1 idx k Hi Hv ltac:(lia)).
    pose proof (IHe2 (S idx) (S k) ltac:(lia) ltac:(lia) ltac:(lia)). lia.
  - pose proof (IHe1 idx k Hi Hv ltac:(lia)). pose proof (IHe2 idx k Hi Hv ltac:(lia)).
    pose proof (IHe3 (S idx) (S k) ltac:(lia) ltac:(lia) ltac:(lia)). lia.
  - apply IHe; assumption.
  - apply IHe; assumption.
Qed.

Lemma expr_has_fvar_subst v e : forall idx,
  expr_has_fvar v = false ->
  expr_has_fvar e = false ->
  expr_has_fvar (subst idx v e) = false.
Proof.
  induction e; intros idx Hv He; simpl in *; try reflexivity; try discriminate;
    repeat match goal with
    | H : (_ || _)%bool = false |- _ => apply orb_false_iff in H; destruct H
    end;
    try (rewrite IHe1, IHe2; try rewrite IHe3; auto);
    try (apply IHe; auto).
  destruct (Nat.eqb n idx).
  - destruct idx; [exact Hv | rewrite expr_has_fvar_lift; exact Hv].
  - destruct (idx <? n); reflexivity.
Qed.

Lemma expr_scoped_instantiate k body val :
  expr_scoped (S k) body ->
  expr_scoped k val ->
  expr_scoped k (instantiate body val).
Proof.
  intros [Hb Hfb] [Hv Hfv]. unfold instantiate. split.
  - apply required_depth_subst; lia.
  - apply expr_has_fvar_subst; assumption.
Qed.

Lemma required_depth_subst_many vs e : forall idx k,
  idx <= k ->
  Forall (fun v => required_depth v <= k - idx) vs ->
  required_depth e <= k + List.length vs ->
  required_depth (subst_many idx vs e) <= k.
Proof.
  induction e; intros idx k Hi Hvs He; simpl in *; try lia.
  - destruct (n <? idx) eqn:Hlt; [simpl; apply Nat.ltb_lt in Hlt; lia |].
    apply Nat.ltb_ge in Hlt.
    destruct (nth_error vs (n - idx)) as [v|] eqn:Hnth.
    + assert (Hv : required_depth v <= k - idx)
        by (exact (proj1 (Forall_forall _ _) Hvs v (nth_error_In _ _ Hnth))).
      destruct idx; [lia |].
      pose proof (required_depth_lift (S idx) (cutoff := 0) Hv ltac:(lia)). lia.
    + simpl. apply nth_error_None in Hnth. lia.
  - pose proof (IHe1 idx k Hi Hvs ltac:(lia)). pose proof (IHe2 idx k Hi Hvs ltac:(lia)). lia.
  - pose proof (IHe1 idx k Hi Hvs ltac:(lia)).
    pose proof (IHe2 (S idx) (S k) ltac:(lia) ltac:(eapply Forall_impl; [|exact Hvs]; simpl; lia) ltac:(lia)). lia.
  - pose proof (IHe1 idx k Hi Hvs ltac:(lia)).
    pose proof (IHe2 (S idx) (S k) ltac:(lia) ltac:(eapply Forall_impl; [|exact Hvs]; simpl; lia) ltac:(lia)). lia.
  - pose proof (IHe1 idx k Hi Hvs ltac:(lia)). pose proof (IHe2 idx k Hi Hvs ltac:(lia)).
    pose proof (IHe3 (S idx) (S k) ltac:(lia) ltac:(eapply Forall_impl; [|exact Hvs]; simpl; lia) ltac:(lia)). lia.
  - apply IHe; assumption.
  - apply IHe; assumption.
Qed.

Lemma expr_has_fvar_subst_many vs e : forall idx,
  Forall (fun v => expr_has_fvar v = false) vs ->
  expr_has_fvar e = false ->
  expr_has_fvar (subst_many idx vs e) = false.
Proof.
  induction e; intros idx Hvs He; simpl in *; try reflexivity; try discriminate;
    repeat match goal with
    | H : (_ || _)%bool = false |- _ => apply orb_false_iff in H; destruct H
    end;
    try (rewrite IHe1, IHe2; try rewrite IHe3; auto);
    try (apply IHe; auto).
  destruct (n <? idx); [reflexivity |].
  destruct (nth_error vs (n - idx)) as [v|] eqn:Hnth; [|reflexivity].
  assert (Hv : expr_has_fvar v = false)
    by (exact (proj1 (Forall_forall _ _) Hvs v (nth_error_In _ _ Hnth))).
  destruct idx; [exact Hv | rewrite expr_has_fvar_lift; exact Hv].
Qed.

Lemma expr_scoped_instantiate_many k body vs :
  expr_scoped (k + List.length vs) body ->
  Forall (expr_scoped k) vs ->
  expr_scoped k (instantiate_many body vs).
Proof.
  intros [Hb Hfb] Hvs. rewrite instantiate_many_eq_subst_many. split.
  - apply required_depth_subst_many; [lia | | exact Hb].
    eapply Forall_impl; [|exact Hvs]; intros x [Hx _]; lia.
  - apply expr_has_fvar_subst_many; [|exact Hfb].
    eapply Forall_impl; [|exact Hvs]; intros x [_ Hx]; exact Hx.
Qed.

Lemma required_depth_subst_levels ps us e :
  required_depth (subst_levels ps us e) = required_depth e.
Proof.
  induction e; simpl; auto;
    try (rewrite IHe1, IHe2; try rewrite IHe3; reflexivity).
Qed.

Lemma expr_has_fvar_subst_levels ps us e :
  expr_has_fvar (subst_levels ps us e) = expr_has_fvar e.
Proof.
  induction e; simpl; auto;
    try (rewrite IHe1, IHe2; try rewrite IHe3; reflexivity).
Qed.

Lemma expr_scoped_subst_levels k ps us e :
  expr_scoped k e -> expr_scoped k (subst_levels ps us e).
Proof.
  intros [Hr Hf]. split;
    [rewrite required_depth_subst_levels | rewrite expr_has_fvar_subst_levels]; assumption.
Qed.

Lemma expr_scoped_core_apps k args : forall head,
  expr_scoped k head ->
  Forall (expr_scoped k) args ->
  expr_scoped k (Checker.core_apps head args).
Proof.
  induction args as [|a rest IH]; intros head Hh Hargs; simpl; [exact Hh |].
  inversion Hargs as [|? ? Ha Hrest]; subst.
  apply IH; [|exact Hrest].
  destruct Hh as [Hrh Hfh], Ha as [Hra Hfa].
  split; simpl; [lia | rewrite Hfh, Hfa; reflexivity].
Qed.

Lemma expr_scoped_core_apps_inv k args : forall head,
  expr_scoped k (Checker.core_apps head args) ->
  expr_scoped k head /\ Forall (expr_scoped k) args.
Proof.
  induction args as [|a rest IH]; intros head H; simpl in *.
  - split; [exact H | constructor].
  - destruct (IH (EApp head a) H) as [[Hha Hfh] Hrest].
    simpl in Hha, Hfh. apply orb_false_iff in Hfh as [Hf1 Hf2].
    split; [split; [lia | exact Hf1] | constructor; [split; [lia | exact Hf2] | exact Hrest]].
Qed.

Lemma expr_scoped_core_beta_collect k args : forall head values,
  expr_scoped (k + List.length values) head ->
  Forall (expr_scoped k) args ->
  Forall (expr_scoped k) values ->
  expr_scoped k (Checker.core_beta_collect head args values).
Proof.
  induction args as [|a rest IH]; intros head values Hh Hargs Hvals.
  - destruct head; cbn [Checker.core_beta_collect]; apply expr_scoped_instantiate_many; assumption.
  - inversion Hargs as [|? ? Ha Hrest]; subst.
    destruct head; cbn [Checker.core_beta_collect];
      try (apply expr_scoped_core_apps;
            [apply expr_scoped_instantiate_many; assumption
            | constructor; assumption]).
    apply IH; [|exact Hrest | constructor; assumption].
    destruct Hh as [Hr Hf]; simpl in Hr, Hf.
    apply orb_false_iff in Hf as [_ Hfb].
    split; [simpl; lia | exact Hfb].
Qed.

Lemma expr_scoped_core_beta k head args :
  expr_scoped k head ->
  Forall (expr_scoped k) args ->
  expr_scoped k (Checker.core_beta head args).
Proof.
  intros Hh Hargs. unfold Checker.core_beta.
  apply expr_scoped_core_beta_collect; [rewrite Nat.add_0_r; exact Hh | exact Hargs | constructor].
Qed.

Lemma expr_scoped_VTrExprS env venv ps L e e' :
  VTrExprS env venv ps L e e' ->
  vl_free L = [] ->
  expr_scoped (List.length (vl_bound L)) e.
Proof.
  unfold expr_scoped.
  induction 1; intros Hfr; simpl in *;
    try (split; [lia | reflexivity]).
  - split; [|reflexivity].
    unfold vl_bvar in H. pose proof (vl_lookup_bound_lt H) as Hlt. lia.
  - unfold vl_fvar in H. rewrite Hfr in H. simpl in H. discriminate.
  - destruct (IHVTrExprS1 Hfr) as [R1 F1], (IHVTrExprS2 Hfr) as [R2 F2].
    split; [lia | rewrite F1, F2; reflexivity].
  - destruct (IHVTrExprS1 Hfr) as [R1 F1], (IHVTrExprS2 Hfr) as [R2 F2].
    simpl in R2. split; [lia | rewrite F1, F2; reflexivity].
  - destruct (IHVTrExprS1 Hfr) as [R1 F1], (IHVTrExprS2 Hfr) as [R2 F2].
    simpl in R2. split; [lia | rewrite F1, F2; reflexivity].
  - destruct (IHVTrExprS1 Hfr) as [R1 F1], (IHVTrExprS2 Hfr) as [R2 F2],
             (IHVTrExprS3 Hfr) as [R3 F3].
    simpl in R3. split; [lia | rewrite F1, F2, F3; reflexivity].
  - exact (IHVTrExprS Hfr).
  - exact (IHVTrExprS Hfr).
Qed.

Lemma expr_scoped_VTrExpr env venv ps L e e' :
  VTrExpr env venv ps L e e' ->
  vl_free L = [] ->
  expr_scoped (List.length (vl_bound L)) e.
Proof.
  intros [e0 [Htr _]] Hfr. eapply expr_scoped_VTrExprS; eassumption.
Qed.

Lemma expr_scoped_char_list k cs : expr_scoped k (core_char_list cs).
Proof.
  unfold expr_scoped.
  induction cs as [|c cs IH]; simpl; [split; [lia | reflexivity] |].
  destruct IH as [Hr Hf]. split; [lia | exact Hf].
Qed.

Lemma expr_scoped_expand_string k s exp :
  core_expand_string s = Accept exp -> expr_scoped k exp.
Proof.
  unfold core_expand_string, expr_scoped. destruct (core_utf8 s) as [cs|]; [|discriminate].
  intro H; inversion H; subst.
  destruct (expr_scoped_char_list k cs) as [Hr Hf].
  split; simpl; [lia | exact Hf].
Qed.

Lemma expr_scoped_nat_constructor k n : expr_scoped k (core_nat_constructor n).
Proof. unfold core_nat_constructor, expr_scoped. destruct n; split; simpl; try lia; reflexivity. Qed.

Definition ctx_top_closed (k : nat) (g : context) : Prop :=
  free_context g = [] /\
  k <= List.length (bound_context g) /\
  forall i b,
    i < k ->
    nth_error (bound_context g) i = Some b ->
    expr_scoped (k - 1 - i) (binding_type b) /\
    (forall v, binding_value b = Some v -> expr_scoped (k - 1 - i) v).

Lemma ctx_top_closed_0 g : free_context g = [] -> ctx_top_closed 0 g.
Proof.
  intro Hf. unfold ctx_top_closed; split_conj; [exact Hf | lia | intros i b Hi; lia].
Qed.

Lemma ctx_top_closed_VTrBoundCtx env venv ps bs Lbs :
  VTrBoundCtx env venv ps [] bs Lbs ->
  forall i b,
    nth_error bs i = Some b ->
    expr_scoped (List.length bs - 1 - i) (binding_type b) /\
    (forall v, binding_value b = Some v -> expr_scoped (List.length bs - 1 - i) v).
Proof.
  induction 1 as [| ty rest ty' rest' Htr IH Hty _ | ty val rest ty' val' rest' Htr IH Hty Hval _];
    intros [|i] b Hnth; simpl in *; try discriminate.
  - inversion Hnth; subst; simpl.
    pose proof (VTrBoundCtx_length Htr) as Hlen.
    pose proof (expr_scoped_VTrExpr Hty eq_refl) as Hs. simpl in Hs.
    rewrite <- Hlen in Hs. repeat rewrite Nat.sub_0_r.
    split; [exact Hs | intros v Hv; discriminate].
  - replace (List.length rest - 0 - S i) with (List.length rest - 1 - i) by lia. exact (IH i b Hnth).
  - inversion Hnth; subst; simpl.
    pose proof (VTrBoundCtx_length Htr) as Hlen.
    pose proof (expr_scoped_VTrExpr Hty eq_refl) as Hst.
    pose proof (expr_scoped_VTrExpr Hval eq_refl) as Hsv.
    simpl in Hst, Hsv. rewrite <- Hlen in Hst, Hsv. repeat rewrite Nat.sub_0_r.
    split; [exact Hst | intros v Hv; inversion Hv; subst; exact Hsv].
  - replace (List.length rest - 0 - S i) with (List.length rest - 1 - i) by lia. exact (IH i b Hnth).
Qed.

Lemma ctx_top_closed_full env venv ps g L :
  free_context g = [] ->
  VTrCtx env venv ps g L ->
  ctx_top_closed (List.length (bound_context g)) g.
Proof.
  intros Hfg [Hf Hb].
  rewrite Hfg in Hf. inversion Hf as [Heq| |]; subst.
  destruct L as [lf lb]; simpl in *; subst lf.
  unfold ctx_top_closed; split_conj; [exact Hfg | lia |].
  intros i b Hi Hnth.
  eapply ctx_top_closed_VTrBoundCtx; eassumption.
Qed.

Lemma ctx_top_closed_push k g ty val :
  ctx_top_closed k g ->
  expr_scoped k ty ->
  (forall v, val = Some v -> expr_scoped k v) ->
  ctx_top_closed (S k) (push_binding g ty val).
Proof.
  intros [Hf [Hle Hent]] Hty Hval.
  unfold ctx_top_closed; split_conj; [exact Hf | simpl; lia |].
  intros [|i] b Hi Hnth; simpl in *.
  - inversion Hnth; subst; simpl.
    repeat rewrite Nat.sub_0_r. split; assumption.
  - replace (k - 0 - S i) with (k - 1 - i) by lia. exact (Hent i b ltac:(lia) Hnth).
Qed.

Lemma ctx_top_closed_alpha k g1 g2 :
  ctx_alpha_eq g1 g2 -> ctx_top_closed k g1 -> ctx_top_closed k g2.
Proof.
  intros [Hfa [Hf1 Hf2]] [_ [Hle Hent]].
  assert (Hlen : List.length (bound_context g1) = List.length (bound_context g2))
    by (eapply Forall2_length; exact Hfa).
  unfold ctx_top_closed; split_conj; [exact Hf2 | lia |].
  intros i b2 Hi Hnth2.
  destruct (Forall2_nth_error_r Hfa Hnth2) as [b1 [Hnth1 Hab]].
  destruct (Hent i b1 Hi Hnth1) as [Hbt Hbv].
  unfold binding_alpha_eqb in Hab; apply andb_true_iff in Hab as [Ht Hv].
  split.
  - eapply expr_scoped_expr_eqb; eassumption.
  - intros v2 Hv2. rewrite Hv2 in Hv.
    destruct (binding_value b1) as [v1|] eqn:Hv1; [|discriminate].
    eapply expr_scoped_expr_eqb; [exact Hv | exact (Hbv v1 eq_refl)].
Qed.

Definition VTrTopCtx (env : environment) (venv : VEnv) (ps : list name)
    (k : nat) (g g2 : context) (L2 : VLCtx) : Prop :=
  free_context g = [] /\
  k <= List.length (bound_context g) /\
  free_context g2 = [] /\
  (exists bs_base, bound_context g2 = firstn k (bound_context g) ++ bs_base) /\
  VTrCtx env venv ps g2 L2.

Lemma VTrTopCtx_0 env venv ps g g2 L2 :
  free_context g = [] ->
  free_context g2 = [] ->
  VTrCtx env venv ps g2 L2 ->
  VTrTopCtx env venv ps 0 g g2 L2.
Proof.
  intros Hfg Hfg2 Hctx2. unfold VTrTopCtx; split_conj; [exact Hfg | lia | exact Hfg2 | | exact Hctx2].
  exists (bound_context g2). reflexivity.
Qed.

Lemma VTrTopCtx_full env venv ps g L :
  free_context g = [] ->
  VTrCtx env venv ps g L ->
  VTrTopCtx env venv ps (List.length (bound_context g)) g g L.
Proof.
  intros Hfg Hctx. unfold VTrTopCtx; split_conj; [exact Hfg | lia | exact Hfg | | exact Hctx].
  exists []. rewrite firstn_all, app_nil_r. reflexivity.
Qed.

Lemma VTrTopCtx_push_lam env venv ps k g g2 L2 ty ty' :
  VTrTopCtx env venv ps k g g2 L2 ->
  VTrExpr env venv ps L2 ty ty' ->
  VIsType venv (List.length ps) (vl_ctx L2) ty' ->
  VTrTopCtx env venv ps (S k) (push_binding g ty None) (push_binding g2 ty None) (vl_push_lam L2 ty').
Proof.
  intros [Hfg [Hle [Hfg2 [[bs_base Heq2] Hctx2]]]] Hty His.
  unfold VTrTopCtx; split_conj; [exact Hfg | simpl; lia | exact Hfg2 | |].
  - exists bs_base. simpl. rewrite Heq2. reflexivity.
  - eapply VTrCtx_push_lam; eassumption.
Qed.

Lemma VTrTopCtx_push_let env venv ps k g g2 L2 ty val ty' val' :
  VTrTopCtx env venv ps k g g2 L2 ->
  VTrExpr env venv ps L2 ty ty' ->
  VTrExpr env venv ps L2 val val' ->
  VHasType venv (List.length ps) (vl_ctx L2) val' ty' ->
  VTrTopCtx env venv ps (S k) (push_binding g ty (Some val)) (push_binding g2 ty (Some val))
    (vl_push_let L2 ty' val').
Proof.
  intros [Hfg [Hle [Hfg2 [[bs_base Heq2] Hctx2]]]] Hty Hval Hhas.
  unfold VTrTopCtx; split_conj; [exact Hfg | simpl; lia | exact Hfg2 | |].
  - exists bs_base. simpl. rewrite Heq2. reflexivity.
  - eapply VTrCtx_push_let; eassumption.
Qed.

Lemma VTrTopCtx_alpha env venv ps k g1 g2 g_alt L2 :
  ctx_alpha_eq g1 g2 ->
  VTrTopCtx env venv ps k g2 g_alt L2 ->
  exists g_alt', ctx_alpha_eq g_alt' g_alt /\ VTrTopCtx env venv ps k g1 g_alt' L2.
Proof.
  intros [Hfa [Hf1 Hf2]] [_ [Hle [Hf_alt [[bs_base Heq] Hctx]]]].
  assert (Hlen : List.length (bound_context g1) = List.length (bound_context g2))
    by (eapply Forall2_length; exact Hfa).
  set (g_alt' := {| bound_context := firstn k (bound_context g1) ++ bs_base; free_context := [] |}).
  assert (Haeq : ctx_alpha_eq g_alt' g_alt).
  { split; [|split; [reflexivity | exact Hf_alt]].
    rewrite Heq. simpl. apply Forall2_app.
    - apply Forall2_firstn; exact Hfa.
    - apply Forall2_binding_alpha_refl. }
  exists g_alt'. split; [exact Haeq |].
  unfold VTrTopCtx; split_conj; [exact Hf1 | lia | reflexivity | exists bs_base; reflexivity |].
  eapply VTrCtx_alpha_eq; [apply ctx_alpha_eq_sym; exact Haeq | exact Hctx].
Qed.

Lemma VTrTopCtx_nth_bound env venv ps k g g2 L2 i :
  VTrTopCtx env venv ps k g g2 L2 ->
  i < k ->
  nth_error (bound_context g2) i = nth_error (bound_context g) i.
Proof.
  intros [_ [Hle [_ [[bs_base Heq] _]]]] Hi.
  rewrite Heq.
  rewrite nth_error_app1 by (rewrite length_firstn; lia).
  rewrite nth_error_firstn. destruct (Nat.ltb_spec i k); [reflexivity | lia].
Qed.

(* --- Disjoint-Join Transfer Theorem (`scoped_defeq_transfer`) --- *)

Fixpoint mk_vlbound_lift (ins : list VLCtxEntry) (top : list VLCtxEntry) (suf : list VLCtxEntry)
    : list VLCtxEntry :=
  match top with
  | [] => ins ++ suf
  | VLLam A :: rest =>
      VLLam (vliftN (List.length (vlentries_to_ctx ins)) (List.length (vlentries_to_ctx rest)) A)
        :: mk_vlbound_lift ins rest suf
  | VLLet A v :: rest =>
      VLLet (vliftN (List.length (vlentries_to_ctx ins)) (List.length (vlentries_to_ctx rest)) A)
            (vliftN (List.length (vlentries_to_ctx ins)) (List.length (vlentries_to_ctx rest)) v)
        :: mk_vlbound_lift ins rest suf
  end.

Lemma mk_vlbound_lift_spec ins top suf :
  VLBoundLift ins (List.length top) (List.length (vlentries_to_ctx top))
    (top ++ suf) (mk_vlbound_lift ins top suf).
Proof.
  induction top as [|[A|A v] rest IH]; simpl.
  - constructor.
  - constructor; exact IH.
  - constructor; exact IH.
Qed.

Lemma mk_vlbound_lift_app ins top suf :
  exists top_lifted,
    mk_vlbound_lift ins top suf = top_lifted ++ (ins ++ suf) /\
    List.length top_lifted = List.length top.
Proof.
  induction top as [|[A|A v] rest IH]; simpl.
  - exists []; split; reflexivity.
  - destruct IH as [tl [Heq Hlen]].
    exists (VLLam (vliftN (List.length (vlentries_to_ctx ins)) (List.length (vlentries_to_ctx rest)) A) :: tl).
    split; [rewrite Heq; reflexivity | simpl; lia].
  - destruct IH as [tl [Heq Hlen]].
    exists (VLLet (vliftN (List.length (vlentries_to_ctx ins)) (List.length (vlentries_to_ctx rest)) A)
                  (vliftN (List.length (vlentries_to_ctx ins)) (List.length (vlentries_to_ctx rest)) v) :: tl).
    split; [rewrite Heq; reflexivity | simpl; lia].
Qed.

Lemma VTrBoundCtx_lift_top env venv ps :
  VEnvWF venv ->
  forall ins g_ins,
    VTrBoundCtx env venv ps [] g_ins ins ->
    forall top suf bs_top bs_suf,
      List.length bs_top = List.length top ->
      (forall i b, i < List.length top -> nth_error top i = Some b ->
         expr_scoped (List.length top - 1 - i) (binding_type b) /\
         (forall v, binding_value b = Some v -> expr_scoped (List.length top - 1 - i) v)) ->
      VTrBoundCtx env venv ps [] (top ++ suf) (bs_top ++ bs_suf) ->
      VTrBoundCtx env venv ps [] (top ++ g_ins ++ suf) (mk_vlbound_lift ins bs_top bs_suf).
Proof.
  intros Hwf ins g_ins Hg_ins.
  assert (Hcl : VEnvClosed venv) by (apply VEnvWF_closed; exact Hwf).
  induction top as [|b top IH]; intros suf bs_top bs_suf Hlen Hsc Htr; simpl in *.
  - destruct bs_top; [|discriminate]. simpl in *.
    (* Need VTrBoundCtx env venv ps [] (g_ins ++ suf) (ins ++ bs_suf) *)
    clear Hlen Hsc.
    assert (Hbs_suf : VLCtxEntriesWF venv (List.length ps) [] bs_suf)
      by exact (VTrBoundCtx_to_VLCtxEntriesWF Htr).
    assert (H_app : forall gi ins0,
      VTrBoundCtx env venv ps [] gi ins0 ->
      VTrBoundCtx env venv ps [] (gi ++ suf) (ins0 ++ bs_suf)).
    { induction 1 as [| ty0 r0 ty0' r0' Hr0 IHr0 Hty0 His0 | ty0 v0 r0 ty0' v0' r0' Hr0 IHr0 Hty0 Hv0 Hhas0]; simpl.
      - exact Htr.
      - assert (Hbs0 : VLCtxEntriesWF venv (List.length ps) [] r0')
          by exact (VTrBoundCtx_to_VLCtxEntriesWF Hr0).
        pose proof (VCtxLiftN_closed_suffix (vlentries_to_ctx bs_suf) Hwf Hbs0) as W0.
        assert (Hcw0 : VCtxClosed (vlentries_to_ctx r0')).
        { apply VCtxWF_closed with (env := venv) (U := List.length ps); [exact Hcl |].
          rewrite <- (app_nil_r (vlentries_to_ctx r0')).
          apply VLCtxEntriesWF_to_VCtxWF; [exact I | exact Hbs0]. }
        eapply VTrBoundCtx_lam; [exact IHr0 | |].
        + destruct Hty0 as [e0 [Ht0 [A0 Hd0]]].
          exists e0; split.
          * exact (VTrExprS_closed_to_any_L Hwf Ht0 eq_refl Hbs0 {| vl_free := []; vl_bound := bs_suf |}).
          * exists A0. unfold vl_ctx, vl_free_ctx in Hd0 |- *; simpl in Hd0 |- *. rewrite app_nil_r in Hd0.
            destruct (VIsDefEq_closedN Hcl Hd0 Hcw0) as [Hc1 [Hc2 HcA]].
            pose proof (VIsDefEq_weakN Hcl Hd0 W0) as Hw.
            rewrite (vliftN_closed_eq _ Hc1 (Nat.le_refl _)),
                    (vliftN_closed_eq _ Hc2 (Nat.le_refl _)),
                    (vliftN_closed_eq _ HcA (Nat.le_refl _)) in Hw.
            rewrite vlentries_to_ctx_app, app_nil_r. exact Hw.
        + destruct His0 as [u Hu]. unfold vl_ctx, vl_free_ctx in Hu |- *; simpl in Hu |- *. rewrite app_nil_r in Hu.
          destruct (VIsDefEq_closedN Hcl Hu Hcw0) as [Hct _].
          pose proof (VIsDefEq_weakN Hcl Hu W0) as Hw.
          rewrite (vliftN_closed_eq _ Hct (Nat.le_refl _)) in Hw.
          exists u. rewrite vlentries_to_ctx_app, app_nil_r. exact Hw.
      - assert (Hbs0 : VLCtxEntriesWF venv (List.length ps) [] r0')
          by exact (VTrBoundCtx_to_VLCtxEntriesWF Hr0).
        pose proof (VCtxLiftN_closed_suffix (vlentries_to_ctx bs_suf) Hwf Hbs0) as W0.
        assert (Hcw0 : VCtxClosed (vlentries_to_ctx r0')).
        { apply VCtxWF_closed with (env := venv) (U := List.length ps); [exact Hcl |].
          rewrite <- (app_nil_r (vlentries_to_ctx r0')).
          apply VLCtxEntriesWF_to_VCtxWF; [exact I | exact Hbs0]. }
        eapply VTrBoundCtx_let; [exact IHr0 | | |].
        + destruct Hty0 as [e0 [Ht0 [A0 Hd0]]].
          exists e0; split.
          * exact (VTrExprS_closed_to_any_L Hwf Ht0 eq_refl Hbs0 {| vl_free := []; vl_bound := bs_suf |}).
          * exists A0. unfold vl_ctx, vl_free_ctx in Hd0 |- *; simpl in Hd0 |- *. rewrite app_nil_r in Hd0.
            destruct (VIsDefEq_closedN Hcl Hd0 Hcw0) as [Hc1 [Hc2 HcA]].
            pose proof (VIsDefEq_weakN Hcl Hd0 W0) as Hw.
            rewrite (vliftN_closed_eq _ Hc1 (Nat.le_refl _)),
                    (vliftN_closed_eq _ Hc2 (Nat.le_refl _)),
                    (vliftN_closed_eq _ HcA (Nat.le_refl _)) in Hw.
            rewrite vlentries_to_ctx_app, app_nil_r. exact Hw.
        + destruct Hv0 as [e0 [Hv0' [A0 Hd0]]].
          exists e0; split.
          * exact (VTrExprS_closed_to_any_L Hwf Hv0' eq_refl Hbs0 {| vl_free := []; vl_bound := bs_suf |}).
          * exists A0. unfold vl_ctx, vl_free_ctx in Hd0 |- *; simpl in Hd0 |- *. rewrite app_nil_r in Hd0.
            destruct (VIsDefEq_closedN Hcl Hd0 Hcw0) as [Hc1 [Hc2 HcA]].
            pose proof (VIsDefEq_weakN Hcl Hd0 W0) as Hw.
            rewrite (vliftN_closed_eq _ Hc1 (Nat.le_refl _)),
                    (vliftN_closed_eq _ Hc2 (Nat.le_refl _)),
                    (vliftN_closed_eq _ HcA (Nat.le_refl _)) in Hw.
            rewrite vlentries_to_ctx_app, app_nil_r. exact Hw.
        + unfold vl_ctx, vl_free_ctx in Hhas0 |- *; simpl in Hhas0 |- *. rewrite app_nil_r in Hhas0.
          destruct (VIsDefEq_closedN Hcl Hhas0 Hcw0) as [Hcv [_ Hct]].
          pose proof (VIsDefEq_weakN Hcl Hhas0 W0) as Hw.
          rewrite (vliftN_closed_eq _ Hcv (Nat.le_refl _)),
                  (vliftN_closed_eq _ Hct (Nat.le_refl _)) in Hw.
          rewrite vlentries_to_ctx_app, app_nil_r. exact Hw. }
    exact (H_app g_ins ins Hg_ins).
  - destruct bs_top as [|e0 bs_top]; [discriminate|].
    simpl in *.
    assert (Hsc_hd : expr_scoped (List.length top) (binding_type b) /\
                     (forall v, binding_value b = Some v -> expr_scoped (List.length top) v)).
    { pose proof (Hsc 0 b ltac:(lia) eq_refl) as [Ht Hv].
      repeat rewrite Nat.sub_0_r in Ht, Hv.
      split; assumption. }
    assert (Hsc_tl : forall i b0, i < List.length top -> nth_error top i = Some b0 ->
      expr_scoped (List.length top - 1 - i) (binding_type b0) /\
      (forall v, binding_value b0 = Some v -> expr_scoped (List.length top - 1 - i) v)).
    { intros i b0 Hi Hnth. pose proof (Hsc (S i) b0 ltac:(lia) Hnth) as [Ht Hv].
      replace (List.length top - 0 - S i) with (List.length top - 1 - i) in Ht, Hv by lia.
      split; assumption. }
    destruct b as [t [v|]].
    + inversion Htr as [| |? ? ? ty' val' ? Hrest Hty Hval Hhas]; subst.
      pose proof (mk_vlbound_lift_spec ins bs_top bs_suf) as Hbl.
      pose proof (VLBoundLift_to_VCtxLiftN [] Hbl) as W.
      destruct Hsc_hd as [[Hrt _] Hrv].
      simpl in Hrt. specialize (Hrv v eq_refl). destruct Hrv as [Hrv _].
      eapply VTrBoundCtx_let; [eapply IH; [lia | exact Hsc_tl | exact Hrest] | | |].
      * pose proof (VTrExpr_lift Hcl Hbl Hty) as Hlt.
        rewrite lift_noop_when_scoped in Hlt by lia. exact Hlt.
      * pose proof (VTrExpr_lift Hcl Hbl Hval) as Hlv.
        rewrite lift_noop_when_scoped in Hlv by lia. exact Hlv.
      * exact (VIsDefEq_weakN Hcl Hhas W).
    + inversion Htr as [|? ? ty' ? Hrest Hty His|]; subst.
      pose proof (mk_vlbound_lift_spec ins bs_top bs_suf) as Hbl.
      pose proof (VLBoundLift_to_VCtxLiftN [] Hbl) as W.
      destruct Hsc_hd as [[Hrt _] _].
      simpl in Hrt.
      eapply VTrBoundCtx_lam; [eapply IH; [lia | exact Hsc_tl | exact Hrest] | |].
      * pose proof (VTrExpr_lift Hcl Hbl Hty) as Hlt.
        rewrite lift_noop_when_scoped in Hlt by lia. exact Hlt.
      * destruct His as [u Hu]. exists u. exact (VIsDefEq_weakN Hcl Hu W).
Qed.

Lemma VTrExpr_closed_append_suffix env venv ps bs0 bs_suf e e' :
  VEnvWF venv ->
  VLCtxEntriesWF venv (List.length ps) [] bs0 ->
  VTrExpr env venv ps {| vl_free := []; vl_bound := bs0 |} e e' ->
  VTrExpr env venv ps {| vl_free := []; vl_bound := bs0 ++ bs_suf |} e e'.
Proof.
  intros Hwf Hbs0 [e0 [Htr [A Hd]]].
  assert (Hcl : VEnvClosed venv) by (apply VEnvWF_closed; exact Hwf).
  pose proof (VCtxLiftN_closed_suffix (vlentries_to_ctx bs_suf) Hwf Hbs0) as W.
  assert (Hcw : VCtxClosed (vlentries_to_ctx bs0)).
  { apply VCtxWF_closed with (env := venv) (U := List.length ps); [exact Hcl |].
    rewrite <- (app_nil_r (vlentries_to_ctx bs0)).
    apply VLCtxEntriesWF_to_VCtxWF; [exact I | exact Hbs0]. }
  exists e0; split.
  - exact (VTrExprS_closed_to_any_L Hwf Htr eq_refl Hbs0 {| vl_free := []; vl_bound := bs_suf |}).
  - exists A. unfold vl_ctx, vl_free_ctx in Hd |- *; simpl in Hd |- *.
    rewrite app_nil_r in Hd.
    destruct (VIsDefEq_closedN Hcl Hd Hcw) as [Hc1 [Hc2 HcA]].
    pose proof (VIsDefEq_weakN Hcl Hd W) as Hw.
    rewrite (vliftN_closed_eq _ Hc1 (Nat.le_refl _)),
            (vliftN_closed_eq _ Hc2 (Nat.le_refl _)),
            (vliftN_closed_eq _ HcA (Nat.le_refl _)) in Hw.
    rewrite vlentries_to_ctx_app, app_nil_r. exact Hw.
Qed.

Lemma VTrBoundCtx_append_closed env venv ps :
  VEnvWF venv ->
  forall g1 bs1 g2 bs2,
    VTrBoundCtx env venv ps [] g1 bs1 ->
    VTrBoundCtx env venv ps [] g2 bs2 ->
    VTrBoundCtx env venv ps [] (g1 ++ g2) (bs1 ++ bs2).
Proof.
  intros Hwf g1 bs1 g2 bs2 H1 H2.
  pose proof (VTrBoundCtx_lift_top Hwf H1 (top := []) (suf := g2) (bs_top := []) (bs_suf := bs2)
                eq_refl (fun i b Hi _ => ltac:(simpl in Hi; lia)) H2) as Hres.
  exact Hres.
Qed.

Theorem scoped_defeq_transfer env venv ps k g L1 t s t1' s1' g2 L2 t2' s2' :
  VEnvSound env venv ->
  ctx_top_closed k g ->
  expr_scoped k t ->
  expr_scoped k s ->
  VTrCtx env venv ps g L1 ->
  VTrExpr env venv ps L1 t t1' ->
  VTrExpr env venv ps L1 s s1' ->
  VIsDefEqU venv (List.length ps) (vl_ctx L1) t1' s1' ->
  VTrTopCtx env venv ps k g g2 L2 ->
  VTrExpr env venv ps L2 t t2' ->
  VTrExpr env venv ps L2 s s2' ->
  VIsDefEqU venv (List.length ps) (vl_ctx L2) t2' s2'.
Proof.
  intros Hves [Hfg [Hkle Htc]] [Hrt _] [Hrs _] [Htf1 Htb1] Ht1 Hs1 Hdef1
         [_ [_ [Hfg2 [[bs_base Heq2] [Htf2 Htb2]]]]] Ht2 Hs2.
  pose proof (ves_wf Hves) as Hwf.
  pose proof (VEnvWF_closed Hwf) as Hcl.
  pose proof (ves_inj Hves) as Hinj.
  destruct L1 as [lf1 lb1]; simpl in *; rewrite Hfg in Htf1; inversion Htf1; subst lf1.
  destruct L2 as [lf2 lb2]; simpl in *; rewrite Hfg2 in Htf2; inversion Htf2; subst lf2.
  simpl in *.
  (* Split lb1 = bs_top1 ++ bs_rest1 matching firstn k g ++ skipn k g *)
  rewrite <- (firstn_skipn k (bound_context g)) in Htb1.
  destruct (VTrBoundCtx_app_inv Htb1) as [bs_top1 [bs_rest1 [Hlb1 [Hltop1 Hrest1]]]].
  subst lb1.
  (* Split lb2 = bs_top2 ++ bs_base2 matching firstn k g ++ bs_base *)
  rewrite Heq2 in Htb2.
  destruct (VTrBoundCtx_app_inv Htb2) as [bs_top2 [bs_base2 [Hlb2 [Hltop2 Hbase2]]]].
  subst lb2.
  (* Lift L1 by inserting bs_base2 at depth k *)
  pose proof (mk_vlbound_lift_spec bs_base2 bs_top1 bs_rest1) as Hbl.
  pose proof (VLBoundLift_to_VCtxLiftN [] Hbl) as W_A.
  destruct (mk_vlbound_lift_app bs_base2 bs_top1 bs_rest1) as [bs_top1_l [Hmk_eq Hltop1_l]].
  set (L_A := {| vl_free := []; vl_bound := mk_vlbound_lift bs_base2 bs_top1 bs_rest1 |}).
  set (L_B := {| vl_free := []; vl_bound := (bs_top2 ++ bs_base2) ++ bs_rest1 |}).
  assert (Hlen_fk : List.length (firstn k (bound_context g)) = k)
    by (rewrite length_firstn; lia).
  assert (Htc_fk : forall i b, i < List.length (firstn k (bound_context g)) ->
    nth_error (firstn k (bound_context g)) i = Some b ->
    expr_scoped (List.length (firstn k (bound_context g)) - 1 - i) (binding_type b) /\
    (forall v, binding_value b = Some v ->
       expr_scoped (List.length (firstn k (bound_context g)) - 1 - i) v)).
  { intros i b Hi Hnth. rewrite Hlen_fk in *.
    rewrite nth_error_firstn in Hnth. destruct (Nat.ltb_spec i k); [|lia].
    exact (Htc i b Hi Hnth). }
  assert (HtrA : VTrBoundCtx env venv ps [] (firstn k (bound_context g) ++ bs_base ++ skipn k (bound_context g))
                   (mk_vlbound_lift bs_base2 bs_top1 bs_rest1))
    by (eapply VTrBoundCtx_lift_top; [exact Hwf | exact Hbase2 | exact Hltop1 | exact Htc_fk | exact Htb1]).
  assert (HtrB : VTrBoundCtx env venv ps [] ((firstn k (bound_context g) ++ bs_base) ++ skipn k (bound_context g))
                   ((bs_top2 ++ bs_base2) ++ bs_rest1))
    by (eapply VTrBoundCtx_append_closed; [exact Hwf | exact Htb2 | exact Hrest1]).
  assert (HwfA : VLCtxWF venv (List.length ps) L_A)
    by (split; [constructor | eapply VTrBoundCtx_to_VLCtxEntriesWF; exact HtrA]).
  assert (HwfB : VLCtxWF venv (List.length ps) L_B)
    by (split; [constructor | eapply VTrBoundCtx_to_VLCtxEntriesWF; exact HtrB]).
  assert (HGB : VCtxWF venv (List.length ps) (vl_ctx L_B)) by (apply VLCtxWF_to_VCtxWF; exact HwfB).
  (* Prove VLCtxDefEq L_A L_B *)
  assert (Hceq : VLCtxDefEq venv (List.length ps) L_A L_B).
  { unfold VLCtxDefEq; split_conj; [reflexivity | constructor |].
    simpl. rewrite Hmk_eq, <- app_assoc.
    assert (Htail_wf : VLCtxEntriesWF venv (List.length ps) [] (bs_base2 ++ bs_rest1))
      by exact (VTrBoundCtx_to_VLCtxEntriesWF (VTrBoundCtx_append_closed Hwf Hbase2 Hrest1)).
    assert (Htail_eq : VLCtxEntriesDefEq venv (List.length ps) [] [] (bs_base2 ++ bs_rest1) (bs_base2 ++ bs_rest1))
      by (apply VLCtxEntriesDefEq_refl; [exact Hwf | exact I | exact Htail_wf]).
    rewrite Hmk_eq in HtrA. rewrite <- app_assoc in HtrB. rewrite <- app_assoc in HtrB.
    eapply VTrBoundCtx_prefix_defeq with
      (top := firstn k (bound_context g))
      (g1 := bs_base ++ skipn k (bound_context g))
      (g2 := bs_base ++ skipn k (bound_context g));
      [ exact Hves | lia | lia | exact Htail_eq | exact HtrA | exact HtrB ]. }
  (* Lift t1', s1', Hdef1 into L_A then transport to L_B *)
  set (n_base := List.length (vlentries_to_ctx bs_base2)).
  set (n_top := List.length (vlentries_to_ctx bs_top1)).
  pose proof (VTrExpr_lift Hcl Hbl Ht1) as Ht1_A.
  rewrite lift_noop_when_scoped in Ht1_A by lia.
  pose proof (VTrExpr_lift Hcl Hbl Hs1) as Hs1_A.
  rewrite lift_noop_when_scoped in Hs1_A by lia.
  assert (Hdef1_A : VIsDefEqU venv (List.length ps) (vl_ctx L_A)
                      (vliftN n_base n_top t1') (vliftN n_base n_top s1')).
  { destruct Hdef1 as [A Hd1]. exists (vliftN n_base n_top A).
    unfold vl_ctx, vl_free_ctx in Hd1 |- *; simpl in Hd1 |- *.
    exact (VIsDefEq_weakN Hcl Hd1 W_A). }
  pose proof (VTrExpr_defeq_ctx Hves HwfA HwfB Hceq Ht1_A) as Ht1_B.
  pose proof (VTrExpr_defeq_ctx Hves HwfA HwfB Hceq Hs1_A) as Hs1_B.
  assert (Hdef1_B : VIsDefEqU venv (List.length ps) (vl_ctx L_B)
                      (vliftN n_base n_top t1') (vliftN n_base n_top s1')).
  { destruct Hdef1_A as [A Hd1A]. exists A.
    eapply VIsDefEq_defeqDFC; [exact Hcl | exact (VLCtxDefEq_to_VIsDefEqCtx Hceq) | exact Hd1A]. }
  (* Weaken t2', s2' from L2 to L_B unchanged *)
  assert (Hbs2_wf : VLCtxEntriesWF venv (List.length ps) [] (bs_top2 ++ bs_base2))
    by exact (VTrBoundCtx_to_VLCtxEntriesWF Htb2).
  pose proof (VTrExpr_closed_append_suffix bs_rest1 Hwf Hbs2_wf Ht2) as Ht2_B.
  pose proof (VTrExpr_closed_append_suffix bs_rest1 Hwf Hbs2_wf Hs2) as Hs2_B.
  (* Chain in L_B *)
  pose proof (VTrExpr_uniq Hves HwfB Ht2_B Ht1_B) as Heq_t.
  pose proof (VTrExpr_uniq Hves HwfB Hs1_B Hs2_B) as Heq_s.
  pose proof (VIsDefEqU_trans Hwf Hinj HGB Heq_t (VIsDefEqU_trans Hwf Hinj HGB Hdef1_B Heq_s)) as Hdef2_B.
  (* Drop bs_rest1 via defeq_weakN_iff *)
  pose proof (VCtxLiftN_closed_suffix (vlentries_to_ctx bs_rest1) Hwf Hbs2_wf) as W_B.
  assert (Hcw2 : VCtxClosed (vlentries_to_ctx (bs_top2 ++ bs_base2))).
  { apply VCtxWF_closed with (env := venv) (U := List.length ps); [exact Hcl |].
    rewrite <- (app_nil_r (vlentries_to_ctx (bs_top2 ++ bs_base2))).
    apply VLCtxEntriesWF_to_VCtxWF; [exact I | exact Hbs2_wf]. }
  destruct (VTrExpr_has_type Ht2) as [At2 Hht2].
  destruct (VTrExpr_has_type Hs2) as [As2 Hhs2].
  unfold vl_ctx, vl_free_ctx in Hht2, Hhs2, Hdef2_B, HGB |- *; simpl in Hht2, Hhs2, Hdef2_B, HGB |- *.
  rewrite app_nil_r in Hht2, Hhs2, Hdef2_B, HGB |- *.
  rewrite vlentries_to_ctx_app in Hdef2_B, HGB.
  destruct (VIsDefEq_closedN Hcl Hht2 Hcw2) as [Hct2 _].
  destruct (VIsDefEq_closedN Hcl Hhs2 Hcw2) as [Hcs2 _].
  rewrite <- (vliftN_closed_eq (List.length (vlentries_to_ctx bs_rest1)) Hct2 (Nat.le_refl _)) in Hdef2_B.
  rewrite <- (vliftN_closed_eq (List.length (vlentries_to_ctx bs_rest1)) Hcs2 (Nat.le_refl _)) in Hdef2_B.
  exact (proj1 (defeq_weakN_iff Hinj HGB W_B) Hdef2_B).
Qed.

Corollary closed_defeq_transfer env venv ps g1 L1 t s t1' s1' g2 L2 t2' s2' :
  VEnvSound env venv ->
  free_context g1 = [] ->
  free_context g2 = [] ->
  expr_scoped 0 t ->
  expr_scoped 0 s ->
  VTrCtx env venv ps g1 L1 ->
  VTrExpr env venv ps L1 t t1' ->
  VTrExpr env venv ps L1 s s1' ->
  VIsDefEqU venv (List.length ps) (vl_ctx L1) t1' s1' ->
  VTrCtx env venv ps g2 L2 ->
  VTrExpr env venv ps L2 t t2' ->
  VTrExpr env venv ps L2 s s2' ->
  VIsDefEqU venv (List.length ps) (vl_ctx L2) t2' s2'.
Proof.
  intros Hves Hf1 Hf2 Hst Hss Hc1 Ht1 Hs1 Hd1 Hc2 Ht2 Hs2.
  exact (scoped_defeq_transfer Hves (ctx_top_closed_0 Hf1) Hst Hss Hc1 Ht1 Hs1 Hd1 (VTrTopCtx_0 Hf1 Hf2 Hc2) Ht2 Hs2).
Qed.

(* ========================================================================= *)
(* 4. Scoped Soundness Predicates & `table_methods` Bridge                   *)
(* ========================================================================= *)

Definition WhnfSound (env : environment) (venv : VEnv) (ps : list name)
    (g : context) (e r : expr) : Prop :=
  forall k g2 L2 e2',
    ctx_top_closed k g ->
    expr_scoped k e ->
    VTrTopCtx env venv ps k g g2 L2 ->
    VTrExpr env venv ps L2 e e2' ->
    expr_scoped k r /\ VTrExpr env venv ps L2 r e2'.

Definition InferChkSound (env : environment) (venv : VEnv) (ps : list name)
    (g : context) (e ty : expr) : Prop :=
  expr_scoped (List.length (bound_context g)) e /\
  forall k g2 L2,
    ctx_top_closed k g ->
    expr_scoped k e ->
    VTrTopCtx env venv ps k g g2 L2 ->
    expr_scoped k ty /\ exists e2' ty2', VTrTyping env venv ps L2 e ty e2' ty2'.

Definition InferNoChkSound (env : environment) (venv : VEnv) (ps : list name)
    (g : context) (e ty : expr) : Prop :=
  forall k g2 L2 e2',
    ctx_top_closed k g ->
    expr_scoped k e ->
    VTrTopCtx env venv ps k g g2 L2 ->
    VTrExpr env venv ps L2 e e2' ->
    expr_scoped k ty /\ exists ty2', VTrExpr env venv ps L2 ty ty2' /\
                                     VHasType venv (List.length ps) (vl_ctx L2) e2' ty2'.

Definition DefEqSound (env : environment) (venv : VEnv) (ps : list name)
    (g : context) (t s : expr) : Prop :=
  forall k g2 L2 t2' s2',
    ctx_top_closed k g ->
    expr_scoped k t ->
    expr_scoped k s ->
    VTrTopCtx env venv ps k g g2 L2 ->
    VTrExpr env venv ps L2 t t2' ->
    VTrExpr env venv ps L2 s s2' ->
    VIsDefEqU venv (List.length ps) (vl_ctx L2) t2' s2'.

Lemma WhnfSound_refl env venv ps g e : WhnfSound env venv ps g e e.
Proof. intros k g2 L2 e2' _ Hsc _ He; split; assumption. Qed.

Lemma WhnfSound_trans env venv ps g e1 e2 e3 :
  WhnfSound env venv ps g e1 e2 ->
  WhnfSound env venv ps g e2 e3 ->
  WhnfSound env venv ps g e1 e3.
Proof.
  intros H1 H2 k g2 L2 e' Htc Hsc Htop He1.
  destruct (H1 k g2 L2 e' Htc Hsc Htop He1) as [Hsc2 He2].
  exact (H2 k g2 L2 e' Htc Hsc2 Htop He2).
Qed.

Lemma WhnfSound_alpha env venv ps g1 g2 e1 e2 r1 r2 :
  ctx_alpha_eq g1 g2 ->
  expr_eqb e1 e2 = true ->
  expr_eqb r1 r2 = true ->
  WhnfSound env venv ps g1 e1 r1 ->
  WhnfSound env venv ps g2 e2 r2.
Proof.
  intros Hga Heq Hrq Hw k ga L2 e' Htc Hsc Htop He2.
  destruct (VTrTopCtx_alpha Hga Htop) as [ga' [_ Htop']].
  pose proof (ctx_top_closed_alpha (ctx_alpha_eq_sym Hga) Htc) as Htc1.
  pose proof (expr_scoped_expr_eqb (expr_eqb_sym Heq) Hsc) as Hsc1.
  pose proof (VTrExpr_expr_eqb_transfer (expr_eqb_sym Heq) He2) as He1.
  destruct (Hw k ga' L2 e' Htc1 Hsc1 Htop' He1) as [Hsr1 Hr1].
  split; [eapply expr_scoped_expr_eqb; eassumption | eapply VTrExpr_expr_eqb_transfer; eassumption].
Qed.

Lemma InferChkSound_alpha env venv ps g1 g2 e1 e2 ty1 ty2 :
  ctx_alpha_eq g1 g2 ->
  expr_eqb e1 e2 = true ->
  expr_eqb ty1 ty2 = true ->
  InferChkSound env venv ps g1 e1 ty1 ->
  InferChkSound env venv ps g2 e2 ty2.
Proof.
  intros Hga Heq Htq [Hsc0 Hi].
  split.
  - destruct Hga as [Hfa _]. rewrite <- (Forall2_length Hfa).
    eapply expr_scoped_expr_eqb; [exact Heq | exact Hsc0].
  - intros k ga L2 Htc Hsc Htop.
    destruct (VTrTopCtx_alpha Hga Htop) as [ga' [_ Htop']].
    pose proof (ctx_top_closed_alpha (ctx_alpha_eq_sym Hga) Htc) as Htc1.
    pose proof (expr_scoped_expr_eqb (expr_eqb_sym Heq) Hsc) as Hsc1.
    destruct (Hi k ga' L2 Htc1 Hsc1 Htop') as [Hst1 [e' [ty' [He1 [Ht1 Hhas]]]]].
    split; [eapply expr_scoped_expr_eqb; eassumption |].
    exists e', ty'. unfold VTrTyping; split_conj;
      [ eapply VTrExpr_expr_eqb_transfer; eassumption
      | eapply VTrExpr_expr_eqb_transfer; eassumption
      | exact Hhas ].
Qed.

Lemma InferNoChkSound_alpha env venv ps g1 g2 e1 e2 ty1 ty2 :
  ctx_alpha_eq g1 g2 ->
  expr_eqb e1 e2 = true ->
  expr_eqb ty1 ty2 = true ->
  InferNoChkSound env venv ps g1 e1 ty1 ->
  InferNoChkSound env venv ps g2 e2 ty2.
Proof.
  intros Hga Heq Htq Hi k ga L2 e' Htc Hsc Htop He2.
  destruct (VTrTopCtx_alpha Hga Htop) as [ga' [_ Htop']].
  pose proof (ctx_top_closed_alpha (ctx_alpha_eq_sym Hga) Htc) as Htc1.
  pose proof (expr_scoped_expr_eqb (expr_eqb_sym Heq) Hsc) as Hsc1.
  pose proof (VTrExpr_expr_eqb_transfer (expr_eqb_sym Heq) He2) as He1.
  destruct (Hi k ga' L2 e' Htc1 Hsc1 Htop' He1) as [Hst1 [ty' [Ht1 Hhas]]].
  split; [eapply expr_scoped_expr_eqb; eassumption |].
  exists ty'. split; [eapply VTrExpr_expr_eqb_transfer; eassumption | exact Hhas].
Qed.

Lemma DefEqSound_alpha env venv ps g1 g2 t1 t2 s1 s2 :
  ctx_alpha_eq g1 g2 ->
  expr_eqb t1 t2 = true ->
  expr_eqb s1 s2 = true ->
  DefEqSound env venv ps g1 t1 s1 ->
  DefEqSound env venv ps g2 t2 s2.
Proof.
  intros Hga Htq Hsq Hd k ga L2 t' s' Htc Hst Hss Htop Ht2 Hs2.
  destruct (VTrTopCtx_alpha Hga Htop) as [ga' [_ Htop']].
  eapply Hd;
    [ eapply ctx_top_closed_alpha; [apply ctx_alpha_eq_sym; exact Hga | exact Htc]
    | eapply expr_scoped_expr_eqb; [apply expr_eqb_sym; exact Htq | exact Hst]
    | eapply expr_scoped_expr_eqb; [apply expr_eqb_sym; exact Hsq | exact Hss]
    | exact Htop'
    | eapply VTrExpr_expr_eqb_transfer; [apply expr_eqb_sym; exact Htq | exact Ht2]
    | eapply VTrExpr_expr_eqb_transfer; [apply expr_eqb_sym; exact Hsq | exact Hs2] ].
Qed.

Lemma DefEqSound_sym env venv ps g t s :
  DefEqSound env venv ps g t s -> DefEqSound env venv ps g s t.
Proof.
  intros Hd k g2 L2 s' t' Htc Hss Hst Htop Hs' Ht'.
  apply VIsDefEqU_symm. exact (Hd k g2 L2 t' s' Htc Hst Hss Htop Ht' Hs').
Qed.

Lemma DefEqSound_refl_eqb env venv ps g t s :
  VEnvSound env venv ->
  expr_eqb t s = true ->
  DefEqSound env venv ps g t s.
Proof.
  intros Hves Heq k g2 L2 t' s' _ _ _ [_ [_ [_ [_ Hctx2]]]] Ht' Hs'.
  eapply VTrExpr_expr_eqb; [exact Hves | eapply VTrCtx_to_VLCtxWF; exact Hctx2 | exact Heq | exact Ht' | exact Hs'].
Qed.

Lemma DefEqSound_of_full env venv ps g L1 t s t1' s1' :
  VEnvSound env venv ->
  free_context g = [] ->
  VTrCtx env venv ps g L1 ->
  VTrExpr env venv ps L1 t t1' ->
  VTrExpr env venv ps L1 s s1' ->
  VIsDefEqU venv (List.length ps) (vl_ctx L1) t1' s1' ->
  DefEqSound env venv ps g t s.
Proof.
  intros Hves Hfg Hctx1 Ht1 Hs1 Hd1 k g2 L2 t2' s2' Htc Hst Hss Htop Ht2 Hs2.
  exact (scoped_defeq_transfer Hves Htc Hst Hss Hctx1 Ht1 Hs1 Hd1 Htop Ht2 Hs2).
Qed.

Lemma WhnfSound_to_closed env venv ps g e r :
  free_context g = [] ->
  expr_scoped 0 e ->
  WhnfSound env venv ps g e r ->
  WhnfSound env venv ps empty_context e r.
Proof.
  intros Hfg Hcl Hw k g2 L2 e2' _ _ [_ [_ [Hfg2 [_ Hctx2]]]] He2.
  destruct (Hw 0 g2 L2 e2' (ctx_top_closed_0 Hfg) Hcl (VTrTopCtx_0 Hfg Hfg2 Hctx2) He2) as [Hsr Hr].
  split; [exact (expr_scoped_mono (Nat.le_0_l k) Hsr) | exact Hr].
Qed.

Lemma WhnfSound_from_closed env venv ps g e r :
  expr_scoped 0 e ->
  WhnfSound env venv ps empty_context e r ->
  WhnfSound env venv ps g e r.
Proof.
  intros Hcl Hw k g2 L2 e2' _ _ [_ [_ [Hfg2 [_ Hctx2]]]] He2.
  destruct (Hw 0 g2 L2 e2' (ctx_top_closed_0 (g := empty_context) eq_refl) Hcl (VTrTopCtx_0 (g := empty_context) eq_refl Hfg2 Hctx2) He2) as [Hsr Hr].
  split; [exact (expr_scoped_mono (Nat.le_0_l k) Hsr) | exact Hr].
Qed.

Lemma InferChkSound_to_closed env venv ps g e ty :
  free_context g = [] ->
  expr_scoped 0 e ->
  InferChkSound env venv ps g e ty ->
  InferChkSound env venv ps empty_context e ty.
Proof.
  intros Hfg Hcl [_ Hi].
  split; [exact Hcl |].
  intros k g2 L2 _ _ [_ [_ [Hfg2 [_ Hctx2]]]].
  destruct (Hi 0 g2 L2 (ctx_top_closed_0 Hfg) Hcl (VTrTopCtx_0 Hfg Hfg2 Hctx2)) as [Hst Hty].
  split; [exact (expr_scoped_mono (Nat.le_0_l k) Hst) | exact Hty].
Qed.

Lemma InferChkSound_from_closed env venv ps g e ty :
  expr_scoped 0 e ->
  InferChkSound env venv ps empty_context e ty ->
  InferChkSound env venv ps g e ty.
Proof.
  intros Hcl [_ Hi].
  split; [exact (expr_scoped_mono (Nat.le_0_l _) Hcl) |].
  intros k g2 L2 _ _ [_ [_ [Hfg2 [_ Hctx2]]]].
  destruct (Hi 0 g2 L2 (ctx_top_closed_0 (g := empty_context) eq_refl) Hcl (VTrTopCtx_0 (g := empty_context) eq_refl Hfg2 Hctx2)) as [Hst Hty].
  split; [exact (expr_scoped_mono (Nat.le_0_l k) Hst) | exact Hty].
Qed.

Lemma InferNoChkSound_to_closed env venv ps g e ty :
  free_context g = [] ->
  expr_scoped 0 e ->
  InferNoChkSound env venv ps g e ty ->
  InferNoChkSound env venv ps empty_context e ty.
Proof.
  intros Hfg Hcl Hi k g2 L2 e2' _ _ [_ [_ [Hfg2 [_ Hctx2]]]] He2.
  destruct (Hi 0 g2 L2 e2' (ctx_top_closed_0 Hfg) Hcl (VTrTopCtx_0 Hfg Hfg2 Hctx2) He2) as [Hst Hty].
  split; [exact (expr_scoped_mono (Nat.le_0_l k) Hst) | exact Hty].
Qed.

Lemma InferNoChkSound_from_closed env venv ps g e ty :
  expr_scoped 0 e ->
  InferNoChkSound env venv ps empty_context e ty ->
  InferNoChkSound env venv ps g e ty.
Proof.
  intros Hcl Hi k g2 L2 e2' _ _ [_ [_ [Hfg2 [_ Hctx2]]]] He2.
  destruct (Hi 0 g2 L2 e2' (ctx_top_closed_0 (g := empty_context) eq_refl) Hcl (VTrTopCtx_0 (g := empty_context) eq_refl Hfg2 Hctx2) He2) as [Hst Hty].
  split; [exact (expr_scoped_mono (Nat.le_0_l k) Hst) | exact Hty].
Qed.

Lemma DefEqSound_to_closed env venv ps g t s :
  free_context g = [] ->
  expr_scoped 0 t ->
  expr_scoped 0 s ->
  DefEqSound env venv ps g t s ->
  DefEqSound env venv ps empty_context t s.
Proof.
  intros Hfg Hst Hss Hd k g2 L2 t2' s2' _ _ _ [_ [_ [Hfg2 [_ Hctx2]]]] Ht2 Hs2.
  exact (Hd 0 g2 L2 t2' s2' (ctx_top_closed_0 Hfg) Hst Hss (VTrTopCtx_0 Hfg Hfg2 Hctx2) Ht2 Hs2).
Qed.

Lemma DefEqSound_from_closed env venv ps g t s :
  expr_scoped 0 t ->
  expr_scoped 0 s ->
  DefEqSound env venv ps empty_context t s ->
  DefEqSound env venv ps g t s.
Proof.
  intros Hst Hss Hd k g2 L2 t2' s2' _ _ _ [_ [_ [Hfg2 [_ Hctx2]]]] Ht2 Hs2.
  exact (Hd 0 g2 L2 t2' s2' (ctx_top_closed_0 (g := empty_context) eq_refl) Hst Hss (VTrTopCtx_0 (g := empty_context) eq_refl Hfg2 Hctx2) Ht2 Hs2).
Qed.

Lemma InferChkSound_to_NoChk env venv ps g e ty :
  VEnvSound env venv ->
  InferChkSound env venv ps g e ty ->
  InferNoChkSound env venv ps g e ty.
Proof.
  intros Hves [_ Hi] k g2 L2 e2' Htc Hsc Htop He2.
  destruct (Hi k g2 L2 Htc Hsc Htop) as [Hst [e0' [ty0' [He0 [Ht0 Hhas]]]]].
  split; [exact Hst |].
  destruct Htop as [_ [_ [_ [_ Hctx2]]]].
  pose proof (VTrCtx_to_VLCtxWF Hctx2) as HwfL2.
  pose proof (VTrExpr_uniq Hves HwfL2 He0 He2) as Heq.
  exists ty0'. split; [exact Ht0 |].
  eapply VHasType_defeqU_l;
    [exact (ves_wf Hves) | exact (ves_inj Hves) | exact (VLCtxWF_to_VCtxWF HwfL2) | exact Heq | exact Hhas].
Qed.

(* Transitivity of DefEqSound when endpoints have witnesses (holds for all nodes in cem_nodes) *)
Lemma DefEqSound_trans_nodes env venv ps g e1 e2 e3 :
  VEnvSound env venv ->
  free_context g = [] ->
  DefEqSound env venv ps g e1 e2 ->
  DefEqSound env venv ps g e2 e3 ->
  ((g = empty_context /\ expr_scoped 0 e2 /\
    exists gw Lw e2w', free_context gw = [] /\ VTrCtx env venv ps gw Lw /\ VTrExpr env venv ps Lw e2 e2w') \/
   (exists L1 e1' e2' e3',
      VTrCtx env venv ps g L1 /\
      VTrExpr env venv ps L1 e1 e1' /\
      VTrExpr env venv ps L1 e2 e2' /\
      VTrExpr env venv ps L1 e3 e3')) ->
  DefEqSound env venv ps g e1 e3.
Proof.
  intros Hves Hfg H12 H23 [Hcl | Hfull].
  - intros k g2 L2 t2' s2' Htc Hst Hss Htop Ht2 Hs2.
    destruct Hcl as [Hge [Hse2 [gw [Lw [e2w' [Hfgw [Hctxw He2w]]]]]]].
    subst g.
    destruct Htc as [_ [Hk0 _]]. simpl in Hk0.
    assert (Hk : k = 0) by lia. subst k.
    destruct Htop as [_ [_ [Hfg2 [_ Hctx2]]]].
    pose proof (ves_wf Hves) as Hwf.
    pose proof (VEnvWF_closed Hwf) as Hclv.
    pose proof (ves_inj Hves) as Hinj.
    destruct L2 as [lf2 lb2]; destruct Hctx2 as [Htf2 Htb2]; simpl in *; rewrite Hfg2 in Htf2; inversion Htf2; subst lf2.
    destruct Lw as [lfw lbw]; destruct Hctxw as [Htfw Htbw]; simpl in *; rewrite Hfgw in Htfw; inversion Htfw; subst lfw.
    set (g_join := {| bound_context := bound_context g2 ++ bound_context gw; free_context := [] |}).
    set (L_join := {| vl_free := []; vl_bound := lb2 ++ lbw |}).
    assert (Htbj : VTrBoundCtx env venv ps [] (bound_context g2 ++ bound_context gw) (lb2 ++ lbw))
      by (eapply VTrBoundCtx_append_closed; [exact Hwf | exact Htb2 | exact Htbw]).
    assert (Hctxj : VTrCtx env venv ps g_join L_join) by (split; [constructor | exact Htbj]).
    assert (Hwfj : VLCtxWF venv (List.length ps) L_join) by (eapply VTrCtx_to_VLCtxWF; exact Hctxj).
    assert (HGj : VCtxWF venv (List.length ps) (vl_ctx L_join)) by (apply VLCtxWF_to_VCtxWF; exact Hwfj).
    assert (Hbs2_wf : VLCtxEntriesWF venv (List.length ps) [] lb2)
      by exact (VTrBoundCtx_to_VLCtxEntriesWF Htb2).
    pose proof (VTrExpr_closed_append_suffix lbw Hwf Hbs2_wf Ht2) as Ht2_j.
    pose proof (VTrExpr_closed_append_suffix lbw Hwf Hbs2_wf Hs2) as Hs2_j.
    pose proof (@VTrExpr_lift env venv ps [] lb2 0 0 lbw (lb2 ++ lbw) e2 e2w'
                  Hclv (VLBoundLift_base lb2 lbw) He2w) as He2_j.
    destruct Hse2 as [Hr2 Hf2].
    rewrite lift_noop_when_scoped in He2_j by lia.
    assert (Htop_j : VTrTopCtx env venv ps 0 empty_context g_join L_join)
      by (apply VTrTopCtx_0; [reflexivity | reflexivity | exact Hctxj]).
    pose proof (H12 0 g_join L_join t2' _ (ctx_top_closed_0 (g := empty_context) eq_refl) Hst (conj Hr2 Hf2) Htop_j Ht2_j He2_j) as Hd12.
    pose proof (H23 0 g_join L_join _ s2' (ctx_top_closed_0 (g := empty_context) eq_refl) (conj Hr2 Hf2) Hss Htop_j He2_j Hs2_j) as Hd23.
    pose proof (VIsDefEqU_trans Hwf Hinj HGj Hd12 Hd23) as Hd13.
    pose proof (VCtxLiftN_closed_suffix (vlentries_to_ctx lbw) Hwf Hbs2_wf) as W_B.
    assert (Hcw2 : VCtxClosed (vlentries_to_ctx lb2)).
    { apply VCtxWF_closed with (env := venv) (U := List.length ps); [exact Hclv |].
      rewrite <- (app_nil_r (vlentries_to_ctx lb2)).
      apply VLCtxEntriesWF_to_VCtxWF; [exact I | exact Hbs2_wf]. }
    destruct (VTrExpr_has_type Ht2) as [At2 Hht2].
    destruct (VTrExpr_has_type Hs2) as [As2 Hhs2].
    unfold vl_ctx, vl_free_ctx in Hht2, Hhs2, Hd13, HGj |- *; simpl in Hht2, Hhs2, Hd13, HGj |- *.
    rewrite app_nil_r in Hht2, Hhs2, Hd13, HGj |- *.
    rewrite vlentries_to_ctx_app in Hd13, HGj.
    destruct (VIsDefEq_closedN Hclv Hht2 Hcw2) as [Hct2 _].
    destruct (VIsDefEq_closedN Hclv Hhs2 Hcw2) as [Hcs2 _].
    rewrite <- (vliftN_closed_eq (List.length (vlentries_to_ctx lbw)) Hct2 (Nat.le_refl _)) in Hd13.
    rewrite <- (vliftN_closed_eq (List.length (vlentries_to_ctx lbw)) Hcs2 (Nat.le_refl _)) in Hd13.
    exact (proj1 (defeq_weakN_iff Hinj HGj W_B) Hd13).
  - destruct Hfull as [L1 [e1' [e2' [e3' [Hctx1 [He1' [He2' He3']]]]]]].
    pose proof (ctx_top_closed_full Hfg Hctx1) as Htc1.
    pose proof (VTrTopCtx_full Hfg Hctx1) as Htop1.
    destruct Hctx1 as [Htf1 Htb1].
    assert (Hfr1 : vl_free L1 = []) by (rewrite Hfg in Htf1; inversion Htf1; reflexivity).
    assert (Hlen1 : List.length (vl_bound L1) = List.length (bound_context g))
      by (symmetry; eapply VTrBoundCtx_length; exact Htb1).
    pose proof (expr_scoped_VTrExpr He1' Hfr1) as Hs1; rewrite Hlen1 in Hs1.
    pose proof (expr_scoped_VTrExpr He2' Hfr1) as Hs2; rewrite Hlen1 in Hs2.
    pose proof (expr_scoped_VTrExpr He3' Hfr1) as Hs3; rewrite Hlen1 in Hs3.
    assert (Hctx1' : VTrCtx env venv ps g L1) by (split; assumption).
    pose proof (H12 _ g L1 e1' e2' Htc1 Hs1 Hs2 Htop1 He1' He2') as Hd12.
    pose proof (H23 _ g L1 e2' e3' Htc1 Hs2 Hs3 Htop1 He2' He3') as Hd23.
    pose proof (VIsDefEqU_trans (ves_wf Hves) (ves_inj Hves) (VTrCtx_to_VCtxWF Hctx1') Hd12 Hd23) as Hd13.
    eapply DefEqSound_of_full; eassumption.
Qed.

(* --- Finite-Table `methods` Bridge to `VerifyTypeChecker.v` --- *)

Fixpoint tbl_find1 (g : context) (e : expr) (xs : list (context * expr * expr)) : result expr :=
  match xs with
  | [] => Decline OutOfFuel
  | (g0, e0, r) :: rest =>
      if ctx_alpha_eqb g g0 && expr_eqb e e0 then Accept r else tbl_find1 g e rest
  end.

Fixpoint tbl_find1_cheap (cheap : bool) (g : context) (e : expr)
    (xs : list (bool * context * expr * expr)) : result expr :=
  match xs with
  | [] => Decline OutOfFuel
  | (c0, g0, e0, r) :: rest =>
      if Bool.eqb cheap c0 && ctx_alpha_eqb g g0 && expr_eqb e e0 then Accept r
      else tbl_find1_cheap cheap g e rest
  end.

Fixpoint tbl_find2 (g : context) (t s : expr) (xs : list (context * expr * expr * bool)) : result bool :=
  match xs with
  | [] => Decline OutOfFuel
  | (g0, t0, s0, b) :: rest =>
      if ctx_alpha_eqb g g0 && expr_eqb t t0 && expr_eqb s s0 then Accept b
      else tbl_find2 g t s rest
  end.

Definition table_methods (mode : reduction_mode)
    (t_inf t_inft t_whnf : list (context * expr * expr))
    (t_whnfc : list (bool * context * expr * expr))
    (t_deq t_edeq : list (context * expr * expr * bool)) : methods :=
  {| infer_method       := fun g e => tbl_find1 g e t_inf;
     infer_type_method  := fun g e => tbl_find1 g e t_inft;
     whnf_method        := fun g e => tbl_find1 g e t_whnf;
     whnf_core_method   := fun c g e => tbl_find1_cheap c g e t_whnfc;
     defeq_method       := fun g t s => tbl_find2 g t s t_deq;
     method_mode        := mode;
     eager_defeq_method := fun g t s => tbl_find2 g t s t_edeq |}.

Lemma tbl_find1_in g e xs r :
  tbl_find1 g e xs = Accept r ->
  exists g0 e0, In (g0, e0, r) xs /\ ctx_alpha_eq g g0 /\ expr_eqb e e0 = true.
Proof.
  induction xs as [|[[g0 e0] r0] rest IH]; simpl; intro H; [discriminate |].
  destruct (ctx_alpha_eqb g g0 && expr_eqb e e0) eqn:Hm.
  - inversion H; subst r0. apply andb_true_iff in Hm as [Hg He].
    exists g0, e0; split_conj; [left; reflexivity | apply ctx_alpha_eqb_iff; exact Hg | exact He].
  - destruct (IH H) as [g1 [e1 [Hin [Hg He]]]].
    exists g1, e1; split_conj; [right; exact Hin | exact Hg | exact He].
Qed.

Lemma tbl_find1_cheap_in cheap g e xs r :
  tbl_find1_cheap cheap g e xs = Accept r ->
  exists g0 e0, In (cheap, g0, e0, r) xs /\ ctx_alpha_eq g g0 /\ expr_eqb e e0 = true.
Proof.
  induction xs as [|[[[c0 g0] e0] r0] rest IH]; simpl; intro H; [discriminate |].
  destruct (Bool.eqb cheap c0 && ctx_alpha_eqb g g0 && expr_eqb e e0) eqn:Hm.
  - inversion H; subst r0. apply andb_true_iff in Hm as [H1 He].
    apply andb_true_iff in H1 as [Hc Hg]. apply Bool.eqb_prop in Hc; subst c0.
    exists g0, e0; split_conj; [left; reflexivity | apply ctx_alpha_eqb_iff; exact Hg | exact He].
  - destruct (IH H) as [g1 [e1 [Hin [Hg He]]]].
    exists g1, e1; split_conj; [right; exact Hin | exact Hg | exact He].
Qed.

Lemma tbl_find2_in g t s xs b :
  tbl_find2 g t s xs = Accept b ->
  exists g0 t0 s0, In (g0, t0, s0, b) xs /\ ctx_alpha_eq g g0 /\ expr_eqb t t0 = true /\ expr_eqb s s0 = true.
Proof.
  induction xs as [|[[[g0 t0] s0] b0] rest IH]; simpl; intro H; [discriminate |].
  destruct (ctx_alpha_eqb g g0 && expr_eqb t t0 && expr_eqb s s0) eqn:Hm.
  - inversion H; subst b0. apply andb_true_iff in Hm as [H1 Hs].
    apply andb_true_iff in H1 as [Hg Ht].
    exists g0, t0, s0; split_conj; [left; reflexivity | apply ctx_alpha_eqb_iff; exact Hg | exact Ht | exact Hs].
  - destruct (IH H) as [g1 [t1 [s1 [Hin [Hg [Ht Hs]]]]]].
    exists g1, t1, s1; split_conj; [right; exact Hin | exact Hg | exact Ht | exact Hs].
Qed.

Lemma table_methods_sound env venv ps chk mode t_inf t_inft t_whnf t_whnfc t_deq t_edeq :
  VEnvSound env venv ->
  (chk = true -> Forall (fun '(g, e, ty) =>
     forall L, VTrCtx env venv ps g L -> exists e' ty', VTrTyping env venv ps L e ty e' ty') t_inf) ->
  Forall (fun '(g, e, ty) =>
    forall L e', VTrCtx env venv ps g L -> VTrExpr env venv ps L e e' ->
      exists ty', VTrExpr env venv ps L ty ty' /\ VHasType venv (List.length ps) (vl_ctx L) e' ty') t_inf ->
  Forall (fun '(g, e, ty) =>
    forall L e', VTrCtx env venv ps g L -> VTrExpr env venv ps L e e' ->
      exists ty', VTrExpr env venv ps L ty ty' /\ VHasType venv (List.length ps) (vl_ctx L) e' ty') t_inft ->
  Forall (fun '(g, e, r) =>
    forall L e', VTrCtx env venv ps g L -> VTrExpr env venv ps L e e' ->
      VTrExpr env venv ps L r e') t_whnf ->
  Forall (fun '(_, g, e, r) =>
    forall L e', VTrCtx env venv ps g L -> VTrExpr env venv ps L e e' ->
      VTrExpr env venv ps L r e') t_whnfc ->
  Forall (fun '(g, t, s, b) =>
    b = true ->
    forall L t' s', VTrCtx env venv ps g L -> VTrExpr env venv ps L t t' -> VTrExpr env venv ps L s s' ->
      VIsDefEqU venv (List.length ps) (vl_ctx L) t' s') t_deq ->
  Forall (fun '(g, t, s, b) =>
    b = true ->
    forall L t' s', VTrCtx env venv ps g L -> VTrExpr env venv ps L t t' -> VTrExpr env venv ps L s s' ->
      VIsDefEqU venv (List.length ps) (vl_ctx L) t' s') t_edeq ->
  FullMethodsSound env venv ps chk (table_methods mode t_inf t_inft t_whnf t_whnfc t_deq t_edeq).
Proof.
  intros Hves Hic Hit Hift Hw Hwc Hd Hed.
  constructor; simpl.
  - intros g L e ty Hctx Hchk Hf.
    destruct (tbl_find1_in Hf) as [g0 [e0 [Hin [Hga Heq]]]].
    destruct (proj1 (Forall_forall _ _) (Hic Hchk) (g0, e0, ty) Hin L (VTrCtx_alpha_eq Hga Hctx))
      as [e' [ty' [He0 [Hty0 Hhas]]]].
    exists e', ty'. unfold VTrTyping; split_conj; [eapply VTrExpr_expr_eqb_transfer; [apply expr_eqb_sym; exact Heq | exact He0] | exact Hty0 | exact Hhas].
  - intros g L e e' ty Hctx He Hf.
    destruct (tbl_find1_in Hf) as [g0 [e0 [Hin [Hga Heq]]]].
    eapply (proj1 (Forall_forall _ _) Hit (g0, e0, ty) Hin L e');
      [eapply VTrCtx_alpha_eq; eassumption | eapply VTrExpr_expr_eqb_transfer; eassumption].
  - intros g L e e' ty Hctx He Hf.
    destruct (tbl_find1_in Hf) as [g0 [e0 [Hin [Hga Heq]]]].
    eapply (proj1 (Forall_forall _ _) Hift (g0, e0, ty) Hin L e');
      [eapply VTrCtx_alpha_eq; eassumption | eapply VTrExpr_expr_eqb_transfer; eassumption].
  - intros cheap g L e e' e1 Hctx He Hf.
    destruct (tbl_find1_cheap_in Hf) as [g0 [e0 [Hin [Hga Heq]]]].
    eapply (proj1 (Forall_forall _ _) Hwc (cheap, g0, e0, e1) Hin L e');
      [eapply VTrCtx_alpha_eq; eassumption | eapply VTrExpr_expr_eqb_transfer; eassumption].
  - intros g L e e' e1 Hctx He Hf.
    destruct (tbl_find1_in Hf) as [g0 [e0 [Hin [Hga Heq]]]].
    eapply (proj1 (Forall_forall _ _) Hw (g0, e0, e1) Hin L e');
      [eapply VTrCtx_alpha_eq; eassumption | eapply VTrExpr_expr_eqb_transfer; eassumption].
  - intros g L t t' s s' Hctx Ht Hs Hf.
    destruct (tbl_find2_in Hf) as [g0 [t0 [s0 [Hin [Hga [Htq Hsq]]]]]].
    eapply (proj1 (Forall_forall _ _) Hd (g0, t0, s0, true) Hin eq_refl L t' s');
      [ eapply VTrCtx_alpha_eq; eassumption
      | eapply VTrExpr_expr_eqb_transfer; eassumption
      | eapply VTrExpr_expr_eqb_transfer; eassumption ].
  - intros g L t t' s s' Hctx Ht Hs Hf.
    destruct (tbl_find2_in Hf) as [g0 [t0 [s0 [Hin [Hga [Htq Hsq]]]]]].
    eapply (proj1 (Forall_forall _ _) Hed (g0, t0, s0, true) Hin eq_refl L t' s');
      [ eapply VTrCtx_alpha_eq; eassumption
      | eapply VTrExpr_expr_eqb_transfer; eassumption
      | eapply VTrExpr_expr_eqb_transfer; eassumption ].
Qed.

(* ========================================================================= *)
(* 5. `CStateSound` Invariant (All 12 Fields of `checker_state`) & Ops       *)
(* ========================================================================= *)

Definition cmap_t := positive -> option context.

Definition cmap_extends (c1 c2 : cmap_t) : Prop :=
  forall cid g, c1 cid = Some g -> c2 cid = Some g.

Lemma cmap_extends_refl c : cmap_extends c c.
Proof. intros cid g H; exact H. Qed.

Lemma cmap_extends_trans c1 c2 c3 :
  cmap_extends c1 c2 -> cmap_extends c2 c3 -> cmap_extends c1 c3.
Proof. intros H1 H2 cid g H; apply H2, H1, H. Qed.

Definition cmap_fresh_bound (cm : cmap_t) (nxt : positive) : Prop :=
  forall cid g, cm cid = Some g -> Pos.lt cid nxt.

Definition cmap_set (cm : cmap_t) (cid : positive) (g : context) : cmap_t :=
  fun k => if Pos.eqb k cid then Some g else cm k.

Lemma cmap_set_eq cm cid g : cmap_set cm cid g cid = Some g.
Proof. unfold cmap_set. rewrite Pos.eqb_refl. reflexivity. Qed.

Lemma cmap_set_extends cm cid g :
  cm cid = None -> cmap_extends cm (cmap_set cm cid g).
Proof.
  intros Hn k g0 Hk. unfold cmap_set.
  destruct (Pos.eqb k cid) eqn:E; [apply Pos.eqb_eq in E; subst; congruence | exact Hk].
Qed.

Lemma cmap_fresh_none cm nxt : cmap_fresh_bound cm nxt -> cm nxt = None.
Proof.
  intros Hfr. destruct (cm nxt) as [g|] eqn:E; [|reflexivity].
  specialize (Hfr nxt g E). lia.
Qed.

Lemma cmap_fresh_set cm nxt g :
  cmap_fresh_bound cm nxt -> cmap_fresh_bound (cmap_set cm nxt g) (Pos.succ nxt).
Proof.
  intros Hfr k g0 Hk. unfold cmap_set in Hk.
  destruct (Pos.eqb k nxt) eqn:E.
  - apply Pos.eqb_eq in E; subst; lia.
  - specialize (Hfr k g0 Hk); lia.
Qed.

Definition cmap_init : cmap_t :=
  fun k => if Pos.eqb k 1%positive then Some empty_context else None.

Definition opt_c_wf (amap : positive -> option expr) (o : option cexpr) : Prop :=
  match o with Some e => c_wf amap e | None => True end.

Lemma opt_c_wf_mono a1 a2 o : amap_extends a1 a2 -> opt_c_wf a1 o -> opt_c_wf a2 o.
Proof. destruct o; simpl; [apply c_wf_mono | auto]. Qed.

Definition opt_amap (amap : positive -> option expr) (oid : option positive) (oe : option expr) : Prop :=
  match oid, oe with
  | None, None => True
  | Some id, Some e => amap id = Some e
  | _, _ => False
  end.

Lemma opt_amap_mono a1 a2 oid oe : amap_extends a1 a2 -> opt_amap a1 oid oe -> opt_amap a2 oid oe.
Proof. destruct oid, oe; simpl; auto. Qed.

Definition c_ctx_wf (env : environment) (venv : VEnv) (ps : list name)
    (amap : positive -> option expr) (cmap : cmap_t) (g : c_context) : Prop :=
  cc_free g = [] /\
  Forall (fun b => c_wf amap (cb_type b) /\ opt_c_wf amap (cb_value b)) (cc_bound g) /\
  (exists g0, cmap (cc_id g) = Some g0 /\ ctx_alpha_eq (c_ctx_erase g) g0) /\
  (exists L, VTrCtx env venv ps (c_ctx_erase g) L).

Lemma c_ctx_wf_mono env venv ps a1 a2 c1 c2 g :
  amap_extends a1 a2 ->
  cmap_extends c1 c2 ->
  c_ctx_wf env venv ps a1 c1 g ->
  c_ctx_wf env venv ps a2 c2 g.
Proof.
  intros Ha Hc [Hfr [Hbs [[g0 [Hcm Haeq]] Hlive]]].
  unfold c_ctx_wf; split_conj; [exact Hfr | | exists g0; split; [apply Hc; exact Hcm | exact Haeq] | exact Hlive].
  eapply Forall_impl; [|exact Hbs].
  intros b [Ht Hv]; split; [eapply c_wf_mono | eapply opt_c_wf_mono]; eassumption.
Qed.

Lemma c_ctx_wf_empty env venv ps amap cmap :
  cmap 1%positive = Some empty_context ->
  c_ctx_wf env venv ps amap cmap empty_c_context.
Proof.
  intro H1. unfold c_ctx_wf; split_conj; [reflexivity | constructor | |].
  - exists empty_context. split; [exact H1 | apply ctx_alpha_eq_refl; reflexivity].
  - exists vl_empty. apply VTrCtx_empty.
Qed.

(* Union-Find (`c_equiv_manager`) Semantic Invariant *)
Definition cem_node_witness (env : environment) (venv : VEnv) (ps : list name)
    (cid : positive) (g0 : context) (e0 : expr) : Prop :=
  (cid = 1%positive /\ expr_scoped 0 e0 /\
   exists gw Lw ew', free_context gw = [] /\ VTrCtx env venv ps gw Lw /\ VTrExpr env venv ps Lw e0 ew') \/
  (exists L1 e1', VTrCtx env venv ps g0 L1 /\ VTrExpr env venv ps L1 e0 e1').

Definition cem_wf (env : environment) (venv : VEnv) (ps : list name)
    (amap : positive -> option expr) (cmap : cmap_t) (em : c_equiv_manager) : Prop :=
  exists nmap : positive -> option (positive * expr),
    (forall cid eid u,
       pmap2_find cid eid (cem_nodes em) = Some u ->
       exists e0, amap eid = Some e0 /\ nmap u = Some (cid, e0)) /\
    (forall u cid e0,
       nmap u = Some (cid, e0) ->
       Pos.lt u (cem_next em) /\
       exists g0, cmap cid = Some g0 /\ cem_node_witness env venv ps cid g0 e0) /\
    (forall u p,
       PositiveMap.find u (cem_parent em) = Some p ->
       exists cid e0 e1 g0,
         nmap u = Some (cid, e0) /\
         nmap p = Some (cid, e1) /\
         cmap cid = Some g0 /\
         DefEqSound env venv ps g0 e0 e1).

Lemma cem_wf_mono env venv ps a1 a2 c1 c2 em :
  amap_extends a1 a2 ->
  cmap_extends c1 c2 ->
  cem_wf env venv ps a1 c1 em ->
  cem_wf env venv ps a2 c2 em.
Proof.
  intros Ha Hc [nmap [Hnd [Hwt Hpr]]].
  exists nmap; split_conj.
  - intros cid eid u Hf. destruct (Hnd cid eid u Hf) as [e0 [Ham Hnm]].
    exists e0; split; [apply Ha; exact Ham | exact Hnm].
  - intros u cid e0 Hnm. destruct (Hwt u cid e0 Hnm) as [Hlt [g0 [Hcm Hw]]].
    split; [exact Hlt | exists g0; split; [apply Hc; exact Hcm | exact Hw]].
  - intros u p Hp. destruct (Hpr u p Hp) as [cid [e0 [e1 [g0 [Hnu [Hnp [Hcm Hd]]]]]]].
    exists cid, e0, e1, g0; split_conj; [exact Hnu | exact Hnp | apply Hc; exact Hcm | exact Hd].
Qed.

Lemma cem_wf_empty env venv ps amap cmap : cem_wf env venv ps amap cmap cem_empty.
Proof.
  exists (fun _ => None); split_conj.
  - intros cid eid u Hf. unfold pmap2_find in Hf; simpl in Hf.
    rewrite PositiveMap.gempty in Hf; discriminate.
  - intros u cid e0 H; discriminate.
  - intros u p Hp; simpl in Hp; rewrite PositiveMap.gempty in Hp; discriminate.
Qed.

(* Compiled declaration invariant *)
Definition compiled_decl_wf (amap : positive -> option expr) (cd : compiled_decl) : Prop :=
  c_wf amap (cd_type cd) /\
  c_erase (cd_type cd) = decl_type (cd_decl cd) /\
  match decl_kind_of (cd_decl cd) with
  | DRecursor info =>
      cd_major_induct cd =
        core_major_induct
          (rec_num_params info + rec_num_motives info + rec_num_minors info + rec_num_indices info)
          (decl_type (cd_decl cd)) /\
      Forall2 (fun '(cn, nf, rhs_c) r =>
        cn = rule_ctor r /\ nf = rule_nfields r /\
        c_wf amap rhs_c /\ expr_eqb (c_erase rhs_c) (rule_rhs r) = true)
        (cd_rules cd) (rec_rules info)
  | _ => True
  end.

Lemma compiled_decl_wf_mono a1 a2 cd :
  amap_extends a1 a2 -> compiled_decl_wf a1 cd -> compiled_decl_wf a2 cd.
Proof.
  intros Hext [Hwt [Het Hk]].
  unfold compiled_decl_wf; split_conj; [eapply c_wf_mono; eassumption | exact Het |].
  destruct (decl_kind_of (cd_decl cd)); try exact I.
  destruct Hk as [Hm Hfa]. split; [exact Hm |].
  induction Hfa as [|[[cn nf] rc] rr rest1 rest2 [H1 [H2 [H3 H4]]] Hrest IH];
    [constructor | constructor; [split_conj; try assumption; eapply c_wf_mono; eassumption | exact IH]].
Qed.

(* Complete 12-Field `checker_state` Soundness Invariant *)
Record CStateSound (env : environment) (venv : VEnv) (ps : list name)
    (lookup : declaration_lookup) (nat_r str_r bool_r : bool)
    (amap : positive -> option expr) (cmap : cmap_t) (st : checker_state) : Prop := {
  css_env_sound : VEnvSound env venv;
  css_lookup : forall n, lookup n = find_decl n env;
  css_nat_r : nat_r = Checker.core_nat_ready env;
  css_str_r : str_r = Checker.core_string_ready env;
  css_bool_r : bool_r = Checker.core_bool_ready env;
  css_hc : hc_wf amap (cs_hc st);
  css_cmap_empty : cmap 1%positive = Some empty_context;
  css_cmap_fresh : cmap_fresh_bound cmap (cs_next_ctx st);
  css_cmap_next_ge2 : Pos.le 2%positive (cs_next_ctx st);
  css_cmap_valid : forall cid g0,
    cmap cid = Some g0 ->
    free_context g0 = [] /\ exists L, VTrCtx env venv ps g0 L;
  css_ctx_trie : forall pid edges tid vid nid,
    PositiveMap.find pid (cs_ctx_trie st) = Some edges ->
    In (tid, vid, nid) edges ->
    exists gp ty0 v0,
      cmap pid = Some gp /\
      amap tid = Some ty0 /\
      opt_amap amap vid v0 /\
      cmap nid = Some (push_binding gp ty0 v0);
  css_whnf : forall cid eid r,
    pmap2_find cid eid (cs_whnf_cache st) = Some r ->
    exists g0 e0,
      cmap cid = Some g0 /\
      amap eid = Some e0 /\
      c_wf amap r /\
      WhnfSound env venv ps g0 e0 (c_erase r);
  css_infer_chk : forall cid eid ty,
    pmap2_find cid eid (cs_infer_chk_cache st) = Some ty ->
    exists g0 e0,
      cmap cid = Some g0 /\
      amap eid = Some e0 /\
      c_wf amap ty /\
      InferChkSound env venv ps g0 e0 (c_erase ty);
  css_infer_nochk : forall cid eid ty,
    pmap2_find cid eid (cs_infer_nochk_cache st) = Some ty ->
    exists g0 e0,
      cmap cid = Some g0 /\
      amap eid = Some e0 /\
      c_wf amap ty /\
      InferNoChkSound env venv ps g0 e0 (c_erase ty);
  css_defeq : forall cid lo hi,
    pmap3_find cid lo hi (cs_defeq_cache st) = Some true ->
    exists g0 t0 s0,
      cmap cid = Some g0 /\
      amap lo = Some t0 /\
      amap hi = Some s0 /\
      DefEqSound env venv ps g0 t0 s0;
  css_equiv : cem_wf env venv ps amap cmap (cs_equiv st);
  css_decl : forall h bucket n cd,
    PositiveMap.find h (cs_decl_cache st) = Some bucket ->
    In (n, cd) bucket ->
    find_decl n env = Some (cd_decl cd) /\ compiled_decl_wf amap cd;
  css_val : forall h bucket n vc,
    PositiveMap.find h (cs_val_cache st) = Some bucket ->
    In (n, vc) bucket ->
    exists d v,
      find_decl n env = Some d /\
      decl_value d = Some v /\
      c_wf amap vc /\
      expr_eqb (c_erase vc) v = true;
  css_lsubst : forall eid bucket ps' us' r,
    PositiveMap.find eid (cs_lsubst_cache st) = Some bucket ->
    In (ps', us', r) bucket ->
    exists e0,
      amap eid = Some e0 /\
      c_wf amap r /\
      expr_eqb (c_erase r) (subst_levels ps' us' e0) = true
}.

(* Helper: updating cs_hc preserves CStateSound when hc_wf holds on an extending amap' *)
Lemma CStateSound_set_hc env venv ps lookup nat_r str_r bool_r amap amap' cmap st hc' :
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  amap_extends amap amap' ->
  hc_wf amap' hc' ->
  CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap (st_set_hc hc' st).
Proof.
  intros Hst Hext Hhc'.
  constructor; simpl;
    try exact (css_env_sound Hst);
    try exact (css_lookup Hst);
    try exact (css_nat_r Hst);
    try exact (css_str_r Hst);
    try exact (css_bool_r Hst);
    try exact Hhc';
    try exact (css_cmap_empty Hst);
    try exact (css_cmap_fresh Hst);
    try exact (css_cmap_next_ge2 Hst);
    try exact (css_cmap_valid Hst).
  - intros pid edges tid vid nid Hf Hin.
    destruct (css_ctx_trie Hst Hf Hin) as [gp [ty0 [v0 [H1 [H2 [H3 H4]]]]]].
    exists gp, ty0, v0; split_conj;
      [exact H1 | apply Hext; exact H2 | eapply opt_amap_mono; eassumption | exact H4].
  - intros cid eid r Hf.
    destruct (css_whnf Hst Hf) as [g0 [e0 [H1 [H2 [H3 H4]]]]].
    exists g0, e0; split_conj; [exact H1 | apply Hext; exact H2 | eapply c_wf_mono; eassumption | exact H4].
  - intros cid eid ty Hf.
    destruct (css_infer_chk Hst Hf) as [g0 [e0 [H1 [H2 [H3 H4]]]]].
    exists g0, e0; split_conj; [exact H1 | apply Hext; exact H2 | eapply c_wf_mono; eassumption | exact H4].
  - intros cid eid ty Hf.
    destruct (css_infer_nochk Hst Hf) as [g0 [e0 [H1 [H2 [H3 H4]]]]].
    exists g0, e0; split_conj; [exact H1 | apply Hext; exact H2 | eapply c_wf_mono; eassumption | exact H4].
  - intros cid lo hi Hf.
    destruct (css_defeq Hst Hf) as [g0 [t0 [s0 [H1 [H2 [H3 H4]]]]]].
    exists g0, t0, s0; split_conj; [exact H1 | apply Hext; exact H2 | apply Hext; exact H3 | exact H4].
  - eapply cem_wf_mono; [exact Hext | apply cmap_extends_refl | exact (css_equiv Hst)].
  - intros h bucket n cd Hf Hin.
    destruct (css_decl Hst Hf Hin) as [Hd Hw].
    split; [exact Hd | eapply compiled_decl_wf_mono; eassumption].
  - intros h bucket n vc Hf Hin.
    destruct (css_val Hst Hf Hin) as [d [v [H1 [H2 [H3 H4]]]]].
    exists d, v; split_conj; [exact H1 | exact H2 | eapply c_wf_mono; eassumption | exact H4].
  - intros eid bucket ps' us' r Hf Hin.
    destruct (css_lsubst Hst Hf Hin) as [e0 [H1 [H2 H3]]].
    exists e0; split_conj; [apply Hext; exact H1 | eapply c_wf_mono; eassumption | exact H3].
Qed.

Lemma hc_wf_set_next_id amap amap' hc nid' :
  hc_wf amap hc ->
  amap_extends amap amap' ->
  amap_fresh_bound amap' nid' ->
  Pos.le (hc_next_id hc) nid' ->
  hc_wf amap' (hc_set_next_id nid' hc).
Proof.
  intros Hhc Hext Hfr' Hle.
  constructor; simpl; try exact Hfr'.
  - intros idf ida id e Hf. destruct (hcw_app Hhc Hf) as [ef [ea [H1 [H2 [H3 [H4 [H5 H6]]]]]]].
    exists ef, ea; split_conj; [apply Hext; exact H1 | apply Hext; exact H2 | apply Hext; exact H3 | exact H4 | exact H5 | eapply c_wf_mono; eassumption].
  - intros idd idb id Hf. destruct (hcw_lam Hhc Hf) as [ed [eb [H1 [H2 H3]]]].
    exists ed, eb; split_conj; apply Hext; assumption.
  - intros idd idb id Hf. destruct (hcw_pi Hhc Hf) as [ed [eb [H1 [H2 H3]]]].
    exists ed, eb; split_conj; apply Hext; assumption.
  - intros idt idv idb id Hf. destruct (hcw_let Hhc Hf) as [et [ev [eb [H1 [H2 [H3 H4]]]]]].
    exists et, ev, eb; split_conj; apply Hext; assumption.
  - intros k id e Hf. destruct (hcw_bvar Hhc Hf) as [i [H1 [H2 [H3 [H4 H5]]]]].
    exists i; split_conj; [exact H1 | apply Hext; exact H2 | exact H3 | exact H4 | eapply c_wf_mono; eassumption].
  - intros h b e id Hf Hin. destruct (hcw_other Hhc Hf Hin) as [e0 [H1 [H2 H3]]].
    exists e0; split_conj; [apply Hext; exact H1 | exact H2 | eapply c_wf_mono; eassumption].
Qed.

Lemma initial_checker_state_sound env venv ps lookup nat_r str_r bool_r amap hc :
  VEnvSound env venv ->
  (forall n, lookup n = find_decl n env) ->
  nat_r = Checker.core_nat_ready env ->
  str_r = Checker.core_string_ready env ->
  bool_r = Checker.core_bool_ready env ->
  hc_wf amap hc ->
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap_init (initial_checker_state hc).
Proof.
  intros Hves Hlk Hnr Hsr Hbr Hhc.
  constructor; simpl; try assumption; try reflexivity; try lia.
  - intros cid g0 H. unfold cmap_init in H.
    destruct (Pos.eqb cid 1%positive) eqn:E; [apply Pos.eqb_eq in E; subst; lia | discriminate].
  - intros cid g0 H. unfold cmap_init in H.
    destruct (Pos.eqb cid 1%positive) eqn:E; [inversion H; subst; split; [reflexivity | exists vl_empty; apply VTrCtx_empty] | discriminate].
  - intros pid edges tid vid nid Hf. rewrite PositiveMap.gempty in Hf; discriminate.
  - intros cid eid r Hf. unfold pmap2_find in Hf; rewrite PositiveMap.gempty in Hf; discriminate.
  - intros cid eid ty Hf. unfold pmap2_find in Hf; rewrite PositiveMap.gempty in Hf; discriminate.
  - intros cid eid ty Hf. unfold pmap2_find in Hf; rewrite PositiveMap.gempty in Hf; discriminate.
  - intros cid lo hi Hf. unfold pmap3_find, pmap2_find in Hf; rewrite PositiveMap.gempty in Hf; discriminate.
  - apply cem_wf_empty.
  - intros h b n cd Hf; rewrite PositiveMap.gempty in Hf; discriminate.
  - intros h b n vc Hf; rewrite PositiveMap.gempty in Hf; discriminate.
  - intros eid b ps' us' r Hf; rewrite PositiveMap.gempty in Hf; discriminate.
Qed.

(* --- Soundness of `c_push_binding` --- *)

Lemma c_ctx_trie_find_in ty_id val_id edges nid :
  c_ctx_trie_find ty_id val_id edges = Some nid ->
  In (ty_id, val_id, nid) edges.
Proof.
  induction edges as [|[[t' v'] n'] rest IH]; simpl; intro H; [discriminate |].
  destruct (Pos.eqb ty_id t' && c_opt_id_eqb val_id v') eqn:E.
  - inversion H; subst n'.
    apply andb_true_iff in E as [Ht Hv].
    apply Pos.eqb_eq in Ht; subst t'.
    assert (Hv' : val_id = v').
    { destruct val_id, v'; simpl in Hv; try discriminate; try reflexivity.
      apply Pos.eqb_eq in Hv; subst; reflexivity. }
    subst v'. left; reflexivity.
  - right; exact (IH H).
Qed.

Lemma In_firstn {A} (x : A) n xs : In x (firstn n xs) -> In x xs.
Proof.
  revert xs. induction n as [|n IH]; intros [|y xs] H; simpl in *; try contradiction.
  destruct H as [->|H]; [left; reflexivity | right; exact (IH xs H)].
Qed.

Lemma c_push_binding_sound env venv ps lookup nat_r str_r bool_r amap cmap st g ty val :
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_ctx_wf env venv ps amap cmap g ->
  c_wf amap ty ->
  opt_c_wf amap val ->
  (exists L', VTrCtx env venv ps (push_binding (c_ctx_erase g) (c_erase ty) (option_map c_erase val)) L') ->
  let '(res, st') := c_push_binding g ty val st in
  exists gb amap' cmap',
    res = Accept gb /\
    amap_extends amap amap' /\
    cmap_extends cmap cmap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
    c_ctx_wf env venv ps amap' cmap' gb /\
    ctx_alpha_eq (c_ctx_erase gb) (push_binding (c_ctx_erase g) (c_erase ty) (option_map c_erase val)).
Proof.
  intros Hst Hcg Hwty Hwval Hlive.
  unfold c_push_binding.
  pose proof (hc_intern_sound (css_hc Hst) Hwty) as Htyi.
  destruct (hc_intern ty (cs_hc st)) as [[ty' ty_id] hc1].
  destruct Htyi as [a1 [ty0 [Hext1 [Hhc1 [Haty0 [Hdagty' [Hty_eq [Hty_e0 Hwty']]]]]]]].
  assert (Hvi : exists a2 val' val_id hc2 v0,
    (match val with
     | None => (None, None, hc1)
     | Some v => let '(v', vid, hc') := hc_intern v hc1 in (Some v', Some vid, hc')
     end) = (val', val_id, hc2) /\
    amap_extends a1 a2 /\
    hc_wf a2 hc2 /\
    opt_c_wf a2 val' /\
    opt_amap a2 val_id v0 /\
    opt_expr_eqb (option_map c_erase val') v0 = true /\
    opt_expr_eqb (option_map c_erase val') (option_map c_erase val) = true).
  { destruct val as [v|]; simpl in Hwval.
    - pose proof (hc_intern_sound Hhc1 (c_wf_mono Hext1 Hwval)) as Hv.
      destruct (hc_intern v hc1) as [[v' vid] hc2].
      destruct Hv as [a2 [v0 [Hext2 [Hhc2 [Hav0 [Hdagv' [Hv_eq [Hv_e0 Hwv']]]]]]]].
      exists a2, (Some v'), (Some vid), hc2, (Some v0); split_conj; try reflexivity; assumption.
    - exists a1, None, None, hc1, None; split_conj; try reflexivity; try exact I; try apply amap_extends_refl; assumption. }
  destruct Hvi as [a2 [val' [val_id [hc2 [v0 [Heqv [Hext2 [Hhc2 [Hwval' [Hav0 [Hve0 Hveq]]]]]]]]]]].
  rewrite Heqv.
  assert (Hext12 : amap_extends amap a2) by (eapply amap_extends_trans; eassumption).
  pose proof (CStateSound_set_hc Hst Hext12 Hhc2) as Hst1.
  set (st1 := st_set_hc hc2 st).
  destruct Hcg as [Hgfr [Hgbs [[g0 [Hgcm Hgaeq]] _]]].
  assert (Hgbe : ctx_alpha_eq
    (c_ctx_erase {| cc_id := 1%positive; cc_bound := {| cb_type := ty'; cb_value := val' |} :: cc_bound g; cc_free := cc_free g |})
    (push_binding (c_ctx_erase g) (c_erase ty) (option_map c_erase val))).
  { unfold ctx_alpha_eq, c_ctx_erase, push_binding; simpl; rewrite Hgfr; simpl.
    split_conj; try reflexivity.
    constructor; [unfold binding_alpha_eqb; simpl; rewrite Hty_eq, Hveq; reflexivity | apply Forall2_binding_alpha_refl]. }
  assert (Hgbe0 : ctx_alpha_eq
    (c_ctx_erase {| cc_id := 1%positive; cc_bound := {| cb_type := ty'; cb_value := val' |} :: cc_bound g; cc_free := cc_free g |})
    (push_binding g0 ty0 v0)).
  { unfold ctx_alpha_eq, c_ctx_erase, push_binding in *; simpl in *.
    destruct Hgaeq as [Hfab [Hfb1 Hfb2]].
    rewrite Hgfr in *; simpl in *.
    split_conj; try reflexivity; try exact Hfb2.
    constructor; [|exact Hfab].
    unfold binding_alpha_eqb; simpl. rewrite Hty_e0, Hve0; reflexivity. }
  assert (Hlive_gb : exists L',
    VTrCtx env venv ps
      (c_ctx_erase {| cc_id := 1%positive; cc_bound := {| cb_type := ty'; cb_value := val' |} :: cc_bound g; cc_free := cc_free g |}) L').
  { destruct Hlive as [L' HL']. exists L'.
    eapply VTrCtx_alpha_eq; [apply ctx_alpha_eq_sym; exact Hgbe | exact HL']. }
  assert (Hlive_g0 : exists L', VTrCtx env venv ps (push_binding g0 ty0 v0) L').
  { destruct Hlive_gb as [L' HL']. exists L'.
    eapply VTrCtx_alpha_eq; [exact Hgbe0 | exact HL']. }
  rewrite cache_find_eq.
  set (edges := match PositiveMap.find (cc_id g) (cs_ctx_trie st1) with Some xs => xs | None => [] end).
  destruct (c_ctx_trie_find ty_id val_id edges) as [nid|] eqn:Htf.
  - (* Trie hit! *)
    pose proof (c_ctx_trie_find_in Htf) as Hin.
    assert (Hfind_e : PositiveMap.find (cc_id g) (cs_ctx_trie st1) = Some edges).
    { subst edges.
      destruct (PositiveMap.find (cc_id g) (cs_ctx_trie st1)) as [xs|] eqn:E; [reflexivity | simpl in Hin; contradiction]. }
    destruct (css_ctx_trie Hst1 Hfind_e Hin) as [gp [ty1 [v1 [Hgp [Hty1 [Hv1 Hnid]]]]]].
    rewrite Hgcm in Hgp; inversion Hgp; subst gp.
    assert (Hty_same : ty1 = ty0) by (pose proof (Hext2 _ _ Haty0); congruence). subst ty1.
    assert (Hv_same : v1 = v0).
    { destruct val_id, v1, v0; simpl in Hv1, Hav0; try contradiction; try reflexivity.
      congruence. }
    subst v1.
    set (gb := {| cc_id := nid; cc_bound := {| cb_type := ty'; cb_value := val' |} :: cc_bound g; cc_free := cc_free g |}).
    exists gb, a2, cmap; split_conj;
      try reflexivity; try assumption; try apply cmap_extends_refl.
    + unfold c_ctx_wf; split_conj; try exact Hgfr.
      * constructor; [split; [exact (c_wf_mono Hext2 Hwty') | exact Hwval'] |].
        eapply Forall_impl; [|exact Hgbs]; intros b [Ht Hv]; split; [exact (c_wf_mono Hext12 Ht) | exact (opt_c_wf_mono Hext12 Hv)].
      * exists (push_binding g0 ty0 v0). split; [exact Hnid | exact Hgbe0].
      * exact Hlive_gb.
  - (* Trie miss: allocate fresh nid = cs_next_ctx st1 *)
    set (nid := cs_next_ctx st1).
    set (cmap' := cmap_set cmap nid (push_binding g0 ty0 v0)).
    assert (Hcm_ext : cmap_extends cmap cmap')
      by (apply cmap_set_extends, cmap_fresh_none, (css_cmap_fresh Hst1)).
    set (gb := {| cc_id := nid; cc_bound := {| cb_type := ty'; cb_value := val' |} :: cc_bound g; cc_free := cc_free g |}).
    exists gb, a2, cmap'; split_conj; try reflexivity; try assumption.
    + (* CStateSound on st' *)
      constructor; cbn [cs_whnf_cache cs_infer_chk_cache cs_infer_nochk_cache cs_defeq_cache cs_fail_cache cs_equiv cs_decl_cache cs_val_cache cs_lsubst_cache cs_ctx_trie cs_next_ctx cs_hc];
        try exact (css_env_sound Hst1);
        try exact (css_lookup Hst1);
        try exact (css_nat_r Hst1);
        try exact (css_str_r Hst1);
        try exact (css_bool_r Hst1);
        try exact (css_hc Hst1).
      * apply Hcm_ext; exact (css_cmap_empty Hst1).
      * apply cmap_fresh_set; exact (css_cmap_fresh Hst1).
      * pose proof (css_cmap_next_ge2 Hst1); unfold nid; lia.
      * intros cid0 g1 Hc1. unfold cmap', cmap_set in Hc1.
        destruct (Pos.eqb cid0 nid) eqn:E.
        -- inversion Hc1; subst g1.
           split; [destruct Hgaeq as [_ [_ Hf0]]; exact Hf0 | exact Hlive_g0].
        -- exact (css_cmap_valid Hst1 Hc1).
      * intros pid0 es0 tid0 vid0 nid0 Hf0 Hin0.
        destruct (Pos.eq_dec pid0 (cc_id g)) as [->|Hne].
        -- rewrite PositiveMap.gss in Hf0. inversion Hf0; subst es0; clear Hf0.
           destruct Hin0 as [Heq0 | Hin_old].
           ++ inversion Heq0; subst tid0 vid0 nid0.
              exists g0, ty0, v0; split_conj;
                [ apply Hcm_ext; exact Hgcm
                | apply Hext2; exact Haty0
                | exact Hav0
                | apply cmap_set_eq ].
           ++ assert (Hfn : In (tid0, vid0, nid0) (firstn 15 edges)) by exact Hin_old.
              apply In_firstn in Hfn.
              assert (Hfe : PositiveMap.find (cc_id g) (cs_ctx_trie st1) = Some edges).
              { subst edges.
                destruct (PositiveMap.find (cc_id g) (cs_ctx_trie st1)); [reflexivity | simpl in Hfn; contradiction]. }
              destruct (css_ctx_trie Hst1 Hfe Hfn) as [gp [ty1 [v1 [H1 [H2 [H3 H4]]]]]].
              exists gp, ty1, v1; split_conj; [apply Hcm_ext; exact H1 | exact H2 | exact H3 | apply Hcm_ext; exact H4].
        -- rewrite PositiveMap.gso in Hf0 by congruence.
           destruct (css_ctx_trie Hst1 Hf0 Hin0) as [gp [ty1 [v1 [H1 [H2 [H3 H4]]]]]].
           exists gp, ty1, v1; split_conj; [apply Hcm_ext; exact H1 | exact H2 | exact H3 | apply Hcm_ext; exact H4].
      * intros cid0 eid0 r Hf0.
        destruct (css_whnf Hst1 Hf0) as [g1 [e1 [H1 [H2 [H3 H4]]]]].
        exists g1, e1; split_conj; [apply Hcm_ext; exact H1 | exact H2 | exact H3 | exact H4].
      * intros cid0 eid0 ty1 Hf0.
        destruct (css_infer_chk Hst1 Hf0) as [g1 [e1 [H1 [H2 [H3 H4]]]]].
        exists g1, e1; split_conj; [apply Hcm_ext; exact H1 | exact H2 | exact H3 | exact H4].
      * intros cid0 eid0 ty1 Hf0.
        destruct (css_infer_nochk Hst1 Hf0) as [g1 [e1 [H1 [H2 [H3 H4]]]]].
        exists g1, e1; split_conj; [apply Hcm_ext; exact H1 | exact H2 | exact H3 | exact H4].
      * intros cid0 lo hi Hf0.
        destruct (css_defeq Hst1 Hf0) as [g1 [t1 [s1 [H1 [H2 [H3 H4]]]]]].
        exists g1, t1, s1; split_conj; [apply Hcm_ext; exact H1 | exact H2 | exact H3 | exact H4].
      * eapply cem_wf_mono; [apply amap_extends_refl | exact Hcm_ext | exact (css_equiv Hst1)].
      * exact (css_decl Hst1).
      * exact (css_val Hst1).
      * exact (css_lsubst Hst1).
    + unfold c_ctx_wf; split_conj; try exact Hgfr.
      * constructor; [split; [exact (c_wf_mono Hext2 Hwty') | exact Hwval'] |].
        eapply Forall_impl; [|exact Hgbs]; intros b [Ht Hv]; split; [exact (c_wf_mono Hext12 Ht) | exact (opt_c_wf_mono Hext12 Hv)].
      * exists (push_binding g0 ty0 v0); split; [apply cmap_set_eq | exact Hgbe0].
      * exact Hlive_gb.
Qed.

(* --- Soundness of `c_whnf_put`, `c_infer_put`, `c_fail_put`, `cem_is_equiv_ro`, `cem_add_equiv`, `c_defeq_put` --- *)

Lemma c_whnf_put_sound env venv ps lookup nat_r str_r bool_r amap cmap st cid eid r g0 e0 :
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  cmap cid = Some g0 ->
  amap eid = Some e0 ->
  c_wf amap r ->
  WhnfSound env venv ps g0 e0 (c_erase r) ->
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap (c_whnf_put cid eid r st).
Proof.
  intros Hst Hcm Ham Hwr Hw.
  constructor; simpl;
    try exact (css_env_sound Hst);
    try exact (css_lookup Hst);
    try exact (css_nat_r Hst);
    try exact (css_str_r Hst);
    try exact (css_bool_r Hst);
    try exact (css_hc Hst);
    try exact (css_cmap_empty Hst);
    try exact (css_cmap_fresh Hst);
    try exact (css_cmap_next_ge2 Hst);
    try exact (css_cmap_valid Hst);
    try exact (css_ctx_trie Hst);
    try exact (css_infer_chk Hst);
    try exact (css_infer_nochk Hst);
    try exact (css_defeq Hst);
    try exact (css_equiv Hst);
    try exact (css_decl Hst);
    try exact (css_val Hst);
    try exact (css_lsubst Hst).
  intros cid' eid' r' Hf.
  destruct (Pos.eq_dec cid' cid) as [->|Hc]; [destruct (Pos.eq_dec eid' eid) as [->|He]|].
  - rewrite pmap2_find_add_eq in Hf. inversion Hf; subst r'.
    exists g0, e0; split_conj; assumption.
  - rewrite pmap2_find_add_neq in Hf by (right; congruence).
    exact (css_whnf Hst Hf).
  - rewrite pmap2_find_add_neq in Hf by (left; congruence).
    exact (css_whnf Hst Hf).
Qed.

Lemma c_infer_put_sound env venv ps lookup nat_r str_r bool_r amap cmap st (checking : bool) cid eid ty g0 e0 :
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  cmap cid = Some g0 ->
  amap eid = Some e0 ->
  c_wf amap ty ->
  (if checking then InferChkSound env venv ps g0 e0 (c_erase ty)
   else InferNoChkSound env venv ps g0 e0 (c_erase ty)) ->
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap (c_infer_put checking cid eid ty st).
Proof.
  intros Hst Hcm Ham Hwt Hi.
  destruct checking; unfold c_infer_put;
    constructor; simpl;
    try exact (css_env_sound Hst);
    try exact (css_lookup Hst);
    try exact (css_nat_r Hst);
    try exact (css_str_r Hst);
    try exact (css_bool_r Hst);
    try exact (css_hc Hst);
    try exact (css_cmap_empty Hst);
    try exact (css_cmap_fresh Hst);
    try exact (css_cmap_next_ge2 Hst);
    try exact (css_cmap_valid Hst);
    try exact (css_ctx_trie Hst);
    try exact (css_whnf Hst);
    try exact (css_infer_chk Hst);
    try exact (css_infer_nochk Hst);
    try exact (css_defeq Hst);
    try exact (css_equiv Hst);
    try exact (css_decl Hst);
    try exact (css_val Hst);
    try exact (css_lsubst Hst).
  - intros cid' eid' ty' Hf.
    destruct (Pos.eq_dec cid' cid) as [->|Hc]; [destruct (Pos.eq_dec eid' eid) as [->|He]|].
    + rewrite pmap2_find_add_eq in Hf. inversion Hf; subst ty'.
      exists g0, e0; split_conj; assumption.
    + rewrite pmap2_find_add_neq in Hf by (right; congruence). exact (css_infer_chk Hst Hf).
    + rewrite pmap2_find_add_neq in Hf by (left; congruence). exact (css_infer_chk Hst Hf).
  - intros cid' eid' ty' Hf.
    destruct (Pos.eq_dec cid' cid) as [->|Hc]; [destruct (Pos.eq_dec eid' eid) as [->|He]|].
    + rewrite pmap2_find_add_eq in Hf. inversion Hf; subst ty'.
      exists g0, e0; split_conj; assumption.
    + rewrite pmap2_find_add_neq in Hf by (right; congruence). exact (css_infer_nochk Hst Hf).
    + rewrite pmap2_find_add_neq in Hf by (left; congruence). exact (css_infer_nochk Hst Hf).
Qed.

Lemma c_fail_put_sound env venv ps lookup nat_r str_r bool_r amap cmap st cid lo hi :
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap (c_fail_put cid lo hi st).
Proof.
  intros Hst; destruct Hst; constructor; assumption.
Qed.

Lemma cem_node_witness_trans env venv ps cid g0 e1 e2 e3 :
  VEnvSound env venv ->
  (cid = 1%positive -> g0 = empty_context) ->
  free_context g0 = [] ->
  cem_node_witness env venv ps cid g0 e1 ->
  cem_node_witness env venv ps cid g0 e2 ->
  cem_node_witness env venv ps cid g0 e3 ->
  DefEqSound env venv ps g0 e1 e2 ->
  DefEqSound env venv ps g0 e2 e3 ->
  DefEqSound env venv ps g0 e1 e3.
Proof.
  intros Hves Hc1 Hfg Hw1 Hw2 Hw3 H12 H23.
  eapply DefEqSound_trans_nodes; [exact Hves | exact Hfg | exact H12 | exact H23 |].
  destruct Hw2 as [[Heqc [Hs2 Hw]] | [L1 [e2' [Hctx1 He2']]]].
  - left. split; [exact (Hc1 Heqc) | split; [exact Hs2 | exact Hw]].
  - destruct Hw1 as [[Heqc _] | [La [e1' [Hctxa He1']]]];
      [| destruct Hw3 as [[Heqc _] | [Lb [e3' [Hctxb He3']]]]].
    + (* cid = 1%positive -> g0 = empty_context, so L1 has empty context, hence e2 is closed! *)
      left. specialize (Hc1 Heqc). subst g0.
      destruct Hctx1 as [Htf1 Htb1].
      assert (Hfr1 : vl_free L1 = []) by (inversion Htf1; reflexivity).
      assert (Hbl1 : vl_bound L1 = []) by (inversion Htb1; reflexivity).
      pose proof (expr_scoped_VTrExpr He2' Hfr1) as Hs2; rewrite Hbl1 in Hs2; simpl in Hs2.
      split; [reflexivity | split; [exact Hs2 | exists empty_context, L1, e2'; split_conj; [reflexivity | split; assumption | exact He2']]].
    + left. specialize (Hc1 Heqc). subst g0.
      destruct Hctx1 as [Htf1 Htb1].
      assert (Hfr1 : vl_free L1 = []) by (inversion Htf1; reflexivity).
      assert (Hbl1 : vl_bound L1 = []) by (inversion Htb1; reflexivity).
      pose proof (expr_scoped_VTrExpr He2' Hfr1) as Hs2; rewrite Hbl1 in Hs2; simpl in Hs2.
      split; [reflexivity | split; [exact Hs2 | exists empty_context, L1, e2'; split_conj; [reflexivity | split; assumption | exact He2']]].
    + right.
      pose proof (VTrCtx_uniq Hves Hfg Hctxa Hctx1) as Hca1.
      pose proof (VTrCtx_uniq Hves Hfg Hctxb Hctx1) as Hcb1.
      exists L1, e1', e2', e3'; split_conj;
        [ exact Hctx1
        | eapply VTrExpr_defeq_ctx; [exact Hves | eapply VTrCtx_to_VLCtxWF; exact Hctxa | eapply VTrCtx_to_VLCtxWF; exact Hctx1 | exact Hca1 | exact He1']
        | exact He2'
        | eapply VTrExpr_defeq_ctx; [exact Hves | eapply VTrCtx_to_VLCtxWF; exact Hctxb | eapply VTrCtx_to_VLCtxWF; exact Hctx1 | exact Hcb1 | exact He3'] ].
Qed.

Lemma cem_find_root_fuel_sound env venv ps cmap (nmap : positive -> option (positive * expr))
    parents fuel :
  VEnvSound env venv ->
  cmap 1%positive = Some empty_context ->
  (forall cid g0, cmap cid = Some g0 -> free_context g0 = []) ->
  (forall u cid e0, nmap u = Some (cid, e0) ->
     exists g0, cmap cid = Some g0 /\ cem_node_witness env venv ps cid g0 e0) ->
  (forall u p, PositiveMap.find u parents = Some p ->
     forall cid e0, nmap u = Some (cid, e0) ->
       exists e1 g0, nmap p = Some (cid, e1) /\ cmap cid = Some g0 /\ DefEqSound env venv ps g0 e0 e1) ->
  forall u cid e0,
    nmap u = Some (cid, e0) ->
    exists r0 g0,
      nmap (cem_find_root_fuel fuel parents u) = Some (cid, r0) /\
      cmap cid = Some g0 /\
      DefEqSound env venv ps g0 e0 r0.
Proof.
  intros Hves Hc1 Hfg Hwt Hpr.
  induction fuel as [|fuel IH]; intros u cid e0 Hnu; simpl.
  - destruct (Hwt u cid e0 Hnu) as [g0 [Hcm _]].
    exists e0, g0; split_conj; [exact Hnu | exact Hcm | apply DefEqSound_refl_eqb; [exact Hves | apply expr_eqb_refl]].
  - destruct (PositiveMap.find u parents) as [p|] eqn:Fp.
    + destruct (Pos.eqb p u).
      * destruct (Hwt u cid e0 Hnu) as [g0 [Hcm _]].
        exists e0, g0; split_conj; [exact Hnu | exact Hcm | apply DefEqSound_refl_eqb; [exact Hves | apply expr_eqb_refl]].
      * destruct (Hpr u p Fp cid e0 Hnu) as [e1 [g0 [Hnp [Hcm Hd01]]]].
        destruct (IH p cid e1 Hnp) as [r0 [g1 [Hnr [Hcm1 Hd1r]]]].
        rewrite Hcm in Hcm1; inversion Hcm1; subst g1.
        destruct (Hwt u cid e0 Hnu) as [g2 [Hc2 Hw0]]. rewrite Hcm in Hc2; inversion Hc2; subst g2.
        destruct (Hwt p cid e1 Hnp) as [g3 [Hc3 Hw1]]. rewrite Hcm in Hc3; inversion Hc3; subst g3.
        destruct (Hwt _ cid r0 Hnr) as [g4 [Hc4 Hwr]]. rewrite Hcm in Hc4; inversion Hc4; subst g4.
        exists r0, g0; split_conj; [exact Hnr | exact Hcm |].
        eapply cem_node_witness_trans;
          [ exact Hves | intro Heq; rewrite Heq in Hcm; congruence | exact (Hfg cid g0 Hcm)
          | exact Hw0 | exact Hw1 | exact Hwr | exact Hd01 | exact Hd1r ].
    + destruct (Hwt u cid e0 Hnu) as [g0 [Hcm _]].
      exists e0, g0; split_conj; [exact Hnu | exact Hcm | apply DefEqSound_refl_eqb; [exact Hves | apply expr_eqb_refl]].
Qed.

Lemma cem_is_equiv_ro_sound env venv ps amap cmap em cid eid1 eid2 :
  VEnvSound env venv ->
  cmap 1%positive = Some empty_context ->
  (forall cid0 g0, cmap cid0 = Some g0 -> free_context g0 = []) ->
  cem_wf env venv ps amap cmap em ->
  cem_is_equiv_ro em cid eid1 eid2 = true ->
  exists g0 e1 e2,
    cmap cid = Some g0 /\
    amap eid1 = Some e1 /\
    amap eid2 = Some e2 /\
    DefEqSound env venv ps g0 e1 e2.
Proof.
  intros Hves Hc1 Hfg [nmap [Hnd [Hwt Hpr]]] Hro.
  unfold cem_is_equiv_ro in Hro.
  destruct (PositiveMap.find cid (cem_nodes em)) as [inner|] eqn:Fc; [|discriminate].
  destruct (PositiveMap.find eid1 inner) as [u1|] eqn:F1; [|discriminate].
  destruct (PositiveMap.find eid2 inner) as [u2|] eqn:F2; [|discriminate].
  apply Pos.eqb_eq in Hro.
  assert (Hp1 : pmap2_find cid eid1 (cem_nodes em) = Some u1) by (unfold pmap2_find; rewrite Fc; exact F1).
  assert (Hp2 : pmap2_find cid eid2 (cem_nodes em) = Some u2) by (unfold pmap2_find; rewrite Fc; exact F2).
  destruct (Hnd cid eid1 u1 Hp1) as [e1 [Ha1 Hn1]].
  destruct (Hnd cid eid2 u2 Hp2) as [e2 [Ha2 Hn2]].
  assert (Hwt' : forall u c e, nmap u = Some (c, e) -> exists g0, cmap c = Some g0 /\ cem_node_witness env venv ps c g0 e)
    by (intros u c e H; exact (proj2 (Hwt u c e H))).
  assert (Hpr' : forall u p, PositiveMap.find u (cem_parent em) = Some p ->
    forall c e, nmap u = Some (c, e) ->
      exists e1' g0, nmap p = Some (c, e1') /\ cmap c = Some g0 /\ DefEqSound env venv ps g0 e e1').
  { intros u p Hp c e Hnu.
    destruct (Hpr u p Hp) as [c' [e0' [e1' [g0 [Hnu' [Hnp [Hcm Hd]]]]]]].
    rewrite Hnu in Hnu'; inversion Hnu'; subst c' e0'.
    exists e1', g0; split_conj; assumption. }
  destruct (cem_find_root_fuel_sound 64 Hves Hc1 Hfg Hwt' Hpr' Hn1) as [r1 [g1 [Hnr1 [Hcm1 Hd1]]]].
  destruct (cem_find_root_fuel_sound 64 Hves Hc1 Hfg Hwt' Hpr' Hn2) as [r2 [g2 [Hnr2 [Hcm2 Hd2]]]].
  unfold cem_find_root in Hro. rewrite Hro in Hnr1.
  rewrite Hnr1 in Hnr2; inversion Hnr2; subst r2.
  rewrite Hcm1 in Hcm2; inversion Hcm2; subst g2.
  destruct (Hwt' _ _ _ Hn1) as [ga [Hca Hw1]]. rewrite Hcm1 in Hca; inversion Hca; subst ga.
  destruct (Hwt' _ _ _ Hn2) as [gb [Hcb Hw2]]. rewrite Hcm1 in Hcb; inversion Hcb; subst gb.
  destruct (Hwt' _ _ _ Hnr1) as [gc [Hcc Hwr]]. rewrite Hcm1 in Hcc; inversion Hcc; subst gc.
  exists g1, e1, e2; split_conj; [exact Hcm1 | exact Ha1 | exact Ha2 |].
  eapply cem_node_witness_trans;
    [ exact Hves | intro Heq; rewrite Heq in Hcm1; congruence | exact (Hfg cid g1 Hcm1)
    | exact Hw1 | exact Hwr | exact Hw2 | exact Hd1 | apply DefEqSound_sym; exact Hd2 ].
Qed.

Lemma cem_add_parent_preserves env venv ps cmap (nmap : positive -> option (positive * expr))
    parents u p cid e0 e1 g0 :
  (forall x q, PositiveMap.find x parents = Some q ->
     exists c ex ey gx, nmap x = Some (c, ex) /\ nmap q = Some (c, ey) /\
       cmap c = Some gx /\ DefEqSound env venv ps gx ex ey) ->
  nmap u = Some (cid, e0) ->
  nmap p = Some (cid, e1) ->
  cmap cid = Some g0 ->
  DefEqSound env venv ps g0 e0 e1 ->
  forall x q, PositiveMap.find x (PositiveMap.add u p parents) = Some q ->
    exists c ex ey gx, nmap x = Some (c, ex) /\ nmap q = Some (c, ey) /\
      cmap c = Some gx /\ DefEqSound env venv ps gx ex ey.
Proof.
  intros Hpr Hnu Hnp Hcm Hd x q Hfx.
  destruct (Pos.eq_dec x u) as [->|Hne].
  - rewrite PositiveMap.gss in Hfx; inversion Hfx; subst q.
    exists cid, e0, e1, g0; split_conj; assumption.
  - rewrite PositiveMap.gso in Hfx by congruence.
    exact (Hpr x q Hfx).
Qed.

Lemma cem_compress_preserves env venv ps cmap (nmap : positive -> option (positive * expr))
    parents u root cid e0 r0 g0 :
  (forall x q, PositiveMap.find x parents = Some q ->
     exists c ex ey gx, nmap x = Some (c, ex) /\ nmap q = Some (c, ey) /\
       cmap c = Some gx /\ DefEqSound env venv ps gx ex ey) ->
  nmap u = Some (cid, e0) ->
  nmap root = Some (cid, r0) ->
  cmap cid = Some g0 ->
  DefEqSound env venv ps g0 e0 r0 ->
  forall x q, PositiveMap.find x (cem_compress u root parents) = Some q ->
    exists c ex ey gx, nmap x = Some (c, ex) /\ nmap q = Some (c, ey) /\
      cmap c = Some gx /\ DefEqSound env venv ps gx ex ey.
Proof.
  intros Hpr Hnu Hnr Hcm Hd. unfold cem_compress.
  destruct (Pos.eqb u root); [exact Hpr | eapply cem_add_parent_preserves; eassumption].
Qed.

Lemma cem_intern_sound env venv ps amap cmap em nmap cid eid g0 e0 :
  cmap cid = Some g0 ->
  amap eid = Some e0 ->
  cem_node_witness env venv ps cid g0 e0 ->
  (forall c e v, pmap2_find c e (cem_nodes em) = Some v -> exists ex, amap e = Some ex /\ nmap v = Some (c, ex)) ->
  (forall v c ex, nmap v = Some (c, ex) ->
     Pos.lt v (cem_next em) /\ exists gx, cmap c = Some gx /\ cem_node_witness env venv ps c gx ex) ->
  (forall v p, PositiveMap.find v (cem_parent em) = Some p ->
     exists c ex e1 gx, nmap v = Some (c, ex) /\ nmap p = Some (c, e1) /\ cmap c = Some gx /\ DefEqSound env venv ps gx ex e1) ->
  let '(u, em') := cem_intern em cid eid in
  exists nmap',
    (forall v x, nmap v = Some x -> nmap' v = Some x) /\
    (forall c e v, pmap2_find c e (cem_nodes em') = Some v -> exists ex, amap e = Some ex /\ nmap' v = Some (c, ex)) /\
    (forall v c ex, nmap' v = Some (c, ex) ->
       Pos.lt v (cem_next em') /\ exists gx, cmap c = Some gx /\ cem_node_witness env venv ps c gx ex) /\
    (forall v p, PositiveMap.find v (cem_parent em') = Some p ->
       exists c ex e1 gx, nmap' v = Some (c, ex) /\ nmap' p = Some (c, e1) /\ cmap c = Some gx /\ DefEqSound env venv ps gx ex e1) /\
    nmap' u = Some (cid, e0).
Proof.
  intros Hcm Ham Hw Hnd Hwt Hpr.
  unfold cem_intern.
  destruct (pmap2_find cid eid (cem_nodes em)) as [u|] eqn:Hf.
  - destruct (Hnd cid eid u Hf) as [e1 [Ha1 Hn1]].
    rewrite Ham in Ha1; inversion Ha1; subst e1.
    exists nmap; split_conj; try assumption; auto.
  - set (u := cem_next em).
    set (nmap' := fun k => if Pos.eqb k u then Some (cid, e0) else nmap k).
    assert (Hn_fresh : nmap u = None).
    { destruct (nmap u) as [[c ex]|] eqn:E; [|reflexivity].
      destruct (Hwt u c ex E) as [Hlt _]; unfold u in Hlt; lia. }
    assert (Hext : forall v x, nmap v = Some x -> nmap' v = Some x).
    { intros v x Hv. unfold nmap'.
      destruct (Pos.eqb v u) eqn:E; [apply Pos.eqb_eq in E; subst; congruence | exact Hv]. }
    exists nmap'; simpl; split_conj; try exact Hext.
    + intros c e v Hfv.
      destruct (Pos.eq_dec c cid) as [->|Hc]; [destruct (Pos.eq_dec e eid) as [->|He]|].
      * rewrite pmap2_find_add_eq in Hfv; inversion Hfv; subst v.
        exists e0; split; [exact Ham | unfold nmap'; rewrite Pos.eqb_refl; reflexivity].
      * rewrite pmap2_find_add_neq in Hfv by (right; congruence).
        destruct (Hnd cid e v Hfv) as [ex [Hae Hnv]].
        exists ex; split; [exact Hae | apply Hext; exact Hnv].
      * rewrite pmap2_find_add_neq in Hfv by (left; congruence).
        destruct (Hnd c e v Hfv) as [ex [Hae Hnv]].
        exists ex; split; [exact Hae | apply Hext; exact Hnv].
    + intros v c ex Hnv. unfold nmap' in Hnv.
      destruct (Pos.eqb v u) eqn:E.
      * apply Pos.eqb_eq in E; subst v; inversion Hnv; subst c ex.
        split; [unfold u; lia | exists g0; split; assumption].
      * destruct (Hwt v c ex Hnv) as [Hlt Hgx].
        split; [unfold u in *; lia | exact Hgx].
    + intros v p Hp.
      destruct (Hpr v p Hp) as [c [ex [e1 [gx [Hnv [Hnp [Hcg Hd]]]]]]].
      exists c, ex, e1, gx; split_conj; [apply Hext; exact Hnv | apply Hext; exact Hnp | exact Hcg | exact Hd].
    + unfold nmap'; rewrite Pos.eqb_refl; reflexivity.
Qed.

Lemma cem_add_equiv_sound env venv ps amap cmap em cid eid1 eid2 g0 e1 e2 :
  VEnvSound env venv ->
  cmap 1%positive = Some empty_context ->
  (forall cid0 gx, cmap cid0 = Some gx -> free_context gx = []) ->
  cmap cid = Some g0 ->
  amap eid1 = Some e1 ->
  amap eid2 = Some e2 ->
  cem_node_witness env venv ps cid g0 e1 ->
  cem_node_witness env venv ps cid g0 e2 ->
  DefEqSound env venv ps g0 e1 e2 ->
  cem_wf env venv ps amap cmap em ->
  cem_wf env venv ps amap cmap (cem_add_equiv em cid eid1 eid2).
Proof.
  intros Hves Hc1 Hfg Hcm Ha1 Ha2 Hw1 Hw2 Hd12 [nm0 [Hnd0 [Hwt0 Hpr0]]].
  unfold cem_add_equiv.
  pose proof (cem_intern_sound Hcm Ha1 Hw1 Hnd0 Hwt0 Hpr0) as Hi1.
  destruct (cem_intern em cid eid1) as [id1 em1].
  destruct Hi1 as [nm1 [_ [Hnd1 [Hwt1 [Hpr1 Hnid1]]]]].
  pose proof (cem_intern_sound Hcm Ha2 Hw2 Hnd1 Hwt1 Hpr1) as Hi2.
  destruct (cem_intern em1 cid eid2) as [id2 em2].
  destruct Hi2 as [nm2 [Hext12 [Hnd2 [Hwt2 [Hpr2 Hnid2]]]]].
  pose proof (Hext12 _ _ Hnid1) as Hnid1_2.
  set (r1 := cem_find_root em2 id1).
  set (r2 := cem_find_root em2 id2).
  assert (Hwt2' : forall u c e, nm2 u = Some (c, e) -> exists gx, cmap c = Some gx /\ cem_node_witness env venv ps c gx e)
    by (intros u c e H; exact (proj2 (Hwt2 u c e H))).
  assert (Hpr2' : forall u p, PositiveMap.find u (cem_parent em2) = Some p ->
    forall c e, nm2 u = Some (c, e) ->
      exists ex gx, nm2 p = Some (c, ex) /\ cmap c = Some gx /\ DefEqSound env venv ps gx e ex).
  { intros u p Hp c e Hnu.
    destruct (Hpr2 u p Hp) as [c' [e0' [ex [gx [Hnu' [Hnp [Hcg Hd]]]]]]].
    rewrite Hnu in Hnu'; inversion Hnu'; subst c' e0'.
    exists ex, gx; split_conj; assumption. }
  destruct (cem_find_root_fuel_sound 64 Hves Hc1 Hfg Hwt2' Hpr2' Hnid1_2) as [er1 [g1 [Hnr1 [Hc1' Hd_1r1]]]].
  destruct (cem_find_root_fuel_sound 64 Hves Hc1 Hfg Hwt2' Hpr2' Hnid2) as [er2 [g2 [Hnr2 [Hc2' Hd_2r2]]]].
  fold r1 in Hnr1; fold r2 in Hnr2.
  rewrite Hcm in Hc1'; inversion Hc1'; subst g1.
  rewrite Hcm in Hc2'; inversion Hc2'; subst g2.
  destruct (Hwt2' _ _ _ Hnr1) as [ga [Hca Hwr1]]. rewrite Hcm in Hca; inversion Hca; subst ga.
  destruct (Hwt2' _ _ _ Hnr2) as [gb [Hcb Hwr2]]. rewrite Hcm in Hcb; inversion Hcb; subst gb.
  assert (Hfg0 : free_context g0 = []) by (exact (Hfg cid g0 Hcm)).
  assert (Hc1_eq : cid = 1%positive -> g0 = empty_context) by (intro Heq; rewrite Heq in Hcm; congruence).
  assert (Hd_r1r2 : DefEqSound env venv ps g0 er1 er2).
  { eapply cem_node_witness_trans;
      [ exact Hves | exact Hc1_eq | exact Hfg0 | exact Hwr1 | exact Hw1 | exact Hwr2
      | apply DefEqSound_sym; exact Hd_1r1
      | eapply cem_node_witness_trans;
          [ exact Hves | exact Hc1_eq | exact Hfg0 | exact Hw1 | exact Hw2 | exact Hwr2 | exact Hd12 | exact Hd_2r2 ] ]. }
  assert (Hd_1r2 : DefEqSound env venv ps g0 e1 er2)
    by (eapply cem_node_witness_trans;
          [exact Hves | exact Hc1_eq | exact Hfg0 | exact Hw1 | exact Hwr1 | exact Hwr2 | exact Hd_1r1 | exact Hd_r1r2]).
  assert (Hd_2r1 : DefEqSound env venv ps g0 e2 er1)
    by (eapply cem_node_witness_trans;
          [exact Hves | exact Hc1_eq | exact Hfg0 | exact Hw2 | exact Hwr2 | exact Hwr1 | exact Hd_2r2 | apply DefEqSound_sym; exact Hd_r1r2]).
  destruct (Pos.eqb r1 r2) eqn:Heqr.
  - apply Pos.eqb_eq in Heqr.
    exists nm2; simpl; split_conj; try assumption.
    eapply cem_compress_preserves; [| exact Hnid2 | exact Hnr1 | exact Hcm | exact Hd_2r1].
    eapply cem_compress_preserves; [exact Hpr2 | exact Hnid1_2 | exact Hnr1 | exact Hcm | exact Hd_1r1].
  - destruct (Pos.compare (cem_rank_of (cem_rank em2) r1) (cem_rank_of (cem_rank em2) r2));
      exists nm2; simpl; split_conj; try assumption.
    + eapply cem_compress_preserves; [| exact Hnid2 | exact Hnr2 | exact Hcm | exact Hd_2r2].
      eapply cem_compress_preserves; [| exact Hnid1_2 | exact Hnr2 | exact Hcm | exact Hd_1r2].
      eapply cem_add_parent_preserves; [exact Hpr2 | exact Hnr1 | exact Hnr2 | exact Hcm | exact Hd_r1r2].
    + eapply cem_compress_preserves; [| exact Hnid2 | exact Hnr2 | exact Hcm | exact Hd_2r2].
      eapply cem_compress_preserves; [| exact Hnid1_2 | exact Hnr2 | exact Hcm | exact Hd_1r2].
      eapply cem_add_parent_preserves; [exact Hpr2 | exact Hnr1 | exact Hnr2 | exact Hcm | exact Hd_r1r2].
    + eapply cem_compress_preserves; [| exact Hnid2 | exact Hnr1 | exact Hcm | exact Hd_2r1].
      eapply cem_compress_preserves; [| exact Hnid1_2 | exact Hnr1 | exact Hcm | exact Hd_1r1].
      eapply cem_add_parent_preserves; [exact Hpr2 | exact Hnr2 | exact Hnr1 | exact Hcm | apply DefEqSound_sym; exact Hd_r1r2].
Qed.

Lemma c_defeq_find_sound env venv ps lookup nat_r str_r bool_r amap cmap st cid lo hi :
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_defeq_find cid lo hi st = Some true ->
  exists g0 t0 s0,
    cmap cid = Some g0 /\
    amap lo = Some t0 /\
    amap hi = Some s0 /\
    DefEqSound env venv ps g0 t0 s0.
Proof.
  intros Hst Hf. unfold c_defeq_find in Hf.
  destruct (cem_is_equiv_ro (cs_equiv st) cid lo hi) eqn:Hro.
  - eapply cem_is_equiv_ro_sound;
      [ exact (css_env_sound Hst)
      | exact (css_cmap_empty Hst)
      | intros c0 gx Hc0; exact (proj1 (css_cmap_valid Hst Hc0))
      | exact (css_equiv Hst)
      | exact Hro ].
  - exact (css_defeq Hst Hf).
Qed.

Lemma c_defeq_put_sound env venv ps lookup nat_r str_r bool_r amap cmap st cid lo hi v g0 t0 s0 :
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  cmap cid = Some g0 ->
  amap lo = Some t0 ->
  amap hi = Some s0 ->
  (v = true ->
     cem_node_witness env venv ps cid g0 t0 /\
     cem_node_witness env venv ps cid g0 s0 /\
     DefEqSound env venv ps g0 t0 s0) ->
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap (c_defeq_put cid lo hi v st).
Proof.
  intros Hst Hcm Hal Hah Hv.
  unfold c_defeq_put.
  constructor; simpl;
    try exact (css_env_sound Hst);
    try exact (css_lookup Hst);
    try exact (css_nat_r Hst);
    try exact (css_str_r Hst);
    try exact (css_bool_r Hst);
    try exact (css_hc Hst);
    try exact (css_cmap_empty Hst);
    try exact (css_cmap_fresh Hst);
    try exact (css_cmap_next_ge2 Hst);
    try exact (css_cmap_valid Hst);
    try exact (css_ctx_trie Hst);
    try exact (css_whnf Hst);
    try exact (css_infer_chk Hst);
    try exact (css_infer_nochk Hst);
    try exact (css_decl Hst);
    try exact (css_val Hst);
    try exact (css_lsubst Hst).
  - intros cid' lo' hi' Hf.
    destruct (Pos.eq_dec cid' cid) as [->|Hc];
      [destruct (Pos.eq_dec lo' lo) as [->|Hl];
        [destruct (Pos.eq_dec hi' hi) as [->|Hh]|]|].
    + rewrite pmap3_find_add_eq in Hf. inversion Hf; subst v.
      destruct (Hv eq_refl) as [_ [_ Hd]].
      exists g0, t0, s0; split_conj; assumption.
    + rewrite pmap3_find_add_neq in Hf by (right; right; congruence). exact (css_defeq Hst Hf).
    + rewrite pmap3_find_add_neq in Hf by (right; left; congruence). exact (css_defeq Hst Hf).
    + rewrite pmap3_find_add_neq in Hf by (left; congruence). exact (css_defeq Hst Hf).
  - destruct v.
    + destruct (Hv eq_refl) as [Hw1 [Hw2 Hd]].
      eapply cem_add_equiv_sound;
        [ exact (css_env_sound Hst)
        | exact (css_cmap_empty Hst)
        | intros c0 gx Hc0; exact (proj1 (css_cmap_valid Hst Hc0))
        | exact Hcm | exact Hal | exact Hah | exact Hw1 | exact Hw2 | exact Hd
        | exact (css_equiv Hst) ].
    + exact (css_equiv Hst).
Qed.

(* --- Soundness of `c_hc_op`, `c_id_op`, `c_subst_levels_cached`, `c_get_compiled`, `c_get_compiled_val`, `c_get_constant` --- *)

Lemma c_lsubst_bucket_find_in ps us bucket r :
  c_lsubst_bucket_find ps us bucket = Some r ->
  exists ps' us',
    In (ps', us', r) bucket /\
    list_eqb level_eqb us us' = true /\
    list_eqb name_eqb ps ps' = true.
Proof.
  induction bucket as [|[[ps' us'] r'] rest IH]; simpl; intro H; [discriminate |].
  destruct (list_eqb level_eqb us us' && list_eqb name_eqb ps ps') eqn:E.
  - inversion H; subst r'. apply andb_true_iff in E as [Hu Hp].
    exists ps', us'; split_conj; [left; reflexivity | exact Hu | exact Hp].
  - destruct (IH H) as [p1 [u1 [Hin [Hu Hp]]]].
    exists p1, u1; split_conj; [right; exact Hin | exact Hu | exact Hp].
Qed.

Lemma list_name_eqb_eq ps : forall ps', list_eqb name_eqb ps ps' = true -> ps = ps'.
Proof.
  induction ps as [|p ps IH]; intros [|q qs] H; simpl in H; try discriminate; [reflexivity |].
  apply andb_true_iff in H as [Hpq Hr]. apply name_eqb_eq in Hpq; subst; f_equal; auto.
Qed.

Lemma c_subst_levels_cached_sound env venv ps lookup nat_r str_r bool_r amap cmap st ps0 us e :
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_wf amap e ->
  let '(res, st') := c_subst_levels_cached ps0 us e st in
  exists r amap',
    res = Accept r /\
    amap_extends amap amap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap st' /\
    c_wf amap' r /\
    expr_eqb (c_erase r) (subst_levels ps0 us (c_erase e)) = true.
Proof.
  intros Hst Hwe. unfold c_subst_levels_cached.
  destruct ps0 as [|p0 ps0'].
  - unfold c_ret. rewrite subst_levels_nil_ps.
    exists e, amap; split_conj; try reflexivity; try assumption; try apply amap_extends_refl; apply expr_eqb_refl.
  - destruct (negb (ce_hlp e) || c_levels_are_params (p0 :: ps0') us) eqn:Hsk.
    + unfold c_ret. exists e, amap; split_conj; try reflexivity; try assumption; try apply amap_extends_refl.
      apply orb_true_iff in Hsk as [Hnp|Hpar].
      * apply negb_true_iff in Hnp. pose proof (c_hlp_wf_eq (proj1 (proj2 (proj2 Hwe)))) as Hhp.
        unfold ce_hlp in Hnp; rewrite Hhp in Hnp.
        rewrite subst_levels_noop_no_param by exact Hnp. apply expr_eqb_refl.
      * rewrite subst_levels_params by exact Hpar. apply expr_eqb_refl.
    + destruct (ce_dag e) as [eid|] eqn:Hdag.
      * set (bucket := match PositiveMap.find eid (cs_lsubst_cache st) with Some b => b | None => [] end).
        destruct (c_lsubst_bucket_find (p0 :: ps0') us bucket) as [r|] eqn:Hf.
        -- pose proof (c_lsubst_bucket_find_in Hf) as [ps' [us' [Hin [Hu Hp]]]].
           apply list_level_eqb_eq in Hu; subst us'.
           apply list_name_eqb_eq in Hp; subst ps'.
           assert (Hfe : PositiveMap.find eid (cs_lsubst_cache st) = Some bucket).
           { subst bucket. destruct (PositiveMap.find eid (cs_lsubst_cache st)); [reflexivity | simpl in Hin; contradiction]. }
           destruct (css_lsubst Hst Hfe Hin) as [e0 [Hae0 [Hwr Heqr]]].
           destruct (c_dag_alpha_wf_top (proj2 (proj2 (proj2 Hwe))) Hdag) as [e1 [Hae1 Heq1]].
           rewrite Hae0 in Hae1; inversion Hae1; subst e1.
           exists r, amap; split_conj; try reflexivity; try assumption; try apply amap_extends_refl.
           eapply expr_eqb_trans; [exact Heqr | apply expr_eqb_subst_levels, expr_eqb_sym; exact Heq1].
        -- pose proof (cm_subst_levels_id_sound (p0 :: ps0') us (hcw_fresh (css_hc Hst)) Hwe) as Hsm.
           destruct (cm_subst_levels_id (p0 :: ps0') us e (hc_next_id (cs_hc st))) as [r nid'].
           destruct Hsm as [a' [Hext [Hfr' [Hle' [Hwr Heqr]]]]].
           pose proof (hc_wf_set_next_id (css_hc Hst) Hext Hfr' Hle') as Hhc'.
           pose proof (CStateSound_set_hc Hst Hext Hhc') as Hst1.
           destruct (c_dag_alpha_wf_top (proj2 (proj2 (proj2 Hwe))) Hdag) as [e0 [Hae0 Heq0]].
           exists r, a'; split_conj; try reflexivity; try assumption.
           constructor; cbn [cs_whnf_cache cs_infer_chk_cache cs_infer_nochk_cache cs_defeq_cache cs_fail_cache cs_equiv cs_decl_cache cs_val_cache cs_lsubst_cache cs_ctx_trie cs_next_ctx cs_hc];
             try exact (css_env_sound Hst1);
             try exact (css_lookup Hst1);
             try exact (css_nat_r Hst1);
             try exact (css_str_r Hst1);
             try exact (css_bool_r Hst1);
             try exact (css_hc Hst1);
             try exact (css_cmap_empty Hst1);
             try exact (css_cmap_fresh Hst1);
             try exact (css_cmap_next_ge2 Hst1);
             try exact (css_cmap_valid Hst1);
             try exact (css_ctx_trie Hst1);
             try exact (css_whnf Hst1);
             try exact (css_infer_chk Hst1);
             try exact (css_infer_nochk Hst1);
             try exact (css_defeq Hst1);
             try exact (css_equiv Hst1);
             try exact (css_decl Hst1);
             try exact (css_val Hst1).
           intros eid1 b1 ps1 us1 r1 Hf1 Hin1.
           destruct (Pos.eq_dec eid1 eid) as [->|Hne].
           ++ rewrite PositiveMap.gss in Hf1; inversion Hf1; subst b1; clear Hf1.
              destruct Hin1 as [Heq1 | Hin_old].
              ** inversion Heq1; subst ps1 us1 r1.
                 exists e0; split_conj; [apply Hext; exact Hae0 | exact Hwr |].
                 eapply expr_eqb_trans; [exact Heqr | apply expr_eqb_subst_levels; exact Heq0].
              ** assert (Hfn : In (ps1, us1, r1) (firstn 7 bucket)) by exact Hin_old.
                 apply In_firstn in Hfn.
                 assert (Hfe : PositiveMap.find eid (cs_lsubst_cache st) = Some bucket).
                 { subst bucket; destruct (PositiveMap.find eid (cs_lsubst_cache st)); [reflexivity | simpl in Hfn; contradiction]. }
                 exact (css_lsubst Hst1 Hfe Hfn).
           ++ rewrite PositiveMap.gso in Hf1 by congruence.
              exact (css_lsubst Hst1 Hf1 Hin1).
      * unfold c_id_op.
        pose proof (cm_subst_levels_id_sound (p0 :: ps0') us (hcw_fresh (css_hc Hst)) Hwe) as Hsm.
        destruct (cm_subst_levels_id (p0 :: ps0') us e (hc_next_id (cs_hc st))) as [r nid'].
        destruct Hsm as [a' [Hext [Hfr' [Hle' [Hwr Heqr]]]]].
        pose proof (hc_wf_set_next_id (css_hc Hst) Hext Hfr' Hle') as Hhc'.
        exists r, a'; split_conj;
          [reflexivity | exact Hext | exact (CStateSound_set_hc Hst Hext Hhc') | exact Hwr | exact Heqr].
Qed.

Lemma c_of_expr_wf nat_r str_r amap e :
  c_wf amap (c_of_expr nat_r str_r e) /\ c_erase (c_of_expr nat_r str_r e) = e.
Proof.
  induction e; simpl;
    try (split; [repeat split; try exact I; intros id Hid; discriminate | reflexivity]).
  - destruct IHe1 as [W1 E1], IHe2 as [W2 E2].
    split; [apply c_wf_mk_capp; assumption | simpl; rewrite E1, E2; reflexivity].
  - destruct IHe1 as [W1 E1], IHe2 as [W2 E2].
    split; [apply c_wf_mk_clam; assumption | simpl; rewrite E1, E2; reflexivity].
  - destruct IHe1 as [W1 E1], IHe2 as [W2 E2].
    split; [apply c_wf_mk_cpi; assumption | simpl; rewrite E1, E2; reflexivity].
  - destruct IHe1 as [W1 E1], IHe2 as [W2 E2], IHe3 as [W3 E3].
    split; [apply c_wf_mk_clet; assumption | simpl; rewrite E1, E2, E3; reflexivity].
  - destruct IHe as [W1 E1].
    split; [apply c_wf_mk_cproj; assumption | simpl; rewrite E1; reflexivity].
  - destruct IHe as [W1 E1].
    split; [apply c_wf_mk_cmdata; assumption | simpl; rewrite E1; reflexivity].
Qed.

Lemma hc_compile_rules_sound nat_r str_r rs : forall hc amap,
  hc_wf amap hc ->
  let '(rc, hc') := hc_compile_rules nat_r str_r rs hc in
  exists amap',
    amap_extends amap amap' /\
    hc_wf amap' hc' /\
    Forall2 (fun '(cn, nf, rhs_c) r =>
      cn = rule_ctor r /\ nf = rule_nfields r /\
      c_wf amap' rhs_c /\ expr_eqb (c_erase rhs_c) (rule_rhs r) = true) rc rs.
Proof.
  induction rs as [|r rest IH]; intros hc amap Hhc; simpl.
  - exists amap; split_conj; [apply amap_extends_refl | exact Hhc | constructor].
  - pose proof (hc_of_expr_sound nat_r str_r (rule_rhs r) Hhc) as Hr.
    destruct (hc_of_expr nat_r str_r (rule_rhs r) hc) as [rhs_c hc1].
    destruct Hr as [a1 [Hext1 [Hhc1 [Heqr Hwr]]]].
    specialize (IH hc1 a1 Hhc1).
    destruct (hc_compile_rules nat_r str_r rest hc1) as [rest_c hc2].
    destruct IH as [a2 [Hext2 [Hhc2 Hfa]]].
    exists a2; split_conj;
      [ eapply amap_extends_trans; eassumption
      | exact Hhc2
      | constructor; [split_conj; try reflexivity; [eapply c_wf_mono; eassumption | exact Heqr] | exact Hfa] ].
Qed.

Lemma c_compile_decl_hc_sound lookup env nat_r str_r d hc amap :
  hc_wf amap hc ->
  let '(cd, hc') := c_compile_decl_hc lookup env nat_r str_r d hc in
  exists amap',
    amap_extends amap amap' /\
    hc_wf amap' hc' /\
    cd_decl cd = d /\
    compiled_decl_wf amap' cd.
Proof.
  intro Hhc. unfold c_compile_decl_hc.
  destruct (decl_kind_of d) eqn:Hk.
  all: try (exists amap; split_conj; try reflexivity; try apply amap_extends_refl; try exact Hhc;
            unfold compiled_decl_wf; split_conj;
            [ exact (proj1 (c_of_expr_wf nat_r str_r amap (decl_type d)))
            | exact (proj2 (c_of_expr_wf nat_r str_r amap (decl_type d)))
            | simpl; rewrite Hk; exact I ]).
  (* DRecursor *)
  pose proof (hc_compile_rules_sound nat_r str_r (rec_rules r) Hhc) as Hcr.
  destruct (hc_compile_rules nat_r str_r (rec_rules r) hc) as [rules hc1].
  destruct Hcr as [a1 [Hext1 [Hhc1 Hfa]]].
  exists a1; split_conj; [exact Hext1 | exact Hhc1 | reflexivity |].
  unfold compiled_decl_wf; split_conj;
    [ exact (proj1 (c_of_expr_wf nat_r str_r a1 (decl_type d)))
    | exact (proj2 (c_of_expr_wf nat_r str_r a1 (decl_type d)))
    | simpl; rewrite Hk; split; [reflexivity | exact Hfa] ].
Qed.

Lemma c_decl_bucket_find_in n bucket cd :
  c_decl_bucket_find n bucket = Some cd -> In (n, cd) bucket.
Proof.
  induction bucket as [|[m cd'] rest IH]; simpl; intro H; [discriminate |].
  destruct (name_eqb n m) eqn:E.
  - apply name_eqb_eq in E; inversion H; subst; left; reflexivity.
  - right; exact (IH H).
Qed.

Lemma c_val_bucket_find_in n bucket v :
  c_val_bucket_find n bucket = Some v -> In (n, v) bucket.
Proof.
  induction bucket as [|[m v'] rest IH]; simpl; intro H; [discriminate |].
  destruct (name_eqb n m) eqn:E.
  - apply name_eqb_eq in E; inversion H; subst; left; reflexivity.
  - right; exact (IH H).
Qed.

Lemma c_get_compiled_sound env venv ps lookup nat_r str_r bool_r amap cmap st n :
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  let '(res, st') := c_get_compiled lookup env nat_r str_r n st in
  exists opt amap',
    res = Accept opt /\
    amap_extends amap amap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap st' /\
    match opt with
    | None => find_decl n env = None
    | Some cd => find_decl n env = Some (cd_decl cd) /\ compiled_decl_wf amap' cd
    end.
Proof.
  intro Hst. unfold c_get_compiled. rewrite cache_find_eq.
  destruct (PositiveMap.find (hash_name n) (cs_decl_cache st)) as [bucket|] eqn:Fb.
  - destruct (c_decl_bucket_find n bucket) as [cd|] eqn:Fcd.
    + pose proof (c_decl_bucket_find_in Fcd) as Hin.
      destruct (css_decl Hst Fb Hin) as [Hd Hw].
      exists (Some cd), amap; cbn beta iota; split_conj; try reflexivity; try assumption; apply amap_extends_refl.
    + rewrite (css_lookup Hst).
      destruct (find_decl n env) as [d|] eqn:Fd.
      * pose proof (c_compile_decl_hc_sound lookup env nat_r str_r d (css_hc Hst)) as Hc.
        destruct (c_compile_decl_hc lookup env nat_r str_r d (cs_hc st)) as [cd hc'].
        destruct Hc as [a' [Hext [Hhc' [Hdecl Hwcd]]]].
        pose proof (CStateSound_set_hc Hst Hext Hhc') as Hst1.
        exists (Some cd), a'; cbn beta iota; split_conj; try reflexivity; try assumption; try (rewrite Hdecl; reflexivity).
        constructor; simpl;
          try exact (css_env_sound Hst1);
          try exact (css_lookup Hst1);
          try exact (css_nat_r Hst1);
          try exact (css_str_r Hst1);
          try exact (css_bool_r Hst1);
          try exact (css_hc Hst1);
          try exact (css_cmap_empty Hst1);
          try exact (css_cmap_fresh Hst1);
          try exact (css_cmap_next_ge2 Hst1);
          try exact (css_cmap_valid Hst1);
          try exact (css_ctx_trie Hst1);
          try exact (css_whnf Hst1);
          try exact (css_infer_chk Hst1);
          try exact (css_infer_nochk Hst1);
          try exact (css_defeq Hst1);
          try exact (css_equiv Hst1);
          try exact (css_val Hst1);
          try exact (css_lsubst Hst1).
        intros h1 b1 n1 cd1 Hf1 Hin1.
        destruct (Pos.eq_dec h1 (hash_name n)) as [->|Hne].
        -- rewrite PositiveMap.gss in Hf1; inversion Hf1; subst b1.
           destruct Hin1 as [Heq1|Hin_old].
           ++ inversion Heq1; subst n1 cd1; split; [rewrite Hdecl; exact Fd | exact Hwcd].
           ++ exact (css_decl Hst1 Fb Hin_old).
        -- rewrite PositiveMap.gso in Hf1 by congruence. exact (css_decl Hst1 Hf1 Hin1).
      * exists None, amap; cbn beta iota; split_conj; try reflexivity; try assumption; apply amap_extends_refl.
  - rewrite (css_lookup Hst).
    destruct (find_decl n env) as [d|] eqn:Fd.
    + pose proof (c_compile_decl_hc_sound lookup env nat_r str_r d (css_hc Hst)) as Hc.
      destruct (c_compile_decl_hc lookup env nat_r str_r d (cs_hc st)) as [cd hc'].
      destruct Hc as [a' [Hext [Hhc' [Hdecl Hwcd]]]].
      pose proof (CStateSound_set_hc Hst Hext Hhc') as Hst1.
      exists (Some cd), a'; cbn beta iota; split_conj; try reflexivity; try assumption; try (rewrite Hdecl; reflexivity).
      constructor; simpl;
        try exact (css_env_sound Hst1);
        try exact (css_lookup Hst1);
        try exact (css_nat_r Hst1);
        try exact (css_str_r Hst1);
        try exact (css_bool_r Hst1);
        try exact (css_hc Hst1);
        try exact (css_cmap_empty Hst1);
        try exact (css_cmap_fresh Hst1);
        try exact (css_cmap_next_ge2 Hst1);
        try exact (css_cmap_valid Hst1);
        try exact (css_ctx_trie Hst1);
        try exact (css_whnf Hst1);
        try exact (css_infer_chk Hst1);
        try exact (css_infer_nochk Hst1);
        try exact (css_defeq Hst1);
        try exact (css_equiv Hst1);
        try exact (css_val Hst1);
        try exact (css_lsubst Hst1).
      intros h1 b1 n1 cd1 Hf1 Hin1.
      destruct (Pos.eq_dec h1 (hash_name n)) as [->|Hne].
      * rewrite PositiveMap.gss in Hf1; inversion Hf1; subst b1.
        destruct Hin1 as [Heq1|[]]. inversion Heq1; subst n1 cd1.
        split; [rewrite Hdecl; exact Fd | exact Hwcd].
      * rewrite PositiveMap.gso in Hf1 by congruence. exact (css_decl Hst1 Hf1 Hin1).
    + exists None, amap; cbn beta iota; split_conj; try reflexivity; try assumption; apply amap_extends_refl.
Qed.

Lemma c_get_compiled_val_sound env venv ps lookup nat_r str_r bool_r amap cmap st d :
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  find_decl (decl_name d) env = Some d ->
  let '(res, st') := c_get_compiled_val nat_r str_r d st in
  exists opt amap',
    res = Accept opt /\
    amap_extends amap amap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap st' /\
    match opt with
    | None => decl_value d = None
    | Some vc => exists v, decl_value d = Some v /\ c_wf amap' vc /\ expr_eqb (c_erase vc) v = true
    end.
Proof.
  intros Hst Hfd. unfold c_get_compiled_val.
  destruct (decl_value d) as [v|] eqn:Hv.
  - rewrite cache_find_eq.
    destruct (PositiveMap.find (hash_name (decl_name d)) (cs_val_cache st)) as [bucket|] eqn:Fb.
    + destruct (c_val_bucket_find (decl_name d) bucket) as [vc|] eqn:Fvc.
      * pose proof (c_val_bucket_find_in Fvc) as Hin.
        destruct (css_val Hst Fb Hin) as [d0 [v0 [Hd0 [Hv0 [Hwvc Heqv]]]]].
        rewrite Hfd in Hd0; inversion Hd0; subst d0.
        rewrite Hv in Hv0; inversion Hv0; subst v0.
        exists (Some vc), amap; cbn beta iota; split_conj; try reflexivity; try assumption; try apply amap_extends_refl.
        exists v; split_conj; try reflexivity; assumption.
      * pose proof (hc_of_expr_sound nat_r str_r v (css_hc Hst)) as Hvc.
        destruct (hc_of_expr nat_r str_r v (cs_hc st)) as [vc hc'].
        destruct Hvc as [a' [Hext [Hhc' [Heqv Hwvc]]]].
        pose proof (CStateSound_set_hc Hst Hext Hhc') as Hst1.
        exists (Some vc), a'; cbn beta iota; split_conj; try reflexivity; try assumption; [| exists v; split_conj; try reflexivity; assumption].
        constructor; simpl;
          try exact (css_env_sound Hst1);
          try exact (css_lookup Hst1);
          try exact (css_nat_r Hst1);
          try exact (css_str_r Hst1);
          try exact (css_bool_r Hst1);
          try exact (css_hc Hst1);
          try exact (css_cmap_empty Hst1);
          try exact (css_cmap_fresh Hst1);
          try exact (css_cmap_next_ge2 Hst1);
          try exact (css_cmap_valid Hst1);
          try exact (css_ctx_trie Hst1);
          try exact (css_whnf Hst1);
          try exact (css_infer_chk Hst1);
          try exact (css_infer_nochk Hst1);
          try exact (css_defeq Hst1);
          try exact (css_equiv Hst1);
          try exact (css_decl Hst1);
          try exact (css_lsubst Hst1).
        intros h1 b1 n1 vc1 Hf1 Hin1.
        destruct (Pos.eq_dec h1 (hash_name (decl_name d))) as [->|Hne].
        -- rewrite PositiveMap.gss in Hf1; inversion Hf1; subst b1.
           destruct Hin1 as [Heq1|Hin_old].
           ++ inversion Heq1; subst n1 vc1. exists d, v; split_conj; assumption.
           ++ exact (css_val Hst1 Fb Hin_old).
        -- rewrite PositiveMap.gso in Hf1 by congruence. exact (css_val Hst1 Hf1 Hin1).
    + pose proof (hc_of_expr_sound nat_r str_r v (css_hc Hst)) as Hvc.
      destruct (hc_of_expr nat_r str_r v (cs_hc st)) as [vc hc'].
      destruct Hvc as [a' [Hext [Hhc' [Heqv Hwvc]]]].
      pose proof (CStateSound_set_hc Hst Hext Hhc') as Hst1.
      exists (Some vc), a'; cbn beta iota; split_conj; try reflexivity; try assumption; [| exists v; split_conj; try reflexivity; assumption].
      constructor; simpl;
        try exact (css_env_sound Hst1);
        try exact (css_lookup Hst1);
        try exact (css_nat_r Hst1);
        try exact (css_str_r Hst1);
        try exact (css_bool_r Hst1);
        try exact (css_hc Hst1);
        try exact (css_cmap_empty Hst1);
        try exact (css_cmap_fresh Hst1);
        try exact (css_cmap_next_ge2 Hst1);
        try exact (css_cmap_valid Hst1);
        try exact (css_ctx_trie Hst1);
        try exact (css_whnf Hst1);
        try exact (css_infer_chk Hst1);
        try exact (css_infer_nochk Hst1);
        try exact (css_defeq Hst1);
        try exact (css_equiv Hst1);
        try exact (css_decl Hst1);
        try exact (css_lsubst Hst1).
      intros h1 b1 n1 vc1 Hf1 Hin1.
      destruct (Pos.eq_dec h1 (hash_name (decl_name d))) as [->|Hne].
      * rewrite PositiveMap.gss in Hf1; inversion Hf1; subst b1.
        destruct Hin1 as [Heq1|[]]. inversion Heq1; subst n1 vc1. exists d, v; split_conj; assumption.
      * rewrite PositiveMap.gso in Hf1 by congruence. exact (css_val Hst1 Hf1 Hin1).
  - exists None, amap; cbn beta iota; split_conj; try reflexivity; try assumption; apply amap_extends_refl.
Qed.

Lemma c_get_constant_sound env venv ps lookup nat_r str_r bool_r amap cmap st n us :
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  let '(res, st') := c_get_constant lookup env nat_r str_r ps n us st in
  exists amap',
    amap_extends amap amap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap st' /\
    forall cd, res = Accept cd ->
      Checker.get_constant env ps n us = Accept (cd_decl cd) /\
      compiled_decl_wf amap' cd.
Proof.
  intro Hst. unfold c_get_constant, c_bind, c_pure, c_ret.
  pose proof (c_get_compiled_sound n Hst) as Hgc.
  destruct (c_get_compiled lookup env nat_r str_r n st) as [r1 st1].
  destruct Hgc as [opt [a1 [Hr1 [Hext1 [Hst1 Hopt]]]]].
  subst r1. destruct opt as [cd|].
  - destruct Hopt as [Hfd Hwcd].
    unfold Checker.get_constant. rewrite Hfd.
    destruct (decl_kind_of (cd_decl cd)) eqn:Hk;
      try (exists a1; split_conj; try assumption; intros cd0 H; discriminate).
    all: destruct (require (Nat.eqb (List.length (decl_params (cd_decl cd))) (List.length us)) UniverseArity)
           as [[]| |]; simpl;
           try (exists a1; split_conj; try assumption; intros cd0 H; discriminate);
           destruct (check_levels ps us) as [[]| |]; simpl;
           try (exists a1; split_conj; try assumption; intros cd0 H; discriminate);
           exists a1; split_conj; try assumption; intros cd0 H; inversion H; subst cd0; split; [reflexivity | exact Hwcd].
  - exists a1; split_conj; try assumption; intros cd0 H; discriminate.
Qed.

Lemma c_find_compiled_rule_sound amap cd info cn nf rhs_c :
  decl_kind_of (cd_decl cd) = DRecursor info ->
  compiled_decl_wf amap cd ->
  c_find_compiled_rule cn (cd_rules cd) = Some (nf, rhs_c) ->
  exists r,
    Checker.core_find_rule cn (rec_rules info) = Some r /\
    nf = rule_nfields r /\
    c_wf amap rhs_c /\
    expr_eqb (c_erase rhs_c) (rule_rhs r) = true.
Proof.
  intros Hk [_ [_ Hrk]]. rewrite Hk in Hrk. destruct Hrk as [_ Hfa].
  induction Hfa as [|[[cn' nf'] rc'] r rest1 rest2 [H1 [H2 [H3 H4]]] Hrest IH]; simpl; intro H; [discriminate |].
  subst cn' nf'.
  destruct (name_eqb (rule_ctor r) cn) eqn:E.
  - inversion H; subst. apply name_eqb_eq in E; subst.
    exists r; split_conj; [simpl; rewrite name_eqb_refl; reflexivity | reflexivity | exact H3 | exact H4].
  - destruct (IH H) as [r0 [Hr0 [Hnf [Hw0 Heq0]]]].
    exists r0; split_conj;
      [ simpl; destruct (name_eqb cn (rule_ctor r)) eqn:E2;
        [apply name_eqb_eq in E2; subst; rewrite name_eqb_refl in E; discriminate | exact Hr0]
      | exact Hnf | exact Hw0 | exact Heq0 ].
Qed.


(* ========================================================================= *)
(* 6. Cached Kernel Operations & `CMethodsSound` (Part 3a: Helpers & WHNF)   *)
(* ========================================================================= *)

(* --- 6.1 Monadic & Cached-to-Core Helpers --- *)

Lemma VTrTopCtx_same_ctx env venv ps k g g2 L2 L0 :
  VTrTopCtx env venv ps k g g2 L2 ->
  VTrCtx env venv ps g2 L0 ->
  VTrTopCtx env venv ps k g g2 L0.
Proof.
  intros [H1 [H2 [H3 [H4 _]]]] H0. unfold VTrTopCtx; split_conj; assumption.
Qed.

Lemma find_decl_name env n d : find_decl n env = Some d -> decl_name d = n.
Proof.
  induction env as [|d0 rest IH]; simpl; intro H; [discriminate |].
  destruct (name_eqb n (decl_name d0)) eqn:E.
  - apply name_eqb_eq in E; inversion H; subst; reflexivity.
  - exact (IH H).
Qed.

Lemma core_spine_core_apps_acc args : forall head acc,
  (forall f a, head <> EApp f a) ->
  Checker.core_spine (core_apps head args) acc = (head, args ++ acc).
Proof.
  induction args as [|x xs IH]; intros head acc Hna; simpl.
  - destruct head; try reflexivity. exfalso; eapply Hna; reflexivity.
  - assert (Hstep : forall l e a0, Checker.core_spine (core_apps e l) a0 = Checker.core_spine e (l ++ a0)).
    { induction l as [|y ys IHy]; intros e0 a0; simpl; [reflexivity | rewrite IHy; reflexivity]. }
    rewrite Hstep; simpl.
    destruct head; try reflexivity. exfalso; eapply Hna; reflexivity.
Qed.

Lemma core_spine_core_apps_non_app head args :
  (forall f a, head <> EApp f a) ->
  Checker.core_spine (core_apps head args) [] = (head, args).
Proof.
  intro Hna. rewrite core_spine_core_apps_acc by exact Hna. rewrite app_nil_r; reflexivity.
Qed.

Lemma expr_scoped_app_inv k f a :
  expr_scoped k (EApp f a) -> expr_scoped k f /\ expr_scoped k a.
Proof.
  intros [Hr Hf]; simpl in Hr, Hf. apply orb_false_iff in Hf as [Hff Hfa].
  split; split; [lia | exact Hff | lia | exact Hfa].
Qed.

Lemma c_tag_dag_erase id e : c_erase (c_tag_dag id e) = c_erase e.
Proof. destruct e; reflexivity. Qed.

Lemma c_id_op_sound {A} env venv ps lookup nat_r str_r bool_r amap cmap st
    (f : positive -> A * positive) (P : (positive -> option expr) -> A -> Prop) :
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  (forall nid, amap_fresh_bound amap nid ->
     let '(x, nid') := f nid in
     exists amap', amap_extends amap amap' /\ amap_fresh_bound amap' nid' /\
       Pos.le nid nid' /\ P amap' x) ->
  let '(res, st') := c_id_op f st in
  exists x amap',
    res = Accept x /\
    amap_extends amap amap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap st' /\
    P amap' x.
Proof.
  intros Hst Hf. unfold c_id_op.
  specialize (Hf (hc_next_id (cs_hc st)) (hcw_fresh (css_hc Hst))).
  destruct (f (hc_next_id (cs_hc st))) as [x nid'].
  destruct Hf as [a' [Hext [Hfr' [Hle HP]]]].
  pose proof (hc_wf_set_next_id (css_hc Hst) Hext Hfr' Hle) as Hhc'.
  exists x, a'; split_conj;
    [reflexivity | exact Hext | exact (CStateSound_set_hc Hst Hext Hhc') | exact HP].
Qed.

Lemma c_id_op_tag_sound env venv ps lookup nat_r str_r bool_r amap cmap st e :
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_wf amap e ->
  let '(res, st') := c_id_op (fun nid => (c_tag_dag nid e, Pos.succ nid)) st in
  exists r amap',
    res = Accept r /\
    amap_extends amap amap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap st' /\
    c_wf amap' r /\
    c_erase r = c_erase e.
Proof.
  intros Hst Hwe.
  eapply c_id_op_sound with (P := fun a' r => c_wf a' r /\ c_erase r = c_erase e); [exact Hst |].
  intros nid Hfr.
  set (a' := amap_set amap nid (c_erase e)).
  assert (Hext : amap_extends amap a') by (apply amap_set_extends, amap_fresh_none; exact Hfr).
  assert (Hfr' : amap_fresh_bound a' (Pos.succ nid)) by (apply amap_fresh_set; exact Hfr).
  exists a'; split_conj; [exact Hext | exact Hfr' | lia | | apply c_tag_dag_erase].
  eapply c_wf_tag_dag; [exact (c_wf_mono Hext Hwe) | apply amap_set_eq | apply expr_eqb_refl].
Qed.

Lemma c_hc_op_intern_ce_sound env venv ps lookup nat_r str_r bool_r amap cmap st e :
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_wf amap e ->
  let '(res, st') := c_hc_op (hc_intern_ce e) st in
  exists r amap',
    res = Accept r /\
    amap_extends amap amap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap st' /\
    c_wf amap' r /\
    expr_eqb (c_erase r) (c_erase e) = true.
Proof.
  intros Hst Hwe. unfold c_hc_op, hc_intern_ce.
  pose proof (hc_intern_sound (css_hc Hst) Hwe) as Hi.
  destruct (hc_intern e (cs_hc st)) as [[e' id] hc'].
  destruct Hi as [a' [e0 [Hext [Hhc' [_ [_ [Heq [_ Hwe']]]]]]]].
  exists e', a'; split_conj;
    [reflexivity | exact Hext | exact (CStateSound_set_hc Hst Hext Hhc') | exact Hwe' | exact Heq].
Qed.

Lemma c_nat_value_erase e : c_nat_value e = Checker.core_nat_value (c_erase e).
Proof. destruct e; simpl; reflexivity. Qed.

Lemma c_nat_constructor_wf amap n :
  c_wf amap (c_nat_constructor n) /\
  c_erase (c_nat_constructor n) = Checker.core_nat_constructor n.
Proof.
  unfold c_nat_constructor, Checker.core_nat_constructor.
  destruct n.
  - split; [apply c_wf_mk_cconst | reflexivity].
  - split; [apply c_wf_mk_capp; [apply c_wf_mk_cconst | apply c_wf_mk_cnat] | reflexivity].
Qed.

Lemma c_char_expr_wf amap code :
  c_wf amap (c_char_expr code) /\
  c_erase (c_char_expr code) = EApp (EConst core_char_of_nat []) (ELit (LitNat code)).
Proof.
  unfold c_char_expr.
  split; [apply c_wf_mk_capp; [apply c_wf_mk_cconst | apply c_wf_mk_cnat] | reflexivity].
Qed.

Lemma c_char_list_wf amap codes :
  c_wf amap (c_char_list codes) /\
  c_erase (c_char_list codes) = Checker.core_char_list codes.
Proof.
  induction codes as [|c rest IH]; cbn [c_char_list Checker.core_char_list]; cbv zeta.
  - split; [apply c_wf_mk_capp; apply c_wf_mk_cconst | reflexivity].
  - destruct IH as [W E]. destruct (c_char_expr_wf amap c) as [Wc Ec].
    split.
    + apply c_apps_wf; [apply c_wf_mk_cconst |].
      apply Forall_cons; [apply c_wf_mk_cconst | apply Forall_cons; [exact Wc | apply Forall_cons; [exact W | apply Forall_nil]]].
    + rewrite c_apps_erase; simpl; rewrite E; reflexivity.
Qed.

Lemma c_expand_string_wf amap s ce :
  c_expand_string s = Accept ce ->
  c_wf amap ce /\ Checker.core_expand_string s = Accept (c_erase ce).
Proof.
  unfold c_expand_string, Checker.core_expand_string.
  destruct (core_utf8 s) as [codes|]; intro H; [|discriminate].
  inversion H; subst ce.
  destruct (c_char_list_wf amap codes) as [W E].
  split; [apply c_wf_mk_capp; [apply c_wf_mk_cconst | exact W] | simpl; rewrite E; reflexivity].
Qed.

Lemma c_core_inductive_eq lookup env n :
  (forall m, lookup m = find_decl m env) ->
  Accessor.core_inductive (fun m _ => lookup m) env n = Checker.core_inductive env n.
Proof. intro H. unfold Accessor.core_inductive, Checker.core_inductive. rewrite H. reflexivity. Qed.

Lemma c_core_constructor_eq lookup env n :
  (forall m, lookup m = find_decl m env) ->
  Accessor.core_constructor (fun m _ => lookup m) env n = Checker.core_constructor env n.
Proof. intro H. unfold Accessor.core_constructor, Checker.core_constructor. rewrite H. reflexivity. Qed.

Lemma c_core_structure_eq lookup env n :
  (forall m, lookup m = find_decl m env) ->
  Accessor.core_structure (fun m _ => lookup m) env n = Checker.core_structure env n.
Proof. intro H. unfold Accessor.core_structure, Checker.core_structure. rewrite c_core_inductive_eq by exact H. reflexivity. Qed.

Lemma Forall_firstn {A : Type} (P : A -> Prop) n l :
  Forall P l -> Forall P (firstn n l).
Proof.
  revert n. induction l as [|x xs IH]; intros [|n] H; simpl; [constructor | constructor | constructor |].
  inversion H; subst; constructor; [assumption | apply IH; assumption].
Qed.

Lemma Forall_skipn {A : Type} (P : A -> Prop) n l :
  Forall P l -> Forall P (skipn n l).
Proof.
  revert n. induction l as [|x xs IH]; intros [|n] H; simpl; [constructor | constructor | exact H |].
  inversion H; subst; apply IH; assumption.
Qed.

Lemma map_skipn {A B : Type} (f : A -> B) n l :
  map f (skipn n l) = skipn n (map f l).
Proof.
  revert n. induction l as [|x xs IH]; intros [|n]; simpl; [reflexivity | reflexivity | reflexivity | apply IH].
Qed.

Lemma c_make_structure_wf lookup env amap owner us params val cand :
  (forall n, lookup n = find_decl n env) ->
  Forall (c_wf amap) params ->
  c_wf amap val ->
  c_make_structure lookup env owner us params val = Some cand ->
  c_wf amap cand /\
  Checker.core_make_structure env owner us (map c_erase params) (c_erase val) = Some (c_erase cand).
Proof.
  intros Hlk Hwp Hwv Hms.
  unfold c_make_structure, Checker.core_make_structure in *.
  rewrite (c_core_inductive_eq owner Hlk) in Hms.
  destruct (Checker.core_inductive env owner) as [info|]; [|discriminate].
  destruct (ind_ctors info) as [|ctor [|? ?]]; try discriminate.
  rewrite (c_core_constructor_eq ctor Hlk) in Hms.
  destruct (Checker.core_constructor env ctor) as [c|]; [|discriminate].
  inversion Hms; subst cand; clear Hms.
  assert (Hfields : forall count idx,
    Forall (c_wf amap)
      ((fix fields (index cnt : nat) : list cexpr :=
          match cnt with 0 => [] | S cnt => mk_cproj owner index val :: fields (S index) cnt end) idx count) /\
    map c_erase
      ((fix fields (index cnt : nat) : list cexpr :=
          match cnt with 0 => [] | S cnt => mk_cproj owner index val :: fields (S index) cnt end) idx count) =
      map (fun i => EProj owner i (c_erase val)) (seq idx count)).
  { induction count as [|cnt IH]; intro idx; simpl; [split; [constructor | reflexivity] |].
    destruct (IH (S idx)) as [Wf Ef].
    split; [constructor; [apply c_wf_mk_cproj; exact Hwv | exact Wf] | rewrite Ef; reflexivity]. }
  destruct (Hfields (ctor_num_fields c) 0) as [Wfs Efs].
  split.
  - apply c_apps_wf; [apply c_wf_mk_cconst |].
    apply Forall_app; split; [apply Forall_firstn; exact Hwp | exact Wfs].
  - rewrite c_apps_erase, map_app, firstn_map, Efs. reflexivity.
Qed.

Lemma c_reduce_proj_core_wf lookup env amap idx e res :
  (forall n, lookup n = find_decl n env) ->
  c_wf amap e ->
  c_reduce_proj_core lookup env idx e = Some res ->
  c_wf amap res /\
  Checker.core_reduce_proj_core env idx (c_erase e) = Some (c_erase res).
Proof.
  intros Hlk Hwe Hrp. unfold c_reduce_proj_core, Checker.core_reduce_proj_core in *.
  pose proof (c_spine_erase e []) as He.
  pose proof (c_spine_wf Hwe (Forall_nil _)) as Hw.
  destruct (c_spine e []) as [head args] eqn:Esp.
  simpl in He.
  destruct head as [| | | |? cn cus| | | | | | |]; try discriminate.
  rewrite (c_core_constructor_eq cn Hlk) in Hrp.
  destruct (Checker.core_constructor env cn) as [ci|] eqn:Hci; [|discriminate].
  destruct ((idx <? ctor_num_fields ci) &&
            Nat.eqb (List.length args) (ctor_num_params ci + ctor_num_fields ci)) eqn:Hchk;
    [|discriminate].
  destruct Hw as [_ Hwa].
  assert (Hsp_eq : Checker.core_spine (c_erase e) [] = (EConst cn cus, map c_erase args)).
  { rewrite <- He. apply core_spine_core_apps_non_app. intros f a H; discriminate. }
  rewrite Hsp_eq, Hci, length_map, Hchk.
  split.
  - exact (proj1 (Forall_forall _ _) Hwa res (nth_error_In _ _ Hrp)).
  - rewrite nth_error_map, Hrp. reflexivity.
Qed.

Lemma c_occurs_eq amap target e :
  c_wf amap e ->
  c_occurs target e = Checker.core_occurs target (c_erase e).
Proof.
  assert (Hnoop : forall x t, required_depth x <= t -> Checker.core_occurs t x = false).
  { induction x; intros t Hle; simpl in *; try reflexivity;
      try (destruct (Nat.eqb_spec n t); [lia | reflexivity]);
      try (rewrite IHx1, IHx2 by lia; reflexivity);
      try (rewrite IHx1, IHx2, IHx3 by lia; reflexivity);
      try (apply IHx; exact Hle). }
  revert target.
  induction e; intros target [Hl [Hf [Hp Hd]]];
    pose proof (c_lbr_wf_eq Hl) as Hl_eq;
    cbn [c_occurs]; unfold ce_lbr; cbn [c_meta] in Hl_eq |- *; rewrite Hl_eq;
    match goal with
    | |- (if (?d <=? ?t) then _ else _) = _ =>
        destruct (Nat.leb_spec d t) as [Hle|Hgt];
        [symmetry; apply Hnoop; exact Hle |]
    end;
    cbn [c_erase Checker.core_occurs]; try reflexivity.
  - (* CApp *) destruct Hl as [_ [Hl1 Hl2]], Hf as [_ [Hf1 Hf2]], Hp as [_ [Hp1 Hp2]], Hd as [_ [Hd1 Hd2]].
    rewrite (IHe1 target), (IHe2 target); try reflexivity; repeat split; assumption.
  - (* CLam *) destruct Hl as [_ [Hl1 Hl2]], Hf as [_ [Hf1 Hf2]], Hp as [_ [Hp1 Hp2]], Hd as [_ [Hd1 Hd2]].
    rewrite (IHe1 target), (IHe2 (S target)); try reflexivity; repeat split; assumption.
  - (* CPi *) destruct Hl as [_ [Hl1 Hl2]], Hf as [_ [Hf1 Hf2]], Hp as [_ [Hp1 Hp2]], Hd as [_ [Hd1 Hd2]].
    rewrite (IHe1 target), (IHe2 (S target)); try reflexivity; repeat split; assumption.
  - (* CLet *) destruct Hl as [_ [Hl1 [Hl2 Hl3]]], Hf as [_ [Hf1 [Hf2 Hf3]]],
                        Hp as [_ [Hp1 [Hp2 Hp3]]], Hd as [_ [Hd1 [Hd2 Hd3]]].
    rewrite (IHe1 target), (IHe2 target), (IHe3 (S target)); try reflexivity; repeat split; assumption.
  - (* CProj *) destruct Hl as [_ Hl1], Hf as [_ Hf1], Hp as [_ Hp1], Hd as [_ Hd1].
    apply IHe; repeat split; assumption.
  - (* CMData *) destruct Hl as [_ Hl1], Hf as [_ Hf1], Hp as [_ Hp1], Hd as [_ Hd1].
    apply IHe; repeat split; assumption.
Qed.

Lemma c_reduce_native_none e r : c_reduce_native e = Accept (Some r) -> False.
Proof.
  unfold c_reduce_native.
  destruct (fst (c_spine e [])); try discriminate.
  destruct (name_eqb n core_reduce_bool_name || name_eqb n core_reduce_nat_name); discriminate.
Qed.

Lemma c_is_true_erase e : c_is_true e = Checker.core_is_true (c_erase e).
Proof. destruct e; simpl; reflexivity. Qed.

Lemma c_is_false_erase e :
  c_is_false e = match c_erase e with EConst n [] => name_eqb n core_false_name | _ => false end.
Proof. destruct e; simpl; reflexivity. Qed.

Lemma c_binary_nat_wf bool_r env {amap} fuel op a b ce :
  bool_r = Checker.core_bool_ready env ->
  c_binary_nat bool_r fuel op a b = Accept (Some ce) ->
  c_wf amap ce /\
  expr_scoped 0 (c_erase ce) /\
  Checker.core_binary_nat fuel env op a b = Accept (Some (c_erase ce)).
Proof.
  intros Hbr Hb. unfold c_binary_nat, Checker.core_binary_nat in *.
  rewrite <- Hbr.
  destruct op; try discriminate;
    try (inversion Hb; subst ce; split_conj;
         [apply c_wf_mk_cnat | split; [simpl; lia | reflexivity] | reflexivity]).
  - destruct (b <=? core_pow_max_exp)%N; [|discriminate].
    inversion Hb; subst ce; split_conj;
      [apply c_wf_mk_cnat | split; [simpl; lia | reflexivity] | reflexivity].
  - destruct bool_r; [|discriminate].
    inversion Hb; subst ce; split_conj;
      [apply c_wf_mk_cconst | split; [simpl; lia | reflexivity] | reflexivity].
  - destruct bool_r; [|discriminate].
    inversion Hb; subst ce; split_conj;
      [apply c_wf_mk_cconst | split; [simpl; lia | reflexivity] | reflexivity].
  - destruct (b <=? core_pow_max_exp)%N; [|discriminate].
    inversion Hb; subst ce; split_conj;
      [apply c_wf_mk_cnat | split; [simpl; lia | reflexivity] | reflexivity].
  - destruct (core_shiftr a b) as [v|]; [|discriminate].
    inversion Hb; subst ce; split_conj;
      [apply c_wf_mk_cnat | split; [simpl; lia | reflexivity] | reflexivity].
Qed.

Lemma expr_scoped_decl_type env venv n d :
  VEnvSound env venv ->
  find_decl n env = Some d ->
  match decl_kind_of d with DUnsupported | DUnsafe _ | DPartial => False | _ => True end ->
  expr_scoped 0 (decl_type d).
Proof.
  intros Hves Hfd Hk.
  pose proof (ves_constants Hves Hfd) as Hc.
  destruct (decl_kind_of d); try contradiction;
    destruct Hc as [ci [_ [_ [Htr _]]]]; exact (expr_scoped_VTrExpr Htr eq_refl).
Qed.

Lemma expr_scoped_decl_value env venv n d val :
  VEnvSound env venv ->
  find_decl n env = Some d ->
  match decl_kind_of d with DDefinition | DTheorem | DPrimitive _ => True | _ => False end ->
  decl_value d = Some val ->
  expr_scoped 0 val.
Proof.
  intros Hves Hfd Hk Hv.
  destruct (ves_delta Hves Hfd Hk Hv) as [_ [val' [_ [_ [Htr _]]]]].
  exact (expr_scoped_VTrExpr Htr eq_refl).
Qed.

Lemma expr_scoped_rule_rhs env venv rname d info rule :
  VEnvSound env venv ->
  find_decl rname env = Some d ->
  decl_kind_of d = DRecursor info ->
  In rule (rec_rules info) ->
  expr_scoped 0 (rule_rhs rule).
Proof.
  intros Hves Hfd Hk Hin.
  destruct (ves_recursor_rhs Hves Hfd Hk Hin) as [rhs_v Htr].
  exact (expr_scoped_VTrExpr Htr eq_refl).
Qed.

Lemma expr_scoped_core_make_structure env k owner us args val cand :
  Forall (expr_scoped k) args ->
  expr_scoped k val ->
  Checker.core_make_structure env owner us args val = Some cand ->
  expr_scoped k cand.
Proof.
  intros Ha Hv Hms. unfold Checker.core_make_structure in Hms.
  destruct (Checker.core_inductive env owner) as [info|]; [|discriminate].
  destruct (ind_ctors info) as [|ctor [|? ?]]; try discriminate.
  destruct (Checker.core_constructor env ctor) as [c|]; [|discriminate].
  inversion Hms; subst cand; clear Hms.
  apply expr_scoped_core_apps; [split; [simpl; lia | reflexivity] |].
  apply Forall_app; split; [apply Forall_firstn; exact Ha |].
  apply Forall_map. apply Forall_forall. intros ? _. exact Hv.
Qed.

Lemma expr_scoped_core_reduce_proj_core env k idx e res :
  expr_scoped k e ->
  Checker.core_reduce_proj_core env idx e = Some res ->
  expr_scoped k res.
Proof.
  intros He Hrp. unfold Checker.core_reduce_proj_core in Hrp.
  pose proof (core_spine_core_apps e []) as Hsp.
  destruct (Checker.core_spine e []) as [head args] eqn:Esp. simpl in Hsp.
  rewrite <- Hsp in He.
  destruct (expr_scoped_core_apps_inv He) as [_ Hargs].
  destruct head; try discriminate.
  destruct (Checker.core_constructor env n) as [ci|]; [|discriminate].
  destruct ((idx <? ctor_num_fields ci) &&
            Nat.eqb (List.length args) (ctor_num_params ci + ctor_num_fields ci)); [|discriminate].
  exact (proj1 (Forall_forall _ _) Hargs res (nth_error_In _ _ Hrp)).
Qed.

(* --- 6.2 `ExprWT`, `CMethodsSound`, and Method Combinators --- *)

Definition ExprWT (env : environment) (venv : VEnv) (ps : list name)
    (g : context) (e : expr) : Prop :=
  forall L, VTrCtx env venv ps g L -> exists e', VTrExpr env venv ps L e e'.

Lemma ExprWT_alpha env venv ps g1 g2 e1 e2 :
  ctx_alpha_eq g1 g2 ->
  expr_eqb e1 e2 = true ->
  ExprWT env venv ps g1 e1 ->
  ExprWT env venv ps g2 e2.
Proof.
  intros Hg He Hwt L Hctx.
  destruct (Hwt L (VTrCtx_alpha_eq (ctx_alpha_eq_sym Hg) Hctx)) as [e' He'].
  exists e'. eapply VTrExpr_expr_eqb_transfer; [exact He | exact He'].
Qed.

Lemma ExprWT_whnf env venv ps g e r :
  free_context g = [] ->
  WhnfSound env venv ps g e r ->
  ExprWT env venv ps g e ->
  ExprWT env venv ps g r.
Proof.
  intros Hfg Hw Hwt L Hctx.
  destruct (Hwt L Hctx) as [e' He'].
  pose proof (ctx_top_closed_full Hfg Hctx) as Htc.
  pose proof (VTrTopCtx_full Hfg Hctx) as Htop.
  assert (Hsc : expr_scoped (List.length (bound_context g)) e).
  { destruct Hctx as [Htf Htb].
    assert (Hfr : vl_free L = []) by (rewrite Hfg in Htf; inversion Htf; reflexivity).
    pose proof (expr_scoped_VTrExpr He' Hfr) as Hs.
    rewrite <- (VTrBoundCtx_length Htb) in Hs. exact Hs. }
  destruct (Hw _ g L e' Htc Hsc Htop He') as [_ Hr'].
  exists e'; exact Hr'.
Qed.

Lemma ExprWT_infer_chk env venv ps g e ty :
  free_context g = [] ->
  InferChkSound env venv ps g e ty ->
  ExprWT env venv ps g e /\ ExprWT env venv ps g ty.
Proof.
  intros Hfg [Hsc Hi]. split; intros L Hctx;
    destruct (Hi _ g L (ctx_top_closed_full Hfg Hctx) Hsc (VTrTopCtx_full Hfg Hctx))
      as [_ [e' [ty' [He' [Hty' _]]]]];
    [exists e'; exact He' | exists ty'; exact Hty'].
Qed.

Lemma ExprWT_infer_nochk env venv ps g e ty :
  free_context g = [] ->
  InferNoChkSound env venv ps g e ty ->
  ExprWT env venv ps g e ->
  ExprWT env venv ps g ty.
Proof.
  intros Hfg Hi Hwt L Hctx.
  destruct (Hwt L Hctx) as [e' He'].
  pose proof (ctx_top_closed_full Hfg Hctx) as Htc.
  pose proof (VTrTopCtx_full Hfg Hctx) as Htop.
  assert (Hsc : expr_scoped (List.length (bound_context g)) e).
  { destruct Hctx as [Htf Htb].
    assert (Hfr : vl_free L = []) by (rewrite Hfg in Htf; inversion Htf; reflexivity).
    pose proof (expr_scoped_VTrExpr He' Hfr) as Hs.
    rewrite <- (VTrBoundCtx_length Htb) in Hs. exact Hs. }
  destruct (Hi _ g L e' Htc Hsc Htop He') as [_ [ty' [Hty' _]]].
  exists ty'; exact Hty'.
Qed.

Lemma ExprWT_to_cem_witness env venv ps amap cmap g cid g0 e e0 :
  c_ctx_wf env venv ps amap cmap g ->
  cmap cid = Some g0 ->
  (cid = 1%positive /\ expr_scoped 0 (c_erase e) \/ cid = cc_id g) ->
  expr_eqb (c_erase e) e0 = true ->
  ExprWT env venv ps (c_ctx_erase g) (c_erase e) ->
  cem_node_witness env venv ps cid g0 e0.
Proof.
  intros [Hfr [_ [[g1 [Hcm1 Haeq1]] [L HL]]]] Hcm [[Hcid Hsc0] | Hcid] Heq Hwt.
  - destruct (Hwt L HL) as [e' He'].
    left; split_conj;
      [ exact Hcid
      | eapply expr_scoped_expr_eqb; [exact Heq | exact Hsc0]
      | exists (c_ctx_erase g), L, e'; split_conj;
        [unfold c_ctx_erase; simpl; rewrite Hfr; reflexivity | exact HL | eapply VTrExpr_expr_eqb_transfer; eassumption] ].
  - subst cid. rewrite Hcm1 in Hcm; inversion Hcm; subst g1.
    destruct (Hwt L HL) as [e' He'].
    right; exists L, e'; split;
      [ eapply VTrCtx_alpha_eq; eassumption
      | eapply VTrExpr_expr_eqb_transfer; eassumption ].
Qed.

Lemma VLCtxDefEq_push_let env U L ty1 ty2 val1 val2 :
  VEnvWF env ->
  DefEqInjectivity env ->
  VLCtxWF env U L ->
  VHasType env U (vl_ctx L) val1 ty1 ->
  VHasType env U (vl_ctx L) val2 ty2 ->
  VIsDefEqU env U (vl_ctx L) ty1 ty2 ->
  VIsDefEqU env U (vl_ctx L) val1 val2 ->
  VLCtxDefEq env U (vl_push_let L ty1 val1) (vl_push_let L ty2 val2).
Proof.
  intros Hwf Hinj HwfL Hh1 Hh2 [At Hdt] [Av Hdv].
  pose proof (VLCtxWF_to_VCtxWF HwfL) as HG.
  destruct (VIsDefEq_isType Hwf HG Hh1) as [u Hu].
  destruct (VIsDefEq_uniq_same Hwf Hinj HG Hu Hdt) as [ut Hcut].
  assert (Hdt' : VIsDefEq env U (vl_ctx L) ty1 ty2 (VSort u))
    by (eapply VDF_defeqDF; [exact (VDF_symm Hcut) | exact Hdt]).
  destruct (VIsDefEq_uniq_same Hwf Hinj HG Hh1 Hdv) as [uv Hcuv].
  assert (Hdv' : VIsDefEq env U (vl_ctx L) val1 val2 ty1)
    by (eapply VDF_defeqDF; [exact (VDF_symm Hcuv) | exact Hdv]).
  pose proof (VLCtxDefEq_refl Hwf HwfL) as [Hfn [Hfde Hbde]].
  unfold VLCtxDefEq, vl_push_let; simpl.
  split_conj; [exact Hfn | exact Hfde |].
  eapply VLCtxEntriesDefEq_let; [exact Hbde | exact Hdt' | exact Hdv'].
Qed.

Lemma ExprWT_app_inv env venv ps g f a :
  ExprWT env venv ps g (EApp f a) ->
  ExprWT env venv ps g f /\ ExprWT env venv ps g a.
Proof.
  intro H. split; intros L Hctx; destruct (H L Hctx) as [e' He'];
    destruct (VTrExpr_inv_app He') as [f' [a' [_ [_ [_ [_ [Hf [Ha _]]]]]]]];
    [exists f'; exact Hf | exists a'; exact Ha].
Qed.

Lemma ExprWT_mdata_inv env venv ps g a :
  ExprWT env venv ps g (EMData a) -> ExprWT env venv ps g a.
Proof.
  intros H L Hctx. destruct (H L Hctx) as [e' He'].
  exists e'. exact (VTrExpr_inv_mdata He').
Qed.

Lemma ExprWT_proj_inv env venv ps g owner idx a :
  ExprWT env venv ps g (EProj owner idx a) -> ExprWT env venv ps g a.
Proof.
  intros H L Hctx. destruct (H L Hctx) as [e' He'].
  destruct (VTrExpr_inv_proj He') as [a' [_ [_ [Ha _]]]]. exists a'; exact Ha.
Qed.

Lemma ExprWT_lam_inv env venv ps g nm bi d b :
  VEnvSound env venv ->
  free_context g = [] ->
  ExprWT env venv ps g (ELam nm bi d b) ->
  ExprWT env venv ps g d /\
  (forall L, VTrCtx env venv ps g L -> exists L', VTrCtx env venv ps (push_binding g d None) L') /\
  ExprWT env venv ps (push_binding g d None) b.
Proof.
  intros Hves Hfg Hwt.
  split_conj.
  - intros L Hctx. destruct (Hwt L Hctx) as [e' He'].
    destruct (VTrExpr_inv_lam He') as [A' [_ [_ [HA _]]]]. exists A'; exact HA.
  - intros L Hctx. destruct (Hwt L Hctx) as [e' He'].
    destruct (VTrExpr_inv_lam He') as [A' [_ [His [HA _]]]].
    exists (vl_push_lam L A'). eapply VTrCtx_push_lam; eassumption.
  - intros L' Hctx'.
    destruct L' as [lf lb]. destruct Hctx' as [Htf Htb].
    unfold push_binding in Htf, Htb; simpl in Htf, Htb.
    rewrite Hfg in Htf; inversion Htf; subst lf.
    inversion Htb as [|? ? A0' lb0 Hrest Hd0 His0|]; subst.
    set (L0 := {| vl_free := []; vl_bound := lb0 |}).
    assert (Hctx0 : VTrCtx env venv ps g L0) by (split; [rewrite Hfg; constructor | exact Hrest]).
    destruct (Hwt L0 Hctx0) as [e' He'].
    destruct (VTrExpr_inv_lam He') as [A1' [b1' [[u1 Hu1] [HA1 [Hb1 _]]]]].
    pose proof (VTrCtx_to_VLCtxWF Hctx0) as Hwf0.
    pose proof (VLCtxWF_to_VCtxWF Hwf0) as HG0.
    destruct (VTrExpr_uniq Hves Hwf0 HA1 Hd0) as [TA HdeA].
    destruct (VIsDefEq_uniq_same (ves_wf Hves) (ves_inj Hves) HG0 Hu1 HdeA) as [uA HcA].
    assert (HdeA' : VIsDefEq venv (List.length ps) (vl_ctx L0) A1' A0' (VSort u1))
      by (eapply VDF_defeqDF; [exact (VDF_symm HcA) | exact HdeA]).
    pose proof (VLCtxDefEq_push_lam (ves_wf Hves) Hwf0 HdeA') as Hdeq.
    assert (Hwf1 : VLCtxWF venv (List.length ps) (vl_push_lam L0 A1'))
      by (eapply VTrCtx_to_VLCtxWF, VTrCtx_push_lam; [exact Hctx0 | exact HA1 | exists u1; exact Hu1]).
    assert (Hwf2 : VLCtxWF venv (List.length ps) (vl_push_lam L0 A0'))
      by (eapply VTrCtx_to_VLCtxWF, VTrCtx_push_lam; [exact Hctx0 | exact Hd0 | exact His0]).
    exists b1'. eapply VTrExpr_defeq_ctx; [exact Hves | exact Hwf1 | exact Hwf2 | exact Hdeq | exact Hb1].
Qed.

Lemma ExprWT_pi_inv env venv ps g nm bi d b :
  VEnvSound env venv ->
  free_context g = [] ->
  ExprWT env venv ps g (EPi nm bi d b) ->
  ExprWT env venv ps g d /\
  (forall L, VTrCtx env venv ps g L -> exists L', VTrCtx env venv ps (push_binding g d None) L') /\
  ExprWT env venv ps (push_binding g d None) b.
Proof.
  intros Hves Hfg Hwt.
  split_conj.
  - intros L Hctx. destruct (Hwt L Hctx) as [e' He'].
    destruct (VTrExpr_inv_pi He') as [A' [_ [_ [_ [HA _]]]]]. exists A'; exact HA.
  - intros L Hctx. destruct (Hwt L Hctx) as [e' He'].
    destruct (VTrExpr_inv_pi He') as [A' [_ [His [_ [HA _]]]]].
    exists (vl_push_lam L A'). eapply VTrCtx_push_lam; eassumption.
  - intros L' Hctx'.
    destruct L' as [lf lb]. destruct Hctx' as [Htf Htb].
    unfold push_binding in Htf, Htb; simpl in Htf, Htb.
    rewrite Hfg in Htf; inversion Htf; subst lf.
    inversion Htb as [|? ? A0' lb0 Hrest Hd0 His0|]; subst.
    set (L0 := {| vl_free := []; vl_bound := lb0 |}).
    assert (Hctx0 : VTrCtx env venv ps g L0) by (split; [rewrite Hfg; constructor | exact Hrest]).
    destruct (Hwt L0 Hctx0) as [e' He'].
    destruct (VTrExpr_inv_pi He') as [A1' [B1' [[u1 Hu1] [_ [HA1 [HB1 _]]]]]].
    pose proof (VTrCtx_to_VLCtxWF Hctx0) as Hwf0.
    pose proof (VLCtxWF_to_VCtxWF Hwf0) as HG0.
    destruct (VTrExpr_uniq Hves Hwf0 HA1 Hd0) as [TA HdeA].
    destruct (VIsDefEq_uniq_same (ves_wf Hves) (ves_inj Hves) HG0 Hu1 HdeA) as [uA HcA].
    assert (HdeA' : VIsDefEq venv (List.length ps) (vl_ctx L0) A1' A0' (VSort u1))
      by (eapply VDF_defeqDF; [exact (VDF_symm HcA) | exact HdeA]).
    pose proof (VLCtxDefEq_push_lam (ves_wf Hves) Hwf0 HdeA') as Hdeq.
    assert (Hwf1 : VLCtxWF venv (List.length ps) (vl_push_lam L0 A1'))
      by (eapply VTrCtx_to_VLCtxWF, VTrCtx_push_lam; [exact Hctx0 | exact HA1 | exists u1; exact Hu1]).
    assert (Hwf2 : VLCtxWF venv (List.length ps) (vl_push_lam L0 A0'))
      by (eapply VTrCtx_to_VLCtxWF, VTrCtx_push_lam; [exact Hctx0 | exact Hd0 | exact His0]).
    exists B1'. eapply VTrExpr_defeq_ctx; [exact Hves | exact Hwf1 | exact Hwf2 | exact Hdeq | exact HB1].
Qed.

Lemma ExprWT_let_inv env venv ps g nm ty val body nd :
  VEnvSound env venv ->
  free_context g = [] ->
  ExprWT env venv ps g (ELet nm ty val body nd) ->
  ExprWT env venv ps g ty /\
  ExprWT env venv ps g val /\
  (forall L, VTrCtx env venv ps g L -> exists L', VTrCtx env venv ps (push_binding g ty (Some val)) L') /\
  ExprWT env venv ps (push_binding g ty (Some val)) body.
Proof.
  intros Hves Hfg Hwt.
  split_conj.
  - intros L Hctx. destruct (Hwt L Hctx) as [e' He'].
    destruct (VTrExpr_inv_let He') as [t' [_ [_ [_ [Ht _]]]]]. exists t'; exact Ht.
  - intros L Hctx. destruct (Hwt L Hctx) as [e' He'].
    destruct (VTrExpr_inv_let He') as [_ [v' [_ [_ [_ [Hv _]]]]]]. exists v'; exact Hv.
  - intros L Hctx. destruct (Hwt L Hctx) as [e' He'].
    destruct (VTrExpr_inv_let He') as [t' [v' [_ [Hvt [Ht [Hv _]]]]]].
    exists (vl_push_let L t' v'). eapply VTrCtx_push_let; eassumption.
  - intros L' Hctx'.
    destruct L' as [lf lb]. destruct Hctx' as [Htf Htb].
    unfold push_binding in Htf, Htb; simpl in Htf, Htb.
    rewrite Hfg in Htf; inversion Htf; subst lf.
    inversion Htb as [| |? ? ? t0' v0' lb0 Hrest Ht0 Hv0 Hvt0]; subst.
    set (L0 := {| vl_free := []; vl_bound := lb0 |}).
    assert (Hctx0 : VTrCtx env venv ps g L0) by (split; [rewrite Hfg; constructor | exact Hrest]).
    destruct (Hwt L0 Hctx0) as [e' He'].
    destruct (VTrExpr_inv_let He') as [t1' [v1' [b1' [Hvt1 [Ht1 [Hv1 [Hb1 _]]]]]]].
    pose proof (VTrCtx_to_VLCtxWF Hctx0) as Hwf0.
    pose proof (VTrExpr_uniq Hves Hwf0 Ht1 Ht0) as Heqt.
    pose proof (VTrExpr_uniq Hves Hwf0 Hv1 Hv0) as Heqv.
    pose proof (VLCtxDefEq_push_let (ves_wf Hves) (ves_inj Hves) Hwf0 Hvt1 Hvt0 Heqt Heqv) as Hdeq.
    assert (Hwf1 : VLCtxWF venv (List.length ps) (vl_push_let L0 t1' v1'))
      by (eapply VTrCtx_to_VLCtxWF, VTrCtx_push_let; eassumption).
    assert (Hwf2 : VLCtxWF venv (List.length ps) (vl_push_let L0 t0' v0'))
      by (eapply VTrCtx_to_VLCtxWF, VTrCtx_push_let; eassumption).
    exists b1'. eapply VTrExpr_defeq_ctx; [exact Hves | exact Hwf1 | exact Hwf2 | exact Hdeq | exact Hb1].
Qed.

Record CMethodsSound (env : environment) (venv : VEnv) (ps : list name)
    (lookup : declaration_lookup) (nat_r str_r bool_r : bool)
    (chk : bool) (m : c_methods) : Prop := {
  cms_infer : forall amap cmap st g e ty st',
    CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
    c_ctx_wf env venv ps amap cmap g ->
    c_wf amap e ->
    (chk = true \/ ExprWT env venv ps (c_ctx_erase g) (c_erase e)) ->
    cm_infer m g e st = (Accept ty, st') ->
    exists amap' cmap',
      amap_extends amap amap' /\
      cmap_extends cmap cmap' /\
      CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
      c_wf amap' ty /\
      (chk = true -> InferChkSound env venv ps (c_ctx_erase g) (c_erase e) (c_erase ty)) /\
      InferNoChkSound env venv ps (c_ctx_erase g) (c_erase e) (c_erase ty);
  cms_infer_type : forall amap cmap st g e ty st',
    CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
    c_ctx_wf env venv ps amap cmap g ->
    c_wf amap e ->
    ExprWT env venv ps (c_ctx_erase g) (c_erase e) ->
    cm_infer_type m g e st = (Accept ty, st') ->
    exists amap' cmap',
      amap_extends amap amap' /\
      cmap_extends cmap cmap' /\
      CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
      c_wf amap' ty /\
      InferNoChkSound env venv ps (c_ctx_erase g) (c_erase e) (c_erase ty);
  cms_whnf : forall amap cmap st g e r st',
    CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
    c_ctx_wf env venv ps amap cmap g ->
    c_wf amap e ->
    cm_whnf m g e st = (Accept r, st') ->
    exists amap' cmap',
      amap_extends amap amap' /\
      cmap_extends cmap cmap' /\
      CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
      c_wf amap' r /\
      WhnfSound env venv ps (c_ctx_erase g) (c_erase e) (c_erase r);
  cms_whnf_core : forall amap cmap st cheap g e r st',
    CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
    c_ctx_wf env venv ps amap cmap g ->
    c_wf amap e ->
    cm_whnf_core m cheap g e st = (Accept r, st') ->
    exists amap' cmap',
      amap_extends amap amap' /\
      cmap_extends cmap cmap' /\
      CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
      c_wf amap' r /\
      WhnfSound env venv ps (c_ctx_erase g) (c_erase e) (c_erase r);
  cms_defeq : forall amap cmap st g t s b st',
    CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
    c_ctx_wf env venv ps amap cmap g ->
    c_wf amap t ->
    c_wf amap s ->
    ExprWT env venv ps (c_ctx_erase g) (c_erase t) ->
    ExprWT env venv ps (c_ctx_erase g) (c_erase s) ->
    cm_defeq m g t s st = (Accept b, st') ->
    exists amap' cmap',
      amap_extends amap amap' /\
      cmap_extends cmap cmap' /\
      CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
      (b = true -> DefEqSound env venv ps (c_ctx_erase g) (c_erase t) (c_erase s));
  cms_eager_defeq : forall amap cmap st g t s b st',
    CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
    c_ctx_wf env venv ps amap cmap g ->
    c_wf amap t ->
    c_wf amap s ->
    ExprWT env venv ps (c_ctx_erase g) (c_erase t) ->
    ExprWT env venv ps (c_ctx_erase g) (c_erase s) ->
    cm_eager_defeq m g t s st = (Accept b, st') ->
    exists amap' cmap',
      amap_extends amap amap' /\
      cmap_extends cmap cmap' /\
      CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
      (b = true -> DefEqSound env venv ps (c_ctx_erase g) (c_erase t) (c_erase s))
}.

Lemma CMethodsSound_inference_only env venv ps lookup nat_r str_r bool_r chk m :
  CMethodsSound env venv ps lookup nat_r str_r bool_r chk m ->
  CMethodsSound env venv ps lookup nat_r str_r bool_r false (cm_inference_only m).
Proof.
  intro Hm. constructor; simpl;
    try exact (cms_infer_type Hm);
    try exact (cms_whnf Hm);
    try exact (cms_whnf_core Hm);
    try exact (cms_defeq Hm);
    try exact (cms_eager_defeq Hm).
  intros amap cmap st g e ty st' Hst Hcg Hwe [Habs|Hwt] Hinf; [discriminate |].
  destruct (cms_infer_type Hm Hst Hcg Hwe Hwt Hinf) as [a' [c' [H1 [H2 [H3 [H4 H5]]]]]].
  exists a', c'; split_conj; try assumption; intro H; discriminate.
Qed.

Lemma cm_app_type_defeq_sound env venv ps lookup nat_r str_r bool_r chk m
    amap cmap st g arg dom arg_ty b st' :
  CMethodsSound env venv ps lookup nat_r str_r bool_r chk m ->
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_ctx_wf env venv ps amap cmap g ->
  c_wf amap dom ->
  c_wf amap arg_ty ->
  ExprWT env venv ps (c_ctx_erase g) (c_erase dom) ->
  ExprWT env venv ps (c_ctx_erase g) (c_erase arg_ty) ->
  cm_app_type_defeq m g arg dom arg_ty st = (Accept b, st') ->
  exists amap' cmap',
    amap_extends amap amap' /\
    cmap_extends cmap cmap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
    (b = true -> DefEqSound env venv ps (c_ctx_erase g) (c_erase dom) (c_erase arg_ty)).
Proof.
  intros Hm Hst Hcg Hwd Hwa Htd Hta Hcall.
  unfold cm_app_type_defeq in Hcall.
  destruct (c_is_eager_reduce_argument arg).
  - eapply cms_eager_defeq; eassumption.
  - eapply cms_defeq; eassumption.
Qed.

Lemma cm_sort_of_sound env venv ps lookup nat_r str_r bool_r chk m
    amap cmap st g e u st' :
  CMethodsSound env venv ps lookup nat_r str_r bool_r chk m ->
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_ctx_wf env venv ps amap cmap g ->
  c_wf amap e ->
  (chk = true \/ ExprWT env venv ps (c_ctx_erase g) (c_erase e)) ->
  cm_sort_of m g e st = (Accept u, st') ->
  exists amap' cmap',
    amap_extends amap amap' /\
    cmap_extends cmap cmap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
    (chk = true -> forall k g2 L2,
       ctx_top_closed k (c_ctx_erase g) ->
       expr_scoped k (c_erase e) ->
       VTrTopCtx env venv ps k (c_ctx_erase g) g2 L2 ->
       exists e2' u',
         vlevel_of_level ps u = Some u' /\
         vlevel_wf (List.length ps) u' /\
         VTrExpr env venv ps L2 (c_erase e) e2' /\
         VHasType venv (List.length ps) (vl_ctx L2) e2' (VSort u')) /\
    (forall k g2 L2 e2',
       ctx_top_closed k (c_ctx_erase g) ->
       expr_scoped k (c_erase e) ->
       VTrTopCtx env venv ps k (c_ctx_erase g) g2 L2 ->
       VTrExpr env venv ps L2 (c_erase e) e2' ->
       exists u',
         vlevel_of_level ps u = Some u' /\
         vlevel_wf (List.length ps) u' /\
         VHasType venv (List.length ps) (vl_ctx L2) e2' (VSort u')).
Proof.
  intros Hm Hst Hcg Hwe Hmode Hso.
  unfold cm_sort_of, c_bind, c_pure, c_ret in Hso.
  destruct (cm_infer m g e st) as [[ty|err|why] st1] eqn:Hi; try discriminate.
  destruct (cms_infer Hm Hst Hcg Hwe Hmode Hi) as [a1 [c1 [Ha1 [Hc1 [Hst1 [Hwty [Hchk Hnochk]]]]]]].
  destruct (cm_whnf m g ty st1) as [[ty_w|err|why] st2] eqn:Hw; try discriminate.
  destruct (cms_whnf Hm Hst1 (c_ctx_wf_mono Ha1 Hc1 Hcg) Hwty Hw) as [a2 [c2 [Ha2 [Hc2 [Hst2 [_ Hwhnf]]]]]].
  destruct ty_w as [| | |? u0| | | | | | | |]; try discriminate.
  inversion Hso; subst u0 st2; clear Hso.
  exists a2, c2; split_conj;
    [ eapply amap_extends_trans; eassumption
    | eapply cmap_extends_trans; eassumption
    | exact Hst2 | |].
  - intros Hct k g2 L2 Htc Hsc Htop.
    destruct (proj2 (Hchk Hct) k g2 L2 Htc Hsc Htop) as [Hsty [e2' [ty2' [He2 [Hty2 Hhas]]]]].
    destruct (Hwhnf k g2 L2 ty2' Htc Hsty Htop Hty2) as [_ Hsort].
    destruct (VTrExpr_inv_sort Hsort) as [u' [Hul [Huw Hequ]]].
    destruct Htop as [_ [_ [_ [_ Hctx2]]]].
    exists e2', u'; split_conj; [exact Hul | exact Huw | exact He2 |].
    eapply VHasType_conv_U;
      [ exact (ves_wf (css_env_sound Hst))
      | exact (ves_inj (css_env_sound Hst))
      | exact (VTrCtx_to_VCtxWF Hctx2)
      | exact Hhas
      | apply VIsDefEqU_symm; exact Hequ ].
  - intros k g2 L2 e2' Htc Hsc Htop He2.
    destruct (Hnochk k g2 L2 e2' Htc Hsc Htop He2) as [Hsty [ty2' [Hty2 Hhas]]].
    destruct (Hwhnf k g2 L2 ty2' Htc Hsty Htop Hty2) as [_ Hsort].
    destruct (VTrExpr_inv_sort Hsort) as [u' [Hul [Huw Hequ]]].
    destruct Htop as [_ [_ [_ [_ Hctx2]]]].
    exists u'; split_conj; [exact Hul | exact Huw |].
    eapply VHasType_conv_U;
      [ exact (ves_wf (css_env_sound Hst))
      | exact (ves_inj (css_env_sound Hst))
      | exact (VTrCtx_to_VCtxWF Hctx2)
      | exact Hhas
      | apply VIsDefEqU_symm; exact Hequ ].
Qed.

(* --- 6.3 Soundness of Cached WHNF & Reduction Helpers --- *)

Lemma c_unfold_compiled_sound env venv ps lookup nat_r str_r bool_r amap cmap st
    {g} cd n us args opt st' :
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  find_decl n env = Some (cd_decl cd) ->
  Checker.get_constant env ps n us = Accept (cd_decl cd) ->
  Forall (c_wf amap) args ->
  c_unfold_compiled nat_r str_r cd us args st = (Accept opt, st') ->
  exists amap',
    amap_extends amap amap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap st' /\
    match opt with
    | None => True
    | Some r =>
        c_wf amap' r /\
        WhnfSound env venv ps g (core_apps (EConst n us) (map c_erase args)) (c_erase r)
    end.
Proof.
  intros Hst Hfd Hgc Hwa Hunf.
  unfold c_unfold_compiled, c_bind, c_pure, c_ret in Hunf.
  destruct (decl_kind_of (cd_decl cd)) eqn:Hk;
    try (inversion Hunf; subst; exists amap; cbn beta iota; split_conj;
         [apply amap_extends_refl | exact Hst | exact I]).
  all: assert (Hkind_ok : match decl_kind_of (cd_decl cd) with DDefinition | DTheorem | DPrimitive _ => True | _ => False end)
         by (rewrite Hk; exact I);
       pose proof (c_get_compiled_val_sound Hst (d := cd_decl cd) ltac:(rewrite (find_decl_name Hfd); exact Hfd)) as Hgv;
       destruct (c_get_compiled_val nat_r str_r (cd_decl cd) st) as [r1 st1];
       destruct Hgv as [vopt [a1 [Hr1 [Ha1 [Hst1 Hvopt]]]]]; subst r1;
       destruct vopt as [vc|]; [|discriminate];
       destruct Hvopt as [val [Hdv [Hwvc Heqvc]]];
       pose proof (c_subst_levels_cached_sound (decl_params (cd_decl cd)) us Hst1 Hwvc) as Hsl;
       destruct (c_subst_levels_cached (decl_params (cd_decl cd)) us vc st1) as [r2 st2];
       destruct Hsl as [inst [a2 [Hr2 [Ha2 [Hst2 [Hwinst Heqinst]]]]]]; subst r2;
       assert (Hwa2 : Forall (c_wf a2) args)
         by (eapply Forall_impl; [|exact Hwa]; intros x Hx; exact (c_wf_mono (amap_extends_trans Ha1 Ha2) Hx));
       pose proof (c_id_op_sound Hst2
         (f := cm_beta_id inst args)
         (P := fun a' r => c_wf a' r /\ expr_eqb (c_erase r) (Checker.core_beta (c_erase inst) (map c_erase args)) = true)
         (fun nid Hfr => cm_beta_id_sound Hfr Hwinst Hwa2)) as Hb;
       destruct (c_id_op (cm_beta_id inst args) st2) as [r3 st3];
       destruct Hb as [r [a3 [Hr3 [Ha3 [Hst3 [Hwr Heqr]]]]]]; subst r3;
       inversion Hunf; subst opt st3; clear Hunf;
       exists a3; cbn beta iota; split_conj;
         [ eapply amap_extends_trans; [exact Ha1 | eapply amap_extends_trans; eassumption]
         | exact Hst3
         | exact Hwr
         |];
       intros k g2 L2 e2' Htc Hsc Htop He2;
       destruct Htop as [_ [_ [_ [_ Hctx2]]]];
       pose proof (css_env_sound Hst) as Hves;
       pose proof (VTrCtx_to_VLCtxWF Hctx2) as HwfL2;
       assert (Hval_sc : expr_scoped 0 val) by (eapply expr_scoped_decl_value; eassumption);
       assert (Hsc_args : Forall (expr_scoped k) (map c_erase args)) by (exact (proj2 (expr_scoped_core_apps_inv Hsc)));
       assert (Hsc_inst : expr_scoped k (c_erase inst))
         by (eapply expr_scoped_expr_eqb; [apply expr_eqb_sym; exact Heqinst |];
             apply expr_scoped_subst_levels; eapply expr_scoped_expr_eqb; [apply expr_eqb_sym; exact Heqvc |];
             exact (expr_scoped_mono (Nat.le_0_l k) Hval_sc));
       split;
       [ eapply expr_scoped_expr_eqb; [apply expr_eqb_sym; exact Heqr | apply expr_scoped_core_beta; assumption]
       | assert (Hunf_core : Checker.core_unfold env ps (core_apps (EConst n us) (map c_erase args)) =
                   Accept (Some (core_apps (instantiate_levels (decl_params (cd_decl cd)) us val) (map c_erase args))));
         [ unfold Checker.core_unfold;
           rewrite core_spine_core_apps_non_app by (intros ? ? H; discriminate);
           rewrite Hgc; simpl; rewrite Hk, Hdv; reflexivity
         | pose proof (core_unfold_sound Hves HwfL2 He2 Hunf_core) as Hu_tr;
           assert (Heq_inst_val : expr_eqb (c_erase inst) (instantiate_levels (decl_params (cd_decl cd)) us val) = true);
           [ rewrite instantiate_levels_correct;
             eapply expr_eqb_trans; [exact Heqinst | apply expr_eqb_subst_levels; exact Heqvc]
           | assert (Htr_apps : VTrExpr env venv ps L2 (core_apps (c_erase inst) (map c_erase args)) e2');
             [ eapply VTrExpr_expr_eqb_transfer; [|exact Hu_tr];
               apply expr_eqb_core_apps; apply expr_eqb_sym; exact Heq_inst_val
             | eapply VTrExpr_expr_eqb_transfer; [apply expr_eqb_sym; exact Heqr |];
               eapply core_beta_sound; [exact Hves | exact HwfL2 | exact Htr_apps] ] ] ] ].
Qed.

Lemma c_unfold_sound env venv ps lookup nat_r str_r bool_r amap cmap st {g} e opt st' :
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_wf amap e ->
  c_unfold lookup env nat_r str_r ps e st = (Accept opt, st') ->
  exists amap',
    amap_extends amap amap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap st' /\
    match opt with
    | None => True
    | Some r => c_wf amap' r /\ WhnfSound env venv ps g (c_erase e) (c_erase r)
    end.
Proof.
  intros Hst Hwe Hunf. unfold c_unfold, c_bind, c_ret in Hunf.
  pose proof (c_spine_erase e []) as He.
  pose proof (c_spine_wf Hwe (Forall_nil _)) as Hw.
  destruct (c_spine e []) as [head args]. simpl in He.
  destruct head as [| | | |? n us| | | | | | |];
    try (inversion Hunf; subst; exists amap; cbn beta iota; split_conj;
         [apply amap_extends_refl | exact Hst | exact I]).
  pose proof (c_get_constant_sound n us Hst) as Hgc.
  destruct (c_get_constant lookup env nat_r str_r ps n us st) as [r1 st1].
  destruct Hgc as [a1 [Ha1 [Hst1 Hcd]]].
  destruct r1 as [cd| |]; try discriminate.
  destruct (Hcd cd eq_refl) as [Hgc_eq _].
  assert (Hfd : find_decl n env = Some (cd_decl cd)).
  { unfold Checker.get_constant in Hgc_eq.
    destruct (find_decl n env) as [d|]; [|discriminate].
    destruct (decl_kind_of d); try discriminate;
      destruct (require _ _); simpl in Hgc_eq; try discriminate;
      destruct (check_levels _ _); simpl in Hgc_eq; try discriminate;
      inversion Hgc_eq; reflexivity. }
  destruct Hw as [_ Hwa].
  assert (Hwa1 : Forall (c_wf a1) args)
    by (eapply Forall_impl; [|exact Hwa]; intros x Hx; exact (c_wf_mono Ha1 Hx)).
  destruct (c_unfold_compiled_sound (g := g) Hst1 Hfd Hgc_eq Hwa1 Hunf)
    as [a2 [Ha2 [Hst2 Hopt]]].
  exists a2; split_conj; [eapply amap_extends_trans; eassumption | exact Hst2 |].
  destruct opt as [r|]; [|exact I].
  destruct Hopt as [Hwr Hws]. split; [exact Hwr |].
  simpl in He. rewrite <- He. exact Hws.
Qed.

Lemma VTrExpr_unary_nat_step env venv ps L n is_succ a a' av e' :
  VEnvSound env venv ->
  VLCtxWF venv (List.length ps) L ->
  Checker.core_nat_ready env = true ->
  (if name_eqb n core_succ_name then Some true
   else match find_decl n env with
        | Some d => match decl_kind_of d with DPrimitive PNatPred => Some false | _ => None end
        | None => None
        end) = Some is_succ ->
  VTrExpr env venv ps L (EApp (EConst n []) a) e' ->
  (forall a_v, VTrExpr env venv ps L a a_v -> VTrExpr env venv ps L a' a_v) ->
  Checker.core_nat_value a' = Some av ->
  VTrExpr env venv ps L (ELit (LitNat (if is_succ then N.succ av else N.pred av))) e'.
Proof.
  intros Hves HwfL Hnr Hop He Hwa Hav.
  pose proof (ves_wf Hves) as Hwf.
  pose proof (VEnvWF_closed Hwf) as Hcl.
  pose proof (ves_inj Hves) as Hinj.
  pose proof (VLCtxWF_to_VCtxWF HwfL) as HG.
  destruct (VTrExpr_inv_app He) as [f' [a_v [A [B [Hf_ty [Ha_ty [Hf_tr [Ha_tr Heq]]]]]]]].
  destruct (VTrExpr_inv_const Hf_tr) as [ci [us' [_ [Hus' [_ [_ Heq_f]]]]]].
  inversion Hus'; subst us'.
  pose proof (Hwa a_v Ha_tr) as Ha'_tr.
  pose proof (core_nat_value_sound Hves HwfL Hnr Ha'_tr Hav) as Hav_eq.
  assert (Happ_eq : VIsDefEqU venv (List.length ps) (vl_ctx L)
            (VApp (VConst n []) (natLit av)) (VApp f' a_v)).
  { destruct Heq_f as [Tf Hdf]. destruct Hav_eq as [Ta Hda].
    destruct (VIsDefEq_uniq_same Hwf Hinj HG Hf_ty (VIsDefEq_refl_r Hdf)) as [u1 Hc1].
    destruct (VIsDefEq_uniq_same Hwf Hinj HG Ha_ty (VIsDefEq_refl_r Hda)) as [u2 Hc2].
    exists (vinst0 B (natLit av)).
    eapply VDF_appDF; [eapply VDF_defeqDF; [exact (VDF_symm Hc1) | exact Hdf]
                      | eapply VDF_defeqDF; [exact (VDF_symm Hc2) | exact Hda]]. }
  assert (Hres_tr : VTrExpr env venv ps L
            (ELit (LitNat (if is_succ then N.succ av else N.pred av)))
            (natLit (if is_succ then N.succ av else N.pred av))).
  { apply VTrExprS_to_VTrExpr. eapply VTrExprS_natlit; [exact Hnr |].
    eapply (@natLit_has_type env); [exact Hcl | exact (ves_prims Hves) | exact Hnr]. }
  assert (Hprim_eq : VIsDefEqU venv (List.length ps) (vl_ctx L)
            (natLit (if is_succ then N.succ av else N.pred av))
            (VApp (VConst n []) (natLit av))).
  { destruct (name_eqb n core_succ_name) eqn:Es.
    - apply name_eqb_eq in Es; subst n; inversion Hop; subst is_succ.
      rewrite <- natLit_succ. exists vnat_ty.
      eapply (@natLit_has_type env); [exact Hcl | exact (ves_prims Hves) | exact Hnr].
    - destruct (find_decl n env) as [d|] eqn:Hfd; [|discriminate].
      destruct (decl_kind_of d) as [| | | | | | | |op| | |] eqn:Hkd; try discriminate.
      destruct op; try discriminate. inversion Hop; subst is_succ.
      pose proof (hp_pred (ves_prims Hves) Hnr Hfd Hkd av) as Hpd.
      pose proof (VIsDefEq_instL (U' := List.length ps) (ls := []) (Forall_nil _) Hpd) as Hpi.
      simpl in Hpi. rewrite !vinstL_natLit in Hpi.
      exists vnat_ty. apply VDF_symm. exact (VIsDefEq_weak0 (vl_ctx L) Hcl Hpi). }
  eapply VTrExpr_defeq_r; [exact Hves | exact HwfL | exact Hres_tr |].
  eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG | exact Hprim_eq |].
  eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG | exact Happ_eq | exact Heq].
Qed.

Lemma VTrExpr_binary_nat_step env venv ps L fuel n d op a a' av b b' bv res e' :
  VEnvSound env venv ->
  VLCtxWF venv (List.length ps) L ->
  Checker.core_nat_ready env = true ->
  find_decl n env = Some d ->
  decl_kind_of d = DPrimitive op ->
  VTrExpr env venv ps L (EApp (EApp (EConst n []) a) b) e' ->
  (forall a_v, VTrExpr env venv ps L a a_v -> VTrExpr env venv ps L a' a_v) ->
  Checker.core_nat_value a' = Some av ->
  (forall b_v, VTrExpr env venv ps L b b_v -> VTrExpr env venv ps L b' b_v) ->
  Checker.core_nat_value b' = Some bv ->
  Checker.core_binary_nat fuel env op av bv = Accept (Some res) ->
  VTrExpr env venv ps L res e'.
Proof.
  intros Hves HwfL Hnr Hfd Hkd He Hwa Hav Hwb Hbv Hbin.
  pose proof (ves_wf Hves) as Hwf.
  pose proof (ves_inj Hves) as Hinj.
  pose proof (VLCtxWF_to_VCtxWF HwfL) as HG.
  destruct (VTrExpr_inv_app He) as [fa' [b_v [Ab [Bb [Hfa_ty [Hb_ty [Hfa_tr [Hb_tr Heq]]]]]]]].
  destruct (VTrExpr_inv_app Hfa_tr) as [f' [a_v [Aa [Ba [Hf_ty [Ha_ty [Hf_tr [Ha_tr Heq_fa]]]]]]]].
  destruct (VTrExpr_inv_const Hf_tr) as [ci [us' [_ [Hus' [_ [_ Heq_f]]]]]].
  inversion Hus'; subst us'.
  pose proof (core_nat_value_sound Hves HwfL Hnr (Hwa a_v Ha_tr) Hav) as Hav_eq.
  pose proof (core_nat_value_sound Hves HwfL Hnr (Hwb b_v Hb_tr) Hbv) as Hbv_eq.
  assert (Hfa_eq : VIsDefEqU venv (List.length ps) (vl_ctx L)
            (VApp (VConst n []) (natLit av)) fa').
  { destruct Heq_f as [Tf Hdf]. destruct Hav_eq as [Ta Hda].
    destruct (VIsDefEq_uniq_same Hwf Hinj HG Hf_ty (VIsDefEq_refl_r Hdf)) as [u1 Hc1].
    destruct (VIsDefEq_uniq_same Hwf Hinj HG Ha_ty (VIsDefEq_refl_r Hda)) as [u2 Hc2].
    eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG | | exact Heq_fa].
    exists (vinst0 Ba (natLit av)).
    eapply VDF_appDF; [eapply VDF_defeqDF; [exact (VDF_symm Hc1) | exact Hdf]
                      | eapply VDF_defeqDF; [exact (VDF_symm Hc2) | exact Hda]]. }
  assert (Hfab_eq : VIsDefEqU venv (List.length ps) (vl_ctx L)
            (VApp (VApp (VConst n []) (natLit av)) (natLit bv)) e').
  { destruct Hfa_eq as [Tfa Hdfa]. destruct Hbv_eq as [Tb Hdb].
    destruct (VIsDefEq_uniq_same Hwf Hinj HG Hfa_ty (VIsDefEq_refl_r Hdfa)) as [u1 Hc1].
    destruct (VIsDefEq_uniq_same Hwf Hinj HG Hb_ty (VIsDefEq_refl_r Hdb)) as [u2 Hc2].
    eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG | | exact Heq].
    exists (vinst0 Bb (natLit bv)).
    eapply VDF_appDF; [eapply VDF_defeqDF; [exact (VDF_symm Hc1) | exact Hdfa]
                      | eapply VDF_defeqDF; [exact (VDF_symm Hc2) | exact Hdb]]. }
  destruct (core_binary_nat_sound Hves HwfL Hnr Hfd Hkd Hbin) as [res_v [rty [Hres_tr Hres_eq]]].
  eapply VTrExpr_defeq_r; [exact Hves | exact HwfL | exact Hres_tr |].
  eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG | exists rty; exact (VDF_symm Hres_eq) | exact Hfab_eq].
Qed.

Lemma c_reduce_nat_sound env venv ps lookup nat_r str_r bool_r chk rec
    amap cmap st fuel g e opt st' :
  CMethodsSound env venv ps lookup nat_r str_r bool_r chk rec ->
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_ctx_wf env venv ps amap cmap g ->
  c_wf amap e ->
  c_reduce_nat lookup nat_r bool_r rec fuel g e st = (Accept opt, st') ->
  exists amap' cmap',
    amap_extends amap amap' /\
    cmap_extends cmap cmap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
    match opt with
    | None => True
    | Some r => c_wf amap' r /\ WhnfSound env venv ps (c_ctx_erase g) (c_erase e) (c_erase r)
    end.
Proof.
  intros Hrec Hst Hcg Hwe Hrn.
  unfold c_reduce_nat, c_bind, c_pure, c_ret in Hrn.
  pose proof (c_spine_erase e []) as He.
  pose proof (c_spine_wf Hwe (Forall_nil _)) as Hw.
  destruct (c_spine e []) as [head args]. simpl in He.
  destruct head as [| | | |? n us| | | | | | |];
    try (inversion Hrn; subst; exists amap, cmap; cbn beta iota; split_conj;
         [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | exact I]).
  destruct us;
    try (inversion Hrn; subst; exists amap, cmap; cbn beta iota; split_conj;
         [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | exact I]).
  destruct args as [|a [|b [|? rest]]];
    try (inversion Hrn; subst; exists amap, cmap; cbn beta iota; split_conj;
         [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | exact I]).
  - (* Unary: Nat.succ or Nat.pred *)
    rewrite (css_lookup Hst) in Hrn.
    destruct (if name_eqb n core_succ_name then Some true
              else match find_decl n env with
                   | Some d => match decl_kind_of d with DPrimitive PNatPred => Some false | _ => None end
                   | None => None
                   end) as [is_succ|] eqn:Hop;
      [| inversion Hrn; subst; exists amap, cmap; cbn beta iota; split_conj;
         [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | exact I]].
    destruct nat_r eqn:Hnr; simpl in Hrn;
      [| inversion Hrn; subst; exists amap, cmap; cbn beta iota; split_conj;
         [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | exact I]].
    destruct (c_is_non_let_local g a);
      [ inversion Hrn; subst; exists amap, cmap; cbn beta iota; split_conj;
        [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | exact I] |].
    destruct Hw as [_ Hwa]; inversion Hwa as [|? ? Hw_a _]; subst.
    destruct (cm_whnf rec g a st) as [[a'| |] st1] eqn:Hwa_r; try discriminate.
    destruct (cms_whnf Hrec Hst Hcg Hw_a Hwa_r) as [a1 [c1 [Ha1 [Hc1 [Hst1 [_ Hws_a]]]]]].
    destruct (c_nat_value a') as [av|] eqn:Hav;
      [| inversion Hrn; subst; exists a1, c1; cbn beta iota; split_conj;
         [exact Ha1 | exact Hc1 | exact Hst1 | exact I]].
    inversion Hrn; subst opt st1; clear Hrn.
    exists a1, c1; cbn beta iota; split_conj; [exact Ha1 | exact Hc1 | exact Hst1 | apply c_wf_mk_cnat |].
    intros k g2 L2 e2' Htc Hsc Htop He2.
    split; [split; [simpl; lia | reflexivity] |].
    rewrite <- He in Hsc, He2; simpl in Hsc, He2.
    pose proof (proj2 (expr_scoped_app_inv Hsc)) as Hsc_a.
    destruct Htop as [Hfg [Hkle [Hfg2 [Hbase Hctx2]]]].
    assert (Htop' : VTrTopCtx env venv ps k (c_ctx_erase g) g2 L2) by (unfold VTrTopCtx; split_conj; assumption).
    eapply VTrExpr_unary_nat_step;
      [ exact (css_env_sound Hst)
      | exact (VTrCtx_to_VLCtxWF Hctx2)
      | symmetry; exact (css_nat_r Hst)
      | exact Hop
      | exact He2
      | intros av0 Hav0; exact (proj2 (Hws_a k g2 L2 av0 Htc Hsc_a Htop' Hav0))
      | rewrite <- c_nat_value_erase; exact Hav ].
  - (* Binary primitive *)
    rewrite (css_lookup Hst) in Hrn.
    destruct (find_decl n env) as [d|] eqn:Hfd;
      [| inversion Hrn; subst; exists amap, cmap; cbn beta iota; split_conj;
         [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | exact I]].
    destruct (decl_kind_of d) as [| | | | | | | |op| | |] eqn:Hkd;
      try (inversion Hrn; subst; exists amap, cmap; cbn beta iota; split_conj;
           [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | exact I]).
    assert (Hnon_bw :
      (if negb nat_r then c_ret None else
       if c_is_non_let_local g a || c_is_non_let_local g b then c_ret None else
       a0 <-- cm_whnf rec g a ;;
       match c_nat_value a0 with
       | Some av =>
           b0 <-- cm_whnf rec g b ;;
           match c_nat_value b0 with
           | Some bv => c_pure (c_binary_nat bool_r fuel op av bv)
           | None => c_ret None
           end
       | None => c_ret None
       end) st = (Accept opt, st') ->
      exists amap' cmap',
        amap_extends amap amap' /\
        cmap_extends cmap cmap' /\
        CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
        match opt with
        | None => True
        | Some r => c_wf amap' r /\ WhnfSound env venv ps (c_ctx_erase g) (c_erase e) (c_erase r)
        end).
    { intro Hrn'. unfold c_bind, c_pure, c_ret in Hrn'.
      destruct nat_r; cbn [negb] in Hrn';
        [| inversion Hrn'; subst; exists amap, cmap; cbn beta iota; split_conj;
           [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | exact I]].
      destruct (c_is_non_let_local g a || c_is_non_let_local g b);
        [ inversion Hrn'; subst; exists amap, cmap; cbn beta iota; split_conj;
          [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | exact I] |].
      destruct Hw as [_ Hwa]; inversion Hwa as [|? ? Hw_a Hwa2]; inversion Hwa2 as [|? ? Hw_b _]; subst.
      destruct (cm_whnf rec g a st) as [[a'| |] st1] eqn:Hwa_r; try discriminate.
      destruct (cms_whnf Hrec Hst Hcg Hw_a Hwa_r) as [a1 [c1 [Ha1 [Hc1 [Hst1 [_ Hws_a]]]]]].
      destruct (c_nat_value a') as [av|] eqn:Hav;
        [| inversion Hrn'; subst; exists a1, c1; cbn beta iota; split_conj;
           [exact Ha1 | exact Hc1 | exact Hst1 | exact I]].
      destruct (cm_whnf rec g b st1) as [[b'| |] st2] eqn:Hwb_r; try discriminate.
      destruct (cms_whnf Hrec Hst1 (c_ctx_wf_mono Ha1 Hc1 Hcg) (c_wf_mono Ha1 Hw_b) Hwb_r)
        as [a2 [c2 [Ha2 [Hc2 [Hst2 [_ Hws_b]]]]]].
      destruct (c_nat_value b') as [bv|] eqn:Hbv;
        [| inversion Hrn'; subst; exists a2, c2; cbn beta iota; split_conj;
           [eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption | exact Hst2 | exact I]].
      destruct (c_binary_nat bool_r fuel op av bv) as [[r|]| |] eqn:Hbin; try discriminate;
        inversion Hrn'; subst opt st2; clear Hrn'.
      - destruct (c_binary_nat_wf (amap := a2) (css_bool_r Hst) Hbin) as [Hwr [Hsr Hbin_core]].
        exists a2, c2; cbn beta iota; split_conj;
          [ eapply amap_extends_trans; eassumption
          | eapply cmap_extends_trans; eassumption
          | exact Hst2 | exact Hwr |].
        intros k g2 L2 e2' Htc Hsc Htop He2.
        split; [exact (expr_scoped_mono (Nat.le_0_l k) Hsr) |].
        rewrite <- He in Hsc, He2; simpl in Hsc, He2.
        destruct (expr_scoped_app_inv Hsc) as [Hsc1 Hsc_b].
        destruct (expr_scoped_app_inv Hsc1) as [_ Hsc_a].
        destruct Htop as [Hfg [Hkle [Hfg2 [Hbase Hctx2]]]].
        assert (Htop' : VTrTopCtx env venv ps k (c_ctx_erase g) g2 L2) by (unfold VTrTopCtx; split_conj; assumption).
        eapply VTrExpr_binary_nat_step;
          [ exact (css_env_sound Hst)
          | exact (VTrCtx_to_VLCtxWF Hctx2)
          | symmetry; exact (css_nat_r Hst)
          | exact Hfd
          | exact Hkd
          | exact He2
          | intros av0 Hav0; exact (proj2 (Hws_a k g2 L2 av0 Htc Hsc_a Htop' Hav0))
          | rewrite <- c_nat_value_erase; exact Hav
          | intros bv0 Hbv0; exact (proj2 (Hws_b k g2 L2 bv0 Htc Hsc_b Htop' Hbv0))
          | rewrite <- c_nat_value_erase; exact Hbv
          | exact Hbin_core ].
      - exists a2, c2; cbn beta iota; split_conj;
          [eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption | exact Hst2 | exact I]. }
    destruct op; try (exact (Hnon_bw Hrn)).
    inversion Hrn; subst; exists amap, cmap; cbn beta iota; split_conj;
      [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | exact I].
Qed.

(* --- Quotient Reduction --- *)

Lemma c_reduce_quotient_parts_sound env venv ps lookup nat_r str_r bool_r chk rec
    amap cmap st g n {us} d qk args opt st' :
  CMethodsSound env venv ps lookup nat_r str_r bool_r chk rec ->
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_ctx_wf env venv ps amap cmap g ->
  find_decl n env = Some d ->
  decl_kind_of d = DQuotient qk ->
  Forall (c_wf amap) args ->
  c_reduce_quotient_parts lookup rec g qk args st = (Accept opt, st') ->
  exists amap' cmap',
    amap_extends amap amap' /\
    cmap_extends cmap cmap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
    match opt with
    | None => True
    | Some r =>
        c_wf amap' r /\
        WhnfSound env venv ps (c_ctx_erase g) (core_apps (EConst n us) (map c_erase args)) (c_erase r)
    end.
Proof.
  intros Hrec Hst Hcg Hfd Hkd Hwa Hrq.
  unfold c_reduce_quotient_parts, c_bind, c_ret in Hrq.
  assert (Hidx : match qk with QLift => Some 5 | QInd => Some 4 | _ => None end = None \/
    exists idx,
      match qk with QLift => Some 5 | QInd => Some 4 | _ => None end = Some idx /\
      (decl_kind_of d = DQuotient QLift /\ idx = 5 \/ decl_kind_of d = DQuotient QInd /\ idx = 4)).
  { destruct qk; [left; reflexivity | left; reflexivity | right; exists 5; auto | right; exists 4; auto]. }
  destruct Hidx as [Hnone | [idx [Hmp Hqidx]]].
  - rewrite Hnone in Hrq. inversion Hrq; subst.
    exists amap, cmap; cbn beta iota; split_conj; [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | exact I].
  - rewrite Hmp in Hrq.
    destruct (nth_error args idx) as [major|] eqn:Hmaj;
      [| inversion Hrq; subst; exists amap, cmap; cbn beta iota; split_conj;
         [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | exact I]].
    destruct (nth_error args 3) as [fn|] eqn:Hfn;
      [| inversion Hrq; subst; exists amap, cmap; cbn beta iota; split_conj;
         [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | exact I]].
    assert (Hwmaj : c_wf amap major) by (exact (proj1 (Forall_forall _ _) Hwa major (nth_error_In _ _ Hmaj))).
    assert (Hwfn : c_wf amap fn) by (exact (proj1 (Forall_forall _ _) Hwa fn (nth_error_In _ _ Hfn))).
    destruct (cm_whnf rec g major st) as [[maj_w| |] st1] eqn:Hwm; try discriminate.
    destruct (cms_whnf Hrec Hst Hcg Hwmaj Hwm) as [a1 [c1 [Ha1 [Hc1 [Hst1 [Hwmw Hws_m]]]]]].
    pose proof (c_spine_erase maj_w []) as Hem.
    pose proof (c_spine_wf Hwmw (Forall_nil _)) as Hwm2.
    destruct (c_spine maj_w []) as [ctor cargs]. simpl in Hem.
    destruct ctor as [| | | |? cn cus| | | | | | |];
      try (inversion Hrq; subst; exists a1, c1; cbn beta iota; split_conj;
           [exact Ha1 | exact Hc1 | exact Hst1 | exact I]).
    destruct cargs as [|ca1 [|ca2 [|rep [|? ?]]]];
      try (inversion Hrq; subst; exists a1, c1; cbn beta iota; split_conj;
           [exact Ha1 | exact Hc1 | exact Hst1 | exact I]).
    rewrite (css_lookup Hst) in Hrq.
    destruct (find_decl cn env) as [cd|] eqn:Hfc;
      [| inversion Hrq; subst; exists a1, c1; cbn beta iota; split_conj;
         [exact Ha1 | exact Hc1 | exact Hst1 | exact I]].
    destruct (decl_kind_of cd) as [| | | | | | | | |qkc| |] eqn:Hkc;
      try (inversion Hrq; subst; exists a1, c1; cbn beta iota; split_conj;
           [exact Ha1 | exact Hc1 | exact Hst1 | exact I]).
    destruct qkc;
      try (inversion Hrq; subst; exists a1, c1; cbn beta iota; split_conj;
           [exact Ha1 | exact Hc1 | exact Hst1 | exact I]).
    destruct Hwm2 as [_ Hwca].
    inversion Hwca as [|? ? _ Hwca1]; inversion Hwca1 as [|? ? _ Hwca2]; inversion Hwca2 as [|? ? Hwrep _]; subst.
    assert (Hw_na : Forall (c_wf a1) (rep :: skipn (S idx) args)).
    { constructor; [exact Hwrep |]. apply Forall_skipn.
      eapply Forall_impl; [|exact Hwa]; intros x Hx; exact (c_wf_mono Ha1 Hx). }
    pose proof (c_id_op_sound Hst1
      (f := cm_apps_id fn (rep :: skipn (S idx) args))
      (P := fun a' r => c_wf a' r /\ expr_eqb (c_erase r) (core_apps (c_erase fn) (map c_erase (rep :: skipn (S idx) args))) = true)
      (fun nid Hfr => cm_apps_id_sound Hfr (c_wf_mono Ha1 Hwfn) Hw_na)) as Happs.
    destruct (c_id_op (cm_apps_id fn (rep :: skipn (S idx) args)) st1) as [r2 st2].
    destruct Happs as [res [a2 [Hr2 [Ha2 [Hst2 [Hwres Heqres]]]]]]; subst r2.
    inversion Hrq; subst opt st2; clear Hrq.
    exists a2, c1; cbn beta iota; split_conj;
      [ eapply amap_extends_trans; eassumption | exact Hc1 | exact Hst2 | exact Hwres |].
    intros k g2 L2 e2' Htc Hsc Htop He2.
    destruct (expr_scoped_core_apps_inv Hsc) as [_ Hsc_args].
    assert (Hsc_maj : expr_scoped k (c_erase major)).
    { apply (proj1 (Forall_forall _ _) Hsc_args).
      eapply nth_error_In. rewrite nth_error_map, Hmaj. reflexivity. }
    assert (Hsc_fn : expr_scoped k (c_erase fn)).
    { apply (proj1 (Forall_forall _ _) Hsc_args).
      eapply nth_error_In. rewrite nth_error_map, Hfn. reflexivity. }
    destruct Htop as [Hfg [Hkle [Hfg2 [Hbase Hctx2]]]].
    assert (Htop' : VTrTopCtx env venv ps k (c_ctx_erase g) g2 L2) by (unfold VTrTopCtx; split_conj; assumption).
    destruct (VTrExpr_core_apps_inv He2) as [h' [args' [Heq_all [Htr_h Htr_args]]]].
    assert (Hmaj_m : nth_error (map c_erase args) idx = Some (c_erase major))
      by (rewrite nth_error_map, Hmaj; reflexivity).
    destruct (Forall2_nth_error Htr_args Hmaj_m) as [maj' [Hmaj' Htr_maj]].
    destruct (Hws_m k g2 L2 maj' Htc Hsc_maj Htop' (VTrExprS_to_VTrExpr Htr_maj)) as [Hsc_mw _].
    rewrite <- Hem in Hsc_mw; simpl in Hsc_mw.
    pose proof (proj2 (expr_scoped_app_inv Hsc_mw)) as Hsc_rep.
    split.
    + eapply expr_scoped_expr_eqb; [apply expr_eqb_sym; exact Heqres |].
      apply expr_scoped_core_apps; [exact Hsc_fn |].
      cbn [map]. constructor; [exact Hsc_rep | rewrite map_skipn; apply Forall_skipn; exact Hsc_args].
    + set (m_tbl := table_methods NormalReduction [] [] [(g2, c_erase major, c_erase maj_w)] [] [] []).
      assert (Hm_s : FullMethodsSound env venv ps false m_tbl).
      { apply table_methods_sound; [exact (css_env_sound Hst) | intro H; discriminate | constructor | constructor | | constructor | constructor | constructor].
        constructor; [|constructor]. intros L0 e0' Hctx0 He0'.
        exact (proj2 (Hws_m k g2 L0 e0' Htc Hsc_maj (VTrTopCtx_same_ctx Htop' Hctx0) He0')). }
      assert (Hcore : Checker.core_reduce_quotient m_tbl env g2 (core_apps (EConst n us) (map c_erase args)) =
                        Accept (Some (core_apps (EApp (c_erase fn) (c_erase rep)) (skipn (S idx) (map c_erase args))))).
      { unfold Checker.core_reduce_quotient.
        rewrite core_spine_core_apps_non_app by (intros ? ? H; discriminate).
        rewrite Hfd, Hkd, Hmp, Hmaj_m.
        rewrite nth_error_map, Hfn; simpl.
        unfold tbl_find1; rewrite (proj2 (ctx_alpha_eqb_iff _ _) (ctx_alpha_eq_refl Hfg2)), expr_eqb_refl; simpl.
        assert (Hspm : Checker.core_spine (c_erase maj_w) [] = (EConst cn cus, [c_erase ca1; c_erase ca2; c_erase rep])).
        { rewrite <- Hem. apply core_spine_core_apps_non_app; intros ? ? H; discriminate. }
        rewrite Hspm, Hfc, Hkc. reflexivity. }
      pose proof (core_reduce_quotient_sound (css_env_sound Hst) Hm_s Hctx2 He2 Hcore) as Hq_tr.
      eapply VTrExpr_expr_eqb_transfer; [apply expr_eqb_sym; exact Heqres |].
      cbn [map core_apps]. rewrite map_skipn. exact Hq_tr.
Qed.

Lemma c_reduce_quotient_sound env venv ps lookup nat_r str_r bool_r chk rec
    amap cmap st g e opt st' :
  CMethodsSound env venv ps lookup nat_r str_r bool_r chk rec ->
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_ctx_wf env venv ps amap cmap g ->
  c_wf amap e ->
  c_reduce_quotient lookup rec g e st = (Accept opt, st') ->
  exists amap' cmap',
    amap_extends amap amap' /\
    cmap_extends cmap cmap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
    match opt with
    | None => True
    | Some r => c_wf amap' r /\ WhnfSound env venv ps (c_ctx_erase g) (c_erase e) (c_erase r)
    end.
Proof.
  intros Hrec Hst Hcg Hwe Hrq.
  unfold c_reduce_quotient, c_ret in Hrq.
  pose proof (c_spine_erase e []) as He.
  pose proof (c_spine_wf Hwe (Forall_nil _)) as Hw.
  destruct (c_spine e []) as [head args]. simpl in He.
  destruct head as [| | | |? n us| | | | | | |];
    try (inversion Hrq; subst; exists amap, cmap; cbn beta iota; split_conj;
         [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | exact I]).
  rewrite (css_lookup Hst) in Hrq.
  destruct (find_decl n env) as [d|] eqn:Hfd;
    [| inversion Hrq; subst; exists amap, cmap; cbn beta iota; split_conj;
       [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | exact I]].
  destruct (decl_kind_of d) as [| | | | | | | | |qk| |] eqn:Hkd;
    try (inversion Hrq; subst; exists amap, cmap; cbn beta iota; split_conj;
         [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | exact I]).
  destruct Hw as [_ Hwa].
  destruct (c_reduce_quotient_parts_sound (us := us) Hrec Hst Hcg Hfd Hkd Hwa Hrq) as [a' [c' [Ha [Hc [Hst' Hopt]]]]].
  exists a', c'; split_conj; [exact Ha | exact Hc | exact Hst' |].
  destruct opt as [r|]; [|exact I].
  destruct Hopt as [Hwr Hws]. split; [exact Hwr |].
  simpl in He; rewrite <- He; exact Hws.
Qed.

(* --- Direct Structure-Eta Candidate Lemma & `c_to_constructor_sound` --- *)

Lemma VTrExpr_struct_eta_cand env venv ps g L owner us args reduced r' ty ty' cand :
  VEnvSound env venv ->
  VTrCtx env venv ps g L ->
  Checker.core_structure env owner = true ->
  VTrExpr env venv ps L reduced r' ->
  VTrExpr env venv ps L ty ty' ->
  VHasType venv (List.length ps) (vl_ctx L) r' ty' ->
  Checker.core_spine ty [] = (EConst owner us, args) ->
  Checker.core_make_structure env owner us args reduced = Some cand ->
  VTrExpr env venv ps L cand r'.
Proof.
  intros Hves Hctx Hkc_orig Hred Hty_tr Hr_ty Esp Hmk.
  pose proof (ves_wf Hves) as Hwf.
  pose proof (ves_inj Hves) as Hinj.
  pose proof (VTrCtx_to_VLCtxWF Hctx) as HwfL.
  pose proof (VLCtxWF_to_VCtxWF HwfL) as HG.
  pose proof (core_spine_core_apps ty []) as Hsp. rewrite Esp in Hsp. simpl in Hsp.
  unfold Checker.core_make_structure in Hmk.
  destruct (Checker.core_inductive env owner) as [info|] eqn:Hi; [|discriminate].
  destruct (ind_ctors info) as [|ctor [|? ?]] eqn:Hctors; try discriminate.
  destruct (Checker.core_constructor env ctor) as [c|] eqn:Hc; [|discriminate].
  inversion Hmk; subst cand; clear Hmk.
  pose proof Hkc_orig as Hkc.
  unfold Checker.core_structure in Hkc. rewrite Hi in Hkc.
  apply andb_true_iff in Hkc as [Hkc1 _].
  apply andb_true_iff in Hkc1 as [_ Hidx0].
  apply Nat.eqb_eq in Hidx0.
  unfold Checker.core_inductive in Hi.
  destruct (find_decl owner env) as [d_ind|] eqn:Hfind_ind; [|discriminate].
  destruct (decl_kind_of d_ind) eqn:Hk_ind; try discriminate.
  inversion Hi; subst i; clear Hi.
  assert (Hi' : Checker.core_inductive env owner = Some info)
    by (unfold Checker.core_inductive; rewrite Hfind_ind, Hk_ind; reflexivity).
  unfold Checker.core_constructor in Hc.
  destruct (find_decl ctor env) as [d_ctor|] eqn:Hfind_ctor; [|discriminate].
  destruct (decl_kind_of d_ctor) eqn:Hk_ctor; try discriminate.
  inversion Hc; subst c0; clear Hc.
  destruct (ves_ind_shape Hves Hfind_ind Hk_ind Hfind_ctor Hk_ctor) as [_ Hsh].
  rewrite Hctors in Hsh.
  destruct (Hsh (or_introl eq_refl)) as [Hcnp Hclen_p].
  rewrite <- Hsp in Hty_tr.
  destruct (VTrExpr_core_apps_inv Hty_tr) as [h' [args' [Heq_ty [Htr_h Htr_args]]]].
  inversion Htr_h as [| | | ? ? ci_ind ? us' Hci_ind Hus' Hlen_us | | | | | | | |]; subst.
  assert (Hr_ty_v : VHasType venv (List.length ps) (vl_ctx L) r' (vapps (VConst owner us') args'))
    by (eapply VHasType_conv_U; [exact Hwf | exact Hinj | exact HG | exact Hr_ty | apply VIsDefEqU_symm; exact Heq_ty]).
  destruct (VIsDefEq_isType Hwf HG Hr_ty_v) as [u_s Hu_s].
  pose proof (ves_ind_type_arity Hves HG Hi' Hu_s) as Hlen_args'.
  rewrite Hidx0, Nat.add_0_r in Hlen_args'.
  pose proof (ves_constants Hves Hfind_ind) as Hdc_ind.
  rewrite Hk_ind in Hdc_ind.
  destruct Hdc_ind as [ci_i [Hci_i [Huv_i _]]].
  rewrite Hci_ind in Hci_i. inversion Hci_i; subst ci_i; clear Hci_i.
  assert (Hwf_us' : Forall (vlevel_wf (List.length ps)) us') by (eapply TrLevels_wf; exact Hus').
  assert (Hlen_us' : List.length us' = List.length (decl_params d_ctor))
    by (rewrite <- (TrLevels_length Hus'); lia).
  destruct (ves_struct_eta Hves HG Hkc_orig Hi' Hctors Hfind_ctor Hk_ctor
              Hlen_args' Hcnp Hwf_us' Hlen_us' Hr_ty_v) as [Hprojs Heta].
  assert (Hlen_args : List.length args = ctor_num_params c)
    by (rewrite (Forall2_length Htr_args), Hlen_args', Hcnp; reflexivity).
  rewrite firstn_all2 by lia.
  pose proof (ves_constants Hves Hfind_ctor) as Hdc_ctor.
  rewrite Hk_ctor in Hdc_ctor.
  destruct Hdc_ctor as [ci_c [Hci_c [Huv_c _]]].
  assert (Hctor_tr : VTrExpr env venv ps L (EConst ctor us) (VConst ctor us'))
    by (apply VTrExprS_to_VTrExpr; eapply VTrExprS_const; [exact Hci_c | exact Hus' | lia]).
  assert (Hprojs_tr : Forall2 (VTrExpr env venv ps L)
      (map (fun i => EProj owner i reduced) (seq 0 (ctor_num_fields c)))
      (map (fun i => vproj_expr owner i us' args' r') (seq 0 (ctor_num_fields c)))).
  { assert (Hgen : forall start len,
      start + len <= ctor_num_fields c ->
      Forall2 (VTrExpr env venv ps L)
        (map (fun i => EProj owner i reduced) (seq start len))
        (map (fun i => vproj_expr owner i us' args' r') (seq start len))).
    { intros start len. revert start. induction len as [|len IH]; intros start Hle; simpl; [constructor |].
      constructor; [| apply IH; lia].
      destruct (Hprojs start ltac:(lia)) as [fty Hp].
      destruct Hred as [r0 [Hr0 [Tr Hreq]]].
      inversion Hp as [info0 ctor0 c0 d0 us0 ps0 idxs0 Hi0 Hc0 Hd0 Hk0 Hlt0 Hlp0 Hli0 Hw0 Hlu0 Hst0 Hpv0 Hty0].
      inversion Hpv0 as [Hpf_eq].
      assert (Hty0' : VHasType venv (List.length ps) (vl_ctx L)
          (VApp (vapps (VConst (proj_const_name owner start) us0) ps0) r') fty)
        by (rewrite <- Hpf_eq; exact Hty0).
      assert (Hpv_eq : VIsDefEqU venv (List.length ps) (vl_ctx L)
          (vproj_expr owner start us0 ps0 r0) (vproj_expr owner start us0 ps0 r')).
      { unfold vproj_expr in *.
        destruct (VHasType_app_inv Hwf HG Hty0') as [Ap [Bp [Hpf Hpe]]].
        destruct (VIsDefEq_uniq_same Hwf Hinj HG Hpe (VIsDefEq_refl_r Hreq)) as [up Hcp].
        exists (vinst0 Bp r0).
        eapply VDF_appDF; [exact Hpf | eapply VDF_defeqDF; [exact (VDF_symm Hcp) | exact Hreq]]. }
      destruct Hpv_eq as [Tpv Hpv_eq'].
      exists (vproj_expr owner start us0 ps0 r0); split.
      - eapply VTrExprS_proj; [exact Hr0 |].
        eapply VTrProj_intro; try eassumption; [| reflexivity | exact (VIsDefEq_refl_l Hpv_eq')].
        eapply VIsDefEqU_hasType_r; [exact Hwf | exact Hinj | exact HG | exact Hst0 |
          apply VIsDefEqU_symm; exists Tr; exact Hreq].
      - unfold vproj_expr in *. rewrite Hpf_eq. exists Tpv. exact Hpv_eq'. }
    apply Hgen; lia. }
  eapply VTrExpr_defeq_r; [exact Hves | exact HwfL | |].
  - eapply VTrExpr_core_apps; [exact Hves | exact HwfL | exact Hctor_tr | |].
    + apply Forall2_app; [apply Forall2_VTrExprS_to_VTrExpr; exact Htr_args | exact Hprojs_tr].
    + exists (vapps (VConst owner us') args'). exact (VIsDefEq_refl_r Heta).
  - exists (vapps (VConst owner us') args'). exact (VDF_symm Heta).
Qed.

Lemma c_to_constructor_sound env venv ps lookup nat_r str_r bool_r rec
    amap cmap st fuel g owner k_rule val res st' :
  CMethodsSound env venv ps lookup nat_r str_r bool_r true rec ->
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_ctx_wf env venv ps amap cmap g ->
  c_wf amap val ->
  c_to_constructor lookup env nat_r rec fuel g owner k_rule val st = (Accept res, st') ->
  exists amap' cmap',
    amap_extends amap amap' /\
    cmap_extends cmap cmap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
    c_wf amap' res /\
    WhnfSound env venv ps (c_ctx_erase g) (c_erase val) (c_erase res).
Proof.
  intros Hrec Hst Hcg Hwv Htc_act.
  unfold c_to_constructor, c_bind, c_pure, c_ret in Htc_act.
  destruct (cm_whnf rec g val st) as [[reduced| |] st1] eqn:Hwv_r; try discriminate.
  destruct (cms_whnf Hrec Hst Hcg Hwv Hwv_r) as [a1 [c1 [Ha1 [Hc1 [Hst1 [Hwred Hws_v]]]]]].
  assert (Htry_eta : forall st_e res_e,
    (if negb (k_rule || Accessor.core_structure (fun nm _ => lookup nm) env owner) then c_ret reduced
     else
       ty <-- cm_infer rec g reduced ;;
       ty <-- cm_whnf rec g ty ;;
       let '(head, args) := c_spine ty [] in
       match head with
       | CConst _ n us =>
           if negb (name_eqb n owner) then c_ret reduced else
           match c_make_structure lookup env owner us args reduced with
           | Some candidate =>
               if k_rule then
                 sort <-- cm_sort_of rec g ty ;;
                 prop <-- c_pure (c_is_prop_level fuel sort) ;;
                 if prop then
                   ct <-- cm_infer rec g candidate ;;
                   ok <-- cm_defeq rec g ty ct ;;
                   if ok then c_ret candidate else c_ret reduced
                 else c_ret reduced
               else
                 sort <-- cm_sort_of rec g ty ;;
                 if core_level_positive sort then c_ret candidate else c_ret reduced
           | None => c_ret reduced
           end
       | _ => c_ret reduced
       end) st1 = (Accept res_e, st_e) ->
    exists a' c',
      amap_extends a1 a' /\ cmap_extends c1 c' /\
      CStateSound env venv ps lookup nat_r str_r bool_r a' c' st_e /\
      c_wf a' res_e /\
      WhnfSound env venv ps (c_ctx_erase g) (c_erase reduced) (c_erase res_e)).
  { intros st_e res_e He_act.
    rewrite (c_core_structure_eq owner (css_lookup Hst1)) in He_act.
    destruct (k_rule || Checker.core_structure env owner) eqn:Hkc; simpl in He_act;
      [| inversion He_act; subst; exists a1, c1; split_conj;
         [apply amap_extends_refl | apply cmap_extends_refl | exact Hst1 | exact Hwred | apply WhnfSound_refl]].
    unfold c_bind, c_pure, c_ret in He_act.
    pose proof (c_ctx_wf_mono Ha1 Hc1 Hcg) as Hcg1.
    destruct (cm_infer rec g reduced st1) as [[ty0| |] st2] eqn:Hinf0; try discriminate.
    destruct (cms_infer Hrec Hst1 Hcg1 Hwred (or_introl eq_refl) Hinf0)
      as [a2 [c2 [Ha2 [Hc2 [Hst2 [Hwty0 [Hichk0 Hinochk0]]]]]]].
    pose proof (c_ctx_wf_mono Ha2 Hc2 Hcg1) as Hcg2.
    destruct (cm_whnf rec g ty0 st2) as [[ty| |] st3] eqn:Hwty; try discriminate.
    destruct (cms_whnf Hrec Hst2 Hcg2 Hwty0 Hwty) as [a3 [c3 [Ha3 [Hc3 [Hst3 [Hwty1 Hws_ty]]]]]].
    pose proof (amap_extends_trans Ha2 Ha3) as Ha23.
    pose proof (cmap_extends_trans Hc2 Hc3) as Hc23.
    pose proof (c_ctx_wf_mono Ha3 Hc3 Hcg2) as Hcg3.
    pose proof (c_spine_erase ty []) as Hty_sp.
    pose proof (c_spine_wf Hwty1 (Forall_nil _)) as Hty_w.
    destruct (c_spine ty []) as [head args]. simpl in Hty_sp.
    destruct head as [| | | |? n us| | | | | | |];
      try (inversion He_act; subst; exists a3, c3; split_conj;
           [exact Ha23 | exact Hc23 | exact Hst3 | exact (c_wf_mono Ha23 Hwred) | apply WhnfSound_refl]).
    destruct (name_eqb n owner) eqn:Eown; simpl in He_act;
      [| inversion He_act; subst; exists a3, c3; split_conj;
         [exact Ha23 | exact Hc23 | exact Hst3 | exact (c_wf_mono Ha23 Hwred) | apply WhnfSound_refl]].
    apply name_eqb_eq in Eown; subst n.
    destruct (c_make_structure lookup env owner us args reduced) as [cand|] eqn:Hmk;
      [| inversion He_act; subst; exists a3, c3; split_conj;
         [exact Ha23 | exact Hc23 | exact Hst3 | exact (c_wf_mono Ha23 Hwred) | apply WhnfSound_refl]].
    destruct Hty_w as [_ Hwargs].
    destruct (c_make_structure_wf (css_lookup Hst3) Hwargs (c_wf_mono Ha23 Hwred) Hmk) as [Hwcand Hmk_core].
    assert (Hsp_core : Checker.core_spine (c_erase ty) [] = (EConst owner us, map c_erase args))
      by (rewrite <- Hty_sp; apply core_spine_core_apps_non_app; intros ? ? H; discriminate).
    destruct k_rule.
    - (* K-rule *)
      destruct (cm_sort_of rec g ty st3) as [[su| |] st4] eqn:Hso; try discriminate.
      destruct (cm_sort_of_sound Hrec Hst3 Hcg3 Hwty1 (or_introl eq_refl) Hso)
        as [a4 [c4 [Ha4 [Hc4 [Hst4 [Hso_chk Hso_nochk]]]]]].
      destruct (c_is_prop_level fuel su) as [prop| |] eqn:Hprop; try discriminate.
      destruct prop;
        [| inversion He_act; subst; exists a4, c4; split_conj;
           [ eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption
           | exact Hst4 | exact (c_wf_mono (amap_extends_trans Ha23 Ha4) Hwred) | apply WhnfSound_refl]].
      pose proof (c_ctx_wf_mono Ha4 Hc4 Hcg3) as Hcg4.
      destruct (cm_infer rec g cand st4) as [[ct| |] st5] eqn:Hict; try discriminate.
      destruct (cms_infer Hrec Hst4 Hcg4 (c_wf_mono Ha4 Hwcand) (or_introl eq_refl) Hict)
        as [a5 [c5 [Ha5 [Hc5 [Hst5 [Hwct [Hichk_c _]]]]]]].
      pose proof (c_ctx_wf_mono Ha5 Hc5 Hcg4) as Hcg5.
      assert (Hfg : free_context (c_ctx_erase g) = [])
        by (unfold c_ctx_erase; simpl; rewrite (proj1 Hcg); reflexivity).
      pose proof (proj2 (ExprWT_infer_chk Hfg (Hichk0 eq_refl))) as Hty0_wt.
      pose proof (ExprWT_whnf Hfg Hws_ty Hty0_wt) as Hty_wt.
      pose proof (proj2 (ExprWT_infer_chk Hfg (Hichk_c eq_refl))) as Hct_wt.
      destruct (cm_defeq rec g ty ct st5) as [[ok| |] st6] eqn:Hok; try discriminate.
      destruct (cms_defeq Hrec Hst5 Hcg5 (c_wf_mono (amap_extends_trans Ha4 Ha5) Hwty1) Hwct Hty_wt Hct_wt Hok)
        as [a6 [c6 [Ha6 [Hc6 [Hst6 Hdeq]]]]].
      assert (Ha26 : amap_extends a1 a6)
        by (eapply amap_extends_trans; [exact Ha23 | eapply amap_extends_trans; [exact Ha4 | eapply amap_extends_trans; eassumption]]).
      assert (Hc26 : cmap_extends c1 c6)
        by (eapply cmap_extends_trans; [exact Hc23 | eapply cmap_extends_trans; [exact Hc4 | eapply cmap_extends_trans; eassumption]]).
      destruct ok;
        [| inversion He_act; subst; exists a6, c6; split_conj;
           [exact Ha26 | exact Hc26 | exact Hst6 | exact (c_wf_mono Ha26 Hwred) | apply WhnfSound_refl]].
      inversion He_act; subst res_e st_e; clear He_act.
      exists a6, c6; split_conj;
        [exact Ha26 | exact Hc26 | exact Hst6 | exact (c_wf_mono (amap_extends_trans Ha4 (amap_extends_trans Ha5 Ha6)) Hwcand) |].
      intros k g2 L2 r2' Htc Hsc Htop Hr2.
      destruct (Hinochk0 k g2 L2 r2' Htc Hsc Htop Hr2) as [Hsc_ty0 [ty0' [Hty0_tr Hr_ty0]]].
      destruct (Hws_ty k g2 L2 ty0' Htc Hsc_ty0 Htop Hty0_tr) as [Hsc_ty Hty_tr].
      rewrite <- Hty_sp in Hsc_ty.
      destruct (expr_scoped_core_apps_inv Hsc_ty) as [_ Hsc_args].
      assert (Hsc_cand : expr_scoped k (c_erase cand))
        by (eapply expr_scoped_core_make_structure; [exact Hsc_args | exact Hsc | exact Hmk_core]).
      split; [exact Hsc_cand |].
      rewrite Hty_sp in Hsc_ty.
      destruct (Hso_nochk k g2 L2 ty0' Htc Hsc_ty Htop Hty_tr) as [su' [Hsu [Hsu_wf Hty_su]]].
      destruct (proj2 (Hichk_c eq_refl) k g2 L2 Htc Hsc_cand Htop) as [Hsc_ct [cand' [ct' [Hcand_tr [Hct_tr Hcand_ct]]]]].
      pose proof (Hdeq eq_refl k g2 L2 ty0' ct' Htc Hsc_ty Hsc_ct Htop Hty_tr Hct_tr) as Hty_ct.
      destruct Htop as [_ [_ [_ [_ Hctx2]]]].
      pose proof (css_env_sound Hst) as Hves.
      pose proof (ves_wf Hves) as Hwf.
      pose proof (ves_inj Hves) as Hinj.
      pose proof (VTrCtx_to_VLCtxWF Hctx2) as HwfL2.
      pose proof (VLCtxWF_to_VCtxWF HwfL2) as HG2.
      assert (Hsu0 : vlevel_equiv su' VLZero) by (eapply c_is_prop_level_sound; eassumption).
      assert (Hty_prop : VHasType venv (List.length ps) (vl_ctx L2) ty0' (VSort VLZero)).
      { eapply VDF_defeqDF; [eapply VDF_sortDF; [exact Hsu_wf | exact I | exact Hsu0] | exact Hty_su]. }
      assert (Hcand_ty : VHasType venv (List.length ps) (vl_ctx L2) cand' ty0')
        by (eapply VHasType_conv_U; [exact Hwf | exact Hinj | exact HG2 | exact Hcand_ct | apply VIsDefEqU_symm; exact Hty_ct]).
      eapply VTrExpr_defeq_r; [exact Hves | exact HwfL2 | exact Hcand_tr |].
      exists ty0'. eapply VDF_proofIrrel; [exact Hty_prop | exact Hcand_ty | exact Hr_ty0].
    - (* Structure eta *)
      destruct (cm_sort_of rec g ty st3) as [[su| |] st4] eqn:Hso; try discriminate.
      destruct (cm_sort_of_sound Hrec Hst3 Hcg3 Hwty1 (or_introl eq_refl) Hso)
        as [a4 [c4 [Ha4 [Hc4 [Hst4 _]]]]].
      destruct (core_level_positive su);
        [| inversion He_act; subst; exists a4, c4; split_conj;
           [ eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption
           | exact Hst4 | exact (c_wf_mono (amap_extends_trans Ha23 Ha4) Hwred) | apply WhnfSound_refl]].
      inversion He_act; subst res_e st_e; clear He_act.
      exists a4, c4; split_conj;
        [ eapply amap_extends_trans; eassumption
        | eapply cmap_extends_trans; eassumption
        | exact Hst4
        | exact (c_wf_mono Ha4 Hwcand) |].
      intros k g2 L2 r2' Htc Hsc Htop Hr2.
      destruct (Hinochk0 k g2 L2 r2' Htc Hsc Htop Hr2) as [Hsc_ty0 [ty0' [Hty0_tr Hr_ty0]]].
      destruct (Hws_ty k g2 L2 ty0' Htc Hsc_ty0 Htop Hty0_tr) as [Hsc_ty Hty_tr].
      rewrite <- Hty_sp in Hsc_ty.
      destruct (expr_scoped_core_apps_inv Hsc_ty) as [_ Hsc_args].
      destruct Htop as [_ [_ [_ [_ Hctx2]]]].
      split; [eapply expr_scoped_core_make_structure; [exact Hsc_args | exact Hsc | exact Hmk_core] |].
      simpl in Hkc.
      eapply VTrExpr_struct_eta_cand;
        [ exact (css_env_sound Hst) | exact Hctx2 | exact Hkc | exact Hr2 | exact Hty_tr | exact Hr_ty0 | exact Hsp_core | exact Hmk_core ]. }
  (* Main match on reduced *)
  assert (Hnon_lit :
    (match fst (c_spine reduced []) with
     | CConst _ n _ =>
         match Accessor.core_constructor (fun nm _ => lookup nm) env n with
         | Some _ => c_ret reduced
         | None =>
             if negb (k_rule || Accessor.core_structure (fun nm _ => lookup nm) env owner) then c_ret reduced
             else
               ty <-- cm_infer rec g reduced ;;
               ty <-- cm_whnf rec g ty ;;
               let '(head, args) := c_spine ty [] in
               match head with
               | CConst _ n0 us =>
                   if negb (name_eqb n0 owner) then c_ret reduced else
                   match c_make_structure lookup env owner us args reduced with
                   | Some candidate =>
                       if k_rule then
                         sort <-- cm_sort_of rec g ty ;;
                         prop <-- c_pure (c_is_prop_level fuel sort) ;;
                         if prop then
                           ct <-- cm_infer rec g candidate ;;
                           ok <-- cm_defeq rec g ty ct ;;
                           if ok then c_ret candidate else c_ret reduced
                         else c_ret reduced
                       else
                         sort <-- cm_sort_of rec g ty ;;
                         if core_level_positive sort then c_ret candidate else c_ret reduced
                   | None => c_ret reduced
                   end
               | _ => c_ret reduced
               end
         end
     | _ =>
         if negb (k_rule || Accessor.core_structure (fun nm _ => lookup nm) env owner) then c_ret reduced
         else
           ty <-- cm_infer rec g reduced ;;
           ty <-- cm_whnf rec g ty ;;
           let '(head, args) := c_spine ty [] in
           match head with
           | CConst _ n0 us =>
               if negb (name_eqb n0 owner) then c_ret reduced else
               match c_make_structure lookup env owner us args reduced with
               | Some candidate =>
                   if k_rule then
                     sort <-- cm_sort_of rec g ty ;;
                     prop <-- c_pure (c_is_prop_level fuel sort) ;;
                     if prop then
                       ct <-- cm_infer rec g candidate ;;
                       ok <-- cm_defeq rec g ty ct ;;
                       if ok then c_ret candidate else c_ret reduced
                     else c_ret reduced
                   else
                     sort <-- cm_sort_of rec g ty ;;
                     if core_level_positive sort then c_ret candidate else c_ret reduced
               | None => c_ret reduced
               end
           | _ => c_ret reduced
           end
     end) st1 = (Accept res, st') ->
    exists amap' cmap',
      amap_extends amap amap' /\
      cmap_extends cmap cmap' /\
      CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
      c_wf amap' res /\
      WhnfSound env venv ps (c_ctx_erase g) (c_erase val) (c_erase res)).
  { intro Hnl.
    destruct (fst (c_spine reduced [])) as [| | | |? cn _| | | | | | |];
      try (destruct (Htry_eta st' res Hnl) as [a_e [c_e [Ha_e [Hc_e [Hst_e [Hw_e Hws_e]]]]]];
           exists a_e, c_e; split_conj;
             [ exact (amap_extends_trans Ha1 Ha_e)
             | exact (cmap_extends_trans Hc1 Hc_e)
             | exact Hst_e | exact Hw_e
             | eapply WhnfSound_trans; [exact Hws_v | exact Hws_e] ]).
    destruct (Accessor.core_constructor (fun nm _ => lookup nm) env cn).
    - inversion Hnl; subst; exists a1, c1; split_conj;
        [exact Ha1 | exact Hc1 | exact Hst1 | exact Hwred | exact Hws_v].
    - destruct (Htry_eta st' res Hnl) as [a_e [c_e [Ha_e [Hc_e [Hst_e [Hw_e Hws_e]]]]]].
      exists a_e, c_e; split_conj;
        [ exact (amap_extends_trans Ha1 Ha_e)
        | exact (cmap_extends_trans Hc1 Hc_e)
        | exact Hst_e | exact Hw_e
        | eapply WhnfSound_trans; [exact Hws_v | exact Hws_e] ]. }
  destruct reduced as [| | | | | | | | | | |? lit]; try (exact (Hnon_lit Htc_act)).
  (* CLit case *)
  destruct lit as [n|s].
  - destruct (name_eqb owner core_nat_name && nat_r) eqn:Enr.
    + apply andb_true_iff in Enr as [Eown Hnr].
      inversion Htc_act; subst res st1; clear Htc_act.
      destruct (c_nat_constructor_wf a1 n) as [Hwc Hec].
      exists a1, c1; split_conj; [exact Ha1 | exact Hc1 | exact Hst1 | exact Hwc |].
      eapply WhnfSound_trans; [exact Hws_v |].
      intros k g2 L2 e2' Htc Hsc Htop He2.
      rewrite Hec. split; [apply expr_scoped_nat_constructor |].
      destruct Htop as [_ [_ [_ [_ Hctx2]]]].
      destruct (VTrExpr_inv_natlit He2) as [Hnat_env [Hnty Heq]].
      assert (Hnc_tr : VTrExpr env venv ps L2 (Checker.core_nat_constructor n) (natLit n)).
      { unfold Checker.core_nat_constructor.
        destruct n as [|p].
        - rewrite natLit_0.
          pose proof (VHasType_const_inv (ves_wf (css_env_sound Hst)) (VTrCtx_to_VCtxWF Hctx2)
                        (eq_rect _ (fun x => VHasType _ _ _ x _) Hnty _ (natLit_0))) as [ci [Hci [_ Hlen]]].
          apply VTrExprS_to_VTrExpr; eapply VTrExprS_const; [exact Hci | constructor | simpl in *; lia].
        - replace (natLit (N.pos p)) with (VApp (VConst core_succ_name []) (natLit (N.pred (N.pos p))))
            in Hnty |- * by (rewrite <- natLit_succ; f_equal; lia).
          destruct (VHasType_app_inv (ves_wf (css_env_sound Hst)) (VTrCtx_to_VCtxWF Hctx2) Hnty)
            as [As [Bs [Hs_ty Hp_ty]]].
          destruct (VHasType_const_inv (ves_wf (css_env_sound Hst)) (VTrCtx_to_VCtxWF Hctx2) Hs_ty)
            as [ci [Hci [_ Hlen]]].
          apply VTrExprS_to_VTrExpr.
          eapply VTrExprS_app; [exact Hs_ty | exact Hp_ty | |].
          + eapply VTrExprS_const; [exact Hci | constructor | simpl in *; lia].
          + eapply VTrExprS_natlit; [exact Hnat_env |].
            eapply (@natLit_has_type env); [exact (VEnvWF_closed (ves_wf (css_env_sound Hst))) | exact (ves_prims (css_env_sound Hst)) | exact Hnat_env]. }
      eapply VTrExpr_defeq_r; [exact (css_env_sound Hst) | exact (VTrCtx_to_VLCtxWF Hctx2) | exact Hnc_tr | exact Heq].
    + inversion Htc_act; subst res st1; exists a1, c1; split_conj;
        [exact Ha1 | exact Hc1 | exact Hst1 | exact Hwred | exact Hws_v].
  - destruct (c_expand_string s) as [exp| |] eqn:Hexp; try discriminate.
    destruct (c_expand_string_wf a1 Hexp) as [Hwexp Hexp_core].
    destruct (cms_whnf Hrec Hst1 (c_ctx_wf_mono Ha1 Hc1 Hcg) Hwexp Htc_act)
      as [a2 [c2 [Ha2 [Hc2 [Hst2 [Hw2 Hws2]]]]]].
    exists a2, c2; split_conj;
      [ eapply amap_extends_trans; eassumption
      | eapply cmap_extends_trans; eassumption
      | exact Hst2 | exact Hw2 |].
    eapply WhnfSound_trans; [exact Hws_v |].
    intros k g2 L2 e2' Htc' Hsc' Htop' He2'.
    destruct (VTrExpr_inv_strlit He2') as [s' [Hstr [Htrs [_ Heq_s]]]].
    assert (Hexp_tr : VTrExpr env venv ps L2 (c_erase exp) e2').
    { exists s'; split;
        [ eapply VTrExprS_core_expand_string;
          [ exact (css_env_sound Hst)
          | exact (VTrCtx_to_VLCtxWF (proj2 (proj2 (proj2 (proj2 Htop')))))
          | exact Hstr | exact Hexp_core | exact Htrs ]
        | exact Heq_s ]. }
    assert (Hexp_sc : expr_scoped k (c_erase exp))
      by (eapply expr_scoped_expand_string; exact Hexp_core).
    exact (Hws2 k g2 L2 e2' Htc' Hexp_sc Htop' Hexp_tr).
Qed.

(* --- Recursor Reduction --- *)

Lemma c_reduce_recursor_compiled_sound env venv ps lookup nat_r str_r bool_r rec
    amap cmap st fuel g rname cd us args opt st' :
  CMethodsSound env venv ps lookup nat_r str_r bool_r true rec ->
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_ctx_wf env venv ps amap cmap g ->
  find_decl rname env = Some (cd_decl cd) ->
  compiled_decl_wf amap cd ->
  Forall (c_wf amap) args ->
  c_reduce_recursor_compiled lookup env nat_r rec fuel g cd us args st = (Accept opt, st') ->
  exists amap' cmap',
    amap_extends amap amap' /\
    cmap_extends cmap cmap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
    match opt with
    | None => True
    | Some r =>
        c_wf amap' r /\
        WhnfSound env venv ps (c_ctx_erase g) (core_apps (EConst rname us) (map c_erase args)) (c_erase r)
    end.
Proof.
  intros Hrec Hst Hcg Hfd Hwcd Hwa Hrr.
  unfold c_reduce_recursor_compiled, c_bind, c_pure, c_ret in Hrr.
  cbv zeta in Hrr.
  destruct (decl_kind_of (cd_decl cd)) as [| | | | | | |info| | | |] eqn:Hkd;
    try (inversion Hrr; subst; exists amap, cmap; cbn beta iota; split_conj;
         [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | exact I]).
  set (first_idx := rec_num_params info + rec_num_motives info + rec_num_minors info) in *.
  set (major_idx := first_idx + rec_num_indices info) in *.
  destruct (nth_error args major_idx) as [major|] eqn:Hmaj;
    [| inversion Hrr; subst; exists amap, cmap; cbn beta iota; split_conj;
       [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | exact I]].
  destruct (cd_major_induct cd) as [owner|] eqn:Hown; [|discriminate].
  assert (Hwmaj : c_wf amap major) by (exact (proj1 (Forall_forall _ _) Hwa major (nth_error_In _ _ Hmaj))).
  destruct (c_to_constructor lookup env nat_r rec fuel g owner (rec_k info) major st) as [[maj1| |] st1] eqn:Htc;
    try discriminate.
  destruct (c_to_constructor_sound Hrec Hst Hcg Hwmaj Htc)
    as [a1 [c1 [Ha1 [Hc1 [Hst1 [Hwmaj1 Hws_m]]]]]].
  pose proof (c_spine_erase maj1 []) as Hem.
  pose proof (c_spine_wf Hwmaj1 (Forall_nil _)) as Hwm2.
  destruct (c_spine maj1 []) as [ctor fields]. simpl in Hem.
  destruct ctor as [| | | |? cn cus| | | | | | |];
    try (inversion Hrr; subst; exists a1, c1; cbn beta iota; split_conj;
         [exact Ha1 | exact Hc1 | exact Hst1 | exact I]).
  destruct (c_find_compiled_rule cn (cd_rules cd)) as [[nf rhs_c]|] eqn:Hfr;
    [| inversion Hrr; subst; exists a1, c1; cbn beta iota; split_conj;
       [exact Ha1 | exact Hc1 | exact Hst1 | exact I]].
  rewrite (c_core_constructor_eq cn (css_lookup Hst1)) in Hrr.
  destruct (Checker.core_constructor env cn) as [ci|] eqn:Hci;
    [| inversion Hrr; subst; exists a1, c1; cbn beta iota; split_conj;
       [exact Ha1 | exact Hc1 | exact Hst1 | exact I]].
  destruct (name_eqb (ctor_induct ci) owner &&
            Nat.eqb (List.length fields) (ctor_num_params ci + ctor_num_fields ci) &&
            Nat.eqb nf (ctor_num_fields ci) &&
            Nat.eqb (List.length us) (List.length (decl_params (cd_decl cd)))) eqn:Hchk;
    cbn [negb] in Hrr;
    [| inversion Hrr; subst; exists a1, c1; cbn beta iota; split_conj;
       [exact Ha1 | exact Hc1 | exact Hst1 | exact I]].
  destruct (c_find_compiled_rule_sound Hkd (compiled_decl_wf_mono Ha1 Hwcd) Hfr)
    as [rule [Hrule [Hnf_eq [Hwrhs Heqrhs]]]].
  pose proof (c_subst_levels_cached_sound (decl_params (cd_decl cd)) us Hst1 Hwrhs) as Hsl.
  destruct (c_subst_levels_cached (decl_params (cd_decl cd)) us rhs_c st1) as [r2 st2].
  destruct Hsl as [rhs_inst [a2 [Hr2 [Ha2 [Hst2 [Hwr_inst Heqr_inst]]]]]]; subst r2.
  destruct Hwm2 as [_ Hwflds].
  set (new_args := firstn first_idx args ++ skipn (ctor_num_params ci) fields ++ skipn (S major_idx) args) in *.
  assert (Hw_na : Forall (c_wf a2) new_args).
  { unfold new_args. apply Forall_app; split; [apply Forall_firstn | apply Forall_app; split; [apply Forall_skipn | apply Forall_skipn]].
    - eapply Forall_impl; [|exact Hwa]; intros x Hx; exact (c_wf_mono (amap_extends_trans Ha1 Ha2) Hx).
    - eapply Forall_impl; [|exact Hwflds]; intros x Hx; exact (c_wf_mono Ha2 Hx).
    - eapply Forall_impl; [|exact Hwa]; intros x Hx; exact (c_wf_mono (amap_extends_trans Ha1 Ha2) Hx). }
  pose proof (c_id_op_sound Hst2
    (f := cm_beta_id rhs_inst new_args)
    (P := fun a' r => c_wf a' r /\ expr_eqb (c_erase r) (Checker.core_beta (c_erase rhs_inst) (map c_erase new_args)) = true)
    (fun nid Hfr0 => cm_beta_id_sound Hfr0 Hwr_inst Hw_na)) as Hb.
  destruct (c_id_op (cm_beta_id rhs_inst new_args) st2) as [r3 st3].
  destruct Hb as [res [a3 [Hr3 [Ha3 [Hst3 [Hwres Heqres]]]]]]; subst r3.
  inversion Hrr; subst opt st3; clear Hrr.
  exists a3, c1; cbn beta iota; split_conj;
    [ eapply amap_extends_trans; [exact Ha1 | eapply amap_extends_trans; eassumption]
    | exact Hc1 | exact Hst3 | exact Hwres |].
  (* Verify WhnfSound using ves_recursor_iota + core_beta_sound *)
  apply andb_true_iff in Hchk as [Hchk1 Hlu].
  apply andb_true_iff in Hchk1 as [Hchk2 Hnf].
  apply andb_true_iff in Hchk2 as [Ho Hlf].
  apply name_eqb_eq in Ho; apply Nat.eqb_eq in Hlf; apply Nat.eqb_eq in Hnf; apply Nat.eqb_eq in Hlu.
  assert (Hown_core : core_major_induct major_idx (decl_type (cd_decl cd)) = Some owner).
  { destruct Hwcd as [_ [_ Hkcd]]. rewrite Hkd in Hkcd. destruct Hkcd as [Hme _].
    rewrite Hown in Hme. symmetry; exact Hme. }
  intros k g2 L2 e2' Htc_g Hsc Htop He2.
  destruct (expr_scoped_core_apps_inv Hsc) as [_ Hsc_args].
  assert (Hmaj_m : nth_error (map c_erase args) major_idx = Some (c_erase major))
    by (rewrite nth_error_map, Hmaj; reflexivity).
  assert (Hsc_maj : expr_scoped k (c_erase major))
    by (exact (proj1 (Forall_forall _ _) Hsc_args _ (nth_error_In _ _ Hmaj_m))).
  destruct Htop as [Hfg [Hkle [Hfg2 [Hbase Hctx2]]]].
  assert (Htop' : VTrTopCtx env venv ps k (c_ctx_erase g) g2 L2) by (unfold VTrTopCtx; split_conj; assumption).
  pose proof (css_env_sound Hst) as Hves.
  pose proof (ves_wf Hves) as Hwf.
  pose proof (ves_inj Hves) as Hinj.
  pose proof (VTrCtx_to_VLCtxWF Hctx2) as HwfL2.
  pose proof (VLCtxWF_to_VCtxWF HwfL2) as HG2.
  destruct (VTrExpr_core_apps_inv He2) as [h' [args' [Heq_all [Htr_h Htr_args]]]].
  inversion Htr_h as [| | | ? ? cir ? us' Hcir Hus' Hlen_us | | | | | | | |]; subst.
  destruct (Forall2_nth_error Htr_args Hmaj_m) as [maj' [Hmaj' Htr_maj]].
  destruct (Hws_m k g2 L2 maj' Htc_g Hsc_maj Htop' (VTrExprS_to_VTrExpr Htr_maj)) as [Hsc_m1 Hmaj1_tr].
  rewrite <- Hem in Hsc_m1, Hmaj1_tr.
  destruct (expr_scoped_core_apps_inv Hsc_m1) as [_ Hsc_flds].
  assert (Hsc_rhs : expr_scoped 0 (rule_rhs rule))
    by (eapply expr_scoped_rule_rhs; [exact Hves | exact Hfd | exact Hkd | exact (core_find_rule_In Hrule)]).
  assert (Hsc_ri : expr_scoped k (c_erase rhs_inst)).
  { eapply expr_scoped_expr_eqb; [apply expr_eqb_sym; exact Heqr_inst |].
    apply expr_scoped_subst_levels. eapply expr_scoped_expr_eqb; [apply expr_eqb_sym; exact Heqrhs |].
    exact (expr_scoped_mono (Nat.le_0_l k) Hsc_rhs). }
  assert (Hsc_na : Forall (expr_scoped k) (map c_erase new_args)).
  { unfold new_args. rewrite !map_app, <- firstn_map, !map_skipn.
    apply Forall_app; split; [apply Forall_firstn; exact Hsc_args |].
    apply Forall_app; split; [apply Forall_skipn; exact Hsc_flds | apply Forall_skipn; exact Hsc_args]. }
  split; [eapply expr_scoped_expr_eqb; [apply expr_eqb_sym; exact Heqres | apply expr_scoped_core_beta; assumption] |].
  destruct (VTrExpr_core_apps_inv Hmaj1_tr) as [c' [fields' [Heq_maj [Htr_c Htr_fields]]]].
  inversion Htr_c as [| | | ? ? cic ? cus' Hcic Hcus' Hlen_cus | | | | | | | |]; subst.
  set (args'' := replace_nth major_idx (vapps (VConst cn cus') fields') args').
  assert (Hargs_wf : Forall (VExprWF venv (List.length ps) (vl_ctx L2)) args')
    by (eapply vapps_args_wf; [exact Hwf | exact HG2 | exact (VIsDefEqU_refl_l Heq_all)]).
  assert (Hargs_eq : Forall2 (VIsDefEqU venv (List.length ps) (vl_ctx L2)) args' args'')
    by (apply Forall2_VIsDefEqU_replace_nth with (x := maj');
        [exact Hargs_wf | exact Hmaj' | apply VIsDefEqU_symm; exact Heq_maj]).
  assert (Hh_refl : VIsDefEqU venv (List.length ps) (vl_ctx L2) (VConst rname us') (VConst rname us'))
    by (destruct (VTrExprS_has_type Htr_h) as [T HT]; exists T; exact HT).
  destruct (vapps_defeq_congr_l Hwf Hinj HG2 (VIsDefEqU_refl_l Heq_all) Hh_refl Hargs_eq)
    as [Hwf_args'' Hcongr].
  assert (Hmaj'' : nth_error args'' major_idx = Some (vapps (VConst cn cus') fields'))
    by (apply replace_nth_same; apply nth_error_Some; rewrite Hmaj'; discriminate).
  destruct (ves_recursor_rhs Hves Hfd Hkd (core_find_rule_In Hrule)) as [rhs_v Hrhs_tr].
  assert (Hwf_us' : Forall (vlevel_wf (List.length ps)) us') by (eapply TrLevels_wf; exact Hus').
  assert (Hlen_us' : List.length us' = List.length (decl_params (cd_decl cd)))
    by (rewrite <- (TrLevels_length Hus'); exact Hlu).
  assert (Hlen_f' : List.length fields' = ctor_num_params ci + ctor_num_fields ci)
    by (rewrite <- (Forall2_length Htr_fields), length_map; exact Hlf).
  assert (Hrn : rule_nfields rule = ctor_num_fields ci) by lia.
  pose proof (ves_recursor_iota Hves HG2 Hfd Hkd eq_refl Hown_core Hmaj'' Hrule Hci eq_refl
                Hlen_f' Hrn Hlen_us' Hwf_us' Hrhs_tr Hwf_args'') as Hiota.
  unfold args'' in Hiota.
  rewrite replace_nth_firstn in Hiota by (unfold major_idx; lia).
  rewrite replace_nth_skipn in Hiota by (unfold major_idx; lia).
  assert (Hrhs_inst_tr : VTrExpr env venv ps L2 (c_erase rhs_inst) (vinstL us' rhs_v)).
  { eapply VTrExpr_expr_eqb_transfer.
    - apply expr_eqb_sym. eapply expr_eqb_trans; [exact Heqr_inst | apply expr_eqb_subst_levels; exact Heqrhs].
    - apply VTrExpr_closed_to_any; [exact Hwf |].
      eapply VTrExpr_subst_levels; [exact Hlu | exact Hus' | exact Hrhs_tr]. }
  assert (Happs_tr : VTrExpr env venv ps L2 (core_apps (c_erase rhs_inst) (map c_erase new_args)) e2').
  { eapply VTrExpr_defeq_r; [exact Hves | exact HwfL2 | |].
    - unfold new_args; rewrite !map_app, <- firstn_map, !map_skipn.
      eapply VTrExpr_core_apps; [exact Hves | exact HwfL2 | exact Hrhs_inst_tr | | exact (VIsDefEqU_refl_r Hiota)].
      apply Forall2_app; [apply Forall2_firstn; apply Forall2_VTrExprS_to_VTrExpr; exact Htr_args |].
      apply Forall2_app; [apply Forall2_skipn; apply Forall2_VTrExprS_to_VTrExpr; exact Htr_fields |].
      apply Forall2_skipn; apply Forall2_VTrExprS_to_VTrExpr; exact Htr_args.
    - eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 | apply VIsDefEqU_symm; exact Hiota |].
      eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 | apply VIsDefEqU_symm; exact Hcongr | exact Heq_all]. }
  eapply VTrExpr_expr_eqb_transfer; [apply expr_eqb_sym; exact Heqres |].
  exact (core_beta_sound Hves HwfL2 Happs_tr).
Qed.

Lemma c_reduce_recursor_sound env venv ps lookup nat_r str_r bool_r rec
    amap cmap st fuel g e opt st' :
  CMethodsSound env venv ps lookup nat_r str_r bool_r true rec ->
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_ctx_wf env venv ps amap cmap g ->
  c_wf amap e ->
  c_reduce_recursor lookup env nat_r str_r rec fuel g e st = (Accept opt, st') ->
  exists amap' cmap',
    amap_extends amap amap' /\
    cmap_extends cmap cmap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
    match opt with
    | None => True
    | Some r => c_wf amap' r /\ WhnfSound env venv ps (c_ctx_erase g) (c_erase e) (c_erase r)
    end.
Proof.
  intros Hrec Hst Hcg Hwe Hrr.
  unfold c_reduce_recursor, c_bind, c_ret in Hrr.
  pose proof (c_spine_erase e []) as He.
  pose proof (c_spine_wf Hwe (Forall_nil _)) as Hw.
  destruct (c_spine e []) as [head args]. simpl in He.
  destruct head as [| | | |? n us| | | | | | |];
    try (inversion Hrr; subst; exists amap, cmap; cbn beta iota; split_conj;
         [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | exact I]).
  pose proof (c_get_compiled_sound n Hst) as Hgc.
  destruct (c_get_compiled lookup env nat_r str_r n st) as [r1 st1].
  destruct Hgc as [copt [a1 [Hr1 [Ha1 [Hst1 Hcopt]]]]]; subst r1.
  destruct copt as [cd|];
    [| inversion Hrr; subst; exists a1, cmap; cbn beta iota; split_conj;
       [exact Ha1 | apply cmap_extends_refl | exact Hst1 | exact I]].
  destruct Hcopt as [Hfd Hwcd]. destruct Hw as [_ Hwa].
  assert (Hwa1 : Forall (c_wf a1) args)
    by (eapply Forall_impl; [|exact Hwa]; intros x Hx; exact (c_wf_mono Ha1 Hx)).
  destruct (c_reduce_recursor_compiled_sound Hrec Hst1 (c_ctx_wf_mono Ha1 (@cmap_extends_refl _) Hcg) Hfd Hwcd Hwa1 Hrr)
    as [a2 [c2 [Ha2 [Hc2 [Hst2 Hopt]]]]].
  exists a2, c2; split_conj; [eapply amap_extends_trans; eassumption | exact Hc2 | exact Hst2 |].
  destruct opt as [r|]; [|exact I].
  destruct Hopt as [Hwr Hws]. split; [exact Hwr |].
  simpl in He; rewrite <- He; exact Hws.
Qed.

(* --- Projection Reduction --- *)

Lemma c_reduce_projection_with_sound env venv ps lookup nat_r str_r bool_r chk rec reduce
    amap cmap st g owner idx val opt st' :
  CMethodsSound env venv ps lookup nat_r str_r bool_r chk rec ->
  (forall a0 c0 s0 g0 e0 r0 s1,
     CStateSound env venv ps lookup nat_r str_r bool_r a0 c0 s0 ->
     c_ctx_wf env venv ps a0 c0 g0 ->
     c_wf a0 e0 ->
     reduce g0 e0 s0 = (Accept r0, s1) ->
     exists a1 c1, amap_extends a0 a1 /\ cmap_extends c0 c1 /\
       CStateSound env venv ps lookup nat_r str_r bool_r a1 c1 s1 /\
       c_wf a1 r0 /\ WhnfSound env venv ps (c_ctx_erase g0) (c_erase e0) (c_erase r0)) ->
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_ctx_wf env venv ps amap cmap g ->
  c_wf amap val ->
  c_reduce_projection_with lookup env rec reduce g owner idx val st = (Accept opt, st') ->
  exists amap' cmap',
    amap_extends amap amap' /\
    cmap_extends cmap cmap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
    match opt with
    | None => True
    | Some r => c_wf amap' r /\ WhnfSound env venv ps (c_ctx_erase g) (EProj owner idx (c_erase val)) (c_erase r)
    end.
Proof.
  intros Hrec Hred_s Hst Hcg Hwv Hrp.
  unfold c_reduce_projection_with, c_bind, c_pure, c_ret in Hrp.
  destruct (reduce g val st) as [[r1| |] st1] eqn:Hr1; try discriminate.
  destruct (Hred_s _ _ _ _ _ _ _ Hst Hcg Hwv Hr1) as [a1 [c1 [Ha1 [Hc1 [Hst1 [Hwr1 Hws1]]]]]].
  assert (Hr2 : exists r2 a2 c2 st2,
    amap_extends a1 a2 /\ cmap_extends c1 c2 /\
    CStateSound env venv ps lookup nat_r str_r bool_r a2 c2 st2 /\
    c_wf a2 r2 /\
    WhnfSound env venv ps (c_ctx_erase g) (c_erase val) (c_erase r2) /\
    (let '(head, args) := c_spine r2 [] in
     match head with
     | CConst _ n _ =>
         match Accessor.core_constructor (fun nm _ => lookup nm) env n with
         | Some ci =>
             if name_eqb (ctor_induct ci) owner && (idx <? ctor_num_fields ci) &&
                Nat.eqb (List.length args) (ctor_num_params ci + ctor_num_fields ci)
             then c_ret (nth_error args (ctor_num_params ci + idx))
             else c_ret None
         | None => c_ret None
         end
     | _ => c_ret None
     end) st2 = (Accept opt, st')).
  { assert (Hsame : forall r,
      c_wf a1 r ->
      WhnfSound env venv ps (c_ctx_erase g) (c_erase val) (c_erase r) ->
      (let '(head, args) := c_spine r [] in
       match head with
       | CConst _ n _ =>
           match Accessor.core_constructor (fun nm _ => lookup nm) env n with
           | Some ci =>
               if name_eqb (ctor_induct ci) owner && (idx <? ctor_num_fields ci) &&
                  Nat.eqb (List.length args) (ctor_num_params ci + ctor_num_fields ci)
               then c_ret (nth_error args (ctor_num_params ci + idx))
               else c_ret None
           | None => c_ret None
           end
       | _ => c_ret None
       end) st1 = (Accept opt, st') ->
      exists r2 a2 c2 st2,
        amap_extends a1 a2 /\ cmap_extends c1 c2 /\
        CStateSound env venv ps lookup nat_r str_r bool_r a2 c2 st2 /\
        c_wf a2 r2 /\
        WhnfSound env venv ps (c_ctx_erase g) (c_erase val) (c_erase r2) /\
        (let '(head, args) := c_spine r2 [] in
         match head with
         | CConst _ n _ =>
             match Accessor.core_constructor (fun nm _ => lookup nm) env n with
             | Some ci =>
                 if name_eqb (ctor_induct ci) owner && (idx <? ctor_num_fields ci) &&
                    Nat.eqb (List.length args) (ctor_num_params ci + ctor_num_fields ci)
                 then c_ret (nth_error args (ctor_num_params ci + idx))
                 else c_ret None
             | None => c_ret None
             end
         | _ => c_ret None
         end) st2 = (Accept opt, st')).
    { intros r Hwr Hws Hst_r. exists r, a1, c1, st1; split_conj;
        [apply amap_extends_refl | apply cmap_extends_refl | exact Hst1 | exact Hwr | exact Hws | exact Hst_r]. }
    destruct r1 as [| | | | | | | | | | |? [n|s]];
      try (exact (Hsame _ Hwr1 Hws1 Hrp)).
    destruct (c_expand_string s) as [exp| |] eqn:Hexp; try discriminate.
    destruct (c_expand_string_wf a1 Hexp) as [Hwexp Hexp_core].
    destruct (cm_whnf rec g exp st1) as [[r2| |] st2] eqn:Hw2; try discriminate.
    destruct (cms_whnf Hrec Hst1 (c_ctx_wf_mono Ha1 Hc1 Hcg) Hwexp Hw2) as [a2 [c2 [Ha2 [Hc2 [Hst2 [Hwr2 Hws2]]]]]].
    exists r2, a2, c2, st2; split_conj; [exact Ha2 | exact Hc2 | exact Hst2 | exact Hwr2 | | exact Hrp].
    eapply WhnfSound_trans; [exact Hws1 |].
    intros k g2 L2 v' Htc Hsc Htop Hv'.
    destruct (VTrExpr_inv_strlit Hv') as [s' [Hstr [Htrs [_ Heq_s]]]].
    assert (Hexp_tr : VTrExpr env venv ps L2 (c_erase exp) v')
      by (exists s'; split;
          [ eapply VTrExprS_core_expand_string;
            [ exact (css_env_sound Hst)
            | exact (VTrCtx_to_VLCtxWF (proj2 (proj2 (proj2 (proj2 Htop)))))
            | exact Hstr | exact Hexp_core | exact Htrs ]
          | exact Heq_s ]).
    exact (Hws2 k g2 L2 v' Htc (expr_scoped_expand_string k Hexp_core) Htop Hexp_tr). }
  destruct Hr2 as [r2 [a2 [c2 [st2 [Ha2 [Hc2 [Hst2 [Hwr2 [Hws2 Hstep]]]]]]]]].
  pose proof (c_spine_erase r2 []) as Her2.
  pose proof (c_spine_wf Hwr2 (Forall_nil _)) as Hwr2_sp.
  destruct (c_spine r2 []) as [head args]. simpl in Her2.
  assert (Ha12 : amap_extends amap a2) by (eapply amap_extends_trans; eassumption).
  assert (Hc12 : cmap_extends cmap c2) by (eapply cmap_extends_trans; eassumption).
  unfold c_ret in Hstep.
  destruct head as [| | | |? cn cus| | | | | | |];
    try (inversion Hstep; subst; exists a2, c2; cbn beta iota; split_conj; [exact Ha12 | exact Hc12 | exact Hst2 | exact I]).
  rewrite (@c_core_constructor_eq lookup env cn (css_lookup Hst2)) in Hstep.
  destruct (Checker.core_constructor env cn) as [ci|] eqn:Hci;
    [| inversion Hstep; subst; exists a2, c2; cbn beta iota; split_conj; [exact Ha12 | exact Hc12 | exact Hst2 | exact I]].
  destruct (name_eqb (ctor_induct ci) owner && (idx <? ctor_num_fields ci) &&
            Nat.eqb (List.length args) (ctor_num_params ci + ctor_num_fields ci)) eqn:Hchk;
    [| inversion Hstep; subst; exists a2, c2; cbn beta iota; split_conj; [exact Ha12 | exact Hc12 | exact Hst2 | exact I]].
  inversion Hstep; subst opt st2; clear Hstep.
  destruct (nth_error args (ctor_num_params ci + idx)) as [fval|] eqn:Hfv;
    [| exists a2, c2; cbn beta iota; split_conj; [exact Ha12 | exact Hc12 | exact Hst2 | exact I]].
  destruct Hwr2_sp as [_ Hwa2].
  exists a2, c2; cbn beta iota; split_conj;
    [exact Ha12 | exact Hc12 | exact Hst2 | exact (proj1 (Forall_forall _ _) Hwa2 fval (nth_error_In _ _ Hfv)) |].
  intros k g2 L2 e2' Htc Hsc Htop He2.
  destruct Htop as [Hfg [Hkle [Hfg2 [Hbase Hctx2]]]].
  assert (Htop' : VTrTopCtx env venv ps k (c_ctx_erase g) g2 L2) by (unfold VTrTopCtx; split_conj; assumption).
  destruct (VTrExpr_inv_proj He2) as [val' [pv [fty [Hval [Hproj Heq_pv]]]]].
  destruct (Hws2 k g2 L2 val' Htc Hsc Htop' Hval) as [Hsc_r2 Hr2_tr].
  rewrite <- Her2 in Hsc_r2.
  destruct (expr_scoped_core_apps_inv Hsc_r2) as [_ Hsc_args].
  assert (Hfv_m : nth_error (map c_erase args) (ctor_num_params ci + idx) = Some (c_erase fval))
    by (rewrite nth_error_map, Hfv; reflexivity).
  split; [exact (proj1 (Forall_forall _ _) Hsc_args _ (nth_error_In _ _ Hfv_m)) |].
  assert (Hcore : Checker.core_reduce_proj_core env idx (c_erase r2) = Some (c_erase fval)).
  { unfold Checker.core_reduce_proj_core.
    assert (Hsp : Checker.core_spine (c_erase r2) [] = (EConst cn cus, map c_erase args))
      by (rewrite <- Her2; apply core_spine_core_apps_non_app; intros ? ? H; discriminate).
    rewrite Hsp, Hci, length_map.
    apply andb_true_iff in Hchk as [Hchk1 Hlen]. apply andb_true_iff in Hchk1 as [_ Hlt].
    rewrite Hlt, Hlen. exact Hfv_m. }
  destruct (core_reduce_proj_core_sound (css_env_sound Hst) (VTrCtx_to_VLCtxWF Hctx2) Hr2_tr Hproj Hcore)
    as [fval' [Hfval_tr Hpv_eq]].
  eapply VTrExpr_defeq_r; [exact (css_env_sound Hst) | exact (VTrCtx_to_VLCtxWF Hctx2) | exact Hfval_tr |].
  eapply VIsDefEqU_trans;
    [ exact (ves_wf (css_env_sound Hst)) | exact (ves_inj (css_env_sound Hst))
    | exact (VTrCtx_to_VCtxWF Hctx2) | apply VIsDefEqU_symm; exact Hpv_eq | exact Heq_pv ].
Qed.

(* --- `c_whnf_core_step_sound` --- *)

Lemma c_whnf_core_step_sound env venv ps lookup nat_r str_r bool_r rec
    amap cmap st fuel cheap g e r st' :
  CMethodsSound env venv ps lookup nat_r str_r bool_r true rec ->
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_ctx_wf env venv ps amap cmap g ->
  c_wf amap e ->
  c_whnf_core_step lookup env nat_r str_r rec fuel ps cheap g e st = (Accept r, st') ->
  exists amap' cmap',
    amap_extends amap amap' /\
    cmap_extends cmap cmap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
    c_wf amap' r /\
    WhnfSound env venv ps (c_ctx_erase g) (c_erase e) (c_erase r).
Proof.
  intros Hrec Hst Hcg Hwe Hwc.
  unfold c_whnf_core_step, c_bind, c_pure, c_ret in Hwc.
  destruct e as [m i | m n | m n | m u | m n us | m f a | m nm bi d b | m nm bi d b | m nm t v b nd | m owner idx val | m body | m lit].
  - (* CBVar *)
    destruct (nth_error (cc_bound g) i) as [cb|] eqn:Hnth; [|discriminate].
    destruct (cb_value cb) as [v|] eqn:Hv.
    + pose proof Hcg as [Hgfr [Hgbs _]].
      pose proof (proj1 (Forall_forall _ _) Hgbs cb (nth_error_In _ _ Hnth)) as [_ Hwv].
      rewrite Hv in Hwv; simpl in Hwv.
      pose proof (c_id_op_sound Hst
        (f := cm_lift_id (S i) 0 v)
        (P := fun a' r0 => c_wf a' r0 /\ expr_eqb (c_erase r0) (lift (S i) 0 (c_erase v)) = true)
        (fun nid Hfr => cm_lift_id_sound (S i) 0 Hfr Hwv)) as Hl.
      destruct (c_id_op (cm_lift_id (S i) 0 v) st) as [r1 st1].
      destruct Hl as [red [a1 [Hr1 [Ha1 [Hst1 [Hwred Heqred]]]]]]; subst r1.
      destruct (cms_whnf_core Hrec Hst1 (c_ctx_wf_mono Ha1 (@cmap_extends_refl _) Hcg) Hwred Hwc)
        as [a2 [c2 [Ha2 [Hc2 [Hst2 [Hwr Hws]]]]]].
      exists a2, c2; split_conj; [eapply amap_extends_trans; eassumption | exact Hc2 | exact Hst2 | exact Hwr |].
      intros k g2 L2 e2' Htc Hsc Htop He2.
      destruct Hsc as [Hri _]; simpl in Hri.
      assert (Hi : i < k) by lia.
      assert (Hnth2 : nth_error (bound_context g2) i = Some (c_binding_erase cb)).
      { rewrite (VTrTopCtx_nth_bound Htop Hi). unfold c_ctx_erase; simpl. rewrite nth_error_map, Hnth; reflexivity. }
      assert (Hsc_v : expr_scoped (k - 1 - i) (c_erase v)).
      { destruct Htc as [_ [_ Htc_i]].
        assert (Hnth_g : nth_error (bound_context (c_ctx_erase g)) i = Some (c_binding_erase cb))
          by (unfold c_ctx_erase; simpl; rewrite nth_error_map, Hnth; reflexivity).
        destruct (Htc_i i (c_binding_erase cb) Hi Hnth_g) as [_ Hvv].
        apply Hvv. unfold c_binding_erase; simpl; rewrite Hv; reflexivity. }
      assert (Hsc_red : expr_scoped k (c_erase red)).
      { eapply expr_scoped_expr_eqb; [apply expr_eqb_sym; exact Heqred |].
        replace k with ((k - 1 - i) + S i) by lia.
        apply expr_scoped_lift; [lia | exact Hsc_v]. }
      destruct Htop as [Hfg' [Hkle' [Hfg2' [Hbase' Hctx2]]]].
      assert (Htop' : VTrTopCtx env venv ps k (c_ctx_erase g) g2 L2) by (unfold VTrTopCtx; split_conj; assumption).
      pose proof (css_env_sound Hst) as Hves.
      destruct (VTrCtx_lookup_bound (VEnvWF_closed (ves_wf Hves)) Hctx2 Hnth2)
        as [eb' [tyb' [Hlk [_ [_ Hval_tr]]]]].
      destruct He2 as [e0 [Htr0 Heq0]].
      inversion Htr0 as [? ? ? ty0 Hlk0 _ | | | | | | | | | | |]; subst.
      rewrite Hlk in Hlk0; inversion Hlk0; subst e0 ty0.
      assert (Hv_eq : binding_value (c_binding_erase cb) = Some (c_erase v))
        by (unfold c_binding_erase; simpl; rewrite Hv; reflexivity).
      pose proof (VTrExpr_defeq_r Hves (VTrCtx_to_VLCtxWF Hctx2) (Hval_tr _ Hv_eq) Heq0) as Hv_tr.
      pose proof (VTrExpr_expr_eqb_transfer (expr_eqb_sym Heqred) Hv_tr) as Hred_tr.
      exact (Hws k g2 L2 e2' Htc Hsc_red Htop' Hred_tr).
    + inversion Hwc; subst; exists amap, cmap; split_conj;
        [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | exact Hwe | apply WhnfSound_refl].
  - (* CFVar: impossible since cc_free g = [] *)
    rewrite (proj1 Hcg) in Hwc; simpl in Hwc; discriminate.
  - (* CMVar *) discriminate.
  - (* CSort *)
    destruct (check_level ps u) as [[]| |]; try discriminate.
    inversion Hwc; subst; exists amap, cmap; split_conj;
      [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | exact Hwe | apply WhnfSound_refl].
  - (* CConst *)
    pose proof (c_get_constant_sound n us Hst) as Hgc.
    destruct (c_get_constant lookup env nat_r str_r ps n us st) as [r1 st1].
    destruct Hgc as [a1 [Ha1 [Hst1 _]]].
    destruct r1 as [cd| |]; try discriminate.
    inversion Hwc; subst; exists a1, cmap; split_conj;
      [exact Ha1 | apply cmap_extends_refl | exact Hst1 | exact (c_wf_mono Ha1 Hwe) | apply WhnfSound_refl].
  - (* CApp *)
    pose proof (c_spine_erase (CApp m f a) []) as He.
    pose proof (c_spine_wf Hwe (Forall_nil _)) as Hw.
    destruct (c_spine (CApp m f a) []) as [head args].
    cbn [fst snd map] in He; change (core_apps (c_erase (CApp m f a)) []) with (c_erase (CApp m f a)) in He.
    destruct Hw as [Hwh Hwa].
    assert (Hother_head :
      (fn <-- cm_whnf_core rec cheap g head ;;
       match fn with
       | CLam _ _ _ _ _ =>
           red <-- c_id_op (cm_beta_id fn args) ;;
           cm_whnf_core rec cheap g red
       | _ =>
           rebuilt <-- c_id_op (cm_apps_id fn args) ;;
           quot <-- c_reduce_quotient lookup rec g rebuilt ;;
           step <-- match quot with Some value => c_ret (Some value)
                    | None => c_reduce_recursor lookup env nat_r str_r rec fuel g rebuilt end ;;
           match step with
           | Some value => cm_whnf_core rec cheap g value
           | None => c_ret rebuilt
           end
       end) st = (Accept r, st') ->
      exists amap' cmap',
        amap_extends amap amap' /\ cmap_extends cmap cmap' /\
        CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
        c_wf amap' r /\ WhnfSound env venv ps (c_ctx_erase g) (c_erase (CApp m f a)) (c_erase r)).
    { intro Hwc'. unfold c_bind, c_ret in Hwc'.
      destruct (cm_whnf_core rec cheap g head st) as [[fn| |] st1] eqn:Hwf_h; try discriminate.
      destruct (cms_whnf_core Hrec Hst Hcg Hwh Hwf_h) as [a1 [c1 [Ha1 [Hc1 [Hst1 [Hwfn Hws_h]]]]]].
      assert (Hwa1 : Forall (c_wf a1) args)
        by (eapply Forall_impl; [|exact Hwa]; intros x Hx; exact (c_wf_mono Ha1 Hx)).
      assert (Hreb_sound : forall k g2 L2 e2',
        ctx_top_closed k (c_ctx_erase g) ->
        expr_scoped k (c_erase (CApp m f a)) ->
        VTrTopCtx env venv ps k (c_ctx_erase g) g2 L2 ->
        VTrExpr env venv ps L2 (c_erase (CApp m f a)) e2' ->
        expr_scoped k (core_apps (c_erase fn) (map c_erase args)) /\
        VTrExpr env venv ps L2 (core_apps (c_erase fn) (map c_erase args)) e2').
      { intros k g2 L2 e2' Htc Hsc Htop He2.
        rewrite <- He in Hsc, He2.
        destruct (expr_scoped_core_apps_inv Hsc) as [Hsc_h Hsc_a].
        destruct (VTrExpr_core_apps_inv He2) as [h' [args' [Heq_all [Htr_h Htr_args]]]].
        destruct (Hws_h k g2 L2 h' Htc Hsc_h Htop (VTrExprS_to_VTrExpr Htr_h)) as [Hsc_fn Hfn_tr].
        split; [apply expr_scoped_core_apps; assumption |].
        destruct Htop as [_ [_ [_ [_ Hctx2]]]].
        eapply VTrExpr_defeq_r; [exact (css_env_sound Hst) | exact (VTrCtx_to_VLCtxWF Hctx2) | | exact Heq_all].
        eapply VTrExpr_core_apps;
          [ exact (css_env_sound Hst) | exact (VTrCtx_to_VLCtxWF Hctx2) | exact Hfn_tr
          | apply Forall2_VTrExprS_to_VTrExpr; exact Htr_args | exact (VIsDefEqU_refl_l Heq_all) ]. }
      assert (Hfn_not_lam :
        (rebuilt <-- c_id_op (cm_apps_id fn args) ;;
         quot <-- c_reduce_quotient lookup rec g rebuilt ;;
         step <-- match quot with Some value => c_ret (Some value)
                  | None => c_reduce_recursor lookup env nat_r str_r rec fuel g rebuilt end ;;
         match step with
         | Some value => cm_whnf_core rec cheap g value
         | None => c_ret rebuilt
         end) st1 = (Accept r, st') ->
        exists amap' cmap',
          amap_extends amap amap' /\ cmap_extends cmap cmap' /\
          CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
          c_wf amap' r /\ WhnfSound env venv ps (c_ctx_erase g) (c_erase (CApp m f a)) (c_erase r)).
      { intro Hnl. unfold c_bind, c_ret in Hnl.
        pose proof (c_id_op_sound Hst1
          (f := cm_apps_id fn args)
          (P := fun a' r0 => c_wf a' r0 /\ expr_eqb (c_erase r0) (core_apps (c_erase fn) (map c_erase args)) = true)
          (fun nid Hfr => cm_apps_id_sound Hfr Hwfn Hwa1)) as Happ.
        destruct (c_id_op (cm_apps_id fn args) st1) as [r2 st2].
        destruct Happ as [rebuilt [a2 [Hr2 [Ha2 [Hst2 [Hwreb Heqreb]]]]]]; subst r2.
        assert (Hws_reb : WhnfSound env venv ps (c_ctx_erase g) (c_erase (CApp m f a)) (c_erase rebuilt)).
        { intros k g2 L2 e2' Htc Hsc Htop He2.
          destruct (Hreb_sound k g2 L2 e2' Htc Hsc Htop He2) as [Hsr Hr].
          split; [eapply expr_scoped_expr_eqb; [apply expr_eqb_sym; exact Heqreb | exact Hsr]
                 | eapply VTrExpr_expr_eqb_transfer; [apply expr_eqb_sym; exact Heqreb | exact Hr]]. }
        pose proof (c_ctx_wf_mono (amap_extends_trans Ha1 Ha2) Hc1 Hcg) as Hcg2.
        destruct (c_reduce_quotient lookup rec g rebuilt st2) as [[qopt| |] st3] eqn:Hq; try discriminate.
        destruct (c_reduce_quotient_sound Hrec Hst2 Hcg2 Hwreb Hq) as [a3 [c3 [Ha3 [Hc3 [Hst3 Hqopt]]]]].
        destruct qopt as [qv|].
        - destruct Hqopt as [Hwqv Hws_q].
          destruct (cms_whnf_core Hrec Hst3 (c_ctx_wf_mono Ha3 Hc3 Hcg2) Hwqv Hnl)
            as [a4 [c4 [Ha4 [Hc4 [Hst4 [Hwr Hws4]]]]]].
          exists a4, c4; split_conj;
            [ eapply amap_extends_trans; [exact Ha1 | eapply amap_extends_trans; [exact Ha2 | eapply amap_extends_trans; eassumption]]
            | eapply cmap_extends_trans; [exact Hc1 | eapply cmap_extends_trans; eassumption]
            | exact Hst4 | exact Hwr
            | eapply WhnfSound_trans; [exact Hws_reb | eapply WhnfSound_trans; [exact Hws_q | exact Hws4]] ].
        - destruct (c_reduce_recursor lookup env nat_r str_r rec fuel g rebuilt st3) as [[ropt| |] st4] eqn:Hr; try discriminate.
          destruct (c_reduce_recursor_sound Hrec Hst3 (c_ctx_wf_mono Ha3 Hc3 Hcg2) (c_wf_mono Ha3 Hwreb) Hr)
            as [a4 [c4 [Ha4 [Hc4 [Hst4 Hropt]]]]].
          destruct ropt as [rv|].
          + destruct Hropt as [Hwrv Hws_r].
            destruct (cms_whnf_core Hrec Hst4 (c_ctx_wf_mono (amap_extends_trans Ha3 Ha4) (cmap_extends_trans Hc3 Hc4) Hcg2) Hwrv Hnl)
              as [a5 [c5 [Ha5 [Hc5 [Hst5 [Hwr Hws5]]]]]].
            exists a5, c5; split_conj;
              [ eapply amap_extends_trans; [exact Ha1 | eapply amap_extends_trans; [exact Ha2 | eapply amap_extends_trans; [exact Ha3 | eapply amap_extends_trans; eassumption]]]
              | eapply cmap_extends_trans; [exact Hc1 | eapply cmap_extends_trans; [exact Hc3 | eapply cmap_extends_trans; eassumption]]
              | exact Hst5 | exact Hwr
              | eapply WhnfSound_trans; [exact Hws_reb | eapply WhnfSound_trans; [exact Hws_r | exact Hws5]] ].
          + inversion Hnl; subst r st4.
            exists a4, c4; split_conj;
              [ eapply amap_extends_trans; [exact Ha1 | eapply amap_extends_trans; [exact Ha2 | eapply amap_extends_trans; eassumption]]
              | eapply cmap_extends_trans; [exact Hc1 | eapply cmap_extends_trans; eassumption]
              | exact Hst4 | exact (c_wf_mono (amap_extends_trans Ha3 Ha4) Hwreb) | exact Hws_reb ]. }
      destruct fn as [| | | | | |m1 n1 b1 d1 bo1| | | | |]; try (exact (Hfn_not_lam Hwc')).
      (* fn is CLam: beta! *)
      pose proof (c_id_op_sound Hst1
        (f := cm_beta_id (CLam m1 n1 b1 d1 bo1) args)
        (P := fun a' r0 => c_wf a' r0 /\ expr_eqb (c_erase r0) (Checker.core_beta (c_erase (CLam m1 n1 b1 d1 bo1)) (map c_erase args)) = true)
        (fun nid Hfr => cm_beta_id_sound Hfr Hwfn Hwa1)) as Hb.
      destruct (c_id_op (cm_beta_id (CLam m1 n1 b1 d1 bo1) args) st1) as [r2 st2].
      destruct Hb as [red [a2 [Hr2 [Ha2 [Hst2 [Hwred Heqred]]]]]]; subst r2.
      destruct (cms_whnf_core Hrec Hst2 (c_ctx_wf_mono (amap_extends_trans Ha1 Ha2) Hc1 Hcg) Hwred Hwc')
        as [a3 [c3 [Ha3 [Hc3 [Hst3 [Hwr Hws3]]]]]].
      exists a3, c3; split_conj;
        [ eapply amap_extends_trans; [exact Ha1 | eapply amap_extends_trans; eassumption]
        | eapply cmap_extends_trans; eassumption | exact Hst3 | exact Hwr |].
      eapply WhnfSound_trans; [| exact Hws3].
      intros k g2 L2 e2' Htc Hsc Htop He2.
      destruct (Hreb_sound k g2 L2 e2' Htc Hsc Htop He2) as [Hsc_reb Hreb_tr].
      destruct (expr_scoped_core_apps_inv Hsc_reb) as [Hsc_fn Hsc_a].
      destruct Htop as [_ [_ [_ [_ Hctx2]]]].
      split;
        [ eapply expr_scoped_expr_eqb; [apply expr_eqb_sym; exact Heqred | apply expr_scoped_core_beta; assumption]
        | eapply VTrExpr_expr_eqb_transfer; [apply expr_eqb_sym; exact Heqred | exact (core_beta_sound (css_env_sound Hst) (VTrCtx_to_VLCtxWF Hctx2) Hreb_tr)] ]. }
    destruct head as [| | | |? n us| |m0 n b e1 e2| | | | |]; try (exact (Hother_head Hwc)).
    + (* CApp with CConst head *)
      pose proof (c_get_constant_sound n us Hst) as Hgc.
      destruct (c_get_constant lookup env nat_r str_r ps n us st) as [r1 st1].
      destruct Hgc as [a1 [Ha1 [Hst1 Hcd]]].
      destruct r1 as [cd| |]; try discriminate.
      destruct (Hcd cd eq_refl) as [Hgc_eq Hwcd].
      assert (Hfd : find_decl n env = Some (cd_decl cd)).
      { unfold Checker.get_constant in Hgc_eq.
        destruct (find_decl n env) as [d|]; [|discriminate].
        destruct (decl_kind_of d); try discriminate;
          destruct (require _ _); simpl in Hgc_eq; try discriminate;
          destruct (check_levels _ _); simpl in Hgc_eq; try discriminate;
          inversion Hgc_eq; reflexivity. }
      assert (Hwa1 : Forall (c_wf a1) args)
        by (eapply Forall_impl; [|exact Hwa]; intros x Hx; exact (c_wf_mono Ha1 Hx)).
      pose proof (c_ctx_wf_mono Ha1 (@cmap_extends_refl _) Hcg) as Hcg1.
      destruct (decl_kind_of (cd_decl cd)) as [| | | | | | |info| |qk| |] eqn:Hkd;
        try (inversion Hwc; subst; exists a1, cmap; split_conj;
             [exact Ha1 | apply cmap_extends_refl | exact Hst1 | exact (c_wf_mono Ha1 Hwe) | apply WhnfSound_refl]).
      * (* DRecursor *)
        destruct (c_reduce_recursor_compiled lookup env nat_r rec fuel g cd us args st1) as [[ropt| |] st2] eqn:Hrr;
          try discriminate.
        destruct (c_reduce_recursor_compiled_sound Hrec Hst1 Hcg1 Hfd Hwcd Hwa1 Hrr)
          as [a2 [c2 [Ha2 [Hc2 [Hst2 Hropt]]]]].
        destruct ropt as [rv|].
        -- destruct Hropt as [Hwrv Hws_r].
           destruct (cms_whnf_core Hrec Hst2 (c_ctx_wf_mono Ha2 Hc2 Hcg1) Hwrv Hwc)
             as [a3 [c3 [Ha3 [Hc3 [Hst3 [Hwr Hws3]]]]]].
           exists a3, c3; split_conj;
             [ eapply amap_extends_trans; [exact Ha1 | eapply amap_extends_trans; eassumption]
             | eapply cmap_extends_trans; eassumption | exact Hst3 | exact Hwr |].
           eapply WhnfSound_trans; [| exact Hws3].
           rewrite <- He; exact Hws_r.
        -- inversion Hwc; subst; exists a2, c2; split_conj;
             [ eapply amap_extends_trans; eassumption | exact Hc2 | exact Hst2
             | exact (c_wf_mono (amap_extends_trans Ha1 Ha2) Hwe) | apply WhnfSound_refl].
      * (* DQuotient *)
        destruct (c_reduce_quotient_parts lookup rec g qk args st1) as [[qopt| |] st2] eqn:Hq; try discriminate.
        destruct (c_reduce_quotient_parts_sound (us := us) Hrec Hst1 Hcg1 Hfd Hkd Hwa1 Hq)
          as [a2 [c2 [Ha2 [Hc2 [Hst2 Hqopt]]]]].
        destruct qopt as [qv|].
        -- destruct Hqopt as [Hwqv Hws_q].
           destruct (cms_whnf_core Hrec Hst2 (c_ctx_wf_mono Ha2 Hc2 Hcg1) Hwqv Hwc)
             as [a3 [c3 [Ha3 [Hc3 [Hst3 [Hwr Hws3]]]]]].
           exists a3, c3; split_conj;
             [ eapply amap_extends_trans; [exact Ha1 | eapply amap_extends_trans; eassumption]
             | eapply cmap_extends_trans; eassumption | exact Hst3 | exact Hwr |].
           eapply WhnfSound_trans; [| exact Hws3].
           rewrite <- He; exact Hws_q.
        -- inversion Hwc; subst; exists a2, c2; split_conj;
             [ eapply amap_extends_trans; eassumption | exact Hc2 | exact Hst2
             | exact (c_wf_mono (amap_extends_trans Ha1 Ha2) Hwe) | apply WhnfSound_refl].
    + (* CApp with CLam head: direct beta *)
      pose proof (c_id_op_sound Hst
        (f := cm_beta_id (CLam m0 n b e1 e2) args)
        (P := fun a' r0 => c_wf a' r0 /\ expr_eqb (c_erase r0) (Checker.core_beta (c_erase (CLam m0 n b e1 e2)) (map c_erase args)) = true)
        (fun nid Hfr => cm_beta_id_sound Hfr Hwh Hwa)) as Hb.
      destruct (c_id_op (cm_beta_id (CLam m0 n b e1 e2) args) st) as [r1 st1].
      destruct Hb as [red [a1 [Hr1 [Ha1 [Hst1 [Hwred Heqred]]]]]]; subst r1.
      destruct (cms_whnf_core Hrec Hst1 (c_ctx_wf_mono Ha1 (@cmap_extends_refl _) Hcg) Hwred Hwc)
        as [a2 [c2 [Ha2 [Hc2 [Hst2 [Hwr Hws2]]]]]].
      exists a2, c2; split_conj;
        [ eapply amap_extends_trans; eassumption | exact Hc2 | exact Hst2 | exact Hwr |].
      eapply WhnfSound_trans; [| exact Hws2].
      intros k g2 L2 e2' Htc Hsc Htop He2.
      rewrite <- He in Hsc, He2.
      destruct (expr_scoped_core_apps_inv Hsc) as [Hsc_h Hsc_a].
      destruct Htop as [_ [_ [_ [_ Hctx2]]]].
      split;
        [ eapply expr_scoped_expr_eqb; [apply expr_eqb_sym; exact Heqred | apply expr_scoped_core_beta; assumption]
        | eapply VTrExpr_expr_eqb_transfer; [apply expr_eqb_sym; exact Heqred | exact (core_beta_sound (css_env_sound Hst) (VTrCtx_to_VLCtxWF Hctx2) He2)] ].
  - (* CLam *)
    inversion Hwc; subst; exists amap, cmap; split_conj;
      [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | exact Hwe | apply WhnfSound_refl].
  - (* CPi *)
    inversion Hwc; subst; exists amap, cmap; split_conj;
      [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | exact Hwe | apply WhnfSound_refl].
  - (* CLet *)
    destruct Hwe as [[_ [_ [Hlv Hlb]]] [[_ [_ [Hfv Hfb]]] [[_ [_ [Hpv Hpb]]] [_ [_ [Hdv Hdb]]]]]].
    assert (Hwv : c_wf amap v) by (repeat split; assumption).
    assert (Hwb : c_wf amap b) by (repeat split; assumption).
    pose proof (c_hc_op_intern_ce_sound Hst Hwv) as Hiv.
    destruct (c_hc_op (hc_intern_ce v) st) as [r1 st1].
    destruct Hiv as [v' [a1 [Hr1 [Ha1 [Hst1 [Hwv' Heqv']]]]]]; subst r1.
    pose proof (c_id_op_sound Hst1
      (f := cm_instantiate_id b v')
      (P := fun a' r0 => c_wf a' r0 /\ expr_eqb (c_erase r0) (instantiate (c_erase b) (c_erase v')) = true)
      (fun nid Hfr => cm_instantiate_id_sound Hfr Hwv' (c_wf_mono Ha1 Hwb))) as Hi.
    destruct (c_id_op (cm_instantiate_id b v') st1) as [r2 st2].
    destruct Hi as [red [a2 [Hr2 [Ha2 [Hst2 [Hwred Heqred]]]]]]; subst r2.
    destruct (cms_whnf_core Hrec Hst2 (c_ctx_wf_mono (amap_extends_trans Ha1 Ha2) (@cmap_extends_refl _) Hcg) Hwred Hwc)
      as [a3 [c3 [Ha3 [Hc3 [Hst3 [Hwr Hws3]]]]]].
    exists a3, c3; split_conj;
      [ eapply amap_extends_trans; [exact Ha1 | eapply amap_extends_trans; eassumption]
      | exact Hc3 | exact Hst3 | exact Hwr |].
    eapply WhnfSound_trans; [| exact Hws3].
    intros k g2 L2 e2' Htc Hsc Htop He2.
    destruct Hsc as [Hr_let Hf_let]; simpl in Hr_let, Hf_let.
    apply orb_false_iff in Hf_let as [Hf1 Hf_b]; apply orb_false_iff in Hf1 as [Hf_t Hf_v].
    assert (Hsc_v : expr_scoped k (c_erase v)) by (split; [lia | exact Hf_v]).
    assert (Hsc_b : expr_scoped (S k) (c_erase b)) by (split; [lia | exact Hf_b]).
    assert (Hsc_v' : expr_scoped k (c_erase v')) by (eapply expr_scoped_expr_eqb; [apply expr_eqb_sym; exact Heqv' | exact Hsc_v]).
    split; [eapply expr_scoped_expr_eqb; [apply expr_eqb_sym; exact Heqred | apply expr_scoped_instantiate; [exact Hsc_b | exact Hsc_v']] |].
    destruct Htop as [_ [_ [_ [_ Hctx2]]]].
    destruct (VTrExpr_inv_let He2) as [ty' [val' [body' [Hvt [_ [Hval_tr [Hbody_tr Heq_b]]]]]]].
    assert (Hinst : VTrExpr env venv ps L2 (instantiate (c_erase b) (c_erase v)) e2').
    { eapply VTrExpr_defeq_r; [exact (css_env_sound Hst) | exact (VTrCtx_to_VLCtxWF Hctx2) | | exact Heq_b].
      eapply VTrExpr_instantiate_let; [exact (css_env_sound Hst) | exact (VTrCtx_to_VLCtxWF Hctx2) | exact Hvt | exact Hval_tr | exact Hbody_tr]. }
    eapply VTrExpr_expr_eqb_transfer; [| exact Hinst].
    apply expr_eqb_sym. eapply expr_eqb_trans; [exact Heqred |].
    apply expr_eqb_subst; [exact Heqv' | apply expr_eqb_refl].
  - (* CProj *)
    pose proof Hwe as [[_ Hlv] [[_ Hfv] [[_ Hpv] [_ Hdv]]]].
    assert (Hwv : c_wf amap val) by (repeat split; assumption).
    assert (Hred_s : forall a0 c0 s0 g0 e0 r0 s1,
      CStateSound env venv ps lookup nat_r str_r bool_r a0 c0 s0 ->
      c_ctx_wf env venv ps a0 c0 g0 -> c_wf a0 e0 ->
      (if cheap then cm_whnf_core rec true else cm_whnf rec) g0 e0 s0 = (Accept r0, s1) ->
      exists a1 c1, amap_extends a0 a1 /\ cmap_extends c0 c1 /\
        CStateSound env venv ps lookup nat_r str_r bool_r a1 c1 s1 /\
        c_wf a1 r0 /\ WhnfSound env venv ps (c_ctx_erase g0) (c_erase e0) (c_erase r0)).
    { intros a0 c0 s0 g0 e0 r0 s1 H0 Hg0 He0 Hr0.
      destruct cheap; [eapply cms_whnf_core; eassumption | eapply cms_whnf; eassumption]. }
    destruct (c_reduce_projection_with lookup env rec (if cheap then cm_whnf_core rec true else cm_whnf rec) g owner idx val st)
      as [[popt| |] st1] eqn:Hrp; try discriminate.
    destruct (c_reduce_projection_with_sound Hrec Hred_s Hst Hcg Hwv Hrp)
      as [a1 [c1 [Ha1 [Hc1 [Hst1 Hpopt]]]]].
    destruct popt as [pv|].
    + destruct Hpopt as [Hwpv Hws_p].
      destruct (cms_whnf_core Hrec Hst1 (c_ctx_wf_mono Ha1 Hc1 Hcg) Hwpv Hwc)
        as [a2 [c2 [Ha2 [Hc2 [Hst2 [Hwr Hws2]]]]]].
      exists a2, c2; split_conj;
        [ eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption
        | exact Hst2 | exact Hwr | eapply WhnfSound_trans; [exact Hws_p | exact Hws2] ].
    + inversion Hwc; subst; exists a1, c1; split_conj;
        [exact Ha1 | exact Hc1 | exact Hst1 | exact (c_wf_mono Ha1 Hwe) | apply WhnfSound_refl].
  - (* CMData *)
    destruct Hwe as [[_ Hlb] [[_ Hfb] [[_ Hpb] [_ Hdb]]]].
    assert (Hwb : c_wf amap body) by (repeat split; assumption).
    destruct (cms_whnf_core Hrec Hst Hcg Hwb Hwc) as [a1 [c1 [Ha1 [Hc1 [Hst1 [Hwr Hws1]]]]]].
    exists a1, c1; split_conj; [exact Ha1 | exact Hc1 | exact Hst1 | exact Hwr |].
    intros k g2 L2 e2' Htc Hsc Htop He2.
    exact (Hws1 k g2 L2 e2' Htc Hsc Htop (VTrExpr_inv_mdata He2)).
  - (* CLit *)
    destruct lit as [n|s];
      [ inversion Hwc; subst; exists amap, cmap; split_conj;
        [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | exact Hwe | apply WhnfSound_refl] |].
    destruct (c_expand_string s) as [exp| |]; try discriminate.
    inversion Hwc; subst; exists amap, cmap; split_conj;
      [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | exact Hwe | apply WhnfSound_refl].
Qed.

(* --- Two-Level `Nat.add` Accumulator Loop Soundness --- *)

Definition AddStepSound (env : environment) (venv : VEnv) (ps : list name)
    (amap' : positive -> option expr) (g : context) (cur : expr) (acc : N)
    (step : c_add_step_res) : Prop :=
  match step with
  | CAddFallback => True
  | CAddDone total =>
      forall k g2 L2 cur',
        ctx_top_closed k g ->
        expr_scoped k cur ->
        VTrTopCtx env venv ps k g g2 L2 ->
        VTrExpr env venv ps L2 cur cur' ->
        exists na, total = N.add na acc /\ VIsDefEqU venv (List.length ps) (vl_ctx L2) (natLit na) cur'
  | CAddNext cur1 acc1 =>
      c_wf amap' cur1 /\
      forall k g2 L2 cur',
        ctx_top_closed k g ->
        expr_scoped k cur ->
        VTrTopCtx env venv ps k g g2 L2 ->
        VTrExpr env venv ps L2 cur cur' ->
        expr_scoped k (c_erase cur1) /\
        exists cur1',
          VTrExpr env venv ps L2 (c_erase cur1) cur1' /\
          (forall na1,
             VIsDefEqU venv (List.length ps) (vl_ctx L2) (natLit na1) cur1' ->
             exists na, N.add na acc = N.add na1 acc1 /\
               VIsDefEqU venv (List.length ps) (vl_ctx L2) (natLit na) cur')
  end.

Lemma c_nat_add_one_step_sound env venv ps lookup nat_r str_r bool_r rec
    amap cmap st fuel g cur acc step st' :
  CMethodsSound env venv ps lookup nat_r str_r bool_r true rec ->
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  nat_r = true ->
  c_ctx_wf env venv ps amap cmap g ->
  c_wf amap cur ->
  c_nat_add_one_step lookup env nat_r str_r rec fuel ps g cur acc st = (Accept step, st') ->
  exists amap' cmap',
    amap_extends amap amap' /\
    cmap_extends cmap cmap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
    AddStepSound env venv ps amap' (c_ctx_erase g) (c_erase cur) acc step.
Proof.
  intros Hrec Hst Hnr Hcg Hwcur Hstep.
  unfold c_nat_add_one_step in Hstep.
  pose proof (hc_intern_sound (css_hc Hst) Hwcur) as Hi.
  destruct (hc_intern cur (cs_hc st)) as [[cur_i cur_id] hc1].
  cbv zeta in Hstep.
  destruct Hi as [a1 [e0 [Ha1 [Hhc1 [Hae0 [_ [Hcur_eq [Hcur_e0 _]]]]]]]].
  pose proof (CStateSound_set_hc Hst Ha1 Hhc1) as Hst1.
  set (st1 := st_set_hc hc1 st) in *.
  assert (Hcur_to_e0 : expr_eqb (c_erase cur) e0 = true)
    by (eapply expr_eqb_trans; [apply expr_eqb_sym; exact Hcur_eq | exact Hcur_e0]).
  destruct (c_whnf_find (cc_id g) cur_id st1) as [cached|] eqn:Hwf_hit.
  - (* WHNF cache hit! *)
    destruct (css_whnf Hst1 Hwf_hit) as [g0 [e1 [Hcm0 [Hae1 [_ Hws0]]]]].
    rewrite Hae0 in Hae1; inversion Hae1; subst e1.
    destruct Hcg as [_ [_ [[g1 [Hcm1 Haeq1]] _]]].
    rewrite Hcm0 in Hcm1; inversion Hcm1; subst g1.
    pose proof (WhnfSound_alpha (ctx_alpha_eq_sym Haeq1) (expr_eqb_sym Hcur_to_e0) (expr_eqb_refl _) Hws0) as Hws_cur.
    destruct (c_nat_value cached) as [na|] eqn:Hna.
    + inversion Hstep; subst step st1.
      exists a1, cmap; unfold AddStepSound; split_conj;
        [exact Ha1 | apply cmap_extends_refl | exact Hst1 |].
      intros k g2 L2 cur' Htc Hsc Htop Htr.
      destruct (Hws_cur k g2 L2 cur' Htc Hsc Htop Htr) as [_ Hc_tr].
      destruct Htop as [_ [_ [_ [_ Hctx2]]]].
      exists na; split; [reflexivity |].
      eapply core_nat_value_sound;
        [ exact (css_env_sound Hst) | exact (VTrCtx_to_VLCtxWF Hctx2)
        | rewrite <- (css_nat_r Hst); exact Hnr | exact Hc_tr | rewrite <- c_nat_value_erase; exact Hna ].
    + inversion Hstep; subst step st1.
      exists a1, cmap; unfold AddStepSound; split_conj;
        [exact Ha1 | apply cmap_extends_refl | exact Hst1 | exact I].
  - (* Cache miss: c_whnf_core_step then nat/add/succ/unfold *)
    unfold c_bind, c_ret in Hstep.
    pose proof (c_ctx_wf_mono Ha1 (@cmap_extends_refl _) Hcg) as Hcg1.
    destruct (c_whnf_core_step lookup env nat_r str_r rec fuel ps false g cur st1) as [[cur1| |] st2] eqn:Hwc;
      try discriminate.
    destruct (c_whnf_core_step_sound Hrec Hst1 Hcg1 (c_wf_mono Ha1 Hwcur) Hwc)
      as [a2 [c2 [Ha2 [Hc2 [Hst2 [Hwcur1 Hws_cur1]]]]]].
    assert (Ha12 : amap_extends amap a2) by (eapply amap_extends_trans; eassumption).
    pose proof (c_ctx_wf_mono Ha2 Hc2 Hcg1) as Hcg2.
    destruct (c_nat_value cur1) as [na|] eqn:Hna.
    + inversion Hstep; subst step st2.
      exists a2, c2; unfold AddStepSound; split_conj; [exact Ha12 | exact Hc2 | exact Hst2 |].
      intros k g2 L2 cur' Htc Hsc Htop Htr.
      destruct (Hws_cur1 k g2 L2 cur' Htc Hsc Htop Htr) as [_ Hc1_tr].
      destruct Htop as [_ [_ [_ [_ Hctx2]]]].
      exists na; split; [reflexivity |].
      eapply core_nat_value_sound;
        [ exact (css_env_sound Hst) | exact (VTrCtx_to_VLCtxWF Hctx2)
        | rewrite <- (css_nat_r Hst); exact Hnr | exact Hc1_tr | rewrite <- c_nat_value_erase; exact Hna ].
    + (* Check c_is_nat_add *)
      destruct (c_is_nat_add lookup cur1) as [[a' b']|] eqn:Hadd.
      * destruct (c_is_non_let_local g b');
          [ inversion Hstep; subst; exists a2, c2; unfold AddStepSound; split_conj; [exact Ha12 | exact Hc2 | exact Hst2 | exact I] |].
        (* Unpack c_is_nat_add *)
        unfold c_is_nat_add in Hadd.
        pose proof (c_spine_erase cur1 []) as Hcur1_e.
        pose proof (c_spine_wf Hwcur1 (Forall_nil _)) as Hcur1_w.
        destruct (c_spine cur1 []) as [hd cargs]; simpl in Hcur1_e.
        destruct hd as [| | | |? n_add us_add| | | | | | |]; try discriminate.
        destruct us_add; try discriminate.
        destruct cargs as [|a0 [|b0 [|? ?]]]; try discriminate.
        rewrite (css_lookup Hst2) in Hadd.
        destruct (find_decl n_add env) as [d_add|] eqn:Hfadd; [|discriminate].
        destruct (decl_kind_of d_add) as [| | | | | | | |op| | |] eqn:Hkadd; try discriminate.
        destruct op; try discriminate.
        inversion Hadd; subst a0 b0; clear Hadd.
        destruct Hcur1_w as [_ Hwargs]; inversion Hwargs as [|? ? Hwa' Hwargs2]; inversion Hwargs2 as [|? ? Hwb' _]; subst.
        destruct (cm_whnf rec g b' st2) as [[bv'| |] st3] eqn:Hwb; try discriminate.
        destruct (cms_whnf Hrec Hst2 Hcg2 Hwb' Hwb) as [a3 [c3 [Ha3 [Hc3 [Hst3 [_ Hws_b]]]]]].
        destruct (c_nat_value bv') as [nb'|] eqn:Hnb';
          [| inversion Hstep; subst; exists a3, c3; unfold AddStepSound; split_conj;
             [eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption | exact Hst3 | exact I]].
        inversion Hstep; subst step st3; clear Hstep.
        exists a3, c3; unfold AddStepSound; split_conj;
          [ eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption
          | exact Hst3 | exact (c_wf_mono Ha3 Hwa') |].
        intros k g2 L2 cur' Htc Hsc Htop Htr.
        destruct (Hws_cur1 k g2 L2 cur' Htc Hsc Htop Htr) as [Hsc1 Hc1_tr].
        rewrite <- Hcur1_e in Hsc1, Hc1_tr; simpl in Hsc1, Hc1_tr.
        destruct (expr_scoped_app_inv Hsc1) as [Hsc1' Hsc_b'].
        destruct (expr_scoped_app_inv Hsc1') as [_ Hsc_a'].
        split; [exact Hsc_a' |].
        destruct (VTrExpr_inv_app Hc1_tr) as [fa' [b_v [Ab [Bb [Hfa_ty [Hb_ty [Hfa_tr [Hb_tr Heq_c1]]]]]]]].
        destruct (VTrExpr_inv_app Hfa_tr) as [f' [a_v [Aa [Ba [Hf_ty [Ha_ty [Hf_tr [Ha_tr Heq_fa]]]]]]]].
        destruct (VTrExpr_inv_const Hf_tr) as [ci [us' [_ [Hus' [_ [_ Heq_f]]]]]].
        inversion Hus'; subst us'.
        exists a_v; split; [exact Ha_tr |].
        intros na1 Hna1.
        exists (N.add na1 nb'); split; [lia |].
        destruct Htop as [Hfg' [Hkle' [Hfg2' [Hbase' Hctx2]]]].
        assert (Htop' : VTrTopCtx env venv ps k (c_ctx_erase g) g2 L2) by (unfold VTrTopCtx; split_conj; assumption).
        pose proof (css_env_sound Hst) as Hves.
        pose proof (ves_wf Hves) as Hwf.
        pose proof (ves_inj Hves) as Hinj.
        pose proof (VTrCtx_to_VLCtxWF Hctx2) as HwfL2.
        pose proof (VLCtxWF_to_VCtxWF HwfL2) as HG2.
        pose proof (core_nat_value_sound Hves HwfL2 ltac:(symmetry; exact (css_nat_r Hst))
                      (proj2 (Hws_b k g2 L2 b_v Htc Hsc_b' Htop' Hb_tr))
                      ltac:(rewrite <- c_nat_value_erase; exact Hnb')) as Hnb_eq.
        assert (Hbin : Checker.core_binary_nat 0 env PNatAdd na1 nb' = Accept (Some (ELit (LitNat (N.add na1 nb')))))
          by reflexivity.
        destruct (core_binary_nat_sound Hves HwfL2 ltac:(symmetry; exact (css_nat_r Hst)) Hfadd Hkadd Hbin)
          as [res_v [rty [Hres_tr Hres_eq]]].
        destruct (VTrExpr_inv_natlit Hres_tr) as [_ [_ Hres_nat]].
        assert (Hfa_eq : VIsDefEqU venv (List.length ps) (vl_ctx L2) (VApp (VConst n_add []) (natLit na1)) fa').
        { destruct Heq_f as [Tf Hdf]. destruct Hna1 as [Ta Hda].
          destruct (VIsDefEq_uniq_same Hwf Hinj HG2 Hf_ty (VIsDefEq_refl_r Hdf)) as [u1 Hc1'].
          destruct (VIsDefEq_uniq_same Hwf Hinj HG2 Ha_ty (VIsDefEq_refl_r Hda)) as [u2 Hc2'].
          eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 | | exact Heq_fa].
          exists (vinst0 Ba (natLit na1)).
          eapply VDF_appDF; [eapply VDF_defeqDF; [exact (VDF_symm Hc1') | exact Hdf]
                            | eapply VDF_defeqDF; [exact (VDF_symm Hc2') | exact Hda]]. }
        assert (Hfab_eq : VIsDefEqU venv (List.length ps) (vl_ctx L2)
                  (VApp (VApp (VConst n_add []) (natLit na1)) (natLit nb')) cur').
        { destruct Hfa_eq as [Tfa Hdfa]. destruct Hnb_eq as [Tb Hdb].
          destruct (VIsDefEq_uniq_same Hwf Hinj HG2 Hfa_ty (VIsDefEq_refl_r Hdfa)) as [u1 Hc1'].
          destruct (VIsDefEq_uniq_same Hwf Hinj HG2 Hb_ty (VIsDefEq_refl_r Hdb)) as [u2 Hc2'].
          eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 | | exact Heq_c1].
          exists (vinst0 Bb (natLit nb')).
          eapply VDF_appDF; [eapply VDF_defeqDF; [exact (VDF_symm Hc1') | exact Hdfa]
                            | eapply VDF_defeqDF; [exact (VDF_symm Hc2') | exact Hdb]]. }
        eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 | exact Hres_nat |].
        eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 | exists rty; exact (VDF_symm Hres_eq) | exact Hfab_eq].
      * (* Not Nat.add: check Nat.succ or c_unfold *)
        assert (Hunf_case :
          (unfolded <-- c_unfold lookup env nat_r str_r ps cur1 ;;
           match unfolded with Some next => c_ret (CAddNext next acc) | None => c_ret CAddFallback end) st2 = (Accept step, st') ->
          exists amap' cmap',
            amap_extends amap amap' /\ cmap_extends cmap cmap' /\
            CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
            AddStepSound env venv ps amap' (c_ctx_erase g) (c_erase cur) acc step).
        { intro Hu. unfold c_bind, c_ret in Hu.
          destruct (c_unfold lookup env nat_r str_r ps cur1 st2) as [[uopt| |] st3] eqn:Hunf; try discriminate.
          destruct (c_unfold_sound (g := c_ctx_erase g) Hst2 Hwcur1 Hunf) as [a3 [Ha3 [Hst3 Huopt]]].
          destruct uopt as [nxt|].
          - destruct Huopt as [Hwnxt Hws_nxt]. inversion Hu; subst step st3.
            exists a3, c2; unfold AddStepSound; split_conj;
              [eapply amap_extends_trans; eassumption | exact Hc2 | exact Hst3 | exact Hwnxt |].
            intros k g2 L2 cur' Htc Hsc Htop Htr.
            destruct (Hws_cur1 k g2 L2 cur' Htc Hsc Htop Htr) as [Hsc1 Hc1_tr].
            destruct (Hws_nxt k g2 L2 cur' Htc Hsc1 Htop Hc1_tr) as [Hsc_n Hn_tr].
            split; [exact Hsc_n | exists cur'; split; [exact Hn_tr | intros na1 Hna1; exists na1; split; [reflexivity | exact Hna1]]].
          - inversion Hu; subst step st3.
            exists a3, c2; unfold AddStepSound; split_conj;
              [eapply amap_extends_trans; eassumption | exact Hc2 | exact Hst3 | exact I]. }
        destruct cur1 as [| | | | |? f1 a1'| | | | | |]; try (exact (Hunf_case Hstep)).
        destruct f1 as [| | | |? m_s us_s| | | | | | |]; try (exact (Hunf_case Hstep)).
        destruct us_s; try (exact (Hunf_case Hstep)).
        destruct (name_eqb m_s core_succ_name) eqn:Es; [| exact (Hunf_case Hstep)].
        apply name_eqb_eq in Es; subst m_s.
        inversion Hstep; subst step st2; clear Hstep.
        destruct Hwcur1 as [[_ [_ Hla1]] [[_ [_ Hfa1]] [[_ [_ Hpa1]] [_ [_ Hda1]]]]].
        assert (Hwa1' : c_wf a2 a1') by (repeat split; assumption).
        exists a2, c2; unfold AddStepSound; split_conj; [exact Ha12 | exact Hc2 | exact Hst2 | exact Hwa1' |].
        intros k g2 L2 cur' Htc Hsc Htop Htr.
        destruct (Hws_cur1 k g2 L2 cur' Htc Hsc Htop Htr) as [Hsc1 Hc1_tr].
        pose proof (proj2 (expr_scoped_app_inv Hsc1)) as Hsc_a1'.
        split; [exact Hsc_a1' |].
        destruct (VTrExpr_inv_app Hc1_tr) as [fs' [a_v [As [Bs [Hfs_ty [Ha_ty [Hfs_tr [Ha_tr Heq_c1]]]]]]]].
        destruct (VTrExpr_inv_const Hfs_tr) as [ci [us' [_ [Hus' [_ [_ Heq_fs]]]]]].
        inversion Hus'; subst us'.
        exists a_v; split; [exact Ha_tr |].
        intros na1 Hna1.
        exists (N.succ na1); split; [lia |].
        destruct Htop as [_ [_ [_ [_ Hctx2]]]].
        pose proof (css_env_sound Hst) as Hves.
        pose proof (ves_wf Hves) as Hwf.
        pose proof (ves_inj Hves) as Hinj.
        pose proof (VTrCtx_to_VCtxWF Hctx2) as HG2.
        rewrite natLit_succ.
        destruct Heq_fs as [Tfs Hdfs]. destruct Hna1 as [Ta Hda].
        destruct (VIsDefEq_uniq_same Hwf Hinj HG2 Hfs_ty (VIsDefEq_refl_r Hdfs)) as [u1 Hc1'].
        destruct (VIsDefEq_uniq_same Hwf Hinj HG2 Ha_ty (VIsDefEq_refl_r Hda)) as [u2 Hc2'].
        eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 | | exact Heq_c1].
        exists (vinst0 Bs (natLit na1)).
        eapply VDF_appDF; [eapply VDF_defeqDF; [exact (VDF_symm Hc1') | exact Hdfs]
                          | eapply VDF_defeqDF; [exact (VDF_symm Hc2') | exact Hda]].
Qed.

Lemma c_nat_add_inner_sound inner env venv ps lookup nat_r str_r bool_r rec fuel g :
  CMethodsSound env venv ps lookup nat_r str_r bool_r true rec ->
  nat_r = true ->
  forall amap cmap st cur acc step st',
    CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
    c_ctx_wf env venv ps amap cmap g ->
    c_wf amap cur ->
    c_nat_add_inner lookup env nat_r str_r inner rec fuel ps g cur acc st = (Accept step, st') ->
    exists amap' cmap',
      amap_extends amap amap' /\
      cmap_extends cmap cmap' /\
      CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
      AddStepSound env venv ps amap' (c_ctx_erase g) (c_erase cur) acc step.
Proof.
  intros Hrec Hnr.
  induction inner as [|inner IH]; intros amap cmap st cur acc step st' Hst Hcg Hwcur Hact; simpl in Hact.
  - inversion Hact; subst step st'.
    exists amap, cmap; unfold AddStepSound; split_conj;
      [apply amap_extends_refl | apply cmap_extends_refl | exact Hst | exact Hwcur |].
    intros k g2 L2 cur' _ Hsc _ Htr; split; [exact Hsc | exists cur'; split; [exact Htr | intros na1 H; exists na1; auto]].
  - unfold c_bind, c_ret in Hact.
    destruct (c_nat_add_one_step lookup env nat_r str_r rec fuel ps g cur acc st) as [[s1| |] st1] eqn:Hs1;
      try discriminate.
    destruct (c_nat_add_one_step_sound Hrec Hst Hnr Hcg Hwcur Hs1) as [a1 [c1 [Ha1 [Hc1 [Hst1 Hadd1]]]]].
    destruct s1 as [total | | cur1 acc1].
    + inversion Hact; subst step st1; exists a1, c1; split_conj; assumption.
    + inversion Hact; subst step st1; exists a1, c1; split_conj; assumption.
    + destruct Hadd1 as [Hwcur1 Hnxt1].
      destruct (IH a1 c1 st1 cur1 acc1 step st' Hst1 (c_ctx_wf_mono Ha1 Hc1 Hcg) Hwcur1 Hact)
        as [a2 [c2 [Ha2 [Hc2 [Hst2 Hadd2]]]]].
      exists a2, c2; split_conj;
        [eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption | exact Hst2 |].
      destruct step as [total | | cur2 acc2]; simpl in Hadd2 |- *; [| exact I |].
      * intros k g2 L2 cur' Htc Hsc Htop Htr.
        destruct (Hnxt1 k g2 L2 cur' Htc Hsc Htop Htr) as [Hsc1 [cur1' [Htr1 Hback1]]].
        destruct (Hadd2 k g2 L2 cur1' Htc Hsc1 Htop Htr1) as [na1 [Htot Hna1]].
        destruct (Hback1 na1 Hna1) as [na [Hsum Hna]].
        exists na; split; [lia | exact Hna].
      * destruct Hadd2 as [Hwcur2 Hnxt2]. split; [exact Hwcur2 |].
        intros k g2 L2 cur' Htc Hsc Htop Htr.
        destruct (Hnxt1 k g2 L2 cur' Htc Hsc Htop Htr) as [Hsc1 [cur1' [Htr1 Hback1]]].
        destruct (Hnxt2 k g2 L2 cur1' Htc Hsc1 Htop Htr1) as [Hsc2 [cur2' [Htr2 Hback2]]].
        split; [exact Hsc2 | exists cur2'; split; [exact Htr2 |]].
        intros na2 Hna2.
        destruct (Hback2 na2 Hna2) as [na1 [Hsum1 Hna1]].
        destruct (Hback1 na1 Hna1) as [na [Hsum0 Hna]].
        exists na; split; [lia | exact Hna].
Qed.

Local Opaque c_nat_add_outer_limit c_nat_add_inner_limit.

Lemma c_nat_add_outer_sound outer env venv ps lookup nat_r str_r bool_r rec fuel g :
  CMethodsSound env venv ps lookup nat_r str_r bool_r true rec ->
  nat_r = true ->
  forall amap cmap st cur acc opt st',
    CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
    c_ctx_wf env venv ps amap cmap g ->
    c_wf amap cur ->
    c_nat_add_outer lookup env nat_r str_r outer rec fuel ps g cur acc st = (Accept opt, st') ->
    exists amap' cmap',
      amap_extends amap amap' /\
      cmap_extends cmap cmap' /\
      CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
      match opt with
      | None => True
      | Some r =>
          c_wf amap' r /\
          exists total, r = mk_cnat total /\
          forall k g2 L2 cur',
            ctx_top_closed k (c_ctx_erase g) ->
            expr_scoped k (c_erase cur) ->
            VTrTopCtx env venv ps k (c_ctx_erase g) g2 L2 ->
            VTrExpr env venv ps L2 (c_erase cur) cur' ->
            exists na, total = N.add na acc /\ VIsDefEqU venv (List.length ps) (vl_ctx L2) (natLit na) cur'
      end.
Proof.
  intros Hrec Hnr.
  induction outer as [|outer IH]; intros amap cmap st cur acc opt st' Hst Hcg Hwcur Hact; cbn [c_nat_add_outer] in Hact;
    [discriminate |].
  unfold c_bind, c_ret in Hact.
  destruct (c_nat_add_inner lookup env nat_r str_r c_nat_add_inner_limit rec fuel ps g cur acc st)
    as [[s1| |] st1] eqn:Hin; try discriminate.
  destruct (c_nat_add_inner_sound Hrec Hnr Hst Hcg Hwcur Hin) as [a1 [c1 [Ha1 [Hc1 [Hst1 Hadd1]]]]].
  destruct s1 as [total | | cur1 acc1].
  - inversion Hact; subst opt st1.
    exists a1, c1; cbn beta iota; split_conj; [exact Ha1 | exact Hc1 | exact Hst1 | apply c_wf_mk_cnat |].
    exists total; split; [reflexivity | exact Hadd1].
  - inversion Hact; subst opt st1.
    exists a1, c1; cbn beta iota; split_conj; [exact Ha1 | exact Hc1 | exact Hst1 | exact I].
  - destruct Hadd1 as [Hwcur1 Hnxt1].
    destruct (IH a1 c1 st1 cur1 acc1 opt st' Hst1 (c_ctx_wf_mono Ha1 Hc1 Hcg) Hwcur1 Hact)
      as [a2 [c2 [Ha2 [Hc2 [Hst2 Hopt]]]]].
    exists a2, c2; split_conj;
      [eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption | exact Hst2 |].
    destruct opt as [r|]; [|exact I].
    destruct Hopt as [Hwr [total [Hr Htot]]].
    split; [exact Hwr | exists total; split; [exact Hr |]].
    intros k g2 L2 cur' Htc Hsc Htop Htr.
    destruct (Hnxt1 k g2 L2 cur' Htc Hsc Htop Htr) as [Hsc1 [cur1' [Htr1 Hback1]]].
    destruct (Htot k g2 L2 cur1' Htc Hsc1 Htop Htr1) as [na1 [Hsum1 Hna1]].
    destruct (Hback1 na1 Hna1) as [na [Hsum0 Hna]].
    exists na; split; [lia | exact Hna].
Qed.

(* --- `c_whnf_round_step_sound`, `c_whnf_loop_aux_sound`, `c_whnf_loop_sound` --- *)

Lemma c_whnf_round_step_sound env venv ps lookup nat_r str_r bool_r rec
    amap cmap st fuel g e rnd st' :
  CMethodsSound env venv ps lookup nat_r str_r bool_r true rec ->
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_ctx_wf env venv ps amap cmap g ->
  c_wf amap e ->
  c_whnf_round_step lookup env nat_r str_r bool_r rec fuel ps g e st = (Accept rnd, st') ->
  exists amap' cmap',
    amap_extends amap amap' /\
    cmap_extends cmap cmap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
    let r := match rnd with CWhnfDone v => v | CWhnfContinue v => v end in
    c_wf amap' r /\
    WhnfSound env venv ps (c_ctx_erase g) (c_erase e) (c_erase r).
Proof.
  intros Hrec Hst Hcg Hwe Hwr.
  unfold c_whnf_round_step, c_bind, c_pure, c_ret in Hwr.
  destruct (c_whnf_core_step lookup env nat_r str_r rec fuel ps false g e st) as [[reduced| |] st1] eqn:Hwc;
    try discriminate.
  destruct (c_whnf_core_step_sound Hrec Hst Hcg Hwe Hwc) as [a1 [c1 [Ha1 [Hc1 [Hst1 [Hwred Hws_red]]]]]].
  pose proof (c_spine_erase reduced []) as Her.
  pose proof (c_spine_wf Hwred (Forall_nil _)) as Hwsp.
  destruct (c_spine reduced []) as [head args]; simpl in Her.
  destruct head as [| | | |? n us| | | | | | |];
    try (inversion Hwr; subst; exists a1, c1; cbn beta iota zeta; split_conj;
         [exact Ha1 | exact Hc1 | exact Hst1 | exact Hwred | exact Hws_red]).
  destruct (name_eqb n core_reduce_bool_name || name_eqb n core_reduce_nat_name); [discriminate |].
  pose proof (c_get_constant_sound n us Hst1) as Hgc.
  destruct (c_get_constant lookup env nat_r str_r ps n us st1) as [r2 st2].
  destruct Hgc as [a2 [Ha2 [Hst2 Hcd]]].
  destruct r2 as [cd| |]; try discriminate.
  destruct (Hcd cd eq_refl) as [Hgc_eq _].
  assert (Hfd : find_decl n env = Some (cd_decl cd)).
  { unfold Checker.get_constant in Hgc_eq.
    destruct (find_decl n env) as [d|]; [|discriminate].
    destruct (decl_kind_of d); try discriminate;
      destruct (require _ _); simpl in Hgc_eq; try discriminate;
      destruct (check_levels _ _); simpl in Hgc_eq; try discriminate;
      inversion Hgc_eq; reflexivity. }
  assert (Ha12 : amap_extends amap a2) by (eapply amap_extends_trans; eassumption).
  pose proof (c_ctx_wf_mono Ha12 Hc1 Hcg) as Hcg2.
  destruct Hwsp as [_ Hwa].
  assert (Hwa2 : Forall (c_wf a2) args)
    by (eapply Forall_impl; [|exact Hwa]; intros x Hx; exact (c_wf_mono Ha2 Hx)).
  destruct (decl_kind_of (cd_decl cd)) as [| | | | | | | |op| | |] eqn:Hkd;
    try (inversion Hwr; subst; exists a2, c1; cbn beta iota zeta; split_conj;
         [exact Ha12 | exact Hc1 | exact Hst2 | exact (c_wf_mono Ha2 Hwred) | exact Hws_red]).
  - (* DDefinition *)
    destruct (c_unfold_compiled nat_r str_r cd us args st2) as [[uopt| |] st3] eqn:Hunf; try discriminate.
    destruct (c_unfold_compiled_sound (g := c_ctx_erase g) Hst2 Hfd Hgc_eq Hwa2 Hunf)
      as [a3 [Ha3 [Hst3 Huopt]]].
    inversion Hwr; subst rnd st3.
    exists a3, c1; cbn beta iota zeta; split_conj; [eapply amap_extends_trans; eassumption | exact Hc1 | exact Hst3 | |].
    + destruct uopt as [v|]; [exact (proj1 Huopt) | exact (c_wf_mono (amap_extends_trans Ha2 Ha3) Hwred)].
    + destruct uopt as [v|]; [eapply WhnfSound_trans; [exact Hws_red | rewrite <- Her; exact (proj2 Huopt)] | exact Hws_red].
  - (* DTheorem *)
    destruct (c_unfold_compiled nat_r str_r cd us args st2) as [[uopt| |] st3] eqn:Hunf; try discriminate.
    destruct (c_unfold_compiled_sound (g := c_ctx_erase g) Hst2 Hfd Hgc_eq Hwa2 Hunf)
      as [a3 [Ha3 [Hst3 Huopt]]].
    inversion Hwr; subst rnd st3.
    exists a3, c1; cbn beta iota zeta; split_conj; [eapply amap_extends_trans; eassumption | exact Hc1 | exact Hst3 | |].
    + destruct uopt as [v|]; [exact (proj1 Huopt) | exact (c_wf_mono (amap_extends_trans Ha2 Ha3) Hwred)].
    + destruct uopt as [v|]; [eapply WhnfSound_trans; [exact Hws_red | rewrite <- Her; exact (proj2 Huopt)] | exact Hws_red].
  - (* DConstructor: Nat.zero and Nat.succ *)
    destruct us;
      [| inversion Hwr; subst; exists a2, c1; cbn beta iota zeta; split_conj;
         [exact Ha12 | exact Hc1 | exact Hst2 | exact (c_wf_mono Ha2 Hwred) | exact Hws_red]].
    destruct args as [|a [|? ?]];
      try (inversion Hwr; subst; exists a2, c1; cbn beta iota zeta; split_conj;
           [exact Ha12 | exact Hc1 | exact Hst2 | exact (c_wf_mono Ha2 Hwred) | exact Hws_red]).
    + (* Nat.zero -> 0 *)
      destruct (name_eqb n core_zero_name && nat_r) eqn:Ez;
        [| inversion Hwr; subst; exists a2, c1; cbn beta iota zeta; split_conj;
           [exact Ha12 | exact Hc1 | exact Hst2 | exact (c_wf_mono Ha2 Hwred) | exact Hws_red]].
      apply andb_true_iff in Ez as [En Hnr]; apply name_eqb_eq in En; subst n.
      inversion Hwr; subst rnd st2.
      exists a2, c1; cbn beta iota zeta; split_conj; [exact Ha12 | exact Hc1 | exact Hst2 | apply c_wf_mk_cnat |].
      eapply WhnfSound_trans; [exact Hws_red |].
      intros k g2 L2 e2' Htc Hsc Htop He2.
      split; [split; [simpl; lia | reflexivity] |].
      rewrite <- Her in He2; simpl in He2.
      destruct Htop as [_ [_ [_ [_ Hctx2]]]].
      pose proof (css_env_sound Hst) as Hves.
      pose proof (VTrCtx_to_VLCtxWF Hctx2) as HwfL2.
      assert (Hnr_env : Checker.core_nat_ready env = true) by (rewrite <- (css_nat_r Hst); exact Hnr).
      destruct (VTrExpr_inv_const He2) as [ci [us' [_ [Hus' [_ [_ Heq_z]]]]]].
      inversion Hus'; subst us'.
      assert (Hlit0 : VTrExpr env venv ps L2 (ELit (LitNat 0%N)) (natLit 0%N))
        by (apply VTrExprS_to_VTrExpr; eapply VTrExprS_natlit;
            [exact Hnr_env | eapply (@natLit_has_type env); [exact (VEnvWF_closed (ves_wf Hves)) | exact (ves_prims Hves) | exact Hnr_env]]).
      eapply VTrExpr_defeq_r; [exact Hves | exact HwfL2 | exact Hlit0 | rewrite natLit_0; exact Heq_z].
    + (* Nat.succ a -> S av *)
      destruct (name_eqb n core_succ_name && nat_r && negb (c_is_non_let_local g a)) eqn:Es;
        [| inversion Hwr; subst; exists a2, c1; cbn beta iota zeta; split_conj;
           [exact Ha12 | exact Hc1 | exact Hst2 | exact (c_wf_mono Ha2 Hwred) | exact Hws_red]].
      apply andb_true_iff in Es as [Es1 _]; apply andb_true_iff in Es1 as [En Hnr].
      inversion Hwa2 as [|? ? Hwa_a _]; subst.
      destruct (cm_whnf rec g a st2) as [[a'| |] st3] eqn:Hwa_r; try discriminate.
      destruct (cms_whnf Hrec Hst2 Hcg2 Hwa_a Hwa_r) as [a3 [c3 [Ha3 [Hc3 [Hst3 [_ Hws_a]]]]]].
      destruct (c_nat_value a') as [av|] eqn:Hav;
        [| inversion Hwr; subst; exists a3, c3; cbn beta iota zeta; split_conj;
           [eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption | exact Hst3
           | exact (c_wf_mono (amap_extends_trans Ha2 Ha3) Hwred) | exact Hws_red]].
      inversion Hwr; subst rnd st3.
      exists a3, c3; cbn beta iota zeta; split_conj;
        [eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption | exact Hst3 | apply c_wf_mk_cnat |].
      eapply WhnfSound_trans; [exact Hws_red |].
      intros k g2 L2 e2' Htc Hsc Htop He2.
      split; [split; [simpl; lia | reflexivity] |].
      rewrite <- Her in Hsc, He2; simpl in Hsc, He2.
      pose proof (proj2 (expr_scoped_app_inv Hsc)) as Hsc_a.
      destruct Htop as [Hfg' [Hkle' [Hfg2' [Hbase' Hctx2]]]].
      assert (Htop' : VTrTopCtx env venv ps k (c_ctx_erase g) g2 L2) by (unfold VTrTopCtx; split_conj; assumption).
      eapply VTrExpr_unary_nat_step with (is_succ := true);
        [ exact (css_env_sound Hst) | exact (VTrCtx_to_VLCtxWF Hctx2)
        | symmetry; exact (css_nat_r Hst)
        | rewrite En; reflexivity
        | exact He2
        | intros av0 Hav0; exact (proj2 (Hws_a k g2 L2 av0 Htc Hsc_a Htop' Hav0))
        | rewrite <- c_nat_value_erase; exact Hav ].
  - (* DPrimitive op *)
    assert (Hfast : forall fopt st3 a3 c3,
      amap_extends a2 a3 -> cmap_extends c1 c3 ->
      CStateSound env venv ps lookup nat_r str_r bool_r a3 c3 st3 ->
      match fopt with
      | None => True
      | Some v => c_wf a3 v /\ WhnfSound env venv ps (c_ctx_erase g) (c_erase reduced) (c_erase v)
      end ->
      (match fopt with
       | Some value => (Accept (CWhnfDone value), st3)
       | None =>
           (unfolded <-- c_unfold_compiled nat_r str_r cd us args ;;
            c_ret (match unfolded with Some v => CWhnfContinue v | None => CWhnfDone reduced end)) st3
       end) = (Accept rnd, st') ->
      exists amap' cmap',
        amap_extends amap amap' /\ cmap_extends cmap cmap' /\
        CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
        let r := match rnd with CWhnfDone v => v | CWhnfContinue v => v end in
        c_wf amap' r /\ WhnfSound env venv ps (c_ctx_erase g) (c_erase e) (c_erase r)).
    { intros fopt st3 a3 c3 Ha3 Hc3 Hst3 Hfopt Htail.
      destruct fopt as [v|].
      - destruct Hfopt as [Hwv Hws_v]. inversion Htail; subst rnd st3.
        exists a3, c3; cbn beta iota zeta; split_conj;
          [ eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption
          | exact Hst3 | exact Hwv | eapply WhnfSound_trans; [exact Hws_red | exact Hws_v] ].
      - unfold c_bind, c_ret in Htail.
        assert (Hwa3 : Forall (c_wf a3) args)
          by (eapply Forall_impl; [|exact Hwa2]; intros x Hx; exact (c_wf_mono Ha3 Hx)).
        destruct (c_unfold_compiled nat_r str_r cd us args st3) as [[uopt| |] st4] eqn:Hunf; try discriminate.
        destruct (c_unfold_compiled_sound (g := c_ctx_erase g) Hst3 Hfd Hgc_eq Hwa3 Hunf)
          as [a4 [Ha4 [Hst4 Huopt]]].
        inversion Htail; subst rnd st4.
        exists a4, c3; cbn beta iota zeta; split_conj;
          [ eapply amap_extends_trans; [exact Ha12 | eapply amap_extends_trans; eassumption]
          | eapply cmap_extends_trans; eassumption | exact Hst4 | |].
        + destruct uopt as [v|]; [exact (proj1 Huopt) | exact (c_wf_mono (amap_extends_trans Ha2 (amap_extends_trans Ha3 Ha4)) Hwred)].
        + destruct uopt as [v|];
            [eapply WhnfSound_trans; [exact Hws_red | rewrite <- Her; exact (proj2 Huopt)] | exact Hws_red]. }
    destruct us; [| eapply Hfast with (fopt := None); [apply amap_extends_refl | apply cmap_extends_refl | exact Hst2 | exact I | exact Hwr]].
    assert (Hbin_other :
      (fast <--
         match args with
         | [a; b] =>
             if nat_r && negb (c_is_non_let_local g a || c_is_non_let_local g b) then
               a' <-- cm_whnf rec g a ;;
               match c_nat_value a' with
               | Some av =>
                   b' <-- cm_whnf rec g b ;;
                   match c_nat_value b' with
                   | Some bv => c_pure (c_binary_nat bool_r fuel op av bv)
                   | None => c_ret None
                   end
               | None => c_ret None
               end
             else c_ret None
         | _ => c_ret None
         end ;;
       match fast with
       | Some value => c_ret (CWhnfDone value)
       | None =>
           unfolded <-- c_unfold_compiled nat_r str_r cd [] args ;;
           c_ret (match unfolded with Some v => CWhnfContinue v | None => CWhnfDone reduced end)
       end) st2 = (Accept rnd, st') ->
      exists amap' cmap',
        amap_extends amap amap' /\ cmap_extends cmap cmap' /\
        CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
        let r := match rnd with CWhnfDone v => v | CWhnfContinue v => v end in
        c_wf amap' r /\ WhnfSound env venv ps (c_ctx_erase g) (c_erase e) (c_erase r)).
    { intro Hwr'. unfold c_bind, c_pure, c_ret in Hwr'.
      destruct args as [|a [|b [|? ?]]];
        try (eapply Hfast with (fopt := None); [apply amap_extends_refl | apply cmap_extends_refl | exact Hst2 | exact I | exact Hwr']).
      destruct (nat_r && negb (c_is_non_let_local g a || c_is_non_let_local g b)) eqn:Ebin;
        [| eapply Hfast with (fopt := None); [apply amap_extends_refl | apply cmap_extends_refl | exact Hst2 | exact I | exact Hwr']].
      apply andb_true_iff in Ebin as [Hnr _].
      inversion Hwa2 as [|? ? Hwa_a Hwa2']; inversion Hwa2' as [|? ? Hwa_b _]; subst.
      destruct (cm_whnf rec g a st2) as [[a'| |] st3] eqn:Hwa_r; try discriminate.
      destruct (cms_whnf Hrec Hst2 Hcg2 Hwa_a Hwa_r) as [a3 [c3 [Ha3 [Hc3 [Hst3 [_ Hws_a]]]]]].
      destruct (c_nat_value a') as [av|] eqn:Hav;
        [| eapply Hfast with (fopt := None); [exact Ha3 | exact Hc3 | exact Hst3 | exact I | exact Hwr']].
      destruct (cm_whnf rec g b st3) as [[b'| |] st4] eqn:Hwb_r; try discriminate.
      destruct (cms_whnf Hrec Hst3 (c_ctx_wf_mono Ha3 Hc3 Hcg2) (c_wf_mono Ha3 Hwa_b) Hwb_r)
        as [a4 [c4 [Ha4 [Hc4 [Hst4 [_ Hws_b]]]]]].
      destruct (c_nat_value b') as [bv|] eqn:Hbv;
        [| eapply Hfast with (fopt := None); [eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption | exact Hst4 | exact I | exact Hwr']].
      destruct (c_binary_nat bool_r fuel op av bv) as [[v|]| |] eqn:Hbin; try discriminate.
      - destruct (c_binary_nat_wf (amap := a4) (css_bool_r Hst) Hbin) as [Hwv [Hsv Hbin_core]].
        eapply Hfast with (fopt := Some v);
          [ eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption | exact Hst4 | | exact Hwr' ].
        split; [exact Hwv |].
        intros k g2 L2 e2' Htc Hsc Htop He2.
        split; [exact (expr_scoped_mono (Nat.le_0_l k) Hsv) |].
        rewrite <- Her in Hsc, He2; simpl in Hsc, He2.
        destruct (expr_scoped_app_inv Hsc) as [Hsc1 Hsc_b]; destruct (expr_scoped_app_inv Hsc1) as [_ Hsc_a].
        destruct Htop as [Hfg' [Hkle' [Hfg2' [Hbase' Hctx2]]]].
        assert (Htop' : VTrTopCtx env venv ps k (c_ctx_erase g) g2 L2) by (unfold VTrTopCtx; split_conj; assumption).
        eapply VTrExpr_binary_nat_step;
          [ exact (css_env_sound Hst) | exact (VTrCtx_to_VLCtxWF Hctx2)
          | symmetry; exact (css_nat_r Hst) | exact Hfd | exact Hkd | exact He2
          | intros av0 Hav0; exact (proj2 (Hws_a k g2 L2 av0 Htc Hsc_a Htop' Hav0))
          | rewrite <- c_nat_value_erase; exact Hav
          | intros bv0 Hbv0; exact (proj2 (Hws_b k g2 L2 bv0 Htc Hsc_b Htop' Hbv0))
          | rewrite <- c_nat_value_erase; exact Hbv | exact Hbin_core ].
      - eapply Hfast with (fopt := None); [eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption | exact Hst4 | exact I | exact Hwr']. }
    destruct op eqn:Hop_eq;
      try (exact (Hbin_other Hwr));
      try (eapply Hfast with (fopt := None); [apply amap_extends_refl | apply cmap_extends_refl | exact Hst2 | exact I | exact Hwr]).
    (* PNatAdd *)
    + destruct args as [|a [|b [|? ?]]];
        try (eapply Hfast with (fopt := None); [apply amap_extends_refl | apply cmap_extends_refl | exact Hst2 | exact I | exact Hwr]).
      destruct nat_r;
        [| eapply Hfast with (fopt := None); [apply amap_extends_refl | apply cmap_extends_refl | exact Hst2 | exact I | exact Hwr]].
      inversion Hwa2 as [|? ? Hwa_a Hwa2']; inversion Hwa2' as [|? ? Hwa_b _]; subst.
      assert (Hadd_fb : forall st_f a3 c3,
        amap_extends a2 a3 -> cmap_extends c1 c3 ->
        CStateSound env venv ps lookup true str_r bool_r a3 c3 st_f ->
        (fast <--
           (if c_is_non_let_local g a || c_is_non_let_local g b then c_ret None else
            a' <-- cm_whnf rec g a ;;
            match c_nat_value a' with
            | Some av =>
                b' <-- cm_whnf rec g b ;;
                match c_nat_value b' with
                | Some bv => c_ret (Some (mk_cnat (N.add av bv)))
                | None => c_ret None
                end
            | None => c_ret None
            end) ;;
         match fast with
         | Some value => c_ret (CWhnfDone value)
         | None =>
             unfolded <-- c_unfold_compiled true str_r cd [] [a; b] ;;
             c_ret (match unfolded with Some v => CWhnfContinue v | None => CWhnfDone reduced end)
         end) st_f = (Accept rnd, st') ->
        exists amap' cmap',
          amap_extends amap amap' /\ cmap_extends cmap cmap' /\
          CStateSound env venv ps lookup true str_r bool_r amap' cmap' st' /\
          let r := match rnd with CWhnfDone v => v | CWhnfContinue v => v end in
          c_wf amap' r /\ WhnfSound env venv ps (c_ctx_erase g) (c_erase e) (c_erase r)).
      { intros st_f a3 c3 Ha3 Hc3 Hst3 Hfb. unfold c_bind, c_ret in Hfb.
        destruct (c_is_non_let_local g a || c_is_non_let_local g b);
          [eapply Hfast with (fopt := None); [exact Ha3 | exact Hc3 | exact Hst3 | exact I | exact Hfb] |].
        pose proof (c_ctx_wf_mono Ha3 Hc3 Hcg2) as Hcg3.
        destruct (cm_whnf rec g a st_f) as [[a'| |] st4] eqn:Hwa_r; try discriminate.
        destruct (cms_whnf Hrec Hst3 Hcg3 (c_wf_mono Ha3 Hwa_a) Hwa_r) as [a4 [c4 [Ha4 [Hc4 [Hst4 [_ Hws_a]]]]]].
        destruct (c_nat_value a') as [av|] eqn:Hav;
          [| eapply Hfast with (fopt := None); [eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption | exact Hst4 | exact I | exact Hfb]].
        destruct (cm_whnf rec g b st4) as [[b'| |] st5] eqn:Hwb_r; try discriminate.
        destruct (cms_whnf Hrec Hst4 (c_ctx_wf_mono Ha4 Hc4 Hcg3) (c_wf_mono (amap_extends_trans Ha3 Ha4) Hwa_b) Hwb_r)
          as [a5 [c5 [Ha5 [Hc5 [Hst5 [_ Hws_b]]]]]].
        destruct (c_nat_value b') as [bv|] eqn:Hbv;
          [| eapply Hfast with (fopt := None);
             [ eapply amap_extends_trans; [exact Ha3 | eapply amap_extends_trans; eassumption]
             | eapply cmap_extends_trans; [exact Hc3 | eapply cmap_extends_trans; eassumption]
             | exact Hst5 | exact I | exact Hfb]].
        eapply Hfast with (fopt := Some (mk_cnat (N.add av bv)));
          [ eapply amap_extends_trans; [exact Ha3 | eapply amap_extends_trans; eassumption]
          | eapply cmap_extends_trans; [exact Hc3 | eapply cmap_extends_trans; eassumption]
          | exact Hst5 | | exact Hfb ].
        split; [apply c_wf_mk_cnat |].
        intros k g2 L2 e2' Htc Hsc Htop He2.
        split; [split; [simpl; lia | reflexivity] |].
        rewrite <- Her in Hsc, He2; simpl in Hsc, He2.
        destruct (expr_scoped_app_inv Hsc) as [Hsc1 Hsc_b]; destruct (expr_scoped_app_inv Hsc1) as [_ Hsc_a].
        destruct Htop as [Hfg' [Hkle' [Hfg2' [Hbase' Hctx2]]]].
        assert (Htop' : VTrTopCtx env venv ps k (c_ctx_erase g) g2 L2) by (unfold VTrTopCtx; split_conj; assumption).
        eapply VTrExpr_binary_nat_step with (fuel := 0) (op := PNatAdd);
          [ exact (css_env_sound Hst) | exact (VTrCtx_to_VLCtxWF Hctx2)
          | symmetry; exact (css_nat_r Hst) | exact Hfd | exact Hkd | exact He2
          | intros av0 Hav0; exact (proj2 (Hws_a k g2 L2 av0 Htc Hsc_a Htop' Hav0))
          | rewrite <- c_nat_value_erase; exact Hav
          | intros bv0 Hbv0; exact (proj2 (Hws_b k g2 L2 bv0 Htc Hsc_b Htop' Hbv0))
          | rewrite <- c_nat_value_erase; exact Hbv | reflexivity ]. }
      destruct (c_is_closed_no_fvar a && negb (c_is_non_let_local g b));
        [| eapply Hadd_fb; [apply amap_extends_refl | apply cmap_extends_refl | exact Hst2 | exact Hwr]].
      destruct (cm_whnf rec g b st2) as [[bv| |] st_b] eqn:Hwb; try discriminate.
      destruct (cms_whnf Hrec Hst2 Hcg2 Hwa_b Hwb) as [ab [cb [Hab [Hcb [Hstb [_ Hws_b]]]]]].
      destruct (c_nat_value bv) as [nb|] eqn:Hnb;
        [| eapply Hadd_fb; [exact Hab | exact Hcb | exact Hstb | exact Hwr]].
      destruct (c_nat_add_outer lookup env true str_r c_nat_add_outer_limit rec fuel ps g a nb st_b)
        as [[oopt| |] st_o] eqn:Ho; try discriminate.
      destruct (c_nat_add_outer_sound Hrec eq_refl Hstb (c_ctx_wf_mono Hab Hcb Hcg2) (c_wf_mono Hab Hwa_a) Ho)
        as [ao [co [Hao [Hco [Hsto Hopt_o]]]]].
      destruct oopt as [v|];
        [| eapply Hadd_fb;
           [eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption | exact Hsto | exact Hwr]].
      destruct Hopt_o as [Hwv [total [Hv_eq Htot]]].
      eapply Hfast with (fopt := Some v);
        [eapply amap_extends_trans; eassumption | eapply cmap_extends_trans; eassumption | exact Hsto | | exact Hwr].
      split; [exact Hwv |].
      intros k g2 L2 e2' Htc Hsc Htop He2.
      rewrite Hv_eq; split; [split; [simpl; lia | reflexivity] |].
      rewrite <- Her in Hsc, He2; simpl in Hsc, He2.
      destruct (expr_scoped_app_inv Hsc) as [Hsc1 Hsc_b]; destruct (expr_scoped_app_inv Hsc1) as [_ Hsc_a].
      destruct Htop as [Hfg' [Hkle' [Hfg2' [Hbase' Hctx2]]]].
      assert (Htop' : VTrTopCtx env venv ps k (c_ctx_erase g) g2 L2) by (unfold VTrTopCtx; split_conj; assumption).
      destruct (VTrExpr_inv_app He2) as [fa' [b_v [Ab [Bb [Hfa_ty [Hb_ty [Hfa_tr [Hb_tr Heq_e]]]]]]]].
      destruct (VTrExpr_inv_app Hfa_tr) as [f' [a_v [Aa [Ba [Hf_ty [Ha_ty [Hf_tr [Ha_tr Heq_fa]]]]]]]].
      destruct (VTrExpr_inv_const Hf_tr) as [ci [us' [_ [Hus' [_ [_ Heq_f]]]]]].
      inversion Hus'; subst us'.
      destruct (Htot k g2 L2 a_v Htc Hsc_a Htop' Ha_tr) as [na [Htot_eq Hna_eq]].
      pose proof (css_env_sound Hst) as Hves.
      pose proof (ves_wf Hves) as Hwf.
      pose proof (ves_inj Hves) as Hinj.
      pose proof (VTrCtx_to_VLCtxWF Hctx2) as HwfL2.
      pose proof (VLCtxWF_to_VCtxWF HwfL2) as HG2.
      assert (Hnr_env : Checker.core_nat_ready env = true) by (symmetry; exact (css_nat_r Hst)).
      pose proof (core_nat_value_sound Hves HwfL2 Hnr_env
                    (proj2 (Hws_b k g2 L2 b_v Htc Hsc_b Htop' Hb_tr))
                    ltac:(rewrite <- c_nat_value_erase; exact Hnb)) as Hnb_eq.
      assert (Hbin : Checker.core_binary_nat 0 env PNatAdd na nb = Accept (Some (ELit (LitNat (N.add na nb)))))
        by reflexivity.
      destruct (core_binary_nat_sound Hves HwfL2 Hnr_env Hfd Hkd Hbin) as [res_v [rty [Hres_tr Hres_eq]]].
      assert (Hfa_eq : VIsDefEqU venv (List.length ps) (vl_ctx L2) (VApp (VConst n []) (natLit na)) fa').
      { destruct Heq_f as [Tf Hdf]. destruct Hna_eq as [Ta Hda].
        destruct (VIsDefEq_uniq_same Hwf Hinj HG2 Hf_ty (VIsDefEq_refl_r Hdf)) as [u1 Hc1'].
        destruct (VIsDefEq_uniq_same Hwf Hinj HG2 Ha_ty (VIsDefEq_refl_r Hda)) as [u2 Hc2'].
        eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 | | exact Heq_fa].
        exists (vinst0 Ba (natLit na)).
        eapply VDF_appDF; [eapply VDF_defeqDF; [exact (VDF_symm Hc1') | exact Hdf]
                          | eapply VDF_defeqDF; [exact (VDF_symm Hc2') | exact Hda]]. }
      assert (Hfab_eq : VIsDefEqU venv (List.length ps) (vl_ctx L2)
                (VApp (VApp (VConst n []) (natLit na)) (natLit nb)) e2').
      { destruct Hfa_eq as [Tfa Hdfa]. destruct Hnb_eq as [Tb Hdb].
        destruct (VIsDefEq_uniq_same Hwf Hinj HG2 Hfa_ty (VIsDefEq_refl_r Hdfa)) as [u1 Hc1'].
        destruct (VIsDefEq_uniq_same Hwf Hinj HG2 Hb_ty (VIsDefEq_refl_r Hdb)) as [u2 Hc2'].
        eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 | | exact Heq_e].
        exists (vinst0 Bb (natLit nb)).
        eapply VDF_appDF; [eapply VDF_defeqDF; [exact (VDF_symm Hc1') | exact Hdfa]
                          | eapply VDF_defeqDF; [exact (VDF_symm Hc2') | exact Hdb]]. }
      rewrite Htot_eq. eapply VTrExpr_defeq_r; [exact Hves | exact HwfL2 | exact Hres_tr |].
      eapply VIsDefEqU_trans; [exact Hwf | exact Hinj | exact HG2 | exists rty; exact (VDF_symm Hres_eq) | exact Hfab_eq].
    (* PNatPred *)
    + destruct args as [|a [|b [|? ?]]];
        try (exact (Hbin_other Hwr));
        try (eapply Hfast with (fopt := None); [apply amap_extends_refl | apply cmap_extends_refl | exact Hst2 | exact I | exact Hwr]).
      destruct (nat_r && negb (c_is_non_let_local g a)) eqn:Ep;
        [| eapply Hfast with (fopt := None); [apply amap_extends_refl | apply cmap_extends_refl | exact Hst2 | exact I | exact Hwr]].
      apply andb_true_iff in Ep as [Hnr _].
      inversion Hwa2 as [|? ? Hwa_a _]; subst.
      destruct (cm_whnf rec g a st2) as [[a'| |] st3] eqn:Hwa_r; try discriminate.
      destruct (cms_whnf Hrec Hst2 Hcg2 Hwa_a Hwa_r) as [a3 [c3 [Ha3 [Hc3 [Hst3 [_ Hws_a]]]]]].
      destruct (c_nat_value a') as [av|] eqn:Hav;
        [| eapply Hfast with (fopt := None); [exact Ha3 | exact Hc3 | exact Hst3 | exact I | exact Hwr]].
      eapply Hfast with (fopt := Some (mk_cnat (N.pred av)));
        [exact Ha3 | exact Hc3 | exact Hst3 | | exact Hwr].
      split; [apply c_wf_mk_cnat |].
      intros k g2 L2 e2' Htc Hsc Htop He2.
      split; [split; [simpl; lia | reflexivity] |].
      rewrite <- Her in Hsc, He2; simpl in Hsc, He2.
      pose proof (proj2 (expr_scoped_app_inv Hsc)) as Hsc_a.
      destruct Htop as [Hfg' [Hkle' [Hfg2' [Hbase' Hctx2]]]].
      assert (Htop' : VTrTopCtx env venv ps k (c_ctx_erase g) g2 L2) by (unfold VTrTopCtx; split_conj; assumption).
      assert (Hnot_succ : name_eqb n core_succ_name = false).
      { destruct (name_eqb n core_succ_name) eqn:Es; [|reflexivity].
        apply name_eqb_eq in Es; subst n.
        assert (Hnr_env : Checker.core_nat_ready env = true) by (symmetry; exact (css_nat_r Hst)).
        unfold Checker.core_nat_ready, Checker.core_ctor_shape in Hnr_env.
        destruct (find_decl core_nat_name env) as [dn|]; [|discriminate].
        destruct (decl_kind_of dn); try discriminate.
        rewrite Hfd, Hkd in Hnr_env; rewrite !andb_false_r in Hnr_env; discriminate. }
      eapply VTrExpr_unary_nat_step with (is_succ := false);
        [ exact (css_env_sound Hst) | exact (VTrCtx_to_VLCtxWF Hctx2)
        | symmetry; exact (css_nat_r Hst)
        | rewrite Hnot_succ, Hfd, Hkd; reflexivity
        | exact He2
        | intros av0 Hav0; exact (proj2 (Hws_a k g2 L2 av0 Htc Hsc_a Htop' Hav0))
        | rewrite <- c_nat_value_erase; exact Hav ].
Qed.

Lemma c_whnf_loop_aux_sound rounds env venv ps lookup nat_r str_r bool_r rec fuel g :
  CMethodsSound env venv ps lookup nat_r str_r bool_r true rec ->
  forall amap cmap st e r st',
    CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
    c_ctx_wf env venv ps amap cmap g ->
    c_wf amap e ->
    c_whnf_loop_aux lookup env nat_r str_r bool_r rounds rec fuel ps g e st = (Accept r, st') ->
    exists amap' cmap',
      amap_extends amap amap' /\
      cmap_extends cmap cmap' /\
      CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
      c_wf amap' r /\
      WhnfSound env venv ps (c_ctx_erase g) (c_erase e) (c_erase r).
Proof.
  intro Hrec.
  induction rounds as [|rounds IH]; intros amap cmap st e r st' Hst Hcg Hwe Hwl; simpl in Hwl;
    [discriminate |].
  unfold c_bind, c_ret in Hwl.
  destruct (c_whnf_round_step lookup env nat_r str_r bool_r rec fuel ps g e st) as [[rnd| |] st1] eqn:Hrnd;
    try discriminate.
  destruct (c_whnf_round_step_sound Hrec Hst Hcg Hwe Hrnd) as [a1 [c1 [Ha1 [Hc1 [Hst1 [Hwr1 Hws1]]]]]].
  destruct rnd as [v|nxt].
  - inversion Hwl; subst r st1.
    exists a1, c1; split_conj; assumption.
  - destruct (IH a1 c1 st1 nxt r st' Hst1 (c_ctx_wf_mono Ha1 Hc1 Hcg) Hwr1 Hwl)
      as [a2 [c2 [Ha2 [Hc2 [Hst2 [Hwr2 Hws2]]]]]].
    exists a2, c2; split_conj;
      [ eapply amap_extends_trans; eassumption
      | eapply cmap_extends_trans; eassumption
      | exact Hst2 | exact Hwr2 | eapply WhnfSound_trans; [exact Hws1 | exact Hws2] ].
Qed.

Lemma c_whnf_loop_sound rounds env venv ps lookup nat_r str_r bool_r rec
    amap cmap st fuel g e r st' :
  CMethodsSound env venv ps lookup nat_r str_r bool_r true rec ->
  CStateSound env venv ps lookup nat_r str_r bool_r amap cmap st ->
  c_ctx_wf env venv ps amap cmap g ->
  c_wf amap e ->
  c_whnf_loop lookup env nat_r str_r bool_r rounds rec fuel ps g e st = (Accept r, st') ->
  exists amap' cmap',
    amap_extends amap amap' /\
    cmap_extends cmap cmap' /\
    CStateSound env venv ps lookup nat_r str_r bool_r amap' cmap' st' /\
    c_wf amap' r /\
    WhnfSound env venv ps (c_ctx_erase g) (c_erase e) (c_erase r).
Proof.
  intros Hrec Hst Hcg Hwe Hwl.
  unfold c_whnf_loop in Hwl.
  destruct (negb (c_should_cache_whnf lookup g e)).
  - exact (c_whnf_loop_aux_sound Hrec Hst Hcg Hwe Hwl).
  - pose proof (hc_intern_sound (css_hc Hst) Hwe) as Hi.
    destruct (hc_intern e (cs_hc st)) as [[e' eid] hc1].
    cbv zeta in Hwl.
    destruct Hi as [a1 [e0 [Ha1 [Hhc1 [Hae0 [_ [He_eq [He_e0 _]]]]]]]].
    pose proof (CStateSound_set_hc Hst Ha1 Hhc1) as Hst1.
    set (st1 := st_set_hc hc1 st) in *.
    assert (He_to_e0 : expr_eqb (c_erase e) e0 = true)
      by (eapply expr_eqb_trans; [apply expr_eqb_sym; exact He_eq | exact He_e0]).
    assert (Hfg : free_context (c_ctx_erase g) = [])
      by (unfold c_ctx_erase; simpl; rewrite (proj1 Hcg); reflexivity).
    set (cid := if c_is_closed_no_fvar e then 1%positive else cc_id g) in *.
    destruct (c_whnf_find cid eid st1) as [cached|] eqn:Hhit.
    + inversion Hwl; subst r st'; clear Hwl.
      destruct (css_whnf Hst1 Hhit) as [g0 [e1 [Hcm0 [Hae1 [Hwc Hws0]]]]].
      rewrite Hae0 in Hae1; inversion Hae1; subst e1.
      exists a1, cmap; split_conj; [exact Ha1 | apply cmap_extends_refl | exact Hst1 | exact Hwc |].
      unfold cid in Hcm0. destruct (c_is_closed_no_fvar e) eqn:Hcl.
      * rewrite (css_cmap_empty Hst1) in Hcm0; inversion Hcm0; subst g0.
        pose proof (expr_scoped_of_c_is_closed_no_fvar Hwe Hcl) as Hsc0.
        pose proof (WhnfSound_alpha (ctx_alpha_eq_refl (g := empty_context) eq_refl) (expr_eqb_sym He_to_e0) (expr_eqb_refl _) Hws0) as Hws1.
        exact (WhnfSound_from_closed Hsc0 Hws1).
      * destruct Hcg as [_ [_ [[g1 [Hcm1 Haeq1]] _]]].
        rewrite Hcm0 in Hcm1; inversion Hcm1; subst g1.
        exact (WhnfSound_alpha (ctx_alpha_eq_sym Haeq1) (expr_eqb_sym He_to_e0) (expr_eqb_refl _) Hws0).
    + destruct (c_whnf_loop_aux lookup env nat_r str_r bool_r rounds rec fuel ps g e st1)
        as [[r1| |] st2] eqn:Haux; try discriminate.
      inversion Hwl; subst r1 st'; clear Hwl.
      destruct (c_whnf_loop_aux_sound Hrec Hst1 (c_ctx_wf_mono Ha1 (@cmap_extends_refl _) Hcg) (c_wf_mono Ha1 Hwe) Haux)
        as [a2 [c2 [Ha2 [Hc2 [Hst2 [Hwr Hws2]]]]]].
      exists a2, c2; split_conj; [eapply amap_extends_trans; eassumption | exact Hc2 | | exact Hwr | exact Hws2].
      unfold cid. destruct (c_is_closed_no_fvar e) eqn:Hcl.
      * eapply c_whnf_put_sound; [exact Hst2 | exact (css_cmap_empty Hst2) | apply Ha2; exact Hae0 | exact Hwr |].
        pose proof (expr_scoped_of_c_is_closed_no_fvar Hwe Hcl) as Hsc0.
        apply WhnfSound_to_closed with (g := c_ctx_erase g);
          [exact Hfg | eapply expr_scoped_expr_eqb; [exact He_to_e0 | exact Hsc0] |].
        exact (WhnfSound_alpha (ctx_alpha_eq_refl Hfg) He_to_e0 (expr_eqb_refl _) Hws2).
      * destruct Hcg as [_ [_ [[g1 [Hcm1 Haeq1]] _]]].
        eapply c_whnf_put_sound; [exact Hst2 | apply Hc2; exact Hcm1 | apply Ha2; exact Hae0 | exact Hwr |].
        exact (WhnfSound_alpha Haeq1 He_to_e0 (expr_eqb_refl _) Hws2).
Qed.


