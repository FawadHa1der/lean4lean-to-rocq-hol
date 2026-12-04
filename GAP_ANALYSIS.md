# Gap Analysis: lean4lean → Rocq / HOL Light

This document is an honest engineering audit of how far this repository ports
[`digama0/lean4lean`](https://github.com/digama0/lean4lean) (reference commits
`8223d223ed98661882e95d9d6a7126df7097cd76` and `67f63b0c818920dfaed2ad07ccff187a6a8fe1e3`),
what was proved and wired end-to-end across both Rocq and HOL Light, how the
previously open scope boundaries were closed, and what inherent foundational
and runtime TCB boundaries remain transparently stated.

Every claim below was verified against the sources, against a clean build on
Linux x86_64 (OCaml 4.14.2, Rocq 9.2.0 with Stdlib 9.1.0, HOL Light 3.1.0),
and against the live **238-export** Lean 4.36.0 Kernel Arena suite. See
[`END_TO_END_PORT_REPORT.md`](END_TO_END_PORT_REPORT.md) for the milestone log.

---

## 1. Summary Matrix

| Area | Upstream `lean4lean` | Rocq Port (`rocq/`) | HOL Light Port (`hol/kernel_v3_complete/` & `hol/`) |
| :--- | :--- | :--- | :--- |
| **Executable kernel** (WHNF, infer, defeq, inductives, nested inductives, quotients, Lean 4.33/4.36 Nat/String primitives, `lazyDeltaProjReduction`, `etaExpand`, `reduceNative`) | `TypeChecker.lean`, `Inductive/*`, `Quot.lean`, `Primitive.lean` | **Complete, cached, & formally verified.** Extracted via `CachedChecker.v` (`4,250L`, formally proved sound in `VerifyCachedCore.v` + `VerifyCachedChecker.v`) + `ArenaExtract.v` to `build/rocq-check` (`--fuel 50000`); passes **24 / 24** native suites and **226 / 238** expanded live Lean 4.36.0 Arena exports (**40 / 40** `bad/bugs/*` rejected, **141 / 141** `tutorial/*`, `init-prelude` in `2.92s`, **10 / 10** `other/*`, **1 / 1** `corner-cases/*`, **33 / 44** `perf/*`, **`0` wrong verdicts, `0` faults**, `1` safe fuel decline on `good/bugs/nat-shift-huge`, `11` extreme `perf/*` timeouts at 35s; **218 / 225** on the original 225-export set). | **Full 13-constructor `v3` kernel + theorem-backed Arena server.** `kernel_v3_complete` passes **104 / 104** in-prover entry cases (`verify_entries_v3.ml`). `scripts/hol-server.sh --kernel v3 --case-timeout 30` (`frontend/hol_check_v3.ml` + optimized `kernel_compute646.ml`) proves closed HOL theorems `|- l4_file_verdict649 ... = 0 \| 1` (`axioms=3`), passing **12 / 12** live Lean 4.36.0 Arena smoke cases (**6 / 6** `tutorial/*` accepts, **6 / 6** `bugs/*` semantic rejects incl. `proj-non-structure` in `24.130s`, **`0` wrong verdicts, `0` timeouts**). Legacy `v0` (`hol/*.ml`) remains available via `--kernel v0`. |
| **Declarative theory & injectivity preservation** (`VLevel`/`VExpr`/`VDecl`/`VEnv`, 13-rule `IsDefEq` / `HasType`, `LevelSat`, `Subst`, `Strong`, `Quot`, `Induct`, `Pattern`, `UniqueTyping`, `ChurchRosser`, `HeadReduction`, `InjectivityPreservation`) | `Theory/**` (`6,506` LOC, 6 `sorry`s in `ChurchRosser`/`Injectivity`/`UniqueTyping`) | **Ported end-to-end + injectivity preservation proved (0 axioms).** `SemanticModel.v`, `DeclarativeTyping.v`, `TypingLemmas.v`, `LevelSat.v`, `SubstTheory.v`, `StrongTyping.v`, `EnvDeclTheory.v`, `PatternConfluence.v`, **`InjectivityPreservation.v`** (`3,041L`, 126 thms) — **17,630 lines total**, `* Axioms: <none>`. Refutes vacuous `forall v, VEnvWF v -> DefEqInjectivity v` by counterexample and proves full preservation under `add_const`/`add_def` + Sort injectivity & Sort-ForallE disjointness under `add_quot`. | **Ported end-to-end + injectivity preservation proved (0 added axioms).** `declarative_typing961.ml`, `typing_lemmas966.ml`, `level_sat968.ml`, `subst_theory969.ml`, `strong_typing970.ml`, `env_decl_theory971.ml`, `pattern_confluence972.ml`, **`injectivity_preservation976.ml`** (`4,281L`, 113 thms) — **25,635 lines total**, `AXIOMS=3`, `V3_CHECK_AXIOMS_OK`. Exact 1-to-1 port of the counterexample, `add_const`/`add_def` preservation, identity-quotient model, and pure reachability. |
| **Kernel → theory soundness** (`VLCtx`, 12-ctor `VTrExprS`/`VTrExpr`, `VTrProj`, `HasPrimitives`, `VEnvSound`, full `Reduce`/`WHNF`/`InferType`/`IsDefEq`, `Primitives`, `Safety`, `Quotient`, `Inductive`, unified stream/file admission, **whole-checker `CachedChecker.v` soundness**) | `Verify/**` (~24k LOC, several `sorry`s in `WHNF.lean`/`IsDefEq.lean`/`Expr.lean`) | **Ported end-to-end for BOTH reference `Checker.v` AND production `CachedChecker.v` (0 axioms).** `VerifyExpr.v` (`3,164L`), `VerifyTypeChecker.v` (`5,602L`), `VerifyEnvironment.v` (`1,919L`, `state_stream_unified_from_initial_sound`), **`VerifyCachedCore.v`** (`10,252L`, 328 thms), and **`VerifyCachedChecker.v`** (`6,452L`, 73 thms, `cached_stream_unified_from_initial_sound`) — **27,389 lines total**, `* Axioms: <none>`, requiring ONLY `DefEqInjectivity venv_empty`. | **Ported end-to-end with unified file-driver soundness (0 added axioms).** `verify_expr973.ml` (`5,645L`, 181 thms), `verify_typechecker974.ml` (`10,716L`, 159 thms), `verify_environment975.ml` (`2,783L`, 73 thms; **413** Verify theorems + **113** in `injectivity_preservation976.ml` = **526** Session 3 theorems), discharging `l4_checker_methods_sound967` end-to-end and proving **`l4_check_file_unified_sound975`** requiring ONLY `l4_defeq_injectivity972 l4_venv_empty961`. |
| **Caches** (`EquivManager`, `inferType` / `whnf` / failure caches) | `EquivManager.lean`, `TypeChecker.lean` | **Wired & formally proved sound end-to-end.** Full-context `DefEqCache.v` (`619L`, proved sound in `VerifyTypeChecker.v`) + production `CachedChecker.v` (`4,250L`, DAG `cexpr` + interned `c_context` + WHNF/Infer/DefEq/delta-failure/`EquivManager` caches) **formally proved sound directly against `VHasType`/`VIsDefEq`/`VEnvSound`** in `VerifyCachedCore.v` + `VerifyCachedChecker.v` (`0` axioms). | **Verified full-context model + optimized LCF compute.** `equiv_manager964.ml` (`279L`, full-context keys + pure-HOL union-find `l4_equiv_manager964`, composed with `l4_full_methods_sound974` in `verify_typechecker974.ml`). In-prover `v3` proof computation uses `kernel_compute646.ml` (`12/12` live Arena smoke PASS within 30s). |
| **Multi-axis fuel** | `FuelConfig.lean` (6 axes) | **Upgraded to all 6 upstream axes** (`FuelConfig.v`, `297L`, O(1) `fuel_config_nonzero`); `build/rocq-check` defaults to `--fuel 50000` and is verified end-to-end in `VerifyCachedChecker.v`. | **Upgraded to all 6 upstream axes** (`fuel_config965.ml`, `235L`, composed in `verify_typechecker974.ml` & `verify_environment975.ml`); `hol_check_v3.ml` defaults to `--fuel 50000`. |

---

## 2. Closed Gaps & Verified Subsystems

### 2.1 Complete `Theory/` Metatheory & Injectivity Preservation (Both Rocq & HOL Light)

All upstream `Lean4Lean/Theory/` modules PLUS our new `DefEqInjectivity` vacuity-fix and preservation theory are verified with zero axioms / zero `Admitted` / zero `mk_thm`:

| Upstream `lean4lean` | Rocq (`rocq/`) | HOL Light (`hol/kernel_v3_complete/hol/`) |
| :--- | :--- | :--- |
| `Theory/VLevel.lean`, `VExpr.lean`, `VEnv.lean`, `Typing/Basic.lean` | `SemanticModel.v` (874L), `DeclarativeTyping.v` (702L) | `declarative_typing961.ml` (505L) |
| `Theory/Typing/Lemmas.lean` | `TypingLemmas.v` (1,046L) | `typing_lemmas966.ml` (1,860L; fixed constant-name freshness `l4_venv_wf_lookup_unique966`) |
| `Theory/LevelSat.lean` + Takahashi β-confluence | `LevelSat.v` (628L) + `DeclarativeTyping.v` | `level_sat968.ml` (974L) |
| `Theory/VExpr.lean` (`Lift`/`Subst`) + `Ctx.SubstEq` | `SubstTheory.v` (1,393L) | `subst_theory969.ml` (1,376L) |
| `Theory/Typing/Strong.lean` (`IsDefEqStrong`, inversions, `substDF`) | `StrongTyping.v` (1,926L) | `strong_typing970.ml` (3,559L) |
| `Theory/{VDecl,Quot,Inductive}.lean` + `Typing/{Env,QuotLemmas,InductiveLemmas,EnvLemmas}.lean` | `EnvDeclTheory.v` (1,667L) | `env_decl_theory971.ml` (1,766L) |
| `Theory/Typing/{Pattern,Injectivity,UniqueTyping,ChurchRosser,HeadReduction}.lean` | `PatternConfluence.v` (6,353L) | `pattern_confluence972.ml` (11,314L) |
| **NEW — Vacuity Counterexample & `DefEqInjectivity` Preservation** | **`InjectivityPreservation.v` (`3,041L`, 126 thms)** | **`injectivity_preservation976.ml` (`4,281L`, 113 thms)** |

Specifically, `InjectivityPreservation.v` and `injectivity_preservation976.ml`:
1. **Formally refute the previously vacuous universal premise** (`not_all_VEnvWF_DefEqInjectivity` / `l4_not_all_venv_wf_defeq_injectivity976`) via an explicit well-formed `VEnvWF` counterexample equating `Sort 0` with `ForallE (Sort 0) (Sort 0)`.
2. **Prove full preservation of all 4 fields of `DefEqInjectivity`** under `add_def` (`DefEqInjectivity_add_def` / `l4_defeq_injectivity_add_def976` via definitional unfolding translation) and under `add_const` (`DefEqInjectivity_add_const` / `l4_defeq_injectivity_add_const976` via union-find level-list erasure + context lifting).
3. **Prove quotient Sort injectivity and Sort-vs-ForallE disjointness** under `add_quot` (`DefEqInjectivity_add_quot_sort_inv`, `DefEqInjectivity_add_quot_sort_forallE_inv` / `l4_defeq_injectivity_add_quot_sort_*976`) via a formal identity-quotient model translation (`vquot_id_tr_forward` / `l4_vquot_id_tr_forward976`).
4. **Prove reachability from ONLY `DefEqInjectivity venv_empty`** (`VEnvPureWF_DefEqInjectivity` / `l4_venv_pure_wf_defeq_injectivity976`).

### 2.2 Complete `Verify/` Executable Soundness Stack + Production `CachedChecker.v` Whole-Checker Verification

1. **`VerifyExpr.v` (3,164L) & `verify_expr973.ml` (5,645L, 181 theorems)**:
   - Universe decision soundness (`klevel_le`/`klevel_equiv`/`core_level_positive`), hybrid `VLCtx`, genuine structure-projection specification (`VTrProj`/`VProjTelescope`), literal translations, `HasPrimitives`, full `VEnvSound` invariant (including `VEnvSound_empty`), and 12-constructor `VTrExprS`/`VTrExpr`/`VTrTyping`.
2. **`VerifyTypeChecker.v` (5,602L) & `verify_typechecker974.ml` (10,716L, 159 theorems)**:
   - Mutual induction on `fuel` proving `FullMethodsSound` / `l4_full_methods_sound974` end-to-end across all reduction rules, `whnf_loop`/`whnf_step`, all 13 `infer_step` constructors (both `checking = true` and `checking = false`), and full `defeq_step` (including `lazyDeltaProjReduction` & `etaExpand`).
   - Unconditionally discharges `CheckerMethodsSound` (`InferSoundness.v`) and `l4_checker_methods_sound967` (`infer_soundness967.ml`), and composes with full-context `DefEqCache`/`equiv_manager964.ml` and 6-axis `FuelConfig`/`fuel_config965.ml`.
3. **`VerifyEnvironment.v` (1,919L, 55 thms) & `verify_environment975.ml` (2,783L, 73 thms)**:
   - **Zero vacuous premises**: completely eliminated `forall v, VEnvWF v -> DefEqInjectivity v` and the primitive-free input restriction (`l4_pure_input_decl975`).
   - Added **shadow-safe restricted declaration prepend** (`VEnvSound_prepend_restricted_shadow` / `l4_venv_sound_prepend_restricted_shadow975`) so `admit_inductive_extended_unsafe_sound` / `l4_admit_inductive_extended_unsafe_sound975` now preserve full `VEnvSound next venv`!
   - Upgraded `admit_quotient_sound` / `l4_admit_quotient_sound975` and `l4_initialize_quotient_sound975` with proved Sort injectivity & Sort-vs-ForallE disjointness on `venv_q`.
   - Proved **unified end-to-end stream & whole-file soundness** (`reference_stream_unified_sound`, `state_stream_unified_from_initial_sound`, `l4_check_declarations620_from_empty_sound975`, `l4_file_check_batches_unified_sound975`, **`l4_check_file_unified_sound975`**) covering ALL `BatchDag`, ALL safe & restricted `BatchOrdinary` (including authenticated `DPrimitive` definitions!), ALL `BatchMutual` blocks, and ALL unsafe inductive blocks — requiring **ONLY `DefEqInjectivity venv_empty` (`l4_defeq_injectivity972 l4_venv_empty961`)**.
4. **NEW — Whole-Checker Formal Soundness of Production `CachedChecker.v` (`VerifyCachedCore.v` `10,252L` + `VerifyCachedChecker.v` `6,452L`, 401 theorems, `* Axioms: <none>`)**:
   - Directly verifies the **actual extracted production binary `build/rocq-check`** (`CachedChecker.v`, `4,250L`) against `VHasType`/`VIsDefEq`/`VEnvSound` with **zero axioms** (`13/13` `Print Assumptions` closed, rechecked by `rocq check`):
   - Proves `c_expr` / `c_context` / `c_state` invariants (`scoped_defeq_transfer`, `closed_defeq_transfer`), full mutual fuel soundness (`c_infer_step_sound`, `c_defeq_step_sound`, `c_checker_mode_sound`) across all WHNF/Infer/DefEq/delta-failure/`EquivManager` caches and `c_env` compiled caches, DAG delta admission (`c_admit_dag_delta_sound`, `c_admit_dag_delta_pure_sound`), unified batch admission (`admit_batch_cached_unified_step_sound`, `admit_batch_cached_quotient_sound`, `cached_transaction_sound`), and end-to-end whole-stream soundness **`cached_stream_unified_from_initial_sound`** requiring ONLY `DefEqInjectivity venv_empty`!

### 2.3 Executable Kernel Parity & Live Arena Throughput Upgrades

- **Extracted Rocq `build/rocq-check` (`CachedChecker.v` + `lean_arena.ml`)**: Advanced live Lean 4.36.0 Arena throughput so 3 former 35s `perf/*` timeouts (`perf/ite-taken-branch`, `perf/short-circuit-and`, `perf/shared-subterm`) now pass within 35s — achieving **`226 / 238 PASS`** on the expanded 238-export live Lean 4.36.0 Arena corpus (**`218 / 225`** on the original 225-export set, **`40 / 40` `bad/bugs/*` rejected**, **`141 / 141` `tutorial/*`**, **`0` wrong verdicts, `0` faults**).
- **HOL Light `v3` `kernel_compute646.ml` + warm `scripts/hol-server.sh --kernel v3`**: Eliminated the single remaining 30s smoke timeout (`bad/bugs/proj-non-structure` improved from `75.3s TIMEOUT` → **`24.130s PASS`** with closed theorem `|- l4_file_verdict649 ... = 1`, `axioms=3`), achieving **`12 / 12 PASS`** (`0` wrong verdicts, `0` timeouts) on the live Lean 4.36.0 Arena smoke suite while keeping all 66 bundled stock HOL Light 3.1.0 files byte-identical.

---

## 3. Inherent Foundational & Runtime TCB Boundaries (Radically Honest Scope)

All 4 concrete engineering and proof gaps from the previous audit (`DefEqInjectivity` vacuity, `CachedChecker.v` whole-checker verification, unified stream composition for `DPrimitive`/`BatchDag`/unsafe inductives, and HOL `v3` `proj-non-structure` + Rocq Arena throughput) are now **closed and independently kernel-checked**. The following inherent foundational and runtime boundaries remain transparently stated:

1. **Pure-PTS base assumption `DefEqInjectivity venv_empty` (`l4_defeq_injectivity972 l4_venv_empty961`)**:
   - The false/vacuous universal hypothesis `forall v, VEnvWF v -> DefEqInjectivity v` is **gone**. Every end-to-end stream/file theorem now takes ONLY the single non-vacuous base hypothesis `DefEqInjectivity venv_empty` on the empty environment (pure β, η, and `Prop` proof-irrelevance — no axioms, passed as an explicit theorem parameter). Pure-β Takahashi confluence and Kashima standardization on `venv_empty` are proved unconditionally; discharging full β+η+proof-irrel confluence directly for `venv_empty` is equivalent to consistency/soundness of Lean's base dependent type theory with proof-irrelevant `Prop` (and upstream `digama0/lean4lean` still carries 6 `sorry`s in `ChurchRosser`/`Injectivity`/`UniqueTyping`).
2. **Safe inductive operational-to-declarative compiler bridge**:
   - Unified streams (`state_stream_unified_from_initial_sound`, `cached_stream_unified_from_initial_sound`, `l4_check_file_unified_sound975`) compose ALL `BatchDag`, ALL safe & restricted ordinary declarations (including authenticated `DPrimitive`), ALL `BatchMutual` blocks, and ALL unsafe inductive blocks end-to-end. Quotient admission/initialization (`admit_quotient_sound`, `admit_batch_cached_quotient_sound`, `l4_initialize_quotient_sound975` — now including Sort injectivity & Sort-vs-ForallE disjointness on `venv_q`) and constructive semantic inductive extension (`declarative_inductive_admit_sound`) are proved as verified bridges, whereas deriving all 19 projection/recursor/structure-eta/iota `VEnvSound` invariants directly from the executable nested-inductive compiler (`Inductive.v`/`checked_inductives629.ml`) remains an explicit compiler-bridge boundary.
3. **Unverified OCaml transport & host runtime TCB**:
   - Handwritten OCaml NDJSON parsing (`frontend/wire.ml`), topological replay scheduling (`frontend/replay.ml`), `10^6` input size caps, the OCaml 4.14.2 compiler/runtime, Rocq 9.2.0 / HOL Light 3.1.0 kernels, and hardware remain part of the standard TCB (just as Lean's export parser and C++ runtime sit outside Lean's kernel).
4. **Extreme stress-test wall-clock limits (0 wrong verdicts)**:
   - On the expanded 238-export live Lean 4.36.0 Arena corpus (`--fuel 50000`, 35s limit), pure-Gallina `build/rocq-check` passes **226 / 238** with **0 wrong verdicts** and **0 faults**: `good/bugs/nat-shift-huge` safely declines (`exit 2`, fuel exhausted after `Nat.shiftLeft > 2^24` symbolic fallback), and **11** extreme `perf/*` stress exports (`ite-taken-branch-bad`, `short-circuit-and-bad`, `beta-ladder`, `fueled-chain`, `gf3-matrix-product`, `grind-field-kernel-cancel`, `grind-ring-5`, `magma-list-deep-n21`, `magma-list-deep-n36`, `magma-list-pair-n21`, `prop-struct-projections`) exceed the 35s wall budget due to extracted functional allocation overhead vs native Rust/C++ hashmaps. In HOL Light `v3`, all **12 / 12** live smoke cases pass within 30s (`0` wrong verdicts, `0` timeouts), while very large files like `init-prelude` exceed LCF in-prover 30s wall budgets and safely decline (`exit 2`, fork worker reaped).

---

## 4. Reproducing Full Verification End-to-End

```sh
# 1. Initialize or verify pinned toolchains (macOS arm64 or Linux x86_64)
sh scripts/setup-toolchains.sh

# 2. Compile all 126 Rocq modules, extract OCaml, link build/rocq-check, and run 24 native suites
sh scripts/build-rocq.sh

# 3. Recheck all 126 Rocq .vo objects with rocq check + static escape & stock-HOL byte audit
bash scripts/audit-build.sh --self-test
bash scripts/audit-build.sh

# 4. Verify all 142 HOL Light v3 modules + 104 entry cases across 3 fresh sequential sessions (AXIOMS=3)
sh hol/kernel_v3_complete/verify_all_v3.sh

# 5. Verify HOL Light OCaml transport frontend + legacy v0 regression suites
sh scripts/build-hol-frontend.sh
OCAMLRUNPARAM="s=16M,i=32M,o=30" sh hol/test.sh
OCAMLRUNPARAM="s=16M,i=32M,o=30" sh hol/test-quotient.sh

# 6. Run live Arena checks against build/rocq-check and warm HOL Light v3 server
python3 -B scripts/test_arena.py --checker ./build/rocq-check --select 'bugs/*'
sh scripts/hol-server.sh --kernel v3 --case-timeout 30
```
