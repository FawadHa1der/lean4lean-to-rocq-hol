# Lean4Lean in Rocq and HOL Light

> **Live Interactive Proof Atlas**: **[https://lean4lean-rocq-hol.pages.dev](https://lean4lean-rocq-hol.pages.dev)** — Explore the [Big Picture](https://lean4lean-rocq-hol.pages.dev/#overview), [Goal-Directed Derivation Trees](https://lean4lean-rocq-hol.pages.dev/#trees), [Interactive Proof DAG](https://lean4lean-rocq-hol.pages.dev/#graph), [Source Catalog & 7,578 Indexed Symbols](https://lean4lean-rocq-hol.pages.dev/#catalog), and [Trust Audit & Live Arena Evidence](https://lean4lean-rocq-hol.pages.dev/#audit) with commit-pinned GitHub `#L...` links.

Independent, machine-verified end-to-end formalizations of the **Lean 4 kernel (`lean4lean`)** in **Rocq 9.2.0** (`Stdlib 9.1.0`) and **HOL Light 3.1.0**, spanning:
- **Executable 13-constructor Lean 4.33/4.36 kernels** (cached Rocq native binary `build/rocq-check` formally proved sound end-to-end in `VerifyCachedCore.v` + `VerifyCachedChecker.v`, and theorem-producing HOL Light `v3` fork-isolated server `scripts/hol-server.sh --kernel v3`),
- **Complete `Theory/` declarative metatheory + vacuity-free `DefEqInjectivity` preservation** (`VLevel`, `VExpr`, `VDecl`, `VEnv`, 13-rule `VIsDefEq`/`VHasType`, `LevelSat`, `SubstTheory`, `StrongTyping`, `EnvDeclTheory`, `PatternConfluence`, and `InjectivityPreservation` / `injectivity_preservation976` — constructively refuting vacuous `forall v, VEnvWF v -> DefEqInjectivity v` and proving preservation under `add_const`/`add_def`/`add_quot`),
- **Complete `Verify/` kernel-to-theory soundness** (`VerifyExpr`, `VerifyTypeChecker`, `VerifyEnvironment`, `VerifyCachedCore`, `VerifyCachedChecker` / `verify_expr973`, `verify_typechecker974`, `verify_environment975`), proving unified end-to-end stream & file soundness (`state_stream_unified_from_initial_sound`, `cached_stream_unified_from_initial_sound`, `l4_check_file_unified_sound975`) from ONLY `DefEqInjectivity venv_empty` with **zero axioms** (`* Axioms: <none>` in Rocq; `AXIOMS=3`, `check_axioms ()` OK in HOL Light),
- **Lean Kernel Arena** live validation harnesses (`226 / 238` expanded live Lean 4.36.0 Arena cases passing on `build/rocq-check` — `40 / 40` `bad/bugs/*` rejected, `0` wrong verdicts, `0` faults; `12 / 12` live Arena smoke cases passing within 30s with closed HOL `v3` theorems `|- l4_file_verdict649 ... = 0 | 1`, `0` timeouts), and
- **Source-Indexed Interactive Proof Atlas** deployed continuously to Cloudflare Pages at **[`lean4lean-rocq-hol.pages.dev`](https://lean4lean-rocq-hol.pages.dev)** (`7,578` theorems/lemmas/definitions across `126` Rocq + `142` HOL Light `v3` modules, verified in CI on every push and PR).

- **[Live Interactive Proof Atlas (`lean4lean-rocq-hol.pages.dev`)](https://lean4lean-rocq-hol.pages.dev)**: Visual 4-layer proof architecture, interactive dependency DAGs, collapsible derivation trees (plain English ↔ verbatim Rocq/HOL signatures), full symbol search, and live Arena breakdown.
- **[End-to-End Port Report (`END_TO_END_PORT_REPORT.md`)](END_TO_END_PORT_REPORT.md)**: Full 8-milestone implementation and verification tracker.
- **[Honest Gap Analysis (`GAP_ANALYSIS.md`)](GAP_ANALYSIS.md)**: Subsystem-by-subsystem engineering audit comparing both ports against upstream `digama0/lean4lean`, detailing all closed gaps and transparent foundational/runtime TCB boundaries.
- **[Final Verification Report (`FINAL_REPORT.md`)](FINAL_REPORT.md)**: Architecture matrix, theorem-by-theorem inventory, and measured verification metrics.
- **[HOL Light v3 Verification Status (`hol/kernel_v3_complete/VERIFICATION_STATUS.md`)](hol/kernel_v3_complete/VERIFICATION_STATUS.md)**: Three-session cold verification report for all 142 `hol/kernel_v3_complete/hol/*.ml` modules and 104 held entry cases.
- **[HOL Light Directory & Stage Guide (`hol/README.md`)](hol/README.md)**: Guide to the four HOL Light kernel layers (`hol/kernel_v3_complete/`, `hol/kernel_v2_full_file/`, `hol/kernel_v1_core_only/`, and baseline `hol/*.ml`).
- **[Toolchain Setup (`docs/TOOLCHAINS.md`)](docs/TOOLCHAINS.md)**: Pinned OCaml 4.14.2, Rocq 9.2.0, and HOL Light 3.1.0 setup on macOS arm64 and Linux x86_64.

---

## 1. Repository Overview & Directory Structure

| Path | Description |
| :--- | :--- |
| **[`rocq/`](rocq/)** | **Rocq 9.2.0 formalization (126 Vernacular `.v` modules, `70,950` LOC, `2,101` theorems/lemmas in [`rocq/_CoqProject`](rocq/_CoqProject))**. Contains the executable Lean 4.33/4.36 kernel (`Syntax.v`, `Universes.v`, `Checker.v`, `LookupCore.v`, `CachedChecker.v`, `Declarations.v`, `Inductive.v`, `InductiveUtils.v`, `InductiveSafety.v`, `NestedTransform.v`, `NestedAdmission.v`, `Quotient.v`, `Primitives.v`), runtime data structures (`EnvironmentIndex.v`, `DagAdmission.v`, `PersistentIndex.v`, `PersistentAdmission.v`, `QuotientTransaction.v`, `QuotientPersistentIndex.v`, `DefEqCache.v`, `FuelConfig.v`), complete `Theory/` metatheory + injectivity preservation (`SemanticModel.v`, `DeclarativeTyping.v`, `TypingLemmas.v`, `LevelSat.v`, `SubstTheory.v`, `StrongTyping.v`, `EnvDeclTheory.v`, `PatternConfluence.v`, `InjectivityPreservation.v`), complete `Verify/` soundness proofs for both reference `Checker.v` and production `CachedChecker.v` (`UniverseSoundness.v`, `SubstitutionProof.v`, `InferSoundness.v`, `CheckerSoundness.v`, `VerifyExpr.v`, `VerifyTypeChecker.v`, `VerifyEnvironment.v`, `VerifyCachedCore.v`, `VerifyCachedChecker.v`), and OCaml extraction (`Extract.v`, `ArenaExtract.v`). |
| **[`hol/`](hol/)** | **HOL Light 3.1.0 formalization** (see [`hol/README.md`](hol/README.md)). Organized into [`hol/kernel_v3_complete/`](hol/kernel_v3_complete/) (**142 `hol/*.ml` modules, `62,507` LOC, `2,203` theorems**: canonical 13-constructor Lean 4.33/4.36 kernel, whole-file admission, optimized `kernel_compute646` Compute registry, quotient dependency authentication, `961`–`972` + `injectivity_preservation976` complete `Theory/` metatheory, and `973`–`975` complete `Verify/` executable soundness with 526 Session 3 proved theorems), [`hol/kernel_v2_full_file/`](hol/kernel_v2_full_file/), [`hol/kernel_v1_core_only/`](hol/kernel_v1_core_only/), and the 97-file baseline 9-constructor LCF checker in [`hol/*.ml`](hol/). |
| **[`frontend/`](frontend/)** | Unverified OCaml NDJSON wire parser (`wire.ml`), topological declaration replay scheduler (`replay.ml`), Rocq native CLI entrypoint (`rocq_main.ml`, `rocq_adapter.ml`, `dag_adapter.ml`, `persistent_adapter.ml`), theorem-backed HOL Light `v3` bridge (`hol_check_v3.ml`), and legacy `v0` CLI/socket bridge (`hol_input.ml`, `hol_check.ml`, `hol_server.ml`) (`47` files, `6,391` LOC). |
| **[`website/`](website/)** | Self-contained, vanilla HTML/CSS/JS **Interactive Proof Atlas** ([`index.html`](website/index.html), [`styles.css`](website/styles.css), [`app.js`](website/app.js), [`favicon.svg`](website/favicon.svg), [`_headers`](website/_headers)) deployed live at [`https://lean4lean-rocq-hol.pages.dev`](https://lean4lean-rocq-hol.pages.dev). |
| **[`.github/workflows/`](.github/workflows/)** & **[`wrangler.toml`](wrangler.toml)** | Automated Cloudflare Pages CI/CD pipeline ([`deploy-site.yml`](.github/workflows/deploy-site.yml)) and Wrangler Pages configuration (`lean4lean-rocq-hol`, `pages_build_output_dir = "build/site"`). |
| **[`arena/`](arena/)** | Pinned **Lean Kernel Arena** corpus manifest ([`arena/manifest.json`](arena/manifest.json)) and adversarial manifest ([`arena/adversarial/manifest.json`](arena/adversarial/manifest.json)). Note: `arena/corpus/` is gitignored and populated via tarball/acquisition scripts (§3.3). |
| **[`scripts/`](scripts/)** | Toolchain setup, proof build/audit, Arena runner, and Proof Atlas build/deploy scripts (`setup-toolchains.sh`, `build-rocq.sh`, `audit-build.sh`, `build-hol-frontend.sh`, `test_rocq_native.py`, `test_arena.py`, `hol-check.py`, `hol-server.sh`, `toolchain-exec.sh`, `build_site.py`, `verify_site.py`, `deploy-site.sh`). |
| **[`tests/`](tests/)** | Unit, regression, differential, and Arena runner test suites. |
| **[`docs/`](docs/)** | Design and verification documentation for Rocq ([`docs/ROCQ.md`](docs/ROCQ.md), [`docs/ROCQ_UNIVERSE_SOUNDNESS.md`](docs/ROCQ_UNIVERSE_SOUNDNESS.md), [`docs/ROCQ_DAG_RUNTIME.md`](docs/ROCQ_DAG_RUNTIME.md)) and HOL Light ([`docs/HOL_LIGHT.md`](docs/HOL_LIGHT.md), [`docs/HOL_DERIVED_LEMMAS.md`](docs/HOL_DERIVED_LEMMAS.md), [`docs/HOL_QUOTIENTS.md`](docs/HOL_QUOTIENTS.md), [`docs/HOL_SAFETY.md`](docs/HOL_SAFETY.md)). |

---

## 2. Faithfulness & Scope Against Upstream `lean4lean`

This repository targets [`digama0/lean4lean`](https://github.com/digama0/lean4lean) (`8223d223ed98661882e95d9d6a7126df7097cd76` & `67f63b0c818920dfaed2ad07ccff187a6a8fe1e3`). See [`GAP_ANALYSIS.md`](GAP_ANALYSIS.md) for the exact scope of each subsystem.

### 2.1 Module-by-Module Mapping to Upstream `lean4lean`

| Upstream `lean4lean` Module | Rocq Module(s) (`rocq/`) | HOL Light Module(s) (`hol/kernel_v3_complete/hol/`) | Scope Note |
| :--- | :--- | :--- | :--- |
| **`Lean4Lean/Level.lean`** *(Universe operations & decision procedures)* | [`Universes.v`](rocq/Universes.v), [`UniverseSoundness.v`](rocq/UniverseSoundness.v) | [`kernel_universes488.ml`](hol/kernel_v3_complete/hol/kernel_universes488.ml), [`universe_decision555.ml`](hol/kernel_v3_complete/hol/universe_decision555.ml), [`universe_properties562.ml`](hol/kernel_v3_complete/hol/universe_properties562.ml) | Complete |
| **`Lean4Lean/Expr.lean`, `Instantiate.lean`, `LiftVar.lean`** *(13-constructor syntax & locally nameless / de Bruijn ops)* | [`Syntax.v`](rocq/Syntax.v), [`SubstitutionProof.v`](rocq/SubstitutionProof.v) | [`kernel_syntax447.ml`](hol/kernel_v3_complete/hol/kernel_syntax447.ml), [`kernel_locals489.ml`](hol/kernel_v3_complete/hol/kernel_locals489.ml), [`nested_keys480.ml`](hol/kernel_v3_complete/hol/nested_keys480.ml) | Complete |
| **`Lean4Lean/TypeChecker/{WHNF,InferType,DefEq,Reduce,TypeChecker}.lean`** | [`Checker.v`](rocq/Checker.v), [`LookupCore.v`](rocq/LookupCore.v), [`CachedChecker.v`](rocq/CachedChecker.v) | [`inference586.ml`](hol/kernel_v3_complete/hol/inference586.ml), [`whnf_control594.ml`](hol/kernel_v3_complete/hol/whnf_control594.ml), [`conversion_helpers595.ml`](hol/kernel_v3_complete/hol/conversion_helpers595.ml), [`conversion_fallback596.ml`](hol/kernel_v3_complete/hol/conversion_fallback596.ml), [`kernel_conversion597.ml`](hol/kernel_v3_complete/hol/kernel_conversion597.ml), [`kernel_checker597.ml`](hol/kernel_v3_complete/hol/kernel_checker597.ml) | Complete (`lazyDeltaProjReduction`, `etaExpand`, `reduceNative`, `Nat.pow`/shifts `<= 2^24` fallback, formally verified `CachedChecker.v` CLI) |
| **`Lean4Lean/TypeChecker/EquivManager.lean`** *(Context-sound `DefEq` caching)* | [`DefEqCache.v`](rocq/DefEqCache.v), [`CachedChecker.v`](rocq/CachedChecker.v) | [`equiv_manager964.ml`](hol/kernel_v3_complete/hol/equiv_manager964.ml) | Full-context keys & union-find soundness proved in `VerifyTypeChecker.v`, `VerifyCachedCore.v`/`VerifyCachedChecker.v`, & `verify_typechecker974.ml` |
| **`Lean4Lean/FuelConfig.lean`** *(6-axis fuel budgets)* | [`FuelConfig.v`](rocq/FuelConfig.v) | [`fuel_config965.ml`](hol/kernel_v3_complete/hol/fuel_config965.ml) | All 6 upstream axes formalized & composed in `VerifyTypeChecker`/`VerifyCachedChecker`/`VerifyEnvironment`; CLI default `--fuel 50000` |
| **`Lean4Lean/Environment.lean`, `Declaration.lean`** *(Constant & declaration admission, safety/opaques)* | [`Declarations.v`](rocq/Declarations.v), [`EnvironmentIndex.v`](rocq/EnvironmentIndex.v), [`DagAdmission.v`](rocq/DagAdmission.v), [`PersistentIndex.v`](rocq/PersistentIndex.v), [`PersistentAdmission.v`](rocq/PersistentAdmission.v) | [`kernel_declarations493.ml`](hol/kernel_v3_complete/hol/kernel_declarations493.ml), [`ordinary_admission607.ml`](hol/kernel_v3_complete/hol/ordinary_admission607.ml), [`safety_admission624.ml`](hol/kernel_v3_complete/hol/safety_admission624.ml), [`checked_admission631.ml`](hol/kernel_v3_complete/hol/checked_admission631.ml), [`file_driver642.ml`](hol/kernel_v3_complete/hol/file_driver642.ml) | Complete |
| **`Lean4Lean/Inductive/{Add,Reduce,Nested}.lean`** *(Inductives, constructors, recursors, $\iota$-reduction, nested elimination)* | [`Inductive.v`](rocq/Inductive.v), [`InductiveUtils.v`](rocq/InductiveUtils.v), [`InductiveSafety.v`](rocq/InductiveSafety.v), [`NestedTransform.v`](rocq/NestedTransform.v), [`NestedAdmission.v`](rocq/NestedAdmission.v) | [`inductive_derivation516.ml`](hol/kernel_v3_complete/hol/inductive_derivation516.ml), [`recursor_construction522.ml`](hol/kernel_v3_complete/hol/recursor_construction522.ml), [`recursor_conversion585.ml`](hol/kernel_v3_complete/hol/recursor_conversion585.ml), [`checked_inductives629.ml`](hol/kernel_v3_complete/hol/checked_inductives629.ml), [`inductive_safety633.ml`](hol/kernel_v3_complete/hol/inductive_safety633.ml), [`nested_admission634.ml`](hol/kernel_v3_complete/hol/nested_admission634.ml) | Complete |
| **`Lean4Lean/Quot.lean`** *(Quotient types, $\iota$-reduction, atomic `addQuot`/`quotInit`)* | [`Quotient.v`](rocq/Quotient.v), [`QuotientTransaction.v`](rocq/QuotientTransaction.v), [`QuotientPersistentIndex.v`](rocq/QuotientPersistentIndex.v), [`QuotientFlagInvariant.v`](rocq/QuotientFlagInvariant.v) | [`projection_quotient550.ml`](hol/kernel_v3_complete/hol/projection_quotient550.ml), [`quotient_admission608.ml`](hol/kernel_v3_complete/hol/quotient_admission608.ml), [`quotient_dependencies839.ml`](hol/kernel_v3_complete/hol/quotient_dependencies839.ml), [`quotient_transaction963.ml`](hol/kernel_v3_complete/hol/quotient_transaction963.ml) | Complete |
| **`Lean4Lean/Primitive.lean`, `Strings.lean`** *(Nat/Bool/String primitives, Lean 4.33 & 4.36 `Decidable` reflection)* | [`Primitives.v`](rocq/Primitives.v), [`StringParityFixtures.v`](rocq/StringParityFixtures.v), [`StringParityRegression.v`](rocq/StringParityRegression.v), [`NatProbeDispatch.v`](rocq/NatProbeDispatch.v), [`NatProbeRegression.v`](rocq/NatProbeRegression.v) | [`kernel_strings539.ml`](hol/kernel_v3_complete/hol/kernel_strings539.ml), [`kernel_naturals544.ml`](hol/kernel_v3_complete/hol/kernel_naturals544.ml), [`natural_reduction549.ml`](hol/kernel_v3_complete/hol/natural_reduction549.ml), [`primitive_foundations619.ml`](hol/kernel_v3_complete/hol/primitive_foundations619.ml)–[`primitive_recursors622.ml`](hol/kernel_v3_complete/hol/primitive_recursors622.ml) | Complete (dual Lean 4.33/4.36 reflection + `67f63b0` domain-only `eraseMData`) |
| **`Lean4Lean/Theory/{VLevel,VExpr,VDecl,VEnv,LevelSat}.lean`, `Theory/Typing/{Basic,Lemmas,Strong,Env,Quot,Inductive,Pattern,Injectivity,UniqueTyping,ChurchRosser,HeadReduction}.lean`** | [`SemanticModel.v`](rocq/SemanticModel.v), [`DeclarativeTyping.v`](rocq/DeclarativeTyping.v), [`TypingLemmas.v`](rocq/TypingLemmas.v), [`LevelSat.v`](rocq/LevelSat.v), [`SubstTheory.v`](rocq/SubstTheory.v), [`StrongTyping.v`](rocq/StrongTyping.v), [`EnvDeclTheory.v`](rocq/EnvDeclTheory.v), [`PatternConfluence.v`](rocq/PatternConfluence.v), [`InjectivityPreservation.v`](rocq/InjectivityPreservation.v) | [`declarative_typing961.ml`](hol/kernel_v3_complete/hol/declarative_typing961.ml), [`typing_lemmas966.ml`](hol/kernel_v3_complete/hol/typing_lemmas966.ml), [`level_sat968.ml`](hol/kernel_v3_complete/hol/level_sat968.ml), [`subst_theory969.ml`](hol/kernel_v3_complete/hol/subst_theory969.ml), [`strong_typing970.ml`](hol/kernel_v3_complete/hol/strong_typing970.ml), [`env_decl_theory971.ml`](hol/kernel_v3_complete/hol/env_decl_theory971.ml), [`pattern_confluence972.ml`](hol/kernel_v3_complete/hol/pattern_confluence972.ml), [`injectivity_preservation976.ml`](hol/kernel_v3_complete/hol/injectivity_preservation976.ml) | Complete, axiom-free, & vacuity-free (`DefEqInjectivity` preservation proved under `add_const`/`add_def`/`add_quot` from ONLY `DefEqInjectivity venv_empty`) |
| **`Lean4Lean/Verify/{VLCtx,Expr,LocalContext,TypeChecker/*,Environment/*}.lean`** | [`VerifyExpr.v`](rocq/VerifyExpr.v), [`VerifyTypeChecker.v`](rocq/VerifyTypeChecker.v), [`VerifyEnvironment.v`](rocq/VerifyEnvironment.v), [`VerifyCachedCore.v`](rocq/VerifyCachedCore.v), [`VerifyCachedChecker.v`](rocq/VerifyCachedChecker.v) *(superseding [`InferSoundness.v`](rocq/InferSoundness.v) & [`CheckerSoundness.v`](rocq/CheckerSoundness.v))* | [`verify_expr973.ml`](hol/kernel_v3_complete/hol/verify_expr973.ml), [`verify_typechecker974.ml`](hol/kernel_v3_complete/hol/verify_typechecker974.ml), [`verify_environment975.ml`](hol/kernel_v3_complete/hol/verify_environment975.ml) *(discharging [`infer_soundness967.ml`](hol/kernel_v3_complete/hol/infer_soundness967.ml))* | Complete 13-constructor type-checker soundness (`FullMethodsSound`), whole-checker `CachedChecker.v` soundness, and unified stream/file soundness from ONLY `DefEqInjectivity venv_empty` (see [`GAP_ANALYSIS.md`](GAP_ANALYSIS.md) §3) |

### 2.2 Auditing Zero Axioms, Zero `Admitted`, and Zero Unsafe Casts

Every proved theorem in this repository is machine-checked with **zero axioms or proof escapes**:

1. **Automated Full Build & Escape Audit (`scripts/audit-build.sh`)**:
   ```sh
   bash scripts/audit-build.sh --self-test
   bash scripts/audit-build.sh
   ```
   This rechecks all **126** `.vo` objects with `rocq check -Q rocq LeanPort -o` (confirming `* Axioms: <none>` and zero `Unsafe` flags), verifies all **66** bundled stock HOL Light 3.1.0 files in `hol/kernel_v2_full_file/` and `hol/kernel_v3_complete/` byte-for-byte against `toolchain/opam-root/lean4lean/lib/hol_light/`, and scans every handwritten `.v`, `.ml`, and `.mli` file for proof escapes.
2. **HOL Light Axiom Audit (`axioms ()` & `check_axioms ()`)**:
   Stock HOL Light has exactly **3 foundational axioms** (`INFINITY_AX`, `SELECT_AX`, `ETA_AX`). `sh hol/kernel_v3_complete/verify_all_v3.sh`, `hol/test.sh`, and `hol/test-quotient.sh` verify `List.length (axioms ()) = 3` and `check_axioms ()` with zero calls to `new_axiom` or `mk_thm`.
3. **Standalone Static Source Scan**:
   ```sh
   python3 -c '
   import re
   from pathlib import Path
   vernac = re.compile(r"(^|[.][ \t\r\n])[ \t\r\n]*((Local|Global|Polymorphic|Monomorphic)[ \t\r\n]+)*(Admitted[ \t\r\n]*[.]|(Axioms?|Parameters?)[ \t\r\n]|Unset[ \t\r\n]+(Guard|Positivity|Universe|Elimination)[ \t\r\n]+Checking|Extract[ \t\r\n]+(Constant|Inductive|Inlined[ \t\r\n]+Constant))", re.M)
   tactics = re.compile(r"(^|[;{}]|[.][ \t\r\n]+)[ \t\r\n]*admit[ \t\r\n]*([.;}]|$)|\b(vm_cast_no_check|native_cast_no_check|exact_no_check)\b", re.M)
   ocaml = re.compile(r"\b(new_axiom|mk_thm)\b|\bObj[ \t\r\n]*[.][ \t\r\n]*(magic|obj|set_field|set_tag)\b", re.M)
   for p in sorted(Path("rocq").glob("*.v")):
       assert not vernac.search(p.read_text()) and not tactics.search(p.read_text()), f"Escape in {p}"
   hol_project = (
       sorted(Path("hol").glob("*.ml"))
       + sorted(Path("hol/kernel_v1_core_only").rglob("*.ml"))
       + sorted(Path("hol/kernel_v2_full_file/hol").glob("*.ml"))
       + sorted(Path("hol/kernel_v3_complete/hol").glob("*.ml"))
       + [Path("hol/kernel_v3_complete/verify_all_v3.ml"), Path("hol/kernel_v3_complete/verify_entries_v3.ml"), Path("hol/kernel_v3_complete/verify_soundness_v3.ml")]
       + sorted(Path("frontend").glob("*.ml"))
   )
   for p in hol_project:
       assert not ocaml.search(p.read_text()), f"Escape in {p}"
   print("AUDIT PASSED: 0 axioms, 0 admits, 0 unsafe casts across all Rocq, HOL Light, and frontend sources.")
   '
   ```

### 2.3 Auditing Oracle-Free Execution on Lean Kernel Arena

- **No Expected-Answer Oracle**: When `scripts/test_arena.py` invokes a checker on an Arena `.ndjson` export, it passes **only** the input file path or stdin stream. The manifest containing expected `accept`/`reject`/`either` outcomes is read exclusively by the test harness after the checker process exits.
- **Formally Verified Extracted Decision Logic in Rocq**: `build/rocq-check` links the OCaml wire/replay frontend (`frontend/wire.ml`, `frontend/replay.ml`) to code extracted from [`rocq/ArenaExtract.v`](rocq/ArenaExtract.v) running [`rocq/CachedChecker.v`](rocq/CachedChecker.v) (default `--fuel 50000`), whose whole-checker soundness is formally proved in [`rocq/VerifyCachedCore.v`](rocq/VerifyCachedCore.v) + [`rocq/VerifyCachedChecker.v`](rocq/VerifyCachedChecker.v) with zero axioms.
- **Theorem-Producing Checking in HOL Light `v3`**: `scripts/hol-server.sh --kernel v3` (loading `frontend/hol_check_v3.ml` + `kernel_compute646.ml`) forks a clean worker per case and proves a closed HOL Light `thm` (`|- l4_file_verdict649 ... = 0` for `accept`, `|- l4_file_verdict649 ... = 1` for semantic `reject`, `axioms=3`) before returning the verdict.

---

## 3. How to Build and Run the Tests

All commands use the project-local toolchain wrapper `scripts/toolchain-exec.sh` (run `sh scripts/setup-toolchains.sh` once on macOS arm64 or Linux x86_64; see [`docs/TOOLCHAINS.md`](docs/TOOLCHAINS.md)).

### 3.1 Build & Test the Rocq Port

1. **Compile all 126 Rocq modules, extract OCaml, link `build/rocq-check`, and run all 24 native test suites**:
   ```sh
   sh scripts/build-rocq.sh
   ```
2. **Run the native Rocq test suites standalone**:
   ```sh
   sh scripts/toolchain-exec.sh python3 -B scripts/test_rocq_native.py
   ```
3. **Run the Rocq kernel recheck & static escape audit**:
   ```sh
   bash scripts/audit-build.sh --self-test
   bash scripts/audit-build.sh
   ```

### 3.2 Run the HOL Light Verification & Test Suites

1. **Verify all 142 modules + 104 held entry cases of `hol/kernel_v3_complete/`**:
   ```sh
   sh hol/kernel_v3_complete/verify_all_v3.sh
   ```
   Runs three fresh HOL Light sessions sequentially under `ulimit -v 4500000` and `OCAMLRUNPARAM="s=16M,i=32M,o=30"` (`verify_all_v3.ml` for the 130 core/metatheory/property/regression modules `447`–`972`, `verify_entries_v3.ml` for the 8 pristine-session `655` entry modules and 104 entry cases, and `verify_soundness_v3.ml` for the 4 end-to-end soundness & injectivity-preservation modules `verify_expr973`, `verify_typechecker974`, `injectivity_preservation976`, `verify_environment975`) and enforces 100% disk coverage (`142/142`), `AXIOMS=3`, and `check_axioms ()`. Individual sessions can also be invoked via `--only main|entries|soundness|check [LOGDIR]`.
2. **Build and test the HOL Light OCaml transport frontend & legacy `v0` regression suites**:
   ```sh
   sh scripts/build-hol-frontend.sh
   OCAMLRUNPARAM="s=16M,i=32M,o=30" sh hol/test.sh
   OCAMLRUNPARAM="s=16M,i=32M,o=30" sh hol/test-quotient.sh
   ```

### 3.3 Run the Lean Kernel Arena Benchmark Suite

1. **Run the Rocq checker (`build/rocq-check`, default `--fuel 50000`) on Arena exports**:
   ```sh
   ./build/rocq-check path/to/export.ndjson
   python3 -B scripts/test_arena.py --checker ./build/rocq-check --select 'bugs/*' --report /tmp/rocq-bugs.json
   python3 -B scripts/test_arena.py --checker ./build/rocq-check --select 'tutorial/*' --report /tmp/rocq-tutorial.json
   ```
2. **Run the warm fork-isolated HOL Light `v3` theorem-proving server on Arena exports**:
   ```sh
   sh scripts/build-hol-frontend.sh
   # Start the warm HOL Light v3 server in one terminal (prints JSON with "socket"):
   sh scripts/hol-server.sh --kernel v3 --case-timeout 30
   # In another terminal, check Arena files against the socket path printed above:
   python3 -B scripts/hol-check.py --socket /tmp/hol-run-XXXX/s path/to/export.ndjson
   ```
   *(Pass `--kernel v0` to `hol-server.sh` for the legacy 9-constructor baseline server.)*

---

## 4. Summary of Verification & Live Arena Results

| Verification Dimension | Rocq Port (`rocq/`, `build/rocq-check`) | HOL Light Port (`hol/kernel_v3_complete/` & `hol/`) |
| :--- | :--- | :--- |
| **Formal Proof Modules** | **126 / 126 `.vo` modules** (`70,950L`, `2,101` thms) verified by `rocq check` + **24 / 24** native regression suites | **142 / 142 `v3` modules** (`62,507L`, `2,203` thms, 3 sequential sessions) + **104 / 104 `v3` entry cases** (`verify_all_v3.sh`) + **67** transport checks + **11 legacy `v0` suites** (1,524 assertions) |
| **Axioms / Proof Escapes** | **`0` axioms** (`* Axioms: <none>`), `0` `Admitted`, `0` unsafe casts | **`0` added axioms** (`List.length (axioms ()) = 3` stock HOL axioms, `check_axioms ()` OK), `0` `mk_thm` |
| **Declarative `Theory/` Metatheory & Injectivity Preservation** | Complete port (`17,630L`, 9 mods): `SemanticModel`, `DeclarativeTyping`, `TypingLemmas`, `LevelSat`, `SubstTheory`, `StrongTyping`, `EnvDeclTheory`, `PatternConfluence`, **`InjectivityPreservation`** (`3,041L`) | Complete port (`25,635L`, 8 mods): `declarative_typing961`, `typing_lemmas966`, `level_sat968`, `subst_theory969`, `strong_typing970`, `env_decl_theory971`, `pattern_confluence972`, **`injectivity_preservation976`** (`4,281L`) |
| **Executable `Verify/` Soundness** | End-to-end (`27,389L`): `VerifyExpr.v`, `VerifyTypeChecker.v`, `VerifyEnvironment.v` (`state_stream_unified_from_initial_sound`), **`VerifyCachedCore.v` + `VerifyCachedChecker.v`** (`cached_stream_unified_from_initial_sound`) | End-to-end (`19,144L`, 413 Verify + 113 InjectivityPreservation = 526 Session 3 thms): `verify_expr973.ml`, `verify_typechecker974.ml`, `verify_environment975.ml` (**`l4_check_file_unified_sound975`**) |
| **Live Lean `4.36.0` Kernel Arena** | **226 / 238 PASS** on expanded live corpus (**40 / 40** `bad/bugs/*` rejected, **141 / 141** `tutorial/*`, `init-prelude` in `2.92s`, **10 / 10** `other/*`, **1 / 1** `corner-cases/*`, **33 / 44** `perf/*`; **`0` wrong verdicts, `0` faults**, `1` safe fuel decline on `good/bugs/nat-shift-huge`, `11` extreme `perf/*` timeouts at 35s; **218 / 225** on original 225-export set) | Warm `hol-server.sh --kernel v3 --case-timeout 30`: **12 / 12 PASS** on live Arena smoke suite (**6 / 6** `tutorial/*` accepts `|- verdict = 0`, **6 / 6** `bugs/*` semantic rejects `|- verdict = 1` incl. `proj-non-structure` in `24.130s`, `axioms=3`, **`0` wrong verdicts, `0` timeouts**); **104 / 104** in-prover `v3` entry cases verified |
| **Interactive Proof Atlas** | **Live at [`lean4lean-rocq-hol.pages.dev`](https://lean4lean-rocq-hol.pages.dev)** — `126` Rocq modules (`70,950L`, `2,101` theorems), real `Require Import` DAG, commit-pinned `#L...` links | **Live at [`lean4lean-rocq-hol.pages.dev`](https://lean4lean-rocq-hol.pages.dev)** — `142` HOL `v3` modules (`62,507L`, `2,203` theorems), real `needs` DAG, **7,578 total indexed symbols** verified by `scripts/verify_site.py` + live HTTP `200` smoke check |

---

## 5. Interactive Proof Atlas Website & Cloudflare Pages Deployment

- **Live Production Site**: **[https://lean4lean-rocq-hol.pages.dev](https://lean4lean-rocq-hol.pages.dev)**
- **Cloudflare Pages Project**: `lean4lean-rocq-hol` (configured in [`wrangler.toml`](wrangler.toml))
- **Branch Preview Deployments**: Automatically published for every PR to `main` at `https://<branch-slug>.lean4lean-rocq-hol.pages.dev`

### 5.1 What You Can Explore on the Site

Every theorem signature, line span, module import edge, and Arena exploit description on the site is extracted directly from this repository at build time by [`scripts/build_site.py`](scripts/build_site.py) (zero third-party build dependencies — Python 3 standard library only) and validated by [`scripts/verify_site.py`](scripts/verify_site.py):

| View | Direct Link | What It Shows |
| :--- | :--- | :--- |
| **Big Picture** | [`#overview`](https://lean4lean-rocq-hol.pages.dev/#overview) | Verification ledger, interactive **4-layer architecture stack** (Executable Kernels → `Verify/` Soundness Bridge → `Theory/` Metatheory → Independent Zero-Axiom Audits), real defects caught via dual-prover cross-verification, and 6 flagship proof journeys. |
| **Derivation Trees** | [`#trees`](https://lean4lean-rocq-hol.pages.dev/#trees) | 6 expandable backward-chaining proof blueprints (*Unified File, Stream & CachedChecker Soundness*, *TypeChecker Soundness*, *12-Ctor Translation & `VEnvSound`*, *Typed Church–Rosser, Unique Typing & `DefEqInjectivity` Preservation*, *Quotients & Inductives*, *Universe Theory & `LevelSat`*) with a one-click toggle between **Simple View (Plain English)** and **Detailed Formal View (Verbatim Rocq & HOL Signatures)** plus global **Both / Rocq / HOL** lens. |
| **Proof DAG** | [`#graph`](https://lean4lean-rocq-hol.pages.dev/#graph) | Interactive layered SVG dependency graph with pan/zoom and transitive premise/dependent highlighting across the **20-unit Conceptual Blueprint**, the real **Rocq `Require Import` DAG**, and the real **HOL Light `v3` `needs` DAG**, paired with a slide-over Source Inspector Drawer. |
| **Source Catalog** | [`#catalog`](https://lean4lean-rocq-hol.pages.dev/#catalog) | Side-by-side upstream [`digama0/lean4lean`](https://github.com/digama0/lean4lean/tree/8223d223ed98661882e95d9d6a7126df7097cd76) parity matrix, expandable browser for all `315` files (`126` Rocq + `142` HOL `v3` + `47` frontend), and instant search (`/` or `⌘K`) over all **7,578** extracted formal symbols with commit-pinned `#L...` links. |
| **Audit & Arena** | [`#audit`](https://lean4lean-rocq-hol.pages.dev/#audit) | Trust boundary breakdown (machine-checked zero-axiom core vs trusted foundations vs unverified OCaml frontend), transparent foundational/runtime TCB notes from [`GAP_ANALYSIS.md`](GAP_ANALYSIS.md), copyable local audit commands, live Lean `4.36.0` Arena breakdown (`226/238` Rocq + `12/12` HOL `v3`), searchable soundness bug showcase from [`arena/manifest.json`](arena/manifest.json), and 8-milestone commit timeline. |

### 5.2 Local Build, Integrity Check, Preview & Manual Deploy

1. **Build & verify locally into `build/site/`** (validates exact module counts `126` Rocq + `142` HOL `v3`, DAG acyclicity, valid URLs, and that all `7,578` source line spans exist within `[1, line_count]`):
   ```sh
   bash scripts/deploy-site.sh --build-only
   ```
2. **Build, verify, and preview locally** (serves `build/site/` on `http://127.0.0.1:8788/`):
   ```sh
   bash scripts/deploy-site.sh --serve 8788
   ```
3. **Deploy manually to Cloudflare Pages**:
   ```sh
   export CLOUDFLARE_ACCOUNT_ID="<your-cloudflare-account-id>"
   export CLOUDFLARE_ACCOUNT_TOKEN="<your-cloudflare-pages-edit-token>" # or CLOUDFLARE_API_TOKEN
   bash scripts/deploy-site.sh --project lean4lean-rocq-hol --branch main
   ```
   [`scripts/deploy-site.sh`](scripts/deploy-site.sh) automatically creates the Cloudflare Pages project via the Cloudflare REST API if it does not yet exist (`production_branch: main`) and publishes `build/site` via `npx wrangler@4 pages deploy`.

### 5.3 Automated GitHub Actions CI/CD Pipeline

[`.github/workflows/deploy-site.yml`](.github/workflows/deploy-site.yml) runs automatically on:
- **`push` to `main`** — rebuilds with exact commit SHA (`github.sha`) and publishes production to **[`https://lean4lean-rocq-hol.pages.dev`](https://lean4lean-rocq-hol.pages.dev)**,
- **`pull_request` targeting `main`** — builds, verifies, and publishes a branch preview deployment (`https://<branch-slug>.lean4lean-rocq-hol.pages.dev`), and
- **`workflow_dispatch`** — manual trigger with optional `project_name` override.

Each CI run executes five verification & deployment gates in order:
1. `python3 scripts/build_site.py --out build/site --git-ref "<commit-sha>"` — generates `data/proof_atlas.json` and `data/theorems_index.json` pinned to the exact commit SHA.
2. `python3 scripts/verify_site.py --site build/site` — enforces exact module counts, DAG acyclicity, and valid file/line spans for every symbol.
3. `bash scripts/audit-build.sh --self-test` — confirms repository escape-scanner compatibility.
4. Idempotent Cloudflare Pages project check/creation + `cloudflare/wrangler-action@v3` deployment using GitHub repository secrets **`CLOUDFLARE_ACCOUNT_ID`** and **`CLOUDFLARE_ACCOUNT_TOKEN`** (with `CLOUDFLARE_API_TOKEN` fallback and optional `vars.CF_PAGES_PROJECT` override).
5. Post-deploy live HTTP `200` smoke verification against `/`, `/data/proof_atlas.json`, and `/data/theorems_index.json`, writing the live URLs into the GitHub Actions Step Summary.
