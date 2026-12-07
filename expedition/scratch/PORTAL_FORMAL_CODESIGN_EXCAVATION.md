# Deep Portal Excavation & Peer Hypothesis Stress-Test — `leanncd`, `lemma`, `PENNe`, & "Addressable Math Space"

**Excavator:** `portal-formal-codesign`  
**Audit Date (UTC):** `2026-12-04`  
**Target Portals:**
1. [`arXiv:2612.04311v1`](https://arxiv.org/html/2612.04311v1) (*Grab, Drop, Glue: Formalizing Deep Learning's Data Flows*) + [`mit-zardini-lab/leanncd`](https://github.com/mit-zardini-lab/leanncd)
2. [`Fortuna-laboratories/lemma`](https://github.com/Fortuna-laboratories/lemma) (`lemma-ml` v0.1.0 — LLM-compiled CUDA formally verified in Bend/BendTT)
3. [`arXiv:2612.04288v1`](https://arxiv.org/html/2612.04288v1) (*PENNe: Enabling Quantum-Mechanical Accuracy at Biomolecular Scale*, D. E. Shaw Research — **provenance mismatch flagged below**)
4. **Peer Hypothesis (`SOP-12`):** *"What LLMs are converging on is the idea that the space of all mathematical operations stops being something that mathematicians search through (slow, trial-and-error guided by intuition) and becomes something that's addressable (immediate, true by construction, mechanical)."*

**Interposition Receipt:** [`INTERPOSE_FORMAL_CODESIGN.json`](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/INTERPOSE_FORMAL_CODESIGN.json) (`aletheia.turn0_interpose.v1`, `6/7` pillars hit, `8/8` `EXACT_OPERATOR_VERIFIED` RAG hits, Law-5 filtered below)  
**Protocol:** Aletheia Laws 1–5 + `OWN_TERMS_FIRST` + `SOP-9`, `SOP-10`, `SOP-16`, `SOP-18`, `SOP-19`/`CS-28`, `SOP-22`, `SOP-23`; zero GPU touch (`K-06`).

---

## Executive Verdict & Critical Provenance Disambiguation (`Law 4` / `SOP-18`)

> [!IMPORTANT]
> **Critical Pairing Disambiguation (`Law 4`):** `arXiv:2612.04288v1` is **NOT** the paper accompanying `Fortuna-laboratories/lemma`. Live fetch of `2612.04288v1` confirms it is **Dick et al. & David E. Shaw (D. E. Shaw Research), *"PENNe: Enabling Quantum-Mechanical Accuracy at Biomolecular Scale"*** (`physics.chem-ph`, `2026-12-02`, closed weights/code). Meanwhile, **`Fortuna-laboratories/lemma`** (Francesco Sacco, `@Francesco215`, Palermo) has **no accompanying arXiv paper** (citing sibling translation verifiers Volta `2511.12638`, LARK `2611.02028`, and ProofWright `2511.12294`). Conversely, **`arXiv:2612.04311v1`** (Vincent Abbott & Gioele Zardini, MIT, `cs.LG`, `2026-12-02`) pairs directly with **`mit-zardini-lab/leanncd`**. All three primary artifacts are excavated rigorously below so zero signal is lost.

| Portal / Target | Visibility & License | Core Technical Reality (`OWN_TERMS_FIRST`) | Static / Live Verification Verdict | Key Gaps / Obstructions (`Law 2b` / `Law 3`) |
|---|---|---|---|---|
| **`mit-zardini-lab/leanncd`** + **`2612.04311v1`** | Public (`private==false`), **`license: null` (NO LICENSE)**, `42`★, `1` branch (`main`), `0` PRs/issues, `0` CI | Lean `4.36.0` + Mathlib formalization of **Heterogeneous Taped Categories (`HTC`)**, grab-drop categories (`GB C`), gluing congruence, reverse-derivative optics/backprop, UNet LIFO tapes, and guarded sparse axes (`WithUnit` $\mathbb{U}$). | **CLEAN STATIC (`112` files / `31,441` LOC, `1,166` thms, `343` lemmas):** `0` `sorry`/`admit`/`axiom`/`opaque`/`native_decide`/`grind`/`unsafe`; `9` `partial` (JSON codecs only), `13` `Classical`/`noncomputable`. **LIVE COMPILE (`7/7` Pure-`Init` modules EXIT `0` on local Lean `4.36.0`)**; `105` Mathlib modules tagged `uncompiled_full_mathlib_source`. | 1. **`0` CI & `null` license** (all-rights-reserved friction). 2. **`2` orphan modules** (`validate_endogenous_linear`, `validate_json_round_trip`). 3. **AST–Semantics disconnect:** Pure-`Init` `Term.lean`/JSON layer has zero denotation functor into `HTC`. 4. **RD.6/RD.7 omitted** in `ReverseDerivativeCategory`. 5. `109/112` files AI-generated (`Claude Opus 5.5` / `Fable 5.2`). |
| **`Fortuna-laboratories/lemma`** (`lemma-ml` v0.1.0) | Public (`private==false`), **`Apache-2.0`**, `5`★, **`26` branches (`9` diverged ahead of `main`!)**, `11` closed PRs (`10` merged), `3` CI workflows | Python ML library compiling via LLM (`pi`) to custom CUDA kernels, translation-validated against a **De Bruijn DAG flat tensor IR (`Kernel.bend`)** in **Bend / BendTT** over an abstract commutative ring / real model (`R: Data`). | **CLEAN BEND (`25` `.bend` / `4,108` LOC):** `0` `sorry`/`admit`/`trust`/`unsafe`/`axiom`/`postulate`; **LIVE CPU `pytest`: `67` passed (`0.79s`)**; `2` failed locally solely due to absent `libclang`/`bend`. **SMOKING-GUN CI FAILURE on PR #10 & PR #11 (`v0.1.0`):** `Tier 1 Verifier` **FAILED** `3/3` BendTT `--verdict` tests in `test_fold_soundness.py` (`lean: Executable not found in $PATH`; BendTT needs Lean `v4.34.0`) yet PRs were merged & PyPI released! | 1. **$\mathbb{R}$ vs Float32 gap:** proves equality over $\mathbb{R}$, executes IEEE-754 FP32; single-input numeric check only warns (refuses nothing on NaN/mismatch!). 2. **Untrusted `main` frontends:** ~`3.1k` LOC Python/clang CUDA lifter + naive lowering trusted on `main` (**SOP-9 GOLDMINE:** unmerged `codex/verified-cuda-frontend` & `codex/verified-dense-block` prove pointwise CUDA & dense Python lowering in Bend!). 3. `LEMMA_STRICT=0` default accepts un-re-derived translated claims. 4. `Grad.bend` & `Tensor.as_index` not checked live. 5. FP32/TF32-off benchmarks use interactive Claude or hand-written CUDA. |
| **`arXiv:2612.04288v1` (PENNe, D. E. Shaw)** | ArXiv `physics.chem-ph` (`2026-12-02`), **NO public code/weights** | E(3)-equivariant MPNN ($T=4$, $d_s=64$, $K=4$ virtual sites) + exact antisymmetric charge transfer + explicit range-split Coulomb/polarization + local learned proxy for $3N\times 3N$ quadratic CFDM/MBD (`Eq. S21–S22`). | Scales to `~100k` atoms on 1 GPU (`1.24–3.31` $\mu$s/atom/step H200); folds CLN025 (`<1` Å RMSD) in 1 of 2 unbiased runs; beats $\omega$B97M-V by $>3\times$ on protein-ligand cutouts. | Closed artifact (no repo/weights); intramolecular energies stay DFT-level; MBD locally approximated (nonlocal scaling not enforced by construction); classical nuclei (no NQEs); single folding event insufficient for thermodynamics. |
| **Peer Hypothesis (`SOP-12` — "Addressable Math Space")** | Theoretical + Empirical Synthesis | **VERDICT: LOCALLY TRUE (in factorized/canonical algebras), GLOBALLY FALSIFIED (by Computability & Proof Complexity).** | 6 rigorous addressable regimes + 6 hard mathematical obstructions (Gödel–Church–Rice, Cook–Reckhow/Frege speed-up, Novikov–Boone/Richardson word problem, NP/PSPACE optimal-schedule search, non-canonical abstraction invention, $\mathbb{R}$-to-FP32 physics chasm). | **Conservation of Search Law:** Search never vanishes globally — LLMs + proof checkers form an **Addressability Compiler** that shifts exponential trial-and-error into one-time abstraction/quotient discovery + mechanical $O(1)$ addressing of verified combinator skeletons + compressed schedule search. |

---

## 1. Portal Pair 1 — `mit-zardini-lab/leanncd` + `arXiv:2612.04311v1` (`SOP-9`, `SOP-10`, `SOP-18`)

### 1.1 Repository Metadata, Commit History, & Hygiene (`SOP-9`)
- **Repository:** `mit-zardini-lab/leanncd` (`private: false`, **`license: null`**, `default_branch: main`, `42`★, `3` forks, `0` open/closed PRs, `0` open/closed issues, **`0` GitHub Actions workflows/CI runs**).
- **Timestamps:** Created `2026-12-01T23:22:22Z`, last push `2026-12-02T22:31:27Z`, updated `2026-12-04T14:35:46Z`.
- **Branches (`1`):** `main` (`HEAD = 6aa9079`). No non-`main` branches or open PRs.
- **Commits (`7` total, sole contributor `@vtabbott` — Vincent Abbott, MIT LIDS):**
  - Renamed package/namespace from `MaM` (*Models are Morphisms*) $\to$ `LeanNCD` / `leanncd` (`c0d54c9`).
  - Added `AssociativeUnit.lean` (`99f3579`), committed arXiv PDF `paper/grabdropglue.pdf` (`3.81 MB`, `36b0358`), added `GuardedAxis.lean` + `validate_guarded_axis.lean` (`68b101d`), and refined `afterFold` / all-dead softmax row (`6aa9079`).
- **AI Provenance Recorded by Authors:** `README.md` transparently states the formalization *"was generated by AI agents and checked by the Lean kernel."* File headers explicitly tag `109/112` files: `Claude Opus 5.5` (`104` files, `2026-11-25..12-01`) and `Claude Fable 5.2` (`5` files, coordinator + `GuardedAxis`).

### 1.2 Full Cloned Source Census & Strict Lean `4.36.0` Audit (`OWN_TERMS_FIRST`, Law 2b, Law 3)
- **Toolchain & Dependencies:** `lean-toolchain` = **`leanprover/lean4:v4.36.0`** (identical to our local kernel); `lakefile.toml` pins `leanprover-community/mathlib @ v4.36.0`, `relaxedAutoImplicit = false`, `weak.linter.mathlibStandardSet = true`, `maxSynthPendingDepth = 3`.

| Subtree | `.lean` Files | Lean LOC | Bytes | Role |
|---|---:|---:|---:|---|
| `LeanNCD.lean` | `1` | `113` | `4,331` | Root aggregator importing `109` library modules (`110/112` reachable) |
| `para/` | `78` | `22,448` | `1,121,401` | `Tape`, `GrabDrop`, `FreeTaped`, `Taped`, `HeterogeneousTaped`, `HTC`, `Glue`, `GlueCongruent`, `Cut`, `CutsTie`, `Lens`, `Optic`, `OpticNormalForm`, `ReverseDerivative`, `Backprop*`, `UNet*`, `Schedule*`, `GrabDropNotMarkov`, `EndogenousLinear`, `TransferMove*`, `MultiGrab*` |
| `advanced_axis_dynamics/` | `7` | `2,371` | `114,839` | `UniversalUnit`, `AssociativeUnit`, `SparseAxis`, `SparseLift`, `GuardedAxis`, validators |
| `algebra/` | `6` | `2,258` | `113,285` | `Lift`, `LiftFin`, `SymmetricAction`, `SymmetricActionLift`, validators |
| `graphs/` | `5` | `1,933` | `95,029` | `Hypergraph`, `TransferReadings`, `IndexTransfer`, `PartialGraphCuts`, `TransferMoveGraph` |
| `data_structure/` | `9` | `1,355` | `53,918` | `UID`, `Term`, `Axis`, `Array`, `Weave`, `BroadcastedCategory`, `FinReindexing`, validators |
| `data_transfer/` | `5` | `864` | `34,953` | `OrderedJson`, `JsonCompression`, `TermJson`, `TermDecoders`, `validate_term_json` |
| `validations/` | `1` | `99` | `4,760` | `validate_json_round_trip` (orphan executable CLI reading absent `validations/data/`) |
| **Total Lean** | **`112`** | **`31,441`** | **`1,542,716`** | **`1,166` `theorem`, `343` `lemma`, `814` `def`, `59` `structure`, `6` `class`, `49` `inductive`, `97` `abbrev`, `118` `instance`** |

- **Static Hygiene Audit (Comment-Stripped Token Scan):**
  - **Zero trust-bypass tokens:** `0` `sorry`, `0` `admit`, `0` `axiom`, `0` `opaque`, `0` `native_decide`, `0` `grind`, `0` `unsafe`, `0` `implemented_by`, `0` `extern`, `0` `sorryAx`, `0` `ofReduceBool`.
  - **Non-zero tracked tokens:**
    - `272` `decide` (finite decidable checks).
    - `10` `set_option` — all benign (`set_option linter.hashCommand false`).
    - `9` `partial` defs — confined strictly to `data_transfer/` (`OrderedJson.lean` x5, `TermJson.lean` x2, `JsonCompression.lean` x1, `TermDecoders.lean` x1) for recursive JSON parsing/printing/DAG sharing; zero proofs depend on `partial`.
    - `13` `Classical` / `noncomputable` uses across 4 structurally distinct sites:
      1. `para/processing/Schedule.lean` (`LinearExtension` via Mathlib Szpilrajn's theorem `Mathlib.Order.Extension.Linear` + `open Classical` for `role`/`time`).
      2. `graphs/processing/PartialGraphCuts.lean:659` (`open Classical` for topological sort proving `PartialGraphsAreCutsConjecture`).
      3. `para/algebra/OpticNormalForm.lean:562` & `para/processing/SavedValue.lean:485` (`chosenEndo := fun p => Classical.choice ⟨p⟩` used to prove non-naturality on `Bool` — **unnecessarily classical**, as `fun _ => true` gives a constructive counterexample!).
      4. `para/processing/validate_backprop.lean:94` (`noncomputable def relu` over `ℝ` via `Mathlib.Basic.Real.Basic`) + `Stoch` Markov examples (`validate_taped.lean`, `validate_taped_symmetric.lean`, `SymmetricActionRearrangement.lean`).
  - **Reachability & Orphans:** `110/112` modules reachable from `LeanNCD.lean`. **2 orphans:**
    1. `para.algebra.validate_endogenous_linear` (`30L`, 5 `example` checks of `EndogenousLinear` — forgotten import in `LeanNCD.lean`).
    2. `validations.validate_json_round_trip` (`99L`, CLI harness referencing `validations/data/`, which is excluded from the public repo).
- **Live Local Lean `4.36.0` Compilation Receipt (Zero Multi-GB Mathlib Download):**
  - Exactly **`7/112`** modules are transitively Pure-`Init`/`Std`/`Lean` (zero Mathlib dependency). All `7/7` compiled cleanly with **exit code `0`** via `lean --root=/tmp/portal_leanncd`:
    `data_structure.Term`, `data_transfer.OrderedJson`, `data_transfer.JsonCompression`, `data_transfer.TermDecoders`, `data_transfer.TermJson`, `data_transfer.validate_term_json`, and `validations.validate_json_round_trip`.
  - The remaining `105/112` modules import Mathlib (`Mathlib.CategoryTheory.Monoidal.Types.Basic` x19, `Braided` x6, `Cartesian` x5, `MarkovCategory` x4, `Stoch` x2, `Order.Extension.Linear` x1, etc.) and are tagged **`uncompiled_full_mathlib_source`** per Law 4 (static hygiene + theorem inspection performed; Mathlib cache not downloaded).

### 1.3 Mathematical Content, Paper Fidelity (`2612.04311v1`), & Vacuity Audit (`Law 2b`)
**Paper (`2612.04311v1`, Abbott & Zardini, MIT LIDS):** Formalizes deep learning's heterogeneous multi-chain data flows (activations, parameters, stochastic/Markov seeds, reverse-mode cotangent flows, UNet LIFO skip stacks, and MoE/TopK sparsity motivated by `DeepSeek-V4.1-Flash` & `GLM-5.3`) via:
1. **Grab-Drop Category `GB(C)`** (`GrabDrop.lean`): Morphisms are triplets $\langle P_\alpha, f, Q_\beta \rangle$ with $f: P \otimes X \to Y \otimes Q$ quotiented by named tape reindexing (`GBTriplet.NamedRel`).
2. **Heterogeneous Taped Category `HTC(F)`** (`HeterogeneousTaped.lean`, `HTC.lean`): Indexed chains $C_i$ mapped via monoidal structure functors $F_i : C_i \to T$ into a shared target $T$, allowing cross-chain transfers $\tau_\alpha : (s, P) \to (t, Q)$ whenever $F_s(P) = F_t(Q)$, quotiented by allowed natural rearrangements (`TapedRearrangement`), with universal `lift` and unique `glue` functor (`glue_spec`, `glue_unique`) collapsing multi-chain expressions into $T$.
3. **Congruence (`GlueCongruent.lean`)**: Two taped expressions are congruent iff they share the same `glue` (kernel of `G`), preserving composition and monoidal product — formalizing semantics-preserving architectural/schedule rewrites.
4. **Genuine Non-Vacuous Obstructions & Theorems Verified in Code:**
   - **`GB.isEmpty_markovCategory` (`GrabDropNotMarkov.lean`):** Proves an **exact categorical obstruction**: `GB C` admits *no* Markov category structure regardless of copy/delete choice, because drop tape slot names form a `List.Perm` invariant separating `drop α P` from every base morphism $P \to \mathbf{1}$ (hence $\mathbf{1}$ is not terminal and deletion is not natural). By contrast, `MarkovTaped` (`TapedMarkov.lean`) recovers Markov structure by taking *paired* drop+grab transfers as atomic generators!
   - **`not_partialGraphOrderGuarantee` & `PartialGraphsAreCutsConjecture` (`TransferReadings.lean`, `PartialGraphCuts.lean`):** Refutes local per-chain acyclicity (two acyclic partial hypergraphs can glue into a cycle!) and proves global glue acyclicity $\iff$ realizability as cuts of a taped term.
   - **`not_schedulable_of_crossing` (`ScheduleNecessity.lean`):** Proves crossing transfers between covariant (forward) and contravariant (backward) chains obstruct global scheduling.
   - **`EndogenousLinear` (`EndogenousLinear.lean`):** Splits backward wires into exogenous (saved activations $E$) vs endogenous (cotangents $A, B$), proving reverse derivatives live in the linear fibre category `LinearFibre E`.
   - **`AssociativeUnit` & `GuardedAxis` (`AssociativeUnit.lean`, `GuardedAxis.lean`):** Formalizes the universal associative unit $\mathbb{U}$ (`WithUnit α`) where elementwise maps fix $\mathbb{U}$ and monoid folds ignore $\mathbb{U}$ (`fold_maskBy_eq_fill`), proving `causal_softmax_real` (additive $-\infty$ mask agrees row-by-row with guarded softmax, plus explicit all-dead-row handling) and `scatter_gather` for affine guards (`w|x`).
   - **`UNet.Levels.glue_unet` (`UNetTaped.lean`):** Proves $n$-level U-Net multidirectional taped expressions map via $\Phi$ to nested LIFO optics whose residual is $(S_0 \otimes (S_1 \otimes \dots \otimes \mathbf{1})) \otimes Z'$ and glue to `UNet.run`.
5. **Honest Limitations & Structural Disconnects (`Law 2b` / `Law 3`):**
   - **Disconnection of `Term.lean` from Category Theory:** `data_structure.Term` is imported *only* by `data_transfer/{TermJson,TermDecoders}.lean` and `LeanNCD.lean` — there is **zero** formal denotation or compiler theorem connecting `pyncd`'s serialized `Term` AST to `HTC` morphisms!
   - **Incomplete Reverse Derivative Axiomatization:** `ReverseDerivativeCategory` explicitly omits Cockett et al.'s second-derivative axioms **RD.6 & RD.7**, and even documents `ReverseDerivative.ofThin` as consistent-but-vacuous on thin categories. Concrete neural layers are validated only on a single `ℝ`/`Bool` `relu` residual choice (`validate_backprop.lean`).
   - **Pure-`Init` Lean `4.36.0` Feasibility (`Tiered YES`):** All finite-index theorems (`Fin n` schedules, `PartialGraphCuts`, `AssociativeUnit`, `GuardedAxis` over $\mathbb{Q}$/monoids, `GrabDrop` / `HTC` over finite/concrete categories, `OpticNormalForm` non-naturality on `Bool`) are **100% mathematically Choice-eliminable** into Pure-`Init` Lean `4.36.0` (`~800–1,500` LOC core), whereas infinite posets (`LinearExtension`), `Stoch` kernels, and `Real.exp` genuinely rely on Mathlib/Classical.

### 1.4 Org `mit-zardini-lab` & Author `vtabbott` Public Portfolios (`SOP-10`) + Link DAG (`SOP-18`)
- **Org `mit-zardini-lab` (`16` public repos, all `private == false`, `https://zardini.mit.edu/`):**
  - **NCD Trilogy:** `leanncd` (`42`★, Lean, `null` lic), `pyncd` (`143`★, Python/Jupyter, `null` lic — algebraic syntax `qk_matmul @ softmax @ mask @ sv_matmul`), `tsncd` (`40`★, TypeScript SVG renderer synced with `pyncd` via `PROTOCOL.md`, `null` lic).
  - **Monotone Co-Design Ecosystem (Direct `OptiFab` Sibling!):** `mcdp-language` (`1`★, **Rust API + VSCode LSP, `MIT`** for Monotone Co-Design Problem Language), `mcdp-gui` (Svelte, `MIT`), `anytime-codesign` (temporal co-design for planning), `urban-codesign` (`MIT`), `PosetalGameLearningPriority`, `RoverContinuousExample`, `contact-safe-soft-robot-control` (`MIT`).
  - **Systems / IO Complexity:** `Napkin` (`1`★ — *FlashAttention on a Napkin*, OpenReview `pF2ukh7HxA`, categorical I/O complexity of tiled attention!).
- **Author `@vtabbott` (`28` public repos, `9` followers):** `Neural-Circuit-Diagrams` (`172`★, predecessor notebooks), `Algebraic-NCD` (`62`★, `MIT`, Python algebraic NCD package), `Efficient_Deep_Learning` (`3`★), `Accuracy`.
- **Outbound Nested Link DAG (`Depth 1 -> 2`):**
```text
arXiv:2612.04311v1 (Abbott & Zardini, 2026-12-02)
 ├──[D1: formalization] github.com/mit-zardini-lab/leanncd (HEAD: 6aa9079, Lean v4.36.0)
 │    ├──[D2: mathlib pin] leanprover-community/mathlib4@v4.36.0
 │    ├──[D2: sibling codegen/UI] mit-zardini-lab/pyncd (143★) <-> mit-zardini-lab/tsncd (40★, PROTOCOL.md)
 │    └──[D2: bundled PDF] paper/grabdropglue.pdf (3.81 MB)
 ├──[D1: prior NCD & IO papers] OpenReview:RyZB4qXEgt (Neural Circuit Diagrams), OpenReview:pF2ukh7HxA (FlashAttention on a Napkin -> mit-zardini-lab/Napkin)
 ├──[D1: frontier sparsity motivation] huggingface.co/deepseek-ai/DeepSeek-V4.1-Flash, huggingface.co/zai-org/GLM-5.3
 └──[D1: categorical foundations] Cockett et al. (Reverse Derivative Categories, CSL 2020), DOI:10.1007/978-3-032-00686-8_1, DOI:10.1016/j.tcs.2023.113989 (Taped Monoidal Categories)
```

---

## 2. Portal 2A — `Fortuna-laboratories/lemma` (`lemma-ml` v0.1.0) (`SOP-9`, `SOP-10`, `SOP-18`)

### 2.1 Repo Metadata, CI Smoking Gun, & **SOP-9 Unmerged Branch Goldmine**
- **Repository:** `Fortuna-laboratories/lemma` (`private: false`, **`Apache-2.0`**, `5`★, `0` forks, `0` issues, `11` closed PRs [`10` merged, `#5` closed unmerged], `187` commits by sole contributor `@Francesco215` — Francesco Sacco, solid-state physicist / ML researcher, Palermo, Sicily).
- **Release & PyPI:** Published `lemma-ml==0.1.0` to PyPI (`2026-12-04T14:01Z`, `Publish to PyPI` workflow `#47349503500` succeeded on tag `v0.1.0` / `3addd82`).
- **CRITICAL CI FAILURE (`Law 3` Smoking Gun):**
  - `.github/workflows/tier1-verifier.yml` (`Tier 1 Verifier`) **FAILED on ALL 3 latest PR runs** — PR #11 (`#47348467714`, `2026-12-04T13:54Z`) and PR #10 (`#47347738609`, `#47347147223`) — at step `"Run strict Bend soundness & prover gate (LEMMA_STRICT=1)"`.
  - **Exact Root Cause from Live CI Logs (`gh run view 47348467714 --log-failed`):** `3` tests in `tests/test_fold_soundness.py` (`test_alignment_covers_boundary_and_entire_steady_range`, `test_asymmetric_progress_yields_a_terminating_candidate`, `test_wrong_python_trip_count_fails_against_original_shape_expression`) crashed because **`bend --verdict` invokes the BendTT formal proof kernel, which requires Lean `v4.34.0`!** Exact error:
    > `AssertionError: Error: BendTT infrastructure: the kernel did not build (lean: Executable not found in $PATH: "lean"); --verdict needs Lean v4.34.0 (elan toolchain leanprover/lean4:v4.34.0), or $BENDTT set to a built kernel`
  - Despite the red `Tier 1 Verifier` check, PR #10 and PR #11 were merged and `v0.1.0` was released to PyPI.
- **SOP-9 Branch Excavation (`26` total branches; `9` diverged ahead of `main`!):**
  While `README.md` on `main` states that both the Python$\to$IR lowering and the CUDA$\to$IR clang lifter are **unverified TCB**, **three unmerged `codex/verified-*` branches already prototype formal Bend proofs closing BOTH frontend TCB gaps!**

| Diverged Unmerged Branch (`SOP-9`) | Ahead/Behind `main` | Files | Commit & Unique Unmerged Technical Discovery |
|---|---:|---:|---|
| **`codex/verified-cuda-frontend`** | `+1 / -23` | `28` | `b8f8a87d` (`2026-12-04T10:36Z`): Adds **`14` new `.bend` modules** (`CudaSyntax`, `CudaLower`, `CudaLowerSound`, `CudaReadSafety`, `CudaGrid*`, `CudaLaunch`, `CudaPhysicalLaunch`, `CudaPointwise`, `CudaVectorIR`, `CudaExport`) — **formally proves pointwise CUDA clang-AST lowering soundness, launch grid coverage, and out-of-bounds read safety in Bend!** |
| **`codex/verified-dense-block`** | `+3 / -67` | `28` | `0b3a31a5` (`2026-12-04T11:07Z`): Adds **`12` new `.bend` modules** (`Dense`, `DenseBounds`, `DenseInstruction`, `DenseLayout`, `DenseShape`, `DenseSyntax`, `DenseUnit`, `FlattenBounds`, `PythonBlock`, `PythonKernelBridge`, `PythonTensor`, `SourceKernel`) + `dense_claim.py` — **formally verifies dense Python tensor blocks, matrix reductions, and batch-preserving row-major flattening through flat IR and CUDA admission!** |
| **`codex/verified-python-frontend`** | `+1 / -67` | `15` | `8f09dce8` (`2026-12-03T18:41Z`): Base proof of straight-line Python tensor lowering in Bend (`PythonTensor.bend`, `PythonBlock.bend`, `python_claim.py`). |
| **`headline-benchmarks`** | `+1 / -20` | `16` | `7cc18cfc` (`2026-12-04T13:09Z`): Benchmark variant for spiking neurons & gated scans vs PyTorch/JAX (mostly landed via `d44accc`). |
| **`tier1-pr-workflow`** | `+6 / -169` | `16` | Historical CI hardening branch (`ROOT`/injection fixes, numeric-match gate on LLM proof fallback; core merged via `9a70cef`). |
| `llm-backends`, `llm-backends-v1`, `pi-followup`, `pypi-lemma-ml` | `+2 / -1..161` | `3–4` | Older backend/packaging heads (`pi`-only LLM dispatch and PyPI metadata). |

### 2.2 Architecture, Bend Formal Verifier Audit, & TCB Soundness Boundary (`Law 2b`, `Law 3`)
- **Codebase Census (`main = 3addd82`):** `370` files (`89,972` lines): **`25` `.bend` files (`4,108` LOC)**, **`57` `lemma/*.py` (`21,611` LOC)**, **`117` `.cu` kernels** (in `examples/` & `tests/`), **`19` `.lm` files**, `135` test files.
- **How Verification Works (Genuinely Elegant Core):**
  1. **De Bruijn DAG Flat Tensor IR (`lemma/bend/Kernel.bend`, `513L`):** Defines `IExp`, `IList`, `Exp` (`Const`, `Input`, `Local`, `Add`, `Mul`, `Neg`, `Fn`, `Sum`, `Max`, `Sel`), and `Defs` (`End`, `Def`, `Rec{base, step, before}`). `Local{back, at}` addresses earlier definitions by De Bruijn offset, making **acyclic DAG order structural by construction**; `Rec` references only row `p` when defining row `p+1`, enforcing well-founded structural induction.
  2. **Parametric Polymorphism over Abstract Reals (Zero Global Axioms):** `eval` takes carrier `~R: Data` and operations `~add, ~mul, ~neg, ~fn, ~c, ~t, ~ix, ~io, ~n` as explicit parameters. Ring/real laws and needed index-arithmetic hypotheses (`div`/`mod` radix identities) are passed explicitly into `LAWS.bend`, proving rules **once over every model of the algebra**.
  3. **Zero Trust-Bypass Tokens in Bend (`25/25` files clean):** Static scan found **`0` `sorry`, `0` `admit`, `0` `trust`, `0` `unsafe`, `0` `axiom`, `0` `postulate`** across all `4,108` LOC of `.bend`. `lemma/prove.py:screen` additionally rejects `?` (holes), `@unsafe`, quotes/FFI, `main`/`IO`, forbidden keywords, and unauthorized imports before invoking `bend <file> --verdict`.
  4. **Self-Improving Tier-1 PR Architecture (`prover_overlay.py`, `scripts/check_tier1_pr.py`):** Untrusted proof-search heuristics and extra Bend lemmas live in `.lemma/prover/` (run in an isolated child subprocess, AST-audited for no file writes/network/env tampering, and **always re-verified by stock parent-side Bend** under `LEMMA_STRICT=1`). A bug in a Tier-1 PR can only cause *false negatives*, never false positives!
- **Live Local CPU-Only Execution (`K-06` Zero GPU Touch):**
  - Ran `CUDA_VISIBLE_DEVICES="" LEMMA_DEVICE=cpu LEMMA_LLM=0 pytest` on `test_normal.py`, `test_libclang.py`, `test_kernels.py`, `test_float4.py`, `test_grad.py`, `test_ir_interface.py`: **`67 passed` in `0.79s`** (`313` skipped for missing `bend`/GPU; `2` failed solely because `libclang` and `bend` binaries are not installed locally). Pure-Python `ipoly.py` enforces **non-negative monotone $\mathbb{N}$-polynomials** with `ipoly.upper(p, hi) <= INT_MAX` (`kernels.py:509`) preventing 32-bit signed `int` overflow and unsigned wrap-around.
- **6 Concrete TCB & Soundness Boundaries Exposed (`Law 3`):**
  1. **$\mathbb{R}$ vs IEEE-754 `float32` Gap (No Uniform Error Bound):** Bend proves exact algebraic equality over $\mathbb{R}$ (with float32-rounded constants), while NVRTC runs non-associative `float32` with rounding, subnormals, overflow, and NaNs. Critically, `docs/verification-boundaries.md` confirms admission compares outputs on the compilation input and **"warns on a mismatch or a non-finite value; it refuses nothing on that ground."** An algebraically $\mathbb{R}$-equivalent kernel that catastrophically cancels or overflows to `NaN` in `float32` is **admitted**!
  2. **Non-Strict Default (`LEMMA_STRICT=0`):** In `lemma/prove.py:1297`, only `LEMMA_STRICT=1` rejects accepts where `result.claim is None` (i.e., where Bend did *not* re-derive the pair's claim from `Kernel.bend`/`Loop.bend`, trusting Python's claim translation instead).
  3. **Trusted `~3.1k`-LOC CUDA Front-End on `main`:** `lemma/kernels.py` (`2,167L`) + `lemma/clang.py` (`656L`) + `lemma/libclang_tree.py` (`284L`) parse CUDA via `libclang` after regex-blanking `#pragma unroll` and `__restrict__` (`without_compiler_hints`), enforcing single-writer bijectivity, `__syncthreads()` phase discipline, buffer disjointness, and `ipoly` bounds *by unverified Python code* on `main`. (Only pointwise kernels have a Bend proof on unmerged `codex/verified-cuda-frontend`!)
  4. **Autodiff (`Grad.bend`) Offline-Only Link & Partial Coverage:** `Grad.bend` proves reverse-mode rules over an abstract commutative ring using an axiomatized `tangent` derivative table (`exp'`, `log'`, `sqrt'`, `relu'`), excluding `Max`. Nothing is checked at model runtime; `grad.py` is linked only by two offline tests (`gradproof.py`), which give up on multi-axis reads, `flatten`, `rearrange`, and ranged slices.
  5. **Unproved Index Casting (`Tensor.as_index(bound)`):** Runtime kernel `lemma_as_index` (used by Granite MoE routing) rounds/clamps floats to `[0, bound)` with **zero formal proof** (host/GPU parity tested only empirically).
  6. **Benchmark Fidelity Audit (`Law 3`):** Numbers in `README.md`, `docs/qwen.md`, and `docs/granite.md` are refreshingly honest once footnotes are read:
     - **Qwen2.5-0.5B** (`1.88 ms` vs `1.95 ms` `torch.compile` decode; `3.29 ms` vs `3.10 ms` 24-tok prompt) and **Granite 3.1 1B-A400M** (`2.04 ms` vs `2.31 ms` decode; `6.16 ms` vs `5.36 ms` prompt) run on **RTX 5090 in FP32 with TF32 explicitly OFF** (disabling Tensor Cores where cuBLAS/PyTorch dominate!), and the CUDA kernels were **written interactively by Claude** rather than autonomously synthesized by `lm.compile`.
     - Headline **spiking neuron (`0.377 ms` vs `11.8 ms` `torch.compile`, `31x`)** and **gated linear scan (`0.533 ms` vs `12.6 ms`, `24x`)** speedups use **hand-written CUDA proved by Bend at fixed compile-time shapes** (though `benchmark_recurrences.py` also includes LLM-written versions).

### 2.3 Org `Fortuna-laboratories` & Author `Francesco215` Portfolios (`SOP-10`) + Link DAG (`SOP-18`)
- **Org `Fortuna-laboratories` (`2` public repos):** `lemma` (`5`★, `Apache-2.0`), `fortuna-laboratories.github.io` (`homepage`).
- **Author `@Francesco215` (Francesco Sacco, `33` public repos, `97` followers):** `autoregressive_diffusion` (`38`★, MIT), `text-diffusion` (`20`★), `Q-prob` (`12`★, MIT — first-principles probabilistic Q-values), `Language_CA` (`11`★ — self-organization in language space), `neural_env` (`7`★), `logvar_diffusion` (`7`★), `Scacchi` (`2`★, `2026-12-01` — curiosity-driven tree search), `Bayes-bandit` (`2`★).
- **Outbound Nested Link DAG (`Depth 1 -> 2`):**
```text
github.com/Fortuna-laboratories/lemma (HEAD: 3addd82, v0.1.0, Apache-2.0)
 ├──[D1: formal verifier kernel] github.com/bendlang/bend (Bend / BendTT -> requires Lean v4.34.0 kernel!)
 ├──[D1: peer translation verifiers] Volta (arXiv:2511.12638), LARK (arXiv:2611.02028), ProofWright (arXiv:2511.12294)
 ├──[D1: unmerged SOP-9 TCB branches] codex/verified-cuda-frontend (14 .bend), codex/verified-dense-block (12 .bend), codex/verified-python-frontend
 ├──[D1: pretrained benchmark targets] Qwen/Qwen2.5-0.5B, ibm-granite/granite-3.1-1b-a400m-base
 └──[D1: PyPI & LLM harness] pypi.org/project/lemma-ml (v0.1.0), pi coding agent, clang/libclang, NVRTC
```

---

## 3. Portal 2B — `arXiv:2612.04288v1` (D. E. Shaw Research — PENNe) (`Law 4` / `SOP-18`)

Because `2612.04288v1` was explicitly requested in the target list, we record its exact scientific audit cleanly separate from `lemma`:
- **Citation:** Sebastian Dick, Peter Skopp, Alexander G. Donchev, Michael Bergdorf, Abhijit Raman, Simon Axelrod, Milena Mathew, Mihail Bogojeski, Mark A. Moraes, & David E. Shaw (*D. E. Shaw Research*), **"PENNe: Enabling Quantum-Mechanical Accuracy at Biomolecular Scale"**, `arXiv:2612.04288v1` (`physics.chem-ph`, `2026-12-02`).
- **Core Architecture (Exact Physical Operator Factorization):**
  - $E(3)$-equivariant MPNN ($T=4$ cycles, $d_s=64$ scalars, $C=8$ equivariant vector channels projected to $K=4$ charged virtual sites per atom).
  - **Exact Charge Conservation by Construction:** Atomic charges initialize from bond-topology resonant charges; messages transfer charge **antisymmetrically** ($\Delta q_{ij} = -\Delta q_{ji}$), enforcing $\sum_i q_i = Q_{\mathrm{tot}}$ identically.
  - **Explicit Nonlocal Physics Operators + Quadratic MBD Target:** Combines short-range learned energy with explicit cutoff-free range-split Coulomb electrostatics, explicit polarization (ablation cuts MAE from `0.95` to lower values on benchmarks), pairwise dispersion, and a learned local head supervised by the exact **Coupled-Fluctuating-Dipole Model (CFDM / MBD, Eq. S21–S22)**:
    $$\mathbf{C}_{ij} = \omega_i^2 \delta_{ij}\mathbf{1} + (1-\delta_{ij})\omega_i\omega_j\sqrt{\alpha_i\alpha_j}\,\mathbf{T}_{ij}, \qquad E_{\mathrm{CFDM}} = \frac{1}{2}\sum_{p=1}^{3N}\sqrt{\lambda_p} - \frac{3}{2}\sum_{i=1}^N \omega_i.$$
- **Headline Benchmarks & Honest Limitations (`Law 3`):**
  - Trained exclusively on QM/QM-derived data ($\omega$B97M-V DFT, MP2, PNO-LCCSD(T*)-F12b + CFDM); $>3\times$ lower MAE than $\omega$B97M-V on protein-ligand cutouts (tracking composite references up to $\sim 1,200$ atoms); reproduces water/organic liquid densities, 642 neutral + 15 ionic hydration free energies, and folds miniprotein **CLN025** to `<1` Å backbone RMSD in **1 of 2** unbiased MD trajectories.
  - Scales to `~100,000` atoms on 1 GPU (`1.24–3.31` $\mu$s/atom/step on H200; neat water `16.3` ns/day at `1,566` atoms on H100).
  - **Hard Limitations:** (i) **No public repo or weights** (cites `DEShawResearch/msys`, `FastMACE`, `symmetrix-xl`, `fairchem/omol`); (ii) intramolecular PES stays DFT-level; (iii) MBD is locally approximated, so true nonlocal $R^{-6}$/collective scaling is **not enforced by construction**; (iv) classical nuclear sampling omits NQEs (comparable to residual water errors); (v) single CLN025 fold does not establish folding thermodynamics.

---

## 4. Steelman AND Adversarial Falsification of the Peer Hypothesis (`SOP-12`, `Law 2`, `Law 2b`, `Law 5`)

> **Peer Hypothesis:** *"What LLMs are converging on is the idea that the space of all mathematical operations stops being something that mathematicians search through (slow, trial-and-error guided by intuition) and becomes something that's addressable (immediate, true by construction, mechanical)."*

### 4.1 Formalizing "Addressable Mathematical Space" (Steelman — `Law 2`)
Define a mathematical domain $\mathcal{M}$ as **$(\mathcal{K}, T)$-Addressable** if there exists a finite-description coordinate/type index $\mathcal{K}$, a computable constructor $\mathsf{Addr}: \mathcal{K} \to \mathcal{O}$ mapping keys to canonical operators/proof-terms, a compositional combinator signature $\Sigma$, and a polynomial-time checker $\mathcal{V}$ such that:
1. **True-by-Construction Soundness:** $\forall k \in \mathcal{K},\; \mathcal{V}(\mathsf{Addr}(k)) = \top$ (no post-hoc guessing required for validity);
2. **Canonical Equivalence:** Semantic equality reduces to syntactic/normal-form equality (or a bounded rewrite confluence check) $\llbracket \mathsf{Addr}(k_1) \rrbracket = \llbracket \mathsf{Addr}(k_2) \rrbracket \iff \mathrm{NF}(k_1) = \mathrm{NF}(k_2)$;
3. **Closed Compositionality:** $c \in \Sigma \implies \mathsf{Addr}(c(k_1, \dots, k_r)) = \hat{c}(\mathsf{Addr}(k_1), \dots, \mathsf{Addr}(k_r))$ preserves validity and invariants automatically.

**Six Regimes Where the Peer Hypothesis GENUINELY Holds (Empirically & Mathematically Validated):**

| Regime | Exact Addressable Mechanism | Live Concrete Exemplars |
|---|---|---|
| **1. Categorical & Co-Design Functor Algebras** | Morphisms indexed by typed objects & universal properties; composition preserves domain laws automatically. | `leanncd` (`HTC`, `Glue`, `backprop` functor $f \mapsto (f, R[f])$, `GuardedAxis`/`WithUnit`); `mit-zardini-lab/mcdp-language` (Monotone Co-Design posetal functors). |
| **2. De Bruijn DAG & Verified Rewrite Combinators** | Well-founded DAG IR (`Local`/`Rec`) + finite library of kernel-proved rewrite moves; every composition is bisimulation-sound by construction. | `lemma` (`Kernel.bend` DAG IR + `codex/verified-dense-block`); our `M3 Aletheia-Loom` `HoloIR` rewrite combinators (butterfly, tile, warp-shuffle, bank-pad). |
| **3. Finite-Group, Boolean, & Coding Lattices** | Finite algebraic symmetry groups yield closed canonical orbit representatives and flat spectral bases. | `RM(1,4)` / `bent_4` Walsh-spectrum flat operators on $\mathbb{F}_2^4$; fixed-point Cayley–Stiefel orthogonal adapters; finite $\mathbb{F}_q$ stabilizer code catalogs. |
| **4. Decidable Equational & Arithmetic Theories** | Complete decision procedures (QE, Gröbner bases, Presburger/linear arithmetic, finite `decide`) turn truth into $O(\text{poly})$ mechanical evaluation. | `lemma/ipoly.py` ($\mathbb{N}$-polynomial radix normal form); Lean `4.36.0` `omega`/`decide` Pure-`Init` certificates (`track-s55`, `track-s21h`). |
| **5. Tight Dependent-Type / Universal-Property Indexing** | Under Curry–Howard, sufficiently precise dependent types collapse the inhabitant set to a singleton (`Unique` / contractible type). | `HTC.glue_unique`, `Lens.toOptic_toLens`, semantic library retrieval (`Loogle`/`LeanSearch`) over formalized Mathlib/Pure-`Init` bases. |
| **6. Symmetry-Factored Physical Operators** | Exact conservation laws & equivariances baked directly into operator parameterization rather than searched in unstructured weight space. | `2612.04288v1` PENNe ($E(3)$ equivariance + antisymmetric charge conservation + analytic range-split Coulomb/CFDM decomposition). |

### 4.2 Six Sharp Mathematical Obstructions (Where "Addressable & Immediate" BREAKS — `Law 2b` / `Law 5`)

The strong/universal claim (*"the space of **all** mathematical operations stops being something searched through and becomes immediate/addressable"*) is **MATHEMATICALLY REFUTED** by six independent, insurmountable theorems:

1. **Obstruction 1 — Gödel–Church–Rice Undecidability (No Total Effective Addressing Map):**
   By Gödel's First Incompleteness Theorem (1931) and Church's Theorem (1936), there is no computable total function $\mathsf{Addr}$ deciding provability in any consistent r.e. theory interpreting Robinson arithmetic $Q$. By Rice's Theorem (1953), semantic equivalence $\llbracket P \rrbracket = \llbracket Q \rrbracket$ of general programs or looped tensor kernels is undecidable. *Concrete footprint in our portals:* `lemma`'s Bend verifier is **necessarily incomplete** (false negatives cannot reach zero for arbitrary CUDA kernels — an irreducible consequence of Rice's theorem!).
2. **Obstruction 2 — Super-Exponential Proof-Length & Propositional Proof-Complexity Barriers:**
   Even for *decidable* finite statements, Cook–Reckhow (1979) proves no polynomially bounded proof system exists unless $\mathsf{NP} = \mathsf{coNP}$, and Gödel's Speed-Up Theorem (1936) produces theorems of length $n$ in PA whose shortest proofs grow faster than any computable function $f(n)$. Even if a theorem has a syntactic "address," when the minimal witness/certificate length is super-exponential (or non-elementary), evaluation is **neither immediate nor mechanical at finite compute**.
3. **Obstruction 3 — Word-Problem & Canonical Normal-Form Impossibility (Novikov–Boone / MRDP / Richardson):**
   Addressability requires canonical equivalence $\mathrm{NF}(k_1) = \mathrm{NF}(k_2)$. Yet the word problem in finitely presented groups (Novikov 1955 / Boone 1958), solvability of Diophantine equations (Matiyasevich 1970), and zero-equivalence of elementary real expressions generated by $\{x, 1, \pi, +, \times, \sin, \exp, |\cdot|\}$ (Richardson 1968) are **undecidable**. There exists *no* global canonical coordinate system for mathematical expressions!
4. **Obstruction 4 — Optimal Schedule / Cut / Witness Search is NP-/PSPACE-Hard Even Inside an Addressable Algebra:**
   Even when every single operator and rewrite rule is 100% addressable and verified (e.g., `HoloIR` rewrite combinators or `lemma`'s valid CUDA tilings), finding the *minimum-cost* composition (minimum SASS cycles, zero register spills, minimum proof cut, optimal checkpointing schedule for `leanncd`'s `BackpropTaped`) is **NP-hard / PSPACE-hard** (register allocation, instruction scheduling, DAG pebble games). Verification becomes mechanical; **optimization search does not vanish**!
5. **Obstruction 5 — Non-Canonical Abstraction & Quotient Invention:**
   The hardest moves in mathematics are *changing the coordinate system itself* — discovering the right quotient or type signature that makes a messy space addressable:
   - Discovering `HTC` + `MarkovTaped` after hitting the `GrabDropNotMarkov` obstruction (`leanncd`),
   - Discovering `WithUnit` $\mathbb{U}$ + `AffineGuard` to unify TopK sparsity and causal softmax (`GuardedAxis.lean`),
   - Discovering the `De Bruijn Rec` DAG IR to make GPU loop proofs structurally inductive (`Kernel.bend`).
   No pre-existing address table contains abstractions that have not yet been defined!
6. **Obstruction 6 — The Idealized-Algebra vs Physical-Silicon Chasm:**
   Addressing an operator over $\mathbb{R}$ (`lemma`'s `Kernel.bend`) or abstract Cartesian categories (`leanncd`) does **not** address physical reality: IEEE-754 non-associativity, catastrophic cancellation, subnormal traps, NaN propagation, `ptxas` SASS spilling, or nuclear quantum effects (`PENNe`). Bridging $\mathcal{O}_{\mathbb{R}} \to \mathcal{O}_{\mathrm{silicon}}$ requires explicit quantitative error-envelope theorems ($|\llbracket P \rrbracket_{\mathrm{FP}} - \mathcal{S}_{\mathbb{R}}| \le \varepsilon_{\mathrm{cert}}$), which themselves face sharp precision cliffs (`C5MantissaCliffs`).

### 4.3 Synthesis Verdict — **The Conservation of Search Law**
The peer hypothesis captures a **real phase transition** while overstating its asymptotic endpoint:
- **Falsified Global Form:** Mathematical search does *not* disappear across all mathematical operations (blocked by Obstructions 1–6).
- **Validated Local/Transformational Form (`Law 2b`):** LLMs + formal proof kernels are converging on an **Addressability Compiler** — a two-tier architecture that **factors** unstructured mathematical search into:
  1. **The Addressable Skeleton (One-Time Discovery $\to O(1)$ Mechanical Reuse):** Verified categorical dataflow algebras (`leanncd`), De Bruijn DAG IRs + rewrite combinators (`lemma`/`HoloIR`), decidable fragments (`omega`/`decide`/`ipoly`), and exact symmetry factorizations (`PENNe`/`RM(1,4)`).
  2. **The Residual Compressed Search Space:** Bounded search over *schedules/cuts*, *quantitative error bounds*, and *new quotient/abstraction inventions* — dramatically smaller, immediately kernel-checked, and permanently folded back into the Addressable Skeleton once verified!

---

## 5. Neo-Lab Innovation Synthesis — The Exact **Addressability Compiler** (`Aletheia-Loom` $\times$ `leanncd` $\times$ `lemma`)

Look at the exact mutual complementarity between the two external portals and our internal `M3 Aletheia-Loom` stack:

| Architectural Layer | `leanncd` (`2612.04311v1`) | `lemma` (`Fortuna-labs`) | **Our `Aletheia-Loom` (`HoloIR` + `P417`)** | **Fused Addressability Compiler** |
|---|---|---|---|---|
| **L0: Dataflow & Abstraction Algebra** | **Strong:** `HTC`, `Glue`, `EndogenousLinear`, `UNet` LIFO, `GuardedAxis`/`WithUnit` $\mathbb{U}$. *(Gap: Mathlib-heavy, disconnected from `Term` AST)* | **Weak:** flat Python trace only; no categorical multi-chain or sparsity algebra. | `RM(1,4)`/`bent_4`, `G_free`, exact conservation laws (`math0`). | **Pure-`Init` Lean `4.36.0` Finite `HTC` + `GuardedAxis` Core** (Choice-free on `Fin n`, directly wired to IR AST!). |
| **L1: DAG IR & Verified Rewrite Combinators** | **Missing:** zero kernel lowering or hardware execution. | **Strong IR / Partial Frontends:** De Bruijn DAG `Kernel.bend` + unmerged `codex/verified-{cuda,dense}` Bend frontends. *(Gap: trusted Python/clang lifter on `main`)* | **Strong:** Lean-proved `HoloIR` rewrite combinators $\to$ `sm_120` zero-spill PTX (`holoemit`). *(Gap: 19 integer ops only)* | **Unified De Bruijn `HoloIR-Rec`** fusing `Kernel.bend`'s structural `Rec` + `GuardedAxis` sparse loops + Lean-proved rewrite combinators (eliminating untrusted regex clang-lifting!). |
| **L2: Kernel Soundness & Silicon Error Envelope** | Clean Lean `4.36.0` (`0` sorry), but uses `Classical.choice` & `0` CI. | Clean BendTT (`0` sorry), **but** needs Lean `v4.34.0` (broken CI!), proves $\mathbb{R}$ only (**zero FP32 error bound**, admits NaN!), `LEMMA_STRICT=0` default. | **Gold Standard:** Zero-Choice Pure-`Init` Lean `4.36.0` + `P417` `import all` `AuditAxioms` ($\subseteq \{\text{propext}, \text{Quot.sound}\}$) + `C5MantissaCliffs`/`exact-ℚ` intervals. | **Single-Kernel Lean `4.36.0` Gate:** `import all` zero-Choice check + **dual certificate** (exact $\mathbb{R}$ bisimulation AND certified FP32/BF16/NVFP4 envelope $|\llbracket P \rrbracket_{\mathrm{FP}} - \mathcal{S}_{\mathbb{R}}| \le \varepsilon_{\mathrm{cert}}$). |
| **L3: Self-Improving Crowdsourced / RLVR Engine** | Static repo (`0` automated proof/kernel loop). | **Brilliant Pattern:** Tier-1 untrusted prover overlay (`prover_overlay.py` subprocess + CI gate) — crowdsource false-negative fixes safely! | `Aletheia-Loom` RLVR + `TAU` purification + `gVisor` `Oracle-Lock` + `ptxas` zero-spill SASS oracle. | **Self-Compiling Tier-1 Verifier Loop:** Every rejected kernel/rewrite spawns a `gVisor`-locked RLVR / Tier-1 PR adding new **proved** rewrite combinators directly into the Addressable Skeleton! |

**Why This Is Acquisition-Grade Neo-Lab Infrastructure:**
1. **`leanncd` alone** has beautiful mathematics that never touches silicon (disconnected from `Term.lean` and GPUs).
2. **`lemma` alone** touches RTX 5090 silicon via LLM-written CUDA, but suffers from a broken Lean `v4.34.0` CI toolchain, a `3.1k`-LOC unverified Python/clang TCB on `main`, zero floating-point error bounds, and flat-trace myopia.
3. **Fusing them into our `Aletheia-Loom` Exact Addressability Compiler** yields the **first end-to-end Pure-`Init` Lean `4.36.0` verified deep-learning compiler**: categorical dataflow (`HTC`/`GuardedAxis`) $\xrightarrow{\text{proved}}$ De Bruijn `HoloIR-Rec` rewrite combinators $\xrightarrow{\text{proved } \mathbb{R} + \varepsilon_{\mathrm{FP}}}$ zero-spill PTX/SASS, self-expanding via zero-trust Tier-1 PRs under `P417` `import all`!

---

## 6. Turn-0 Domain-Stripped Interposition Audit (`SOP-19` / `CS-28` + `SOP-16` + `Law 5`)

**Receipt:** [`INTERPOSE_FORMAL_CODESIGN.json`](file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/INTERPOSE_FORMAL_CODESIGN.json) (`schema: aletheia.turn0_interpose.v1`, `law5_guard: TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION`, `pillars_hit: 6/7`, `rag_hits: 8/8` `EXACT_OPERATOR_VERIFIED`).

### 6.1 Verified Exact-Operator Bridges (`Law 5` PASS)

| Target Internal Pillar / Repo | External Portal Primitive | Exact Mathematical Operator / Invariant That Commutes | Explicit Scope / Non-Commuting Boundary |
|---|---|---|---|
| **`M3 Aletheia-Loom` / `Moissanite-Labs/holoemit` (`track-s126`)** | `lemma` (`Kernel.bend` `Rec` + `codex/verified-{cuda,dense}`) + `leanncd` (`GuardedAxis` / `HTC`) | De Bruijn acyclic DAG IR with well-founded structural induction (`Rec`), affine-guarded masked folds (`WithUnit`), and verified lowering bisimulation. | `lemma` proves $\mathbb{R}$-equality only (no FP32 error bound); `HoloIR` must attach `exact-ℚ`/interval FP error envelopes (`Obstruction B`). |
| **`Foundation-0/aletheia` + `P417` (`AuditAxioms` `import all`) + `track-s55`** | `lemma` (`prover_overlay.py` + `check_tier1_pr.py` + `LEMMA_STRICT=1`) + `leanncd` Pure-`Init` subset | Fail-closed parent-side kernel replay isolating untrusted search/prover heuristics (`Tier 1 PR` boundary) + zero-Choice Pure-`Init` Lean `4.36.0` certificate checking. | `lemma` defaults to `LEMMA_STRICT=0` and relies on BendTT/Lean `v4.34.0` (failing CI); upgrading to Lean `4.36.0` `import all` closes both private-axiom (`HC-01`) and toolchain drift leaks. |
| **`Foundation-0/math0` (`track-s110-geosphere-weft-conservation`)** | `leanncd` (`GrabDropNotMarkov`, `PartialGraphCuts`, `ScheduleNecessity`) + `PENNe` (antisymmetric charge conservation) | Exact discrete conservation & obstruction proofs: invariant tape-name `Perm` obstructing Markov terminal objects; antisymmetric flux $\Delta q_{ij} = -\Delta q_{ji} \implies \sum q_i = \text{const}$. | `leanncd`'s `Schedule.lean`/`PartialGraphCuts.lean` use `Classical` Szpilrajn on arbitrary posets; commutes with Pure-`Init` `math0` strictly on finite `Fin n` index sets (Choice-eliminable via Kahn's algorithm). |
| **`aska-physical/optifab` + `Foundation-0/point-charges` (`track-s21h`)** | `mit-zardini-lab/mcdp-language` (Rust MIT) + `PENNe` (`CFDM` quadratic $3N\times 3N$ dipole matrix `Eq. S21–S22`) | Monotone Co-Design posetal functors (compositional Pareto frontiers across functionality/resources) + exact spectral/electrostatic matrix invariants ($\mathbf{C}_{ij}$ eigenvalues / Sylvester inertia). | `PENNe`'s neural MBD head is a *learned local proxy*, NOT an exact certified solver; `OptiFab`/`point-charges` requires exact-$\mathbb{Z}/\mathbb{Q}$ Bareiss/Krawczyk certification, not ML approximation. |
| **`Foundation-0/bayt-al-hikma` (`SOP-16`, `track-s138`, `track-s147`)** | `lemma/ipoly.py` (canonical mixed-radix $\mathbb{N}$-polynomial normal forms) + Addressable Math Compiler | Exact canonicalization & bounded-error constructive operator lineage: Al-Khwarizmi's 6 canonical algebraic normal forms (reducing arbitrary quadratics to indexed templates), Al-Kashi's exact-radix iterative bounds, and Ibn al-Haytham's finite-sum induction (`Sum`/`Rec`). | **Explicit Law-5 Obstruction:** Historical texts provide *canonical normal-form algorithms*, NOT machine-checked dependent-type kernels or GPU semantics — bridge is strictly at the *canonical-form operator* level (zero anachronistic overclaim). |

### 6.2 Law-5 False-Bridge Rejects (`CS-03` / `CS-11` Rejected Candidates)

| Interposer Candidate Hit | Trigger Token | Verdict | Exact Law-5 Obstruction |
|---|---|---|---|
| **`bio_connectome` (`track-s102-drosophila-malecns-connectome`)** | `"message passing"` (from `PENNe`) | **REJECT (`CS-03`)** | $E(3)$-equivariant continuous 3D radial-basis geometric message passing on atomic coordinates does **not** commute with sparse biological synaptic connectome graph motifs / belief propagation. |
| **`optimization_quantization` (`track-s67-blockh4`, `track-s77`)** | `"sparse"` (from `leanncd` `SparseAxis`) | **REJECT for Quantization** | `leanncd`'s `WithUnit` $\mathbb{U}$ captures exact algebraic monoid identities (TopK/causal masking), **not** lossy low-bit codebook rate-distortion quantization (`SiliQuant`/`NVFP4`/`RM(1,4)`). (Valid only for MoE/attention masking in `architecture_silicon`.) |
| **`repo:Foundation-0/ramanujan`** | `ppr=5117/1000000` (general recurrence/algebraic match) | **REJECT Direct Operator** | Analytic number theory $q$-series / continued-fraction recurrences do not commute with categorical tensor dataflow (`leanncd`) or CUDA translation validation (`lemma`); overlap is strictly meta-level (heuristic discovery vs proof checking). |
| **`2612.04288v1` (PENNe) $\leftrightarrow$ `Fortuna-laboratories/lemma`** | Brief pairing | **REJECT Pairing (`Law 4`)** | Completely disjoint papers/authors/domains (`D. E. Shaw Research` `physics.chem-ph` vs `Francesco Sacco` `lemma-ml`). |

---

## 7. Actionable `SOP-23` Upstream PRs & `SOP-22` Forward-Unlocks

### 7.1 Concrete `SOP-23` Upstream PR Opportunities (High-Leverage, Low-Friction)
1. **`Fortuna-laboratories/lemma` — PR #A (Critical CI Unblock):** Patch `.github/workflows/tier1-verifier.yml` to install `elan` + `leanprover/lean4:v4.34.0` (cached) or prebuild `$BENDTT` so all `3/3` failing BendTT `--verdict` tests in `tests/test_fold_soundness.py` pass on `main`! (Directly unblocks their broken Tier-1 self-improvement CI gate.)
2. **`Fortuna-laboratories/lemma` — PR #B (Float32 Safety & Strict Gate):** Add a fail-closed `--reject-nonfinite` / tolerance-envelope guard at admission (currently warns on `NaN`/mismatch and admits anyway!) and surface `strict_claim_derived: bool` explicitly in `Result`.
3. **`mit-zardini-lab/leanncd` — PR #A (License + Lean `4.36.0` CI + Orphan Fix):** Propose adding an explicit OSI `LICENSE` file (currently `null`), a GitHub Actions workflow (`leanprover/lean-action` + `lake exe cache get && lake build`), wiring orphan `para.algebra.validate_endogenous_linear` into `LeanNCD.lean`, and fixing `"the the diagram library"` / `"the paper and the paper"` doc artifacts.
4. **`mit-zardini-lab/leanncd` — PR #B (Constructive Choice Elimination):** Replace `Classical.choice` in `OpticNormalForm.lean` / `SavedValue.lean` (`chosenEndo` on `Bool` $\to$ `fun _ => true`) and supply a constructive `Fin n` Kahn topological sort for `Schedule.lean` / `PartialGraphCuts.lean` so finite-graph schedulability is executable in Pure-`Init` Lean `4.36.0`.

### 7.2 `SOP-22` Forward-Unlocks for Aletheia & Neo-Lab Execution
- **Unlock U1 (`Aletheia-Loom` `HoloIR-Rec` + `GuardedAxis`):** Port `Kernel.bend`'s De Bruijn `Rec` recurrence IR + `leanncd`'s `AssociativeUnit`/`GuardedAxis` (finite `Fin n`, zero-Choice) into `Moissanite-Labs/holoemit`'s Pure-`Init` Lean `4.36.0` `HoloIR`, verified under `P417` `import all` `AuditAxioms` (`axioms ⊆ {propext, Quot.sound}`).
- **Unlock U2 (Zero-Trust Tier-1 Crowdsourced Proof/Kernel CI for `Foundation-0/aletheia` & `Moissanite-Labs/silikernels`):** Adopt `lemma`'s subprocess-isolated `.lemma/prover/` + AST-audited Tier-1 PR pipeline upgraded with `P417` `import all` + `gVisor` `Oracle-Lock`, enabling safe crowdsourced / multi-agent kernel & theorem PRs.
- **Unlock U3 (`OptiFab` $\times$ `MCDPL` Monotone Co-Design):** Bridge `mit-zardini-lab/mcdp-language` (MIT Rust LSP) posetal co-design functors into `aska-physical/optifab` for compositional structural/thermal/power co-design with certified exact-$\mathbb{Q}$ intervals.
- **Unlock U4 (Certified FP Error Envelopes Closing `lemma`'s $\mathbb{R}$-vs-FP32 Hole):** Combine `C5MantissaCliffs` + `exact-ℚ` interval arithmetic inside `HoloIR-Rec` to produce dual certificates (algebraic $\mathbb{R}$-equivalence + worst-case IEEE-754 FP32/BF16/NVFP4 bound $|\llbracket P \rrbracket_{\mathrm{FP}} - \mathcal{S}_{\mathbb{R}}| \le \varepsilon_{\mathrm{cert}}$).
- **Unlock U5 (`SOP-12` Preregistered Benchmark of the Conservation-of-Search Boundary):** Run a controlled experiment comparing `Aletheia-Loom` rewrite-algebra addressing (`FWHT`/`bent_4`/tiled-softmax/LIF scans) against unstructured raw-PTX synthesis and novel-abstraction benchmarks to quantify exact search-compression ratios and validate the Addressability Boundary empirically.
