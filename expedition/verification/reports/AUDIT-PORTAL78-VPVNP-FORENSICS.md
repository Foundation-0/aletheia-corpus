# AUDIT-PORTAL78-VPVNP-FORENSICS — Independent Trust-Boundary, Lean 4 Static Scanner, Statement-Fidelity & Appendix-Q Forensic Audit of Portal 78 (`VP != VNP`)

- **Audit Track:** `TRACK S75-FORENSICS` (independent clean-room forensic verification; twin mechanism audit owned separately in `track-s75-vp-vnp-formal-audit/`)
- **Target Repository:** `https://github.com/anthropics/formal-math` (`vp-vnp/` subdirectory; PR `#51`, *"VP != VNP over every field"*)
- **Pinned Commit Audited:** `11b6c7e3c927df2658f513b6b68ea7f8929c62c5` (`2026-11-23T13:43:48-08:00`)
- **Pinned Toolchain / Mathlib:** `leanprover/lean4:v4.33.1` / `leanprover-community/mathlib4 @ 0df444a360eaa60ab8c11dca51a86af692955474`
- **Local Verification Status (Honest Classification):** `static_forensic_audit` (`uncompiled_source` locally — host system pins `leanprover/lean4:v4.36.0`; no local Lean `4.33.1` / Mathlib compilation was executed). Full from-scratch kernel and `nanoda` verification is corroborated via live read-only GitHub Actions CI receipt (`check-run #45272623486`, `completed / success`, `21m41s`, `event=push`).
- **Headline Forensic Verdict:** **`TRUST-BOUNDARY & STATEMENT-FIDELITY SOUND (STATIC FORENSIC AUDIT; ZERO KERNEL/AXIOM/SCANNER BYPASSES; UNCOMPILED LOCALLY, CORROBORATED BY LIVE CI NANODA RECEIPT — SUBJECT TO EXPLICIT SCOPE CAVEATS IN §4–§6)`**

---

## 1. Repository Inventory & Cryptographic Manifest

Inspection of a clean read-only shallow clone of `anthropics/formal-math @ 11b6c7e3` (`vp-vnp/` subtree) yields **333 total files**, including **324 `.lean` files totaling 72,932 lines**:

| Subtree | `.lean` Files | Lines | Role |
|---|---:|---:|---|
| `(root)` | 4 | 215 | `Statement.lean` (98L), `Challenge.lean` (33L), `Solution.lean` (55L), `Paper.lean` (29L) |
| `NS1/` | 29 | 7,308 | Nullstellensatz / algebraic-closure transfer library |
| `Nc/` | 236 | 46,094 | Core complexity, circuit, tower, universal evaluator, HC/Perm library |
| `Ov/` | 11 | 1,855 | Tensor / spectral-point core (`Ten`, `Spec`) |
| `Paper/` | 43 | 17,448 | Paper-aligned theorem interface (`Paper.*`, 24 root imports in `Paper.lean`) |
| `scripts/` | 1 | 12 | `scripts/PrintAxioms.lean` (`#print axioms` for all 5 `Solution.*` theorems) |
| **Total** | **324** | **72,932** | Plus `paper.pdf`, `comparator.json`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `README.md`, `LICENSE`, `NOTICE`, `.gitignore` |

Trust-critical file fingerprints (SHA-256 prefix, byte length, line count):

| File (`vp-vnp/...`) | Bytes | Lines | SHA-256 (16-hex) |
|---|---:|---:|---|
| `Statement.lean` | 4,837 | 98 | `f090345dafa13c76` |
| `Challenge.lean` | 859 | 33 | `808337bc2f4bc2a6` |
| `Solution.lean` | 2,170 | 55 | `97bdfbf83eb1f84b` |
| `Paper.lean` | 662 | 29 | `91e5df3888661e1f` |
| `scripts/PrintAxioms.lean` | 377 | 12 | `de62909ab66c165b` |
| `comparator.json` | 391 | 18 | `e52c3c8a04ee33f7` |
| `lakefile.toml` | 459 | 31 | `48059b78ff6f9ebd` |
| `lake-manifest.json` | 3,157 | 96 | `e802752382ed2edd` |
| `lean-toolchain` | 25 | 1 | `3aac669c7a910ec2` |
| `paper.pdf` | 1,023,554 | — | `882f5eefb1e067cc` |

---

## 2. `aletheia#34` R9 11-Class Lean 4 Static Scanner & Deep Beyond-R9 Forensics

### 2.1 `aletheia#34` R9 (`e06992dd`) Static Audit Across All `324/324` `.lean` Files

Running `aletheia.audit_check.audit_lean4_directory` (`publish/aletheia-fix-lean-gates-v2 @ e06992dd`, R9 11-class Lean 4 static soundness scanner) over the entire `vp-vnp/` tree produced:

- **Files scanned:** `324 / 324` (`72,932` lines).
- **Non-`Init` imports (`LEAN4_NON_INIT_IMPORT`):** `562` hits across `324` files — expected and benign because `vp-vnp` is a multi-module Lake + Mathlib project (the R9 `LEAN4_NON_INIT_IMPORT` gate targets standalone `Init`-only verification artifacts).
- **Soundness findings across all `323/323` non-`Challenge.lean` files (`72,899` lines):** **`0` findings**.
- **Soundness findings in `Challenge.lean` (`33` lines):** **`5` `LEAN4_SORRY`** hits (`L18, L21, L24, L27, L31`) — the five intentional stub placeholders (`mainTheorem`, `mainTheoremApprox`, `separation`, `separationClosure`, `permanent_over_real`) required as Comparator's specification file. Verified via tree-wide import grep that **zero files import `Challenge`**.
- **Zero-hit soundness classes (`0 / 324` files):**
  - `admit`, `sorryAx`, `mkSorry` (`0`)
  - custom `axiom` declarations (`0`)
  - `unsafe` / `partial` declarations (`0`)
  - `native_decide`, `decide +native`, `Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.trustCompiler` (`0`)
  - `@[extern]`, `@[implemented_by]`, `@[csimp]` (`0`)
  - `debug.byAsSorry`, `debug.proofAsSorry`, `debug.terminalTacticsAsSorry`, `debug.skipKernelTC` (`0`)
  - `#eval`, `#reduce`, `#exit`, `initialize`, `builtin_initialize`, `run_cmd` (`0`)
- **Informational notices (`LEAN4_EXISTS_IMPLICATION_NOTICE`):** `17` hits across `15` internal files (`Nc/Dl/{Bd2,DealThm,Does,Phases}.lean`, `Nc/Grp/SumSim.lean`, `Nc/SlpCalc.lean`, `Nc/Sort/Runs.lean`, `Nc/Tower/Inst.lean`, `Nc/Uni/{Exist,SortU}.lean`, `Ov/Core/Basic.lean`, `Paper/{Flat,LowDegChains,Rate,Tree}.lean`). All 17 lines were inspected verbatim and confirmed benign internal lemma/hypothesis patterns (e.g., Skolemized witnesses on inhabited types, `↔ ∃ v, ...` equivalences, and inductive hypothesis clauses); **none** appear in `Statement.lean`, `Challenge.lean`, or `Solution.lean`.

### 2.2 Beyond-R9 Deep Forensic Scan (Options, Macros, Attributes, Shadowing)

| Forensic Surface | Observed Inventory Across `324` Files | Assessment |
|---|---|---|
| `set_option` (`238` total) | `linter.unusedSectionVars` (196), `linter.unusedSimpArgs` (19), `maxHeartbeats` (16), `synthInstance.maxSize` (5), `exponentiation.threshold` (1), `linter.unusedTactic` (1) | **CLEAN** — linter/resource knobs only; zero `debug.*`, `compiler.*`, or kernel bypass flags |
| Metaprogramming / syntax (`macro`, `elab`, `syntax`, `notation`, `infix`/`prefix`/`postfix`, `opaque`) | **1 total hit:** `Paper/Identity.lean:246`: `local macro "entries" : tactic => \`(tactic\| simp only [...])` | **CLEAN** — single local `simp only` shorthand; zero `elab`, `syntax`, `notation`, or `opaque` |
| Attributes (`@[...]` / `attribute [...]`) | `simp` (27), `instance` (8), `reducible` (1), `-instance` (1) | **CLEAN** — zero compiler/FFI/override attributes |
| `lakefile.toml` compiler options | `[leanOptions] autoImplicit = false` | **STRONG** — blocks silent auto-bound variable/universe generalization bugs |
| `namespace Statement` shadowing | Sole occurrence is `Statement.lean:18` | **CLEAN** — zero re-opening or shadowing of `Statement.*` anywhere |

---

## 3. Trust-Boundary, Dependency Pinning, `comparator`/`nanoda` & CI Pipeline Audit

### 3.1 Dependency Supply Chain (`lake-manifest.json`)

Every package in `lake-manifest.json` is pinned to an exact 40-hex commit SHA under `leanprover-community` or `leanprover` (zero forked/custom Mathlib or unofficial registries):

- `mathlib`: `leanprover-community/mathlib4 @ 0df444a360eaa60ab8c11dca51a86af692955474` (verified upstream commit dated `2026-08-21T12:04:53Z`, *"chore: bump toolchain to v4.33.1"*)
- `batteries @ 4488d40d...`, `aesop @ 3448c0bc...`, `Qq @ 92c15be1...`, `plausible @ b7eb3304...`, `proofwidgets @ 4be2e3d5...`, `importGraph @ 16f02aa7...`, `LeanSearchClient @ 5f4d51b8...`, `Cli @ 6130a478...`

### 3.2 `comparator.json`, `scripts/PrintAxioms.lean` & CI Hardening

- **`comparator.json`:** Specifies `challenge_module = "Challenge"`, `solution_module = "Solution"`, all **5/5** claimed theorems (`Solution.mainTheorem`, `Solution.mainTheoremApprox`, `Solution.separation`, `Solution.separationClosure`, `Solution.permanent_over_real`), `definition_names = []`, `permitted_axioms = ["propext", "Quot.sound", "Classical.choice"]`, and `enable_nanoda = true`.
- **Why `definition_names = []` is safe here:** Both `Challenge.lean` (`L6: import Statement`) and `Solution.lean` (`L6: import Statement`) import the exact same `Statement` module, which imports only `Mathlib`. Because no definitions are redefined inside `Challenge.lean` or `Solution.lean` for the theorem statements, every `Statement.*` symbol in all 5 theorem types resolves to identical shared environment constants; Comparator verifies exact type compatibility of all 5 theorems, checks axiom dependencies against `{propext, Quot.sound, Classical.choice}`, and re-typechecks exported proofs in both the Lean 4 kernel and the independent Rust kernel checker `nanoda`.
- **`scripts/PrintAxioms.lean`:** Imports `Solution` and runs `#print axioms` on all **5/5** `Solution.*` theorems.
- **CI Script & Workflow Audit (`.github/workflows/lean-projects.yml`, `.github/scripts/comparator-check.sh`):**
  - Enforces `enable_nanoda = true` and `permitted_axioms ⊆ {propext, Quot.sound, Classical.choice}`.
  - Pins checker tooling to exact SHAs: `comparator @ 57567492`, `nanoda_lib @ 68d5ca9d`, `landrun @ 811cfff5`, and SHA-256-verified `elan v4.2.3`.
  - On `push` to `main`, skips `.lake/build` cache restoration (full clean build) and fails CI on any `declaration uses 'sorry'` outside `Challenge.lean`.
- **Live CI Receipt (read-only `gh api` query on `11b6c7e3`):**
  - Check-run `verify (vp-vnp)` (`#45272623486`, `event=push`): **`status = completed`, `conclusion = success`**, runtime **`21m41s`** (`2026-11-23T21:44:02Z` -> `2026-11-23T22:05:43Z`).

---

## 4. Line-by-Line Statement-Fidelity Audit (`Statement.lean` & `Solution.lean`)

Every definition and theorem in `Statement.lean` (98 lines) and its bridge in `Solution.lean` (55 lines) was audited against textbook algebraic complexity definitions (Valiant 1979, Bürgisser 2000/2004, Mulmuley–Sohoni GCT) and checked for vacuity, hidden hypotheses, or semantic drift:

| Symbol (`Statement.lean`) | Formal Definition Summary | Fidelity Verdict & Exact Nuances |
|---|---|---|
| `Computes` (`L23–27`) | Straight-line sequence `l : ℕ → MvPolynomial V R` of length `< s`; each step is `X v`, `C a` (`a : R`), `l i + l j`, or `l i * l j` (`i, j < k`); `∃ k < s, l k = f` | **FAITHFUL (division-free Valiant model).** Counts input variables and constants as gates (`≤ s`; differs from non-leaf gate count by at most a factor `≤ 3`, irrelevant to superpolynomial bounds). **Caveat:** Explicitly division-free; Strassen's (1973) division-elimination theorem is not formalized (over infinite fields, divisions do not change `VP` for poly-degree families; over finite fields, division-free is the standard formal model). |
| `perm` (`L30–31`) | `∑ σ : Equiv.Perm (Fin m), ∏ i, X (σ i, i)` | **FAITHFUL.** Matches Mathlib's `Matrix.permanent` (transpose of `∏ i, X (i, σ i)` written in paper §1; algebraically identical via bijection `σ ↦ σ⁻¹`, explicitly disclosed in Appendix Q). |
| `hc` (`L35–36`) | `∑ σ : Equiv.Perm (Fin m) with σ.IsCycleOn Set.univ, ∏ i, X (i, σ i)` | **FAITHFUL for `m ≥ 2`; small-`m` convention noted.** For `m ≥ 2`, `σ.IsCycleOn Set.univ` picks out exactly the `(m - 1)!` single Hamiltonian `m`-cycles (`Nc/Hc/Vnp.lean:51–90`). At `m = 0`, `1 : Perm (Fin 0)` vacuously satisfies `IsCycleOn Set.univ`, so `hc F 0 = 1` (disclosed in Appendix Q); at `m = 1`, `hc F 1 = X (0, 0)` (1-cycle self-loop). **Non-vacuity verified:** `Paper/Fields.lean:102` and `Paper/Approximate.lean:286` set `m₀ = M₁ + M₂ + 2 ≥ 2`, so lower-bound quantifiers never evaluate at `m ∈ {0, 1}`. |
| `Beyond` (`L39`) | `(m : ℝ) ^ (c * Real.logb 2 m ^ (1 / 3 : ℝ)) < s` | **FAITHFUL.** Strictly superpolynomial in `m` for any `c > 0` (formally proved in `Paper/Fields.lean:113–128`, `exists_beyond_poly`). Explicit universal constant instantiated in `Paper/Fields.lean:87` & `Paper/Approximate.lean:295`: `c = 1 / 1600^2 = 1 / 2,560,000` (field- and characteristic-independent). |
| `MainTheorem` (`L44–46`) & `permanent_over_real` (`Challenge.lean:29–30`) | `∃ c > 0, ∀ p : ℕ, ∃ m₀ : ℕ, ∀ (F : Type u) [Field F] [CharP F p], ∀ m ≥ m₀, ∀ s, (Computes (hc F m) s → Beyond c m s) ∧ (p ≠ 2 → Computes (perm F m) s → Beyond c m s)` | **FAITHFUL with two important quantifier caveats:** (1) `m₀ = m₀(p)` depends on characteristic `p` (uniform across all fields of the same characteristic `p` via Nullstellensatz transfer `lem_transfer` to an algebraically closed field, NOT uniform across all `p`), and is **non-effective** (`Classical.choice` + Mathlib `hyperfilter` in `thm_alt`). This does **not** weaken `Separation` (which fixes `F` first). (2) Composite `p` (`p ≠ 0 ∧ ¬ p.Prime`) is vacuously handled because `[Field F] [CharP F p]` is uninhabited (`Solution.lean:29–31`); `p ≠ 2` for `perm` is mathematically necessary since `perm = det ∈ VP` in char `2`, while `hc` holds in all characteristics including `p = 2`. |
| `Approximates` (`L53–55`) & `MainTheoremApprox` (`L58–60`) | `∃ q : MvPolynomial V (LaurentSeries F), Computes q s ∧ ∀ d (i ≤ 0), (coeff d q).coeff i = if i = 0 then coeff d f else 0` | **FAITHFUL (algebraic Laurent-series border complexity).** Uses `LaurentSeries F` (`F((ε))`, Mathlib `HahnSeries ℤ F`). **Caveat:** Over algebraically closed fields (`ℂ`, algebraic closures of `𝔽_p`), Laurent-series approximation coincides with Zariski-closure border complexity (Alder 1984, Bürgisser 2004 — external, not formalized). Over non-algebraically-closed fields (`ℝ`, `ℚ`, finite fields), `Approximates` captures algebraic `F((ε))`-border complexity (distinct from arbitrary Euclidean-topology limits over `ℝ`; note `lem_transfer_approx` proves the lower bound even against circuits over the algebraic closure's Laurent series). |
| `Family`, `VP`, `VPBar`, `VNP` (`L65–90`) | `Family.vars : ℕ → Type` (universe `0`, `Fintype`), `F : Type u`; `VP` bounds `#vars`, `totalDegree`, and `Computes` size by `n^a + a`; `VPBar` swaps `Computes` for `Approximates`; `VNP` sums `g n (x, e)` over `e : Fin (r n) → Bool` with `g ∈ VP F` | **FAITHFUL.** Universe-polymorphic in `F : Type u`; `+ a` cleanly handles `n = 0` without vacuity; requiring `{vars := f.vars n ⊕ Fin (r n), poly := g} ∈ VP F` automatically enforces polynomial witness length `r n ≤ n^a + a`. Exact textbook Valiant 1979 definitions. |
| `Separation` (`L93`) | `∀ (F : Type u) [Field F], VP F ⊂ VNP F` | **FAITHFUL (strict inclusion).** Proves BOTH `VP F ⊆ VNP F` (`vp_subset_vnp`) and `¬ VNP F ⊆ VP F` (via `hc_mem_VNP` + `thm_allfields` + `exists_beyond_poly`). |
| `SeparationClosure` (`L96`) | `∀ (F : Type u) [Field F], ¬ VNP F ⊆ VPBar F` | **FAITHFUL & MATHEMATICALLY PRECISE.** Correctly omits `VPBar F ⊆ VNP F`, which remains an **open conjecture** in algebraic complexity theory (Bürgisser 2004 / Mulmuley–Sohoni). |

**`Solution.lean` Definitional Alignment Check:** Verified verbatim that `Solution.toNc` / `Solution.ofNc` (`Solution.lean:20–23`) are trivial field-rename bijections (`vars` <-> `X`) between `Statement.Family` and `Nc.Family`, and that `Statement.{Computes, Approximates, perm, hc, VP, VPBar, VNP}` match `Nc.{Computes, Approximates, genPerm, genHC, VP, VNP}` and `Paper.VPBar` definitionally (confirmed by `Solution.lean:26–53` closing all 5 theorems without auxiliary conversion lemmas).

---

## 5. Paper Section 3, Appendix Q & Table 3 Cross-Check

1. **Paper Section 3 vs `Statement.lean`:** Token-by-token comparison of `paper.pdf` Section 3 (extracted via `pdftotext`) against `Statement.lean` lines `6–98` (stripping the 5-line Apache-2.0 header) yields **`1,012 / 1,012` matching tokens**. Every difference observed in raw `pdftotext` output is purely PDF font/glyph extraction (`ℕ`->`N`, `σ`->`𝜎`, `≠`->`̸=`, `∏` kerning, page footers); **zero semantic or syntactic discrepancies** exist between the printed paper statement file and `Statement.lean`.
2. **Appendix Q Table 3 Declaration Coverage:** All **`87 / 87`** distinct `Paper.*` Lean declarations listed in Table 3 exist in the repository:
   - `86` are declared directly inside `vp-vnp/Paper/*.lean`.
   - `1` (`Paper.prop_tower_representatives`) is declared via `theorem _root_.Paper.prop_tower_representatives` in `Nc/Tower/Inst.lean:422` and cross-referenced in `Paper/Tower.lean:24`.
3. **Explicitly Unformalized Paper Items (Confirmed against Appendix Q §Q.3):**
   - `Remark N.6` (determinantal complexity `dc(PERM_m)` / `dc(HC_m)`) is **not formalized** in Lean and does **not** appear in `Statement.lean`.
   - Also unformalized (and cleanly disclosed in Appendix Q): the flattening-rank example after Definition A.1, the remarks after Theorem D.2, limit-existence of `r` in Proposition A.5, and the factor-of-3 comparison between gate-counting conventions in §1.
4. **Disclosed Human Review Status:** Appendix Q §Q.1 candidly reports that statement fidelity was previously judged only by AI readers and that no human mathematician had yet reviewed the development, `Statement.lean`, or the proofs.

---

## 6. Irreducible Trust Base & Remaining Verification Obligations

Even after passing static forensics and CI `comparator` + `nanoda` verification, accepting the mathematical claim rests on three explicitly bounded obligations:

1. **Kernel & Verifier Toolchain TCB:** Soundness of Lean `4.33.1`, the independent Rust checker `nanoda_lib @ 68d5ca9d`, `comparator @ 57567492` (`landrun @ 811cfff5`), and GitHub Actions execution integrity for run `#45272623486`.
2. **Mathlib Definition Fidelity (`0df444a3`):** Correctness of Mathlib's foundational definitions invoked by `Statement.lean` (`MvPolynomial`, `Equiv.Perm.IsCycleOn`, `LaurentSeries` / `HahnSeries`, `Real.logb`, `Real.rpow`, `Field`, `CharP`, `Fintype.card`).
3. **Independent Local Re-Compilation (Optional Follow-Up):** Because this audit ran on a host pinned to Lean `4.36.0` and did not locally build Lean `4.33.1` + Mathlib, full zero-CI-trust local reproducibility would additionally require an isolated Lean `4.33.1` container executing `lake build`, `lake env lean scripts/PrintAxioms.lean`, and `comparator` with `nanoda` against pinned commit `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`.
