# Retroactive Palomar Registry Audit (`EXP-PALOMAR-RETRO-SUBQ-4M-1`)

**Experiment ID:** `EXP-PALOMAR-RETRO-SUBQ-4M-1`  
**Audit Date:** `2026-12-15` (UTC)  
**Primary Long-Context Auditor:** `opencode/subq-savant-1.4-free` (4M-token context window; strict `--read-only`, `$0.0000` cloud, `H4` 0-Claude, `CUDA_VISIBLE_DEVICES=""`)  
**Independent Forensic Verifier:** Live GitHub + raw `.lean` AST/source audit across all Tier-1, borderline, and freshly updated PR candidates (Step 4)  
**Privacy & Scope:** `PRIV=0` — **484** non-blocklisted public repositories enumerated across 6 public organizations (`Foundation-0`, `Moissanite-Labs`, `aska-physical`, `siliconcordat`, `Proven-Commons`, `ahrazzle`); **48** external-author forks excluded from original-work attribution; **47** flagship public repositories shallow-cloned (`1,129` `.lean` files on `main`) plus **98** open PR git refs fetched (`refs/pr/<N>`). Zero private repositories are inspected or cited anywhere.

---

## 0. Audit Telemetry & Independent Forensic Reconciliation Ledger

### 0.1 `subq-savant-1.4-free` Run Metrics (`$0.0000`)

| Metric | Verified Value |
|---|---:|
| Corpus pack ingested (`0` truncations, `0` skips) | **54** documents (`MANIFEST.md`, `PALOMAR_AGENT_GUIDE_SPEC.md`, 52 chunks `<= 45 KiB`) |
| Pack size | **9,080** lines / **~2.00 MB** / **~501K** tokens |
| `subq-savant-1.4-free` exit status & wall time | `rc=0`, `834.8s` (`13m 55s`), `homing=CONVERGING (+0.83)` |
| Peak context / reasoning / output tokens | **798,259** peak ctx / **50,770** reasoning / **29,961** output |
| Cloud cost | **`$0.0000`** |
| Raw model output | `487` lines / `83,418` bytes across all 7 required sections |

### 0.2 Independent Step-4 Live Forensic Verification Findings (Critical Corrections)

Every candidate proposed by `subq-savant-1.4-free` — plus freshly merged/updated PRs and previously unreviewed high-signal PRs — was audited directly against live GitHub (`gh repo view`, `gh pr view`) and raw `.lean` source files (`VerifyAxioms.lean`, headline `theorem` signatures, `sorry`/`native_decide`/`axiom`/`module` counts). This forensic pass resolved **every** truncated SHA, count discrepancy, and Statement-Alignment risk:

| # | Live Forensic Catch | Raw `subq-savant` Entry | Verified Ground Truth (Live GitHub + `.lean` Source) | Action Taken |
|---:|---|---|---|---|
| 1 | **`math0#112` Major Live Upgrade (`WeierstrassPadic.lean`)** | `c4fb241ef9bf`, 7 files, 55 `#print` thms | Live head updated to **`98cc62adb0882405243905c843f5a41dd55a0dab`** (`OPEN`): now **8 Lean files**, **19,084 L** (max file `WeierstrassPadic.lean` = `8,247 L < 10,000 L`), **670 pub + 453 priv = 1,123 thms**, **107 `#print axioms`** (`[]`/`[propext]`), adding Weierstrass–Eisenstein exponential identity + all-primes $p \ge 5$ mod-$p^2$ cusp-form congruence + composite $k=21$ counterexample. | Upgraded & anchored as **Tier 1 #1** (`PQ-01`). |
| 2 | **Statement-Alignment Catch: `point-charges#40` (Maxwell `n=4`)** | Ranked Tier 1 #8 ("Exact Global Count of 11 Equilibria") | Live `.lean` audit of `MaxwellN4GlobalExclusion.lean` (`16` pub + `30` priv = `46` thms) and `PointChargesExactCert.lean` (`22` pub + `10` priv = `32` thms) proves **Lean only certifies 16 abstract soundness lemmas** (`separatingPlane`, `octreeCover`, `inverseFifthBounds`, `morse`) + box disjointness (`t19`). The 26,241-node octree exclusion and Krawczyk root uniqueness ran in **C/Python**, NOT inside Lean. | **Downgraded Tier 1 → Tier 3 (`PQ-T3-01`)** to prevent Statement-Alignment rejection. |
| 3 | **Statement-Alignment Catch: `ground0#51` (`LatticeKissing10D.lean`)** | Ranked Tier 1 #11 ("10D Kissing Number $\kappa^*(B^{10})=336$") | Live `.lean` audit (`33` pub + `76` priv = `109` thms, `33` `#print`, **MERGED** `5c05b8c8...`) proves unconditional `Λ10 >= 336` (`lambda10_kissing_lower_bound_336`), quartic Gram-PSD (`P4_gram_sum_nonneg`, `lemma610_unconditional_psd`), Bernstein positivity (`Fh_pos_on_2_3/3_4`), and **new general-$d$ Farkas obstructions (`d >= 10, d >= 18`)**, but `thm14_coset_aggregation` takes `hGpos` as a hypothesis rather than proving full $\kappa^*(B^{10}) \le 336$ from an arbitrary 10D lattice. | **Reframed honestly & moved Tier 1 → Tier 2 (`PQ-12`) + Group G4**. |
| 4 | **Statement-Alignment Catch: `ground0#50` (`KissingD17To23.lean`)** | Ranked Tier 1 #12 ("`d=3..24` Atlas with `d=23 <= 128,095`") | Live `.lean` audit (`81` pub + `112` priv = `193` thms, **MERGED** `627d8b1a...`) proves exact polynomial nonpositivity `delsarte_nonpos_on_interval_d17..d23` on `[-1, 1/2]` unconditionally, **but** `delsarte_kissing_bound_d17..d23` takes Schoenberg positivity (`hpsd`) and `hoff : sOff <= 0` as **hypotheses** (does not prove Schoenberg's theorem for spherical codes in Lean). | **Moved Tier 1 → Tier 2 (`PQ-13`) + Group G4** (pair with Mathlib Schoenberg PSD for unconditional Tier 1). |
| 5 | **Scope Tightening: `Moissanite-Labs/hone#7` (`SphereCoveringS3.lean`)** | Described as "Universal $S^3$ minimax for F4 AND 600-cell saturating Coxeter–Few–Rogers" | Live `.lean` audit (`main@14b99ef6...`, **MERGED** `06d7723e...`; `215` pub + `40` priv = `255` thms across 10 files, `36` in `SphereCoveringS3.lean`, `116` `#print` — resolving 36/255/116!) confirms `f4_chamber_exact_minimax_universal` IS universally proved over the entire $F_4$ Weyl chamber, while `cell600_tetrahedral_deep_hole_zsqrt5` computes the exact deep-hole constant `(7+3√5)/16` at one tetrahedral facet (not full-$S^3$ 600-cell minimax or CFR). | Retained as **Tier 1 #10 (`PQ-10`)** with exact scope (extract `SphereCoveringS3.lean` only; drop ML/RoPE/byte-footprint modules). |
| 6 | **Hidden Tier-1 Gem Promoted: `Foundation-0/math0#87` (`graph-rayleigh-lean`)** | Omitted from Tier 1/2/3 | Live `.lean` audit (`OPEN`, `98292fa17a0d0e57df74aa8ce0fc21324f896edf`, 14 modular files `<= 409 L`, `55` `#print axioms`, Pure-`Init` `v4.36.0`, **ZERO `RatQ`/`CReal` — pure `Int`/`Nat`**): proves `Feasible m n A B D F ↔ Realized m n A B D F` (`classification`), `four_vertex_reduction`, `one_interior_exact`, `four_vertex_threshold` (4 vertices universally suffice; 3 provably fail). | **Promoted to Tier 1 #4 (`PQ-04`)** — zero-bridge exact iff theorem! |
| 7 | **Hidden Tier-1 Gem Promoted: `Foundation-0/math0#101` (`GeneralQIncidenceMatroidCert.lean`)** | Omitted from Tier 1/2/3 | Live `.lean` audit (`OPEN`, `d8058dd880f5cd42118d42eb3992aab1f19489be`, 1 file `1,796 L`, **`prelude` Pure-`Init` `v4.36.0`**, **197 public thms, ALL literal `[]` zero axioms!**): proves `generalGap`, `generalMixing` (general-$q$ projective incidence expander mixing), `frameMod`, `pappusInt`, `fano`/`nonFano`/`directSumObstruction`/`nonPappus` characteristic obstructions. | **Promoted to Tier 1 #11 (`PQ-11`)** — zero-bridge, literal `[]`! |
| 8 | **Evaluated Uncovered PRs: `continuum#65/#64/#63` (2D Yang–Mills & Quantum Bootstrap)** | Omitted from Tier 1/2/3 | Live `.lean` audit of `#65` (`3cb2ccc4...`, `25` pub + `38` priv = `63` thms), `#64` (`7a3ae8be...`, `18` pub), `#63` (`7ba67e6d...`, `14` pub) shows Lean proves abstract finite-matrix soundness lemmas (Temple–Kato, Weyl rank-1/2 deflation, parity decoupling, Gershgorin DD, KMS contraction, Hankel 2x2/3x3 Sylvester) while the 2D YM / instanton SDP numbers ran in C/Python. | Placed honestly in **Tier 3 (`PQ-T3-02`)** + **G7/G8** (never pitch as a Lean proof of 2D YM mass gap). |
| 9 | **PR States, Deduplication & Org Fixes** | `math0#106`, `ground0#50/#51`, `hone#7` listed as open PRs; `math0#102` listed as merged; `pi-packing-covering` duplicated in T1 #5 & T2 #1; `fibral-rigidity` listed under `Foundation-0` | Verified live on GitHub: `math0#106`, `ground0#50`, `ground0#51`, `point-charges#40`, `hone#7` are **MERGED** on `main`; `math0#102` is **OPEN** (`c9aa5564...`); deduplicated `pi-packing-covering` cleanly to Tier 1 only; corrected `aska-physical/fibral-rigidity`. | All fixed below and in `cartography/PALOMAR_SUBMISSION_QUEUE.md`. |
| 10 | **Count Reconciliations & `math0/catalog.json` Non-OEIS Audit** | Unresolved count mismatches (`46/16`, `36/255/116`, `353/401`, `203/185`, `55/663`); `math0` non-OEIS entries grouped generically | Reconciled every count to exact `(public, private, #print axioms)` triples from live source; extracted all **43 non-OEIS `math0/catalog.json` entries** (`v4.33.1`, including Blekherman–Teitler `arXiv:0805.3777`, Gowers–Long `arXiv:1609.08688`, Poisson conjecture dim 3, Erdős–Wetzel, Goodman–Goodman, Erdős–Hajnal, Bugeaud `p`-adic Littlewood) as a dedicated high-value Mathlib-upgrade backlog in Tier 3; audited all **18** new packages in `ground0#52` Wave-2 (`5865e3bf...`, `+750` pub thms). | Fully documented in Sections 2–7. |

---

## 1. Exact Palomar Registry Eligibility Criteria (`T^0`) & Systemic Blockers

### 1.1 Hard Technical & Editorial Contract (Verified from `palomar-registry.org`, `PalomarPolicy`, & `PalomarSubmission@e54accd4...`)

1. **Mandatory Notability Floor (`notability >= 4`):** Submissions scoring `< 4` are immediately `rejected` and review terminates. Clearing `>= 4` requires BOTH:
   - *(Test 1)* The mathematical content plausibly warrants a research paper or serious research note (novelty is not strictly required — landmark first formalizations of published theorems clear `>= 4`, while routine lemmas, manufactured definitions, engineering/CUDA/PTX/SOP proofs, and uncompared famous-conjecture claims fail).
   - *(Test 2)* A concrete research area and a plausible mathematician in a research department would care about the formalized statement.
2. **Lean Toolchain Window:** Minimum `v4.35.0-rc2`; Verso supported rendering window `["v4.35.0", "v4.36.0", "v4.37.0-rc1", "v4.37.0-rc2"]`. Our Pure-`Init` Lean **`v4.36.0`** stack sits squarely in the ideal window (zero external deps, instant CI, `trust_level: high`). Legacy `Foundation-0/math0` catalog (`v4.33.1`) and `point-charges/formal` (`v4.18.0`) are below minimum.
3. **`module` Header & 10,000-Line Cap (CRITICAL):** EVERY regular `.lean` file in a submitted repository (even unused files!) MUST begin with `module` (only `--`/`/-` comments permitted before `module`; `/-!` docstrings must appear after `module`) and contain `<= 10,000` physical lines. Consequently, **monorepos (`math0`, `ground0`, `continuum`, `hone`, etc.) CANNOT be submitted directly** — every submission requires a clean standalone public repository.
4. **`Challenge.lean` Declaration Closure & Purity:** Recommended `<= 300` lines / `<= 32 KiB` (hard cap `1,000` lines / `100 KiB`); transitive import closure restricted strictly to Lean core (`Init`), Mathlib (exact toolchain match), Tau Ceti, or CSLib. Custom proof-carrying wrappers (`RatQ`, `QMod`, `CReal`, `FieldQ`) should NOT leak into Challenge public theorem types when pure `Int`/`Nat`/`Rat` suffices — bridge them internally via `Bridge.lean`.
5. **Permitted Axioms & Independent Kernel Verification:** Strictly a subset of `{propext, Quot.sound, Classical.choice}` — **ZERO `sorryAx`, ZERO `Lean.ofReduceBool`/`Lean.ofReduceNat`/`native_decide`, ZERO custom axioms**. Verified by Lean + independent kernels (`con-ron`/`con-leche`) + `Comparator`.
6. **Metadata, Human Accountability & Pinned Preflight:** Root `LICENSE` file matching `formalization.yaml` v0.4 `project.license` (single standard SPDX identifier); `project.authors` and `project.responsible_maintainers` MUST be human only (`["Ahraz Arifuddin"]`, with AI tooling disclosed in `automation`); `review.status` reflects honest local state; preflight workflow pinned strictly to `PalomarRegistry/PalomarSubmission/.github/workflows/submission.yml@e54accd4d2753bddebc7a485cad6f6ca73ec6df5`.

### 1.2 Corpus Totals & Systemic Blockers Found

| Source Corpus | Verified Scope & Blockers |
|---|---|
| `Foundation-0/ground0` | `main@5c05b8c839034ac8ac48c2843845ef046f816356` (`37` hosted packages, `6,043` ledger entries; `README.md:5,9,13` & `packages/README.md:58,60,62` have stray `<<<<<<< HEAD` merge-conflict markers); PR `#52@5865e3bfaf74aba88acc6c3102a704491e0711a5` adds `18` Pure-`Init` packages (`+750` pub thms, marker-clean, mostly engineering/Wilkinson/bootstrap certificates). |
| `Foundation-0/math0` | `main@39ac8160b5edf68b66cc319f0f7193af578f5239`: `153` `catalog.json` items (`v4.33.1`, `formal_conjectures@c77fdd446d`: `74` routine new OEIS, `55` first formal proofs, `17` independent formalizations, `7` misformalizations) + `15` open PRs (`v4.36.0` Pure-`Init`). `MesaNetAnd2DCA.lean` (`#63`) is `10,849 L` (>10K cap); `#97` has 41 `statements_only` `sorry` files. |
| `Foundation-0/continuum` | `main@627d439d8fffb84f8cb450203fa789cae8dd0b8c`: `7` Pure-`Init` `v4.36.0` packages + `20` open PRs. |
| `Foundation-0/f0` | `146` verified public breakthroughs (`9,257` deduplicated core-only Pure-`Init` `v4.36.0` thms across `36` public repos at final sync). Hub/tracker only (no standalone math theorem package). |
| **Repo-wide Technical Gaps** | (1) `0%` of `.lean` files have `module` header yet (`mod=0`); (2) monorepo extraction mandatory for every candidate; (3) `RatQ`/`QMod`/`CReal` bridge needed for non-`Int` packages; (4) explicit violations isolated (`optifab/formal/PlantGate/Spec.lean` `24 sorry`, `math0#97` `41 sorry`, `formal-claims-audit/.../MetaObserverShield.lean` `4 native_decide`); (5) `6` `aska-physical/*` repos lack root `LICENSE` (`fibral-rigidity`, `works`, `graph-fab`, `funi-floors`, `funi-frame`, `venturi-collars`), `optifab` has `LICENSE:OTHER`, `cfrp-strengthening` has ambiguous `LICENSE:CC`. |

### 1.3 Final Verified Disposition Summary

| Disposition Category | Count | Notes |
|---|---:|---|
| Primary public repositories audited | **47** | Out of `484` non-blocklisted public repos (`48` forks excluded) |
| **Tier 1 — Immediate Flagship Palomar Submissions** | **11** | All 11 live-verified: Pure-`Init` `v4.36.0`, `0` sorry, `0` `native_decide`, genuine full proofs inside Lean |
| **Grouped / Braided Unified Opportunities** | **8** | `G1..G8` (notably **G1** merges T1 `#2/#5/#6` + `trig-creal` into one Notability-5 mega-certificate) |
| **Tier 2 — Strong Secondary Candidates** | **23** | Deduplicated & live-corrected (incl. reframed kissing `10D` and `d=17..23` certificates + `incentre`/`rigid`/`optifab` Lean PRs) |
| **Tier 3 — Needs Strengthening / Lean Replay / `v4.36.0` Upgrade** | **25** | Incl. `point-charges#40`, `continuum#65/#64/#63`, top non-OEIS `math0` `v4.33.1` proofs (Blekherman–Teitler, Gowers–Long, etc.) |
| **Exclude — Do Not Submit** | **16 classes** | 74 routine OEIS lemmas, 41 `statements_only`, 7 misformalizations, 48 forks, engineering/CUDA/SOP/hardware Lean, `PRIV=0` |

---

## 2. Verified Tier 1 — Immediate Flagship Palomar Submissions (11 Champions)

> **Shared Green-Preflight Template (Applies to All 11 Entries):**
> Standalone public repo under `Foundation-0/palomar-<slug>` · `leanprover/lean4:v4.36.0` · `lakefile.toml` + committed `lake-manifest.json` · `module` header on EVERY `.lean` file · `Challenge.lean` (`<= 300 L`, `<= 32 KiB`, `Init`-only closure) + `Defs.lean` + (`Bridge.lean` if `RatQ`/`QMod`/`CReal` used) + `Solution.lean` + `VerifyAxioms.lean` · root `LICENSE` (`Apache-2.0` or `MIT`) matching `formalization.yaml` v0.4 · human-only `authors: ["Ahraz Arifuddin"]` & `responsible_maintainers: ["Ahraz Arifuddin"]` · `comparator.json` with exact minimal `permitted_axioms` · `.github/workflows/palomar-preflight.yml` pinned to `PalomarRegistry/PalomarSubmission/.github/workflows/submission.yml@e54accd4d2753bddebc7a485cad6f6ca73ec6df5`.  
> *(All arXiv/MSC codes below are proposed subject classifications, not existing arXiv IDs.)*

---

### Tier 1 #1 — All-$r$ Fuss–Catalan Quasimodular Family, Weierstrass–Eisenstein Exponential Identity, Sharp $\Delta$ Onset & All-Primes $p^2$ Congruence

- **Proposed Title:** *An All-$r$ Quasimodular Master Formula for Fuss–Catalan Families, the Weierstrass–Eisenstein Exponential Identity, Sharp Ramanujan $\Delta$ Onset, and an All-Primes $p^2$ Cusp-Form Congruence*
- **Verified Source Anchor:** `Foundation-0/math0` **PR `#112` (`OPEN`)**, live head **`98cc62adb0882405243905c843f5a41dd55a0dab`**, path `results/oeis-all-r-fuss-catalan-quasimodular/` (`isPrivate=false`, `isFork=false`, root `Apache-2.0`).
- **Exact Files (8 Lean files, 19,084 L — all `< 10,000 L` cap!):** `AllRFussCatalan.lean` (14 L), `AllRFussCatalan/RatQ.lean` (1,163 L), `FPS.lean` (2,098 L), `LagrangeBurgers.lean` (2,056 L), `QuasimodularRing.lean` (3,639 L), `ColumnsK1ToK8.lean` (1,742 L), `WeierstrassPadic.lean` (**8,247 L**), `VerifyAxioms.lean` (125 L).
- **Verified Live Counts & Axioms:** Lean `v4.36.0` Pure-`Init` · **670 public + 453 private = 1,123 theorems** · **107 `#print axioms`** audited headline theorems · `sorry=0` · `native_decide=0` · `axiom=0` · `mod=0` · axioms strictly `[]` / `[propext]` (0 `Classical.choice`, 0 `Quot.sound`).
- **Verified Exact Headline Theorem Identifiers:**
  - `AllRFussCatalan.LagrangeBurgers.lagrangeFlow_burgers_pde`, `lagrangeFlow_zero_defect_window`, `lagrangeFlow_linear_window`, `lagrangeFlow_quadratic_onset`
  - `AllRFussCatalan.QuasimodularRing.masterFormula_even_vanish`, `masterFormula_odd_pure_top`, `masterFormula_6_eq_lagrangeBurgers_gap3`
  - `AllRFussCatalan.ColumnsK1ToK8.k13_weight12_slice_all_r`, `k13_ramanujan_delta_decomp1`, `k13_ramanujan_delta_decomp2`, `a355350_columns_1_to_6`, `a355360_columns_1_to_6`
  - `AllRFussCatalan.WeierstrassPadic.aE_19_closed_form`, `witness_19_padic_valuations`, `weightProj_masterFormula_21_decomp_a`, `weightProj_masterFormula_21_decomp_b`, `aE_21_closed_form`, `composite_k21_counterexample`
- **Mathematical Payload:** Unifies Paul Hanna's OEIS A355350 ($r=0$) and A355360 ($r=1$) into the full rational-$r$ Lagrange–Burgers flow $A_r(x,y) = A_0(x, y A_r(x,y)^r)$ over $\widetilde{M}_*(\mathrm{SL}_2(\mathbb{Z})) = \mathbb{Q}[E_2,E_4,E_6]$; proves closed exponential master formula via Weierstrass–Eisenstein identity; proves sharp Ramanujan $\Delta$ onset at $k=13$ (exact rational coefficients $-109967/150450048000$ and $+32539/40120012800$); proves an all-primes $p \ge 5$ modulo-$p^2$ cusp-form congruence with exact witnesses at $p \le 19$ and a composite-$k=21$ counterexample.
- **Novelty & Attribution:** **`N1`** (Palomar Notability: **`5`**). **Mandatory Attribution:** cite `lflowers01/oeis-a355350@64042aef` (Lucas Daniel Flowers' independent Palomar-verified formalization of A355350 columns 3–5) in `related_formalizations` and Paul D. Hanna's OEIS conjectures as `formalizes`/`adapts`.
- **Proposed Classification:** arXiv `math.NT`, `math.CO` · MSC `11F11`, `05A15`, `11B83`.
- **Prep to Green:** Merge PR `#112` (or extract cleanly at `98cc62adb...`) into `Foundation-0/palomar-all-r-fuss-catalan-quasimodular`; add `module` to all 8 files; keep `WeierstrassPadic.lean` `<= 8,500 L` (already under 10K cap); expose clean `Int`/`Rat` polynomial-ring statements in `Challenge.lean` with `Bridge.lean` mapping `RatQ`/`QMod`; set `permitted_axioms: ["propext"]`.

---

### Tier 1 #2 — Unconditional Leech Minimal-Shell Spherical Covering $\pi$-Defect ($\Lambda_{24}$ + $\mathrm{Co}_0$ Transitivity + 11-Design)

- **Proposed Title:** *Unconditional Discharge of the Leech 11-Design Hypothesis: The Minimal-Shell Spherical Covering Angle Is Not a Rational Multiple of $\pi$*
- **Verified Source Anchor:** `Foundation-0/continuum` **PR `#60` (`OPEN`)**, live head **`4b6d4179d40cd5c75e3e88ff5e76b8480926b70d`**, path `studies/leech-unconditional-pi-defect/` (`isPrivate=false`, `isFork=false`, root `Apache-2.0`).
- **Exact Files (7 Lean files, 10,789 L):** `LeechUnconditionalPiDefect.lean` (6 L), `GolayLeechShell.lean` (3,686 L), `Co0Transitivity.lean` (2,303 L), `SidelnikovTensor.lean` (2,219 L), `PolarRationality.lean` (1,657 L), `MainTheorem.lean` (886 L), `VerifyAxioms.lean` (32 L).
- **Verified Live Counts & Axioms:** Lean `v4.36.0` Pure-`Init` · **382 public + 77 private = 459 theorems** · **29 `#print axioms`** · `sorry=0` · `native_decide=0` · `axiom=0` · `mod=0` · axioms within `[propext, Quot.sound]`.
- **Verified Exact Headline Theorem Identifiers:**
  - `LeechUnconditionalPiDefect.nonvacuity_leech_unconditional` (4,096 Golay codewords, 759 octads, 196,560 distinct norm-32 Leech vectors, full $\mathrm{Co}_0$ transitivity `∀ u ∈ leechShell, ∃ g : LeechAuto, g.apply u = u0Vec`)
  - `LeechUnconditionalPiDefect.leechShell_pair5` & `leechShell_pair6_ne` (exact spherical 11-design & sharp failure at degree 12)
  - `LeechUnconditionalPiDefect.design8_S23_polar_normSq_lt_one_eighth_rat`, `polar_max_is_rational`, `leech_polar_max_unconditional`
  - `LeechUnconditionalPiDefect.leech_unconditional_spherical_creal_pi_defect`, `leech_euclidean_vs_spherical_unconditional_split`
- **Mathematical Payload:** Constructs the full 196,560-vector $\Lambda_{24}$ minimal shell from the extended binary Golay code inside Lean, proves $\mathrm{Co}_0$ transitivity and the spherical 11-design identity unconditionally, bounds the polar polytope maximum strictly via the Sidelnikov tensor certificate ($1 < 4\cos^2\theta_{\mathrm{cov}} \le 3/2 < 2$), and proves $\theta_{\mathrm{cov}} \notin \pi\mathbb{Q}$ over constructive reals — separating spherical covering from Euclidean deep holes ($\pi/4$).
- **Novelty & Classification:** **`N1`** (Palomar Notability: **`5`**) · arXiv `math.MG`, `math.NT`, `math.CO` · MSC `52C17`, `11H31`, `05B30`.
- **Prep to Green:** Merge `#60` or extract to `Foundation-0/palomar-leech-pi-defect` (OR merge into **Grouped Flagship G1**!); `module` port; state `leechShell` integer moment identities + rational polar maximum bound $1 < p/q \le 3/2 < 2$ + $\theta_{\mathrm{cov}} \notin \pi\mathbb{Q}$ cleanly in `Challenge.lean` with `Bridge.lean` connecting `RatQ`/`CReal`.

---

### Tier 1 #3 — Unique Barba Completion & Dyadic Extremal Theorem $M(2^t) = 2^t$ ($t \ge 3$)

- **Proposed Title:** *Unique Barba Completion and the Dyadic Extremal Theorem $M(2^t) = 2^t$ for $t \ge 3$*
- **Verified Source Anchor:** `Foundation-0/ground0` **`main` (MERGED)**, live HEAD **`5c05b8c839034ac8ac48c2843845ef046f816356`**, path `theorems/barba-completion-dyadic-extremal/` (`isPrivate=false`, `isFork=false`, root `Apache-2.0`).
- **Exact Files (22 Lean files, 4,024 L — all `<= 1,046 L`!):** `BarbaFrame.lean` + 19 `BarbaFrame/*.lean` modules (`Barba`, `Bound`, `Boundary`, `Cross`, `Degrees`, `Design`, `Dyadic`, `Equality`, `Examples`, `Finite`, `Operators`, `Parity`, `Residual`, `Results`, `Rigidity`, `Saturation`, `Square`, `Sylvester`, `Uniqueness`) + `CoreInit/{IntDiffRing,NatArith}.lean`.
- **Verified Live Counts & Axioms:** Lean `v4.36.0` Pure-`Init` · **246 public + 107 private = 353 explicit theorems** *(reconciles README "401" which included auxiliary/compiler-generated decls; add `VerifyAxioms.lean`!)* · `sorry=0` · `native_decide=0` · `axiom=0` · `mod=0` · **literal `[]` zero axioms** · **ZERO `RatQ` / ZERO `CReal` — PURE `Int`/`Nat`!**
- **Verified Exact Headline Theorem Identifiers:**
  - `BarbaFrame.upper` ($M(n) \le n + 1$ for $4 \mid n, n \ge 8$)
  - `BarbaFrame.rigidity`, `BarbaFrame.completion`, `BarbaFrame.necessary_square` ($m = n+1 \implies 2n + 1 = r^2$)
  - `BarbaFrame.sharp_iff_barba`, `BarbaFrame.unique_completion` (unique Barba completion up to two global signs)
  - `BarbaFrame.nonsquare_upper`, `BarbaFrame.sharp_dyadic` ($M(2^{k+3}) = 2^{k+3}$ for all $k : \mathbb{N}$), `BarbaFrame.Boundary.obstruction` ($n=4$ fails)
  - `BarbaFrame.design_realizes`, `BarbaFrame.sharp12`, `sharp24`, `sharp112`, `sharp264`, `sharp760`
- **Mathematical Payload:** Complete extremal classification of $\{\pm 1\}$ sign frames of width $n = 4k \ge 8$ with $|x_i \cdot x_j| \le 2$ (equivalently self-complementary binary codes of distance $\ge n/2 - 1$): universal upper bound $M(n) \le n+1$, rigidity & unique Barba completion forcing $2n+1 = r^2$, exact dyadic theorem $M(2^t) = 2^t$ ($t \ge 3$), $n=4$ boundary obstruction, and constructive conference/design witnesses at $n \in \{12,24,112,264,760\}$.
- **Novelty & Classification:** **`N1` candidate** *(complete full-text prior-art audit against Barba 1933 / Hadamard / self-complementary Plotkin-type code literature before choosing `original-proof` vs `adapts` in `formalization.yaml`)* · arXiv `math.CO`, `math.MG` · MSC `05B20`, `05B30`, `15B34`.
- **Prep to Green (FASTEST / CLEANEST STANDALONE SUBMISSION!):** Zero rational/real bridge required! Standalone repo `Foundation-0/palomar-barba-dyadic-extremal`; add `module` to 22 files; add `VerifyAxioms.lean` confirming `[]`; `Challenge.lean` (`~100 L`) directly exposes `Sign`, `Packed`, `Realizes`, `Sharp`, `Barba`, `upper`, `unique_completion`, `sharp_dyadic`, `Boundary.obstruction`; `permitted_axioms: []`.

---

### Tier 1 #4 — Sharp Finite-Network Rayleigh Gain Classification & Universality of Four Vertices *(Promoted from Live Forensic Audit)*

- **Proposed Title:** *Sharp Classification of Finite Electrical Network Gains from Three Scalar Observations and Universality of Four Vertices*
- **Verified Source Anchor:** `Foundation-0/math0` **PR `#87` (`OPEN`)**, live head **`98292fa17a0d0e57df74aa8ce0fc21324f896edf`**, path `packages/graph-rayleigh-lean/` (`isPrivate=false`, `isFork=false`, root `Apache-2.0`).
- **Exact Files (14 Lean files, ~1,675 L — all `<= 409 L`!):** `GraphRayleigh.lean` + 12 submodules (`Basic`, `Bounds`, `Classification`, `Connectivity`, `Dirichlet`, `Extension`, `Extremal`, `Gram`, `Rayleigh`, `Ring`, `Sharpness`, `Threshold`) + `VerifyAxioms.lean` (80 L).
- **Verified Live Counts & Axioms:** Lean `v4.36.0` Pure-`Init` · **~71 public + 32 private** across PR (55 `#print axioms` in `GraphRayleigh/VerifyAxioms.lean`) · `sorry=0` · `native_decide=0` · `axiom=0` · `mod=0` · **ZERO `RatQ` / ZERO `CReal` — PURE `Int`/`Nat`!**
- **Verified Exact Headline Theorem Identifiers:**
  - `GraphRayleigh.dirichlet`, `GraphRayleigh.rayleigh`, `GraphRayleigh.rayleigh_eq_iff`, `GraphRayleigh.resistance_order`, `GraphRayleigh.resistance_strict_iff`, `GraphRayleigh.harmonic_extension`
  - `GraphRayleigh.feasible_of_network` (necessity on arbitrary finite undirected multigraphs)
  - **`GraphRayleigh.classification`** (`Feasible m n A B D F ↔ Realized m n A B D F`)
  - **`GraphRayleigh.four_vertex_reduction`** (every feasible tuple on an arbitrary network is realized on at most 4 vertices!)
  - **`GraphRayleigh.one_interior_exact`** & **`GraphRayleigh.four_vertex_threshold`** (3 vertices provably fail at `(m,n)=(1,2)`, proving 4 vertices are universally minimal and sharp!)
- **Mathematical Payload:** Solves an exact inverse problem in discrete potential theory / electrical network theory: given three scalar Dirichlet-energy observations $(A,B,D)$ at scales $0$ and $1$ on an arbitrary finite weighted multigraph $G+H$, characterizes the exact closed rational interval of attainable gains $F$ at contrast $t = n/m$ (`Feasible ↔ Realized`), proves every attainable gain is realized on a $\le 4$-vertex network, and proves 3 vertices strictly fail (`four_vertex_threshold`).
- **Novelty & Classification:** **`N1`** (Palomar Notability: **`4–5`**) · arXiv `math.CO`, `math.CA`, `math-ph` · MSC `05C50`, `31C20`, `94C05`.
- **Prep to Green (SECOND CLEANEST STANDALONE SUBMISSION!):** Zero rational/real bridge! Extract ONLY `packages/graph-rayleigh-lean/` (leave `geodesic-interp-operators-lean` out) into `Foundation-0/palomar-graph-rayleigh-classification`; `module` port; `Challenge.lean` (`~130 L`) defines `Graph`, `Harmonic`, `Feasible`, `Realized` directly over `Int`/`Nat`; verify exact axiom subset via `VerifyAxioms.lean`.

---

### Tier 1 #5 — Complete Non-ADE Finite Coxeter $\pi$-Rationality Classification

- **Proposed Title:** *A Complete Classification of Rational Multiples of $\pi$ in Packing and Covering Angles Across All Irreducible Finite Coxeter Root Shells*
- **Verified Source Anchor:** `Foundation-0/continuum` **`main` (MERGED)**, live HEAD **`627d439d8fffb84f8cb450203fa789cae8dd0b8c`**, path `packages/coxeter-pi-dichotomy-nonade/` (`isPrivate=false`, `isFork=false`, root `Apache-2.0`).
- **Exact Files (6 Lean files, 4,987 L):** `CoxeterPiDichotomy.lean` (22 L), `NonADECoxeter.lean` (696 L), `NonADECoxeterGeo.lean` (789 L), `NonADECoxeterVoronoi.lean` (1,267 L), `PiDichotomyUpgrade.lean` (1,941 L), `VerifyAxioms.lean` (272 L).
- **Verified Live Counts & Axioms:** Lean `v4.36.0` Pure-`Init` · **196 public + 63 private = 259 theorems** · **255 `#print axioms`** (`35 []`, `15 [propext]`, `205 [propext, Quot.sound]`, **0 `Classical.choice`**) · `sorry=0` · `native_decide=0` · `axiom=0` · `mod=0`.
- **Verified Exact Headline Theorem Identifiers:**
  - **`CoxeterPiDichotomy.NonADECoxeter.all_irreducible_finite_coxeter_pi_dichotomy`** *(confirmed live!)*
  - `H3_creal_classII`, `H4_creal_classII`, `H3_hole_angle_hierarchy_creal`, `H3_unit_sphere_covering_creal`, `F4_unit_sphere_covering_lb_creal`, `B_2_unit_sphere_covering_creal`
  - `universal_packing_vs_covering_creal_pi_dichotomy`, `nonvacuity_creal_pi_dichotomy`
- **Mathematical Payload:** Completes the exact $\pi$-rationality classification across every irreducible finite Coxeter root system ($I_2(m)/G_2$, $A_n$, $B_n/C_n$, $D_n$, $E_6,E_7,E_8$, $F_4$, $H_3$, $H_4$) over constructive reals: zero Class III/IV root shells; Class I iff $I_2(m)$ or $\{A_3=D_3, B_4=C_4, D_4, A_7, B_8=C_8, D_8, E_8\}$; Voronoi chamber covering bounds for $B_2, F_4, H_3$.
- **Novelty & Classification:** **`N1`** (Palomar Notability: **`4–5`**, rises to **`5`** inside **Grouped G1**) · arXiv `math.CO`, `math.GR`, `math.RT` · MSC `20F55`, `52C17`, `05E10`.
- **Prep to Green:** Strongly recommended to **bundle with #2 (`Leech`) & #6 (`PiDichotomy`) + `trig-creal` into Grouped Flagship G1** (`Foundation-0/palomar-spherical-pi-dichotomy`), avoiding 3 overlapping standalone reviews. If standalone: `module` port + `CReal`/`ZSqrt2` bridge in `Bridge.lean`.

---

### Tier 1 #6 — Universal Packing-vs-Covering $\pi$-Rationality Dichotomy (Pure Algebraic Integer Rings) *(Deduplicated from Tier 2)*

- **Proposed Title:** *A Universal Algebraic Packing-versus-Covering $\pi$-Rationality Dichotomy for Regular Polytopes and Simply-Laced Root Shells*
- **Verified Source Anchor:** `Foundation-0/continuum` **`main` (MERGED)**, live HEAD **`627d439d8fffb84f8cb450203fa789cae8dd0b8c`**, path `packages/pi-packing-covering-dichotomy/` (`isPrivate=false`, `isFork=false`, root `Apache-2.0`).
- **Exact Files (7 Lean files, 3,360 L):** `PiDichotomy.lean` (6 L), `ChebyshevObstruction.lean` (1,576 L), `LeechDecoupling.lean` (435 L), `Polytopes.lean` (399 L), `RootSystems.lean` (609 L), `UniversalTheorem.lean` (112 L), `VerifyAxioms.lean` (223 L).
- **Verified Live Counts & Axioms:** Lean `v4.36.0` Pure-`Init` · **203 public + 22 private = 225 theorems** · **203 `#print axioms`** *(reconciles 203 vs 185 completely!)* · `sorry=0` · `native_decide=0` · `axiom=0` · `mod=0` · axioms within `[propext, Quot.sound]`.
- **Verified Exact Headline Theorem Identifiers:**
  - `PiDichotomy.universal_packing_vs_covering_pi_dichotomy`, `PiDichotomy.nonvacuity_pi_dichotomy`
  - `PiDichotomy.RootSystems.ADE_complete_dichotomy`, `E8_classI_with_shallow_hole_split`
  - `PiDichotomy.Polytopes.all_regular_polytopes_ge3_summary`, `V720_classIII`
  - `PiDichotomy.Leech.leech_spherical_cov_pi_defect`, `leech_euclidean_vs_spherical_split`
- **Mathematical Payload:** Purely algebraic (ZERO `CReal`!) Niven–Chebyshev degree-1/2/4 obstructions over $\mathbb{Z}, \mathbb{Z}[\phi], \mathbb{Z}[\sqrt{2}], \mathbb{Z}[\phi,\sqrt{2}]$; complete regular-polytope and ADE root-shell dichotomy (Class I iff $N$-gons or $\{A_2, A_3, D_4, A_7, D_8, E_8\}$); 600-cell/120-cell/V720 Class III dual-defect proof (`norm = 151`).
- **Novelty & Classification:** **`N1`** (Palomar Notability: **`4–5`**, **`5`** inside **G1**) · arXiv `math.MG`, `math.NT`, `math.CO` · MSC `52C17`, `11H31`, `52B11`.
- **Prep to Green:** **Recommended merge into Grouped G1**; if submitted standalone, this is much faster to bridge than `#5` because it avoids `CReal` entirely (pure `Int`/algebraic-integer Chebyshev predicates).

---

### Tier 1 #7 — Constructive Finite-Profile Converse to the Catalytic Strassen Positivstellensatz

- **Proposed Title:** *A Constructive Finite-Profile Converse to the Catalytic Strassen Positivstellensatz with Rank-7 Matrix-Multiplication Certificates and Sharpness Obstructions*
- **Verified Source Anchor:** `Foundation-0/math0` **`main` (MERGED via PR `#106` `f4331b22e0d04e86fdf0863d43276fcff5f7b0ec`)**, live HEAD **`39ac8160b5edf68b66cc319f0f7193af578f5239`**, path `studies/strassen-positivstellensatz-converse/` (`isPrivate=false`, `isFork=false`, root `Apache-2.0`).
- **Exact Files (6 Lean files, 4,626 L):** `StrassenPositivstellensatz.lean` (18 L), `RatQ.lean` (1,032 L), `FarkasStrong.lean` (1,409 L), `StrassenConverse.lean` (929 L), `SumOrGapStrassenBraid.lean` (1,015 L), `VerifyAxioms.lean` (223 L).
- **Verified Live Counts & Axioms:** Lean `v4.36.0` Pure-`Init` · **204 public + 55 private = 259 theorems** · **206 `#print axioms`** · `sorry=0` · `native_decide=0` · `axiom=0` · `mod=0`.
- **Verified Exact Headline Theorem Identifiers:**
  - `StrassenPositivstellensatz.FarkasStrong.conic_farkas_iff`, `nat_cone_farkas_dichotomy`, `nat_cone_farkas_iff`
  - `StrassenPositivstellensatz.StrassenConverse.catalytic_cone_weak_duality`, `catalytic_cone_dichotomy`, `catalytic_cone_positivstellensatz`, `finite_power_catalytic_positivstellensatz`
  - `StrassenPositivstellensatz.derange3_rank_lower`, `sumOrGap_kron_id_derange3_exact`, `z2_parity_obstruction`, `zero_catalyst_collapse`, `farkas_scaling_necessity_and_boundary_obstruction`
- **Mathematical Payload:** Constructive rational Farkas/Positivstellensatz equivalence `CatalyticConeDom ↔ ¬ SpectralConeSeparator` on finite-profile tensor cones (`TensorProfile`), finite-power converse, explicit rank-7 `mm222` witness, `derange3` rank lower bound, and 5 formal sharpness obstructions showing each hypothesis (nonzero catalyst, monotonicity, submultiplicativity, scaling, parity) is sharp.
- **Novelty & Scope Discipline:** **`N1`** (Palomar Notability: **`4`**; rises to **`4–5`** if braided in **G2**) · arXiv `cs.CC`, `math.AG`, `math.RA` · MSC `15A69`, `68Q17`, `14P10`. **CRITICAL:** explicitly scope title, abstract, and Challenge to **finite-profile cones** — never imply the full real asymptotic Strassen Positivstellensatz!
- **Prep to Green:** Standalone `Foundation-0/palomar-strassen-catalytic-converse` (or bundle in **G2**); `module` port; `Bridge.lean` clearing `RatQ` to cross-multiplied `Int`/`Rat`; rerun `VerifyAxioms.lean` to record exact minimal `permitted_axioms`.

---

### Tier 1 #8 — Exact Kähler–Schur–Plücker Identities, Singular Schur Associator & PT-Symmetric Krein Invariants over $\mathbb{Z}[i]$

- **Proposed Title:** *Exact Kähler–Schur–Plücker Identities, Closed-Form Singular Schur Associators, and PT-Symmetric Krein-Space Invariants over $\mathbb{Z}$ and $\mathbb{Z}[i]$*
- **Verified Source Anchor:** `Foundation-0/continuum` **`main` (MERGED)**, live HEAD **`627d439d8fffb84f8cb450203fa789cae8dd0b8c`**, path `packages/kahler-schur-ptkrein/` (`isPrivate=false`, `isFork=false`, root `Apache-2.0`).
- **Exact Files (7 Lean files, 4,588 L):** `KahlerSchurPTKrein.lean` (22 L), `GaussInt.lean` (865 L), `CholeskyDD.lean` (795 L), `KahlerSchur.lean` (781 L), `PTKrein.lean` (552 L), `SingularAssociator.lean` (1,286 L), `VerifyAxioms.lean` (287 L).
- **Verified Live Counts & Axioms:** Lean `v4.36.0` Pure-`Init` · **266 public + 0 private = 266 theorems** · **266 `#print axioms`** · `sorry=0` · `native_decide=0` · `axiom=0` · `mod=0` · axioms within `[propext, Quot.sound]`.
- **Verified Exact Headline Theorem Identifiers:**
  - `KahlerSchurPTKrein.CholeskyDD.herm_scaled_ldlt_dd_psd_sound`, `herm_cholesky_dd_psd_sound`
  - `KahlerSchurPTKrein.KahlerSchur.herm_schur_psd_iff`, `dark_mode_correction_psd`, `kahler_dark_mode_split_bound`
  - `KahlerSchurPTKrein.SingularAssociator.singular_schur_associator_zero_of_no_dark_cross`, `ratqi_singular_schur_associator_closed_form`, `singular_herm_schur_congruence`
  - `KahlerSchurPTKrein.PTKrein.ptHam2_intertwines_both`, `pt2_unbroken_metric_posdef`, `pt2_broken_metric_indefinite`, `ep2_metric_dark_mode_noncongruence`, `ep2_hamiltonian_defective`
- **Mathematical Payload:** Exact Hermitian scaled $LDL^\dagger$ + diagonal-dominance PSD certificates over $\mathbb{Z}[i]$; exact Hermitian Schur complement & Kähler dark-mode split bound; closed-form singular Schur associator over $\mathbb{Q}(i)$ under range-inclusion hypotheses; PT-symmetric Krein metric unbroken/broken/EP2 defectivity separation.
- **Novelty & Classification:** **`N1`** (Palomar Notability: **`4–5`**, strong anchor for **G3**) · arXiv `math.RA`, `math.SP`, `math.CV` · MSC `15A45`, `15B57`, `47A55`.
- **Prep to Green:** Standalone `Foundation-0/palomar-kahler-schur-pt-krein` (or bundle in **G3** with `schur-steklov-galois`); `module` port; represent Gaussian integers as `Int × Int` in `Challenge.lean` and bridge `GaussInt`/`RatQI` in `Bridge.lean`.

---

### Tier 1 #9 — Sharp GF(7) `[55,10]` Delsarte Primal–Dual Wall ($M_{\mathrm{LP}}(55,7,39) = 889{,}630{,}678{,}664/277 > 7^{11}$)

- **Proposed Title:** *Exact Primal–Dual Optimality and Sharpness Wall of the Degree-55 Delsarte Linear Program over $\mathbb{F}_7$*
- **Verified Source Anchor:** `Foundation-0/gfq-codes` **PR `#21` (`OPEN`)**, live head **`be5f94cb67f4701e77db2a40aa72b8d2225d90df`**, path `studies/gf7-delsarte-sharpness-lean/` — AND **byte-identical MERGED copy** in `Foundation-0/ground0` `main@5c05b8c839034ac8ac48c2843845ef046f816356` at `packages/gf7-delsarte-sharpness-lean/` (`isPrivate=false`, `isFork=false`, root `Apache-2.0`).
- **Exact Files (2 Lean files, 781 L!):** `GF7DelsarteSharpness.lean` (733 L), `VerifyAxioms.lean` (48 L).
- **Verified Live Counts & Axioms:** Lean `v4.36.0` Pure-`Init` · **44 public + 13 private = 57 theorems** · **44 `#print axioms`** · `sorry=0` · `native_decide=0` · `axiom=0` · `mod=0` · pure `Int`-style arithmetic (`Z` wrapper -> trivial `Int` bridge).
- **Verified Exact Headline Theorem Identifiers:**
  - `GF7DelsarteSharpness.delsarte_weak_duality_all_n` (proves general Delsarte LP weak duality for all $n, \mathrm{deg}, d$!)
  - `GF7DelsarteSharpness.delsarte_lp_impossibility_wall_all_n`
  - `GF7DelsarteSharpness.gf7_55_10_40_primal_dual_exact_optimum`
  - `GF7DelsarteSharpness.gf7_55_39_delsarte_lp_sharpness_wall` ($M_{\mathrm{LP}}(55,7,39) = 889{,}630{,}678{,}664 / 277 > 7^{11}$)
  - `GF7DelsarteSharpness.gf7_53_10_39_exclusion_and_49x_scaling`, `gf7_companion_table_exclusions_verified`
- **Mathematical Payload:** Proves general-degree Delsarte LP weak duality and impossibility-wall soundness, then exhibits exact zero-duality-gap primal–dual rational certificates proving $M_{\mathrm{LP}}(55,7,39) = 889{,}630{,}678{,}664/277 > 7^{11} > 7^{10}$ (ruling out any pure Delsarte LP improvement for $[55,10,39]_7$), exact optimality for $[55,10,40]_7$, and exact $49\times$ puncturing scaling for $[53,10,39]_7$.
- **Novelty & Classification:** **`N1`** (Palomar Notability: **`4`**, rises to **`4–5`** if paired with `gfq-codes#22` wall-break in **G6**) · arXiv `math.CO`, `cs.IT`, `math.OC` · MSC `94B65`, `05E30`, `90C05`.
- **Prep to Green (SUPER FAST — 781 L TOTAL!):** Standalone `Foundation-0/palomar-gf7-delsarte-wall`; `module` port; replace custom `Z` in `Challenge.lean` with Lean core `Int`; **bonus hardening (~40 lines):** add the finite-sum MacWilliams character-orthogonality lemma proving any code $C \subseteq \mathbb{F}_q^n$ satisfies `hB_mom` so reviewers see the direct code-size bound too (not only the LP optimum!).

---

### Tier 1 #10 — Universal $F_4$ Minimax Covering Constant on $S^3$ & Exact 600-Cell Deep-Hole Constant

- **Proposed Title:** *Universal $S^3$ Minimax Covering Constant for the $F_4$ Root System and Exact 600-Cell Tetrahedral Deep-Hole Radius over $\mathbb{Z}[\sqrt{2}]$ and $\mathbb{Z}[\sqrt{5}]$*
- **Verified Source Anchor:** `Moissanite-Labs/hone` **`main` (MERGED via PR `#7` `06d7723e446b80c53543e50a3837d5f5c1301674`)**, live HEAD **`14b99ef60533ead3ab5c4f231462c88742a66fbe`**, path `lean/HoneCore/SphereCoveringS3.lean` — AND identical copy in `Foundation-0/ground0` `main@5c05b8c839034ac8ac48c2843845ef046f816356` at `theorems/hone-core-sphere-covering-s3/` (`isPrivate=false`, `isFork=false`, root `Apache-2.0`).
- **Exact Files (Extract Geometry Core Only!):** `HoneCore/SphereCoveringS3.lean` (1,493 L, **36 thms** — extract ONLY this + needed `HoneCore/Arith.lean` lemmas; **EXCLUDE** ML/RoPE/byte-footprint files `BedrockHorizon`, `GaugeInvariance`, `WishartPullback`, `Layer2Operators`, `SphericalQuantization`, `hone0_scale2_exact_byte_footprints`!). *(Total package had `215` pub + `40` priv = `255` thms across 10 files, `116` `#print` in `VerifyAxioms.lean` — completely resolving the 36/255/116 discrepancy!)*
- **Verified Exact Headline Theorem Identifiers:**
  - `HoneCore.SphereCovering.f4_chamber_half_bound`
  - **`HoneCore.SphereCovering.f4_chamber_exact_minimax_universal`** (`∀ y1 y2 y3 y4 : Nat, y4 ≤ y3 → y3 ≤ y2 → y2 ≤ y1 → 12 * mu * N ≤ 4 * mu^2 + N^2`, equivalent to universal $\cos^2\theta_{\mathrm{cov}}(F_4) \ge (3+2\sqrt{2})/8$!)
  - `HoneCore.SphereCovering.f4_deep_hole_orbit1_equidistant_zsqrt2`, `f4_deep_hole_orbit2_equidistant_zsqrt2`
  - `HoneCore.SphereCovering.cell600_tetrahedral_deep_hole_zsqrt5` (exact deep-hole constant $(7+3\sqrt{5})/16$ over $\mathbb{Z}[\sqrt{5}]$)
- **Honest Scope Precision (Live Forensic Fix):** State clearly that universal minimax over the entire fundamental Weyl chamber is proved for **$F_4$**, while for the **600-cell** Lean certifies the exact tetrahedral deep-hole circumradius $(7+3\sqrt{5})/16$ (do NOT claim a Lean proof of Coxeter–Few–Rogers saturation unless the full 600-cell Voronoi-chamber universal inequality is added first!). Best folded into **Grouped G1** or submitted cleanly as a pure $S^3$ geometry note.
- **Novelty & Classification:** **`N1`** (Palomar Notability: **`4`**) · arXiv `math.MG`, `math.CO` · MSC `52C17`, `51M20`, `20F55`.

---

### Tier 1 #11 — General-$q$ Projective Incidence Spectral Gap, Expander Mixing & Matroid Characteristic Obstructions *(Promoted from Live Forensic Audit)*

- **Proposed Title:** *Zero-Axiom Formalization of General-$q$ Projective Incidence Expander Mixing and Projective Matroid Characteristic Obstructions (Fano, Non-Fano, Direct Sum, and Non-Pappus)*
- **Verified Source Anchor:** `Foundation-0/math0` **PR `#101` (`OPEN`)**, live head **`d8058dd880f5cd42118d42eb3992aab1f19489be`**, path `studies/general-q-incidence-spectral-matroid-certs/lean/GeneralQIncidenceMatroidCert.lean` (`isPrivate=false`, `isFork=false`, root `Apache-2.0`).
- **Exact Files (1 Lean file, 1,796 L!):** `GeneralQIncidenceMatroidCert.lean` (uses `prelude` + `Init.Data.Int.Basic` + `Init.Data.List.Notation`).
- **Verified Live Counts & Axioms:** Lean `v4.36.0` Pure-`Init` (`prelude`) · **197 public + 0 private = 197 theorems** · **197 `#print axioms`** · `sorry=0` · `native_decide=0` · `axiom=0` · `mod=0` · **ALL 197 theorems literal `[]` (ZERO axioms — not even `propext`!)** · **ZERO `RatQ` / ZERO `CReal` — PURE `Int`!**
- **Verified Exact Headline Theorem Identifiers:**
  - `Cert.generalGap` ($\mathrm{geo}_q(m+2)^2 - q^{m+1} = \mathrm{geo}_q(m+1)\mathrm{geo}_q(m+3)$), `Cert.generalPositive`
  - `Cert.generalMixing` (general-$q$ projective incidence expander mixing bound for arbitrary $q, t, n$ and indicator vectors!)
  - `Cert.fano`, `Cert.nonFano`, `Cert.directSumObstruction`, `Cert.fanoMod`, `Cert.nonFanoMod`, `Cert.charZeroExclusion`, `Cert.oddPrimeExclusion`
  - `Cert.frameMod`, `Cert.pappus`, `Cert.nonPappus`, `Cert.pappusInt`
- **Novelty & Classification:** **`N0`/`N1`** (clean zero-axiom unification of general-$q$ incidence mixing + matroid representability obstructions over arbitrary commutative rings; Palomar Notability: **`4`**) · arXiv `math.CO`, `math.AG` · MSC `05B35`, `51E20`, `05C50`.
- **Prep to Green (FASTEST ZERO-AXIOM PORT!):** Merge `#101` or extract single 1,796-line file into `Foundation-0/palomar-projective-incidence-matroid`; split `Challenge.lean` (`~150 L` over core `Int`) + `Solution.lean`; add `module`; `permitted_axioms: []`.

---

## 3. Grouped / Braided Unified Palomar Certificate Opportunities (`G1..G8`)

Each group below unifies theorems sharing an **exact mathematical structure** (Law 5 — zero vocabulary smuggling), raising Palomar Notability and keeping our standalone repo count well under our SOP-14 `<= 10 new repos/UTC-day` budget:

| Group | Unified Palomar Title & Target Repo | Merged Sources (All Public) | Exact Shared Mathematical Object | Notability Lift |
|---|---|---|---|---|
| **G1 (FLAGSHIP MEGA)** | **Unified Spherical $\pi$-Rationality Engine** (`Foundation-0/palomar-spherical-pi-dichotomy`) | `continuum#60` (Leech), `continuum/packages/{coxeter-pi-dichotomy-nonade, pi-packing-covering-dichotomy, trig-creal}` (+ opt. `hone` $F_4$ `SphereCoveringS3`) | Finite unit-vector spherical shell $S \subset S^{d-1}$ with algebraic/rational Gram matrix, packing/covering angles $\theta_{\mathrm{pack}}, \theta_{\mathrm{cov}}$, and Chebyshev/algebraic-norm obstructions to $\theta/\pi \in \mathbb{Q}$ | **T1 #2 + #5 + #6 (+ #10) → Unified Notability `5`** (saves 3 separate repos; single `SphericalPiDichotomy` theorem instantiated across $N$-gons, regular polytopes, all irreducible finite Coxeter root shells, and $\Lambda_{24}$!) |
| **G2** | **Finite Strassen Asymptotic-Spectrum Braid** (`Foundation-0/palomar-strassen-spectrum-braid`) | `math0/studies/strassen-positivstellensatz-converse`, `math0/packages/{strassen-spectrum-dsi, sum-or-gap-148-q149-lean}` | Preordered commutative semirings (`TensorProfile`), spectral cone separators, rank/entropy monotonicity, and finite-power catalytic duality | T1 #7 + T2 #3 → **`4–5`** |
| **G3** | **Exact Schur–Cayley–Steklov Inertia Bundle** (`Foundation-0/palomar-schur-cayley-steklov`) | `continuum/packages/{kahler-schur-ptkrein, schur-steklov-galois}`, `continuum/studies/schur-omitted-gauge-invariance`, `math0/packages/unified-schur-cayley-lean` | Star-ring / $\mathbb{Z}[i]$-Hermitian congruence $C M C^* = D$, Sylvester inertia, Schur complement, and Cayley transform | T1 #8 + T2 #22 → **`5`** |
| **G4** | **Complete Exact Delsarte–Gegenbauer Kissing Atlas** (`Foundation-0/palomar-kissing-atlas-d3-24`) | `ground0/studies/{lattice-kissing-10d-harmonic-lp, popper-to-lean-and-kissing-d17-23}` + `ground0` PRs `#48`, `#49` (+ Mathlib Schoenberg PSD bridge!) | Gegenbauer harmonic polynomial LP certificates (`P_k^{(d)}`, `P4_gram_sum_nonneg`, Bernstein nonpositivity on $[-1,1/2]$, Farkas obstructions for $d \ge 10, 18$, $\Lambda_{10}$ 336-shell) | Upgrades T2 #12/#13 → **Unconditional Notability `5`** once Schoenberg PSD is bridged! |
| **G5** | **Exact qLDPC Chain-Complex & Distance Closure Family** (`Foundation-0/palomar-qldpc-exact-bounds`) | `math0` PRs `#109`, `#111`; `gfq-codes` PRs `#22`, `#23` | Chain complexes over $\mathbb{F}_q$ with Hamming weight, CSS orthogonality, half-weight pruning, SNF torsion, and Delsarte dual bounds | **`4–5`** |
| **G6** | **Hadamard / Butson / Association-Scheme Stratification** (`Foundation-0/palomar-hadamard-delsarte-strat`) | `gfq-codes` PRs `#21` & `#22`, `math0` PR `#102` (Butson/Circulant Hadamard), `siliquant` PR `#178` (`Had.16.3`) | Finite abelian group algebras, character/Walsh/cyclotomic/Krawtchouk transforms, Parseval/uncertainty & dual LP walls | T1 #9 + T2 #6/#10/#19 → **`4–5`** |
| **G7** | **Exact Finite-Dimensional Quantum & Spectral Operator Inequalities** (`Foundation-0/palomar-exact-operator-ineq`) | `quantum#3` (Pauli–Fierz TRK), `continuum/packages/pure-init-physics-pack` (`LogBounds`, `CycleRate`), `optifab#31` ($\mathbb{Q}[i]$ Cayley–Schur passivity), `continuum#65` (Temple–Kato / Weyl deflation / KMS) | Finite $\dagger$-algebras with positive linear functionals, trace/variance sum rules, and passivity/Kato brackets | **`4`** (only if unified under one general operator-algebra theorem!) |
| **G8** | **Exact Rational Sylvester Inertia & Krawczyk Certification Framework** (`Foundation-0/palomar-krawczyk-inertia`) | `spectral-inertia` PRs `#6/#7/#8`, `continuum#49` (PT dimer boxes), `point-charges` `MaxwellN4GlobalExclusion` / `PointChargesExactCert`, `rigid-realizations#27` (`HarmonicPoincareHopf`) | Rational symmetric matrix congruence $C M C^\top = D$, Sylvester inertia, and Krawczyk contraction/box-enclosure soundness | **`4–5`** (cleanly elevates multiple numerical-cert soundness fragments into one general theorem!) |

---

## 4. Tier 2 — Strong Secondary Palomar Candidates (23 Deduplicated & Live-Corrected)

| # | Candidate & Live Verified Anchor | Live Evidence & Key Identifiers | Novelty / Proposed arXiv–MSC | Why Tier 2 (vs Tier 1) | Prep Effort |
|---:|---|---|---|---|---|
| 1 | **`ground0/studies/lattice-kissing-10d-harmonic-lp`** (`main@5c05b8c83903...`, PR `#51` MERGED) | `2` files, `2,863 L`, `33` pub + `76` priv = `109` thms, `33` `#print`, `0` `Classical.choice`: `lambda10_kissing_lower_bound_336`, `P4_gram_sum_nonneg`, `lemma610_unconditional_psd`, `deg4_farkas_obstruction_all_d_ge_10`, `deg6_farkas_obstruction_all_d_ge_18` | `N1` (Farkas walls) / `N0-mech` (Li–Zong sub-lemmas); `math.MG`, `math.CO`; `52C17`, `11H31` | Downgraded from T1: `thm14_coset_aggregation` takes `hGpos` as hypothesis (does not prove full $\kappa^*(B^{10}) \le 336$ unconditionally). Strongest inside **G4** or framed honestly as Farkas obstructions + $\Lambda_{10}$ lower bound. | Medium |
| 2 | **`ground0/studies/popper-to-lean-and-kissing-d17-23`** (`main@5c05b8c83903...`, PR `#50` MERGED `627d8b1a...`) | `3` files, `4,298 L`, `81` pub + `112` priv = `193` thms, `81` `#print` (`8 [] + 73 [propext]`): `delsarte_nonpos_on_interval_d17..d23`, `delsarte_kissing_bound_d23` (`<= 128,095`) + `PopperSurvivors` | `N1` / `N0-mech`; `math.MG`, `math.CO`, `cs.IT`; `52C17`, `05E30` | Downgraded from T1: `delsarte_kissing_bound_d23` assumes Schoenberg positivity (`hpsd`) as a hypothesis. Pair with Mathlib spherical harmonics in **G4** to unlock Tier 1! | Medium |
| 3 | **`continuum/packages/trig-creal`** (`main@627d439d8fff...`) | `702` decls / `650` metadata thms; `archimedes_piCReal_bracket`, `all_eleven_rational_controls`, `cheb2_ofRat`, `two_mul_cosCReal_nat_mul` | `N1`; `math.CA`, `math.NT`; `33B10`, `26E40`, `11J72` | Constructive analysis library rather than single headline theorem; best bundled into **G1**. | Medium |
| 4 | **`math0/packages/strassen-spectrum-dsi`** (`main@39ac8160b5ed...`) | `292` decls / `207` metadata thms; `RatBetTreeDSI`, `Chi2DPIPolymatroid`, `StrassenSpectrum`, `ThreeRegimeChannels` | `N1`; `cs.CC`, `math.RA`; `15A69`, `68Q17` | Best bundled with T1 #7 in **G2**. | Medium |
| 5 | **`math0/packages/gauge-sterbenz-frobenius-lean`** (`main@39ac8160b5ed...`, shipped `#82`) | `242` public thms, all literal `[]` (`AdvantageSignPreservation`, `Bf16Sterbenz`, `FrobeniusAnnihilation`, `HeteroscedasticCommutator`, `KeyBiasGauge`) | `N1`; `math.NT`, `cs.LO`; `13A35`, `68Q55` | 5 distinct algebraic families; pick 1 cohesive headline (`FrobeniusAnnihilation` or `Bf16Sterbenz`). | Medium |
| 6 | **`math0/packages/continuum-wave-algebra-lean`** (`main@39ac8160b5ed...`, shipped `#83`) | `425` metadata thms (`StrangWaveSplitting`, `WishartMobiusWave`, `ChiralCayleyWave`, `OrthogonalRadialWave`) | `N1`; `math.RA`, `math.SP`; `15A45`, `65L20` | 5-topic bundle; needs single headline selection. | Medium |
| 7 | **`math0` PR `#102`** (`OPEN`, head `c9aa5564968e1a311f85778e19c2b9fcd1065205`) | `CirculantButsonHadamard.lean` `2,600 L` / `264` thms; unconditional `n=16` real circulant Hadamard obstruction + cyclotomic `BH(n,q)` | `N0` (honestly tagged); `math.CO`, `math.NT`; `05B20`, `11T24` | Open PR (`subq-savant` mistakenly marked merged); classical `N0` theorem, great candidate for **G6**. | Low–Med |
| 8 | **`math0` PR `#100`** (`OPEN`, head `087ae610605e8f68c1f5d8cc0e4963546eab5ef9`) | `DisjointTranspositionBecCert.lean` `4,590 L`; `63/63` pub `[]` (`340` total thms); disjoint-transposition 2-SAT dichotomy | `N1`; `cs.CC`, `math.CO`; `68Q25`, `05C69` | Open PR; reconcile `63` pub vs `340` total; finite CS-theory scope. | Medium |
| 9 | **`math0` PR `#103`** (MERGED `2a273d5d...`) | `HammingH34Equitable.lean` `3,954 L` / `188` thms; no 21-block equitable partition `(6³,4⁵,3²,2⁹,1²)` in $H(3,4)$; sharp 3-divisibility | `N1`; `math.CO`, `q-bio.QM`; `05C69`, `05E30`, `92D10` | Clean exact obstruction, narrower specialist audience. | Medium |
| 10 | **`math0` PR `#99`** (MERGED `0bb3ac94...`) | `Kuo.lean` `1,090 L` / `99` thms; $K_{3,3}$ 96/320/96 across 512 signings ($|\det| \le 4 < 6$); Aztec diamonds $2,8,64,1024$ | `N1`; `math.CO`; `05A15`, `05C70` | Clean compact finite combinatorics; narrower scope than Tier 1. | Low |
| 11 | **`math0` PR `#89`** (`OPEN`, head `18a1e4155b7c0c059021487e6319865f08bcf908`) | `PositiveKernelObstructionCone.lean` `1,435 L`, `106` thms, `102` `#print`: `master_positive_kernel_obstruction_cone_theorem`, `barycentric_cone_critical_zero_and_reversal_above_threshold` | `N1`; `math.CO`, `math.OC`; `05E30`, `90C05` | Promoted from live check; multi-domain cone bundle needs crisp Challenge curation. | Medium |
| 12 | **`gfq-codes` PR `#22`** (`OPEN`, head `ad802f52ad0d66ab42ef47cd2bae4d5420a16fc2`) | `GF7DelsarteWallBreak.lean` `3,615 L`; `94` pub + `100` priv = `194` thms, all `[]`; $q^s$-slack escape law & residual $[54,10,39]_7$ wall-break | `N1`; `math.CO`, `cs.IT`; `94B65`, `05E30` | Direct sequel to T1 #9; pair with #9 in **G6** or submit right after #9. | Medium |
| 13 | **`spectral-inertia` PRs `#6`, `#7`, `#8`** (`#6` MERGED `1923810a`, `#7` `89b183fc...`, `#8` `27eb1c72...`) | `#8` hollow-involution `152 []`; `#7` `CurlSchur` `222` thms (`M_crit=4096/9, 3125/147`); `#6` `KrawczykSylvesterMorseCert` `115` thms | `N1`; `math.SP`, `math.RA`, `math.NA`; `15A45`, `65G30` | Specialized spectral packages; strongest bundled in **G8** (`KrawczykInertia`). | Medium |
| 14 | **`Foundation-0/quantum` PR `#3`** (MERGED `63455d55...`) | `CavityQedTrkCert.lean` `218 L` / `25` thms; Pauli–Fierz TRK variance sum rules | `N1`; `math-ph`, `quant-ph`; `81V10` | Small standalone payload; best folded into **G7**. | Low |
| 15 | **`Foundation-0/quotient-lp-bounds`** (`main@0b490a456caf...`) | `timecut_duality/lean/CleanRoomTimeCutDuality.lean` `581 L` / `30` thms; $P_N=T_N$ for $2 \le N \le 17$, sharp break $N_{\min}=18$, $P_{18}=D_{18}=107/3 > 35$ | `N1`; `math.OC`, `cs.DM`; `90C05`, `68Q25` | Small finite-$N$ LP separation, clean and fast to package. | Low |
| 16 | **`Foundation-0/silic0n`** (`main@e9de1cfff2e8...`) | `HBRIIntertwiner.lean` `6,814 L` / `353` thms; `FlowCutConservation` `104`; `MultiChannelQSIContraction` `91` | `N1`; `cs.LO`, `math.RA`; `68Q60`, `15A45` | Large frontier-spec monorepo; requires heavy curation to isolate 1 standalone theorem. | High |
| 17 | **`Foundation-0/verge`** (`main@4d22f22ca9e0...`) | `VergeCore` `103/103 []` (`EFCompression`, `Lakatos`, `ReverseMath`, `ZeroDistortion`); PR `#13` `152 []` | `N1`; `cs.LO`, `math.LO`; `03F07`, `03B70` | Proof-system infrastructure; verify Notability `>= 4` per headline theorem. | Medium |
| 18 | **`Moissanite-Labs/holosphere`** (`main@c8b3713b3696...`) | `HoloSphereInvariants` `86`, `QuatStrang` `43`, `FourierMuxLoopOperators` `79`, Cayley $SO(3)$ full cover | `N1`; `math.RA`, `math.MG`; `15A66`, `52C17` | Mixed ML/geometry monorepo; extract pure Cayley/$SO(3)$ theorem only. | Medium |
| 19 | **`Moissanite-Labs/siliquant` PR `#178`** (`4300e377...`) | `95` thms (`14 [] + 81 [propext,Quot.sound]`); centered Hadamard MSE threshold $(\mu/\sigma)^2 > 9/256$ & chiral `Had.16.3` | `N1`; `cs.LG`, `math.SP`; `15A45`, `68T07` | Narrow ML-quantization theorem; best folded into **G6**. | Medium |
| 20 | **`Moissanite-Labs/transverse-interp`** (`main@da341045ac52...`, PR `#13@f6a7d1fa`) | `GLGauge` `315`, `Polymer` `400`, `TransverseDAG` `191`, `SpectralPhase` `32`, `HaarBox2D` `51` | `N1`; `math.SP`, `cs.LG`; `15A18`, `68T07` | Mixed empirical/formal monorepo; extract pure spectral-phase or gauge-theory theorem. | Medium |
| 21 | **`continuum/packages/wall-breaker-adelic`** (`main@627d439d8fff...`) | `228` decls / `138` metadata thms (`146` zero-axiom); `w1a_r2_ydelta_boundary_equiv`, `w1b_bt_geom_identity` | `N1`; `math.NT`, `math.SP`; `11M41`, `47B39` | Five-part bundle (DtN, Bruhat–Tits, gauge, slope, cumulants); select 1 headline. | Medium |
| 22 | **`continuum/packages/schur-steklov-galois`** (`main@627d439d8fff...`) | `230` thms; `GaloisDescent.lean` `1,302 L` / `28` thms (rational Chebyshev order $M \in \{1,2,3,4,6\}$) | `N1`; `math.NT`, `math.SP`; `33B10`, `15A18` | Overlaps T1 #8 & **G3**; best bundled into **G3**. | Medium |
| 23 | **`incentre-lattices` PRs `#118/#119/#120/#123` + `rigid-realizations` PR `#27` + `optifab` PR `#31`** | Live verified Lean `v4.36.0`: `incentre` `#118` (`84` thms all-$n$ elasticity), `#119` (`147` thms signless Laplacian rigidity), `#120` (`184` thms polytope TKNN Bravais), `#123` (`27` thms $\mathbb{Q}(\sqrt{7})$ square packing); `rigid#27` (`310` thms `HarmonicPoincareHopf`); `optifab#31` (`225 []` $\mathbb{Q}[i]$ Cayley–Schur) | `N1`; `math.MG`, `math.SP`, `math.CO`; `52C25`, `15A18` | Open PRs (and `optifab` has `LICENSE:OTHER` — extract with Apache-2.0/MIT); `incentre#119/#120` and `rigid#27` are strong Tier-2 standalone or **G8** candidates once audited line-by-line! | Medium |

---

## 5. Tier 3 — Needs Strengthening / Lean Certification Replay / `v4.36.0` Upgrade (25 Candidates)

| # | Candidate & Live Verified Anchor | Exact Gate Blocking Tier 1/2 | Exact Upgrade Path |
|---:|---|---|---|
| 1 | **`point-charges` PR `#40`** (MERGED `d043dba4...`, `main@98e7f8cd79bf...`) — Maxwell `n=4` (11 equilibria) | **Statement Alignment:** Lean (`MaxwellN4GlobalExclusion.lean` `16` pub + `PointChargesExactCert.lean` `22` pub) only proves abstract soundness lemmas + box disjointness; the 26,241-node octree & Krawczyk uniqueness ran in C/Python. Also `formal/PointCharges.lean` is `v4.18.0` Mathlib (exclude it). | Replay the 26,241-node octree exclusion + 11 Krawczyk contraction certificates inside Lean (or via certified reflection), OR fold soundness lemmas into **G8** (`KrawczykInertia`). |
| 2 | **`continuum` PRs `#65` (`3cb2ccc4...`), `#64` (`7a3ae8be...`), `#63` (`7ba67e6d...`)** — 2D Yang–Mills mass gap, instanton tunneling & quantum bootstrap | **Statement Alignment / Notability:** Live audit confirms Lean (`25` / `18` / `14` pub thms) proves abstract finite-matrix linear-algebra lemmas (Temple–Kato, Weyl deflation, Gershgorin DD, Hankel Sylvester) while the 2D YM / instanton rational SDP bounds ran in C/Python. | Embed actual certified rational SDP dual witnesses & finite-truncation Hamiltonian matrix bounds inside Lean, OR unify the abstract operator lemmas into **G7/G8**. |
| 3 | **`math0/catalog.json` Non-OEIS First Formalizations (`v4.33.1`, 8+ Landmark Research Theorems)** | **Toolchain `< v4.35.0-rc2` (`v4.33.1`) + Monorepo + `module` absent.** Live `catalog.json` audit confirms high-notability published research theorems: **(a) Blekherman–Teitler (`arXiv:0805.3777`)** maximal tensor rank $\le 2\times$ generic rank; **(b) Gowers–Long (`arXiv:1609.08688`)** $F(k^2) \ge k^3$ & supermultiplicativity; **(c) Poisson Conjecture (`arXiv:math/0608009`)** dim-3 failure & Jacobian implication; **(d) Erdős–Wetzel (`Erdős #1119`)**; **(e) Goodman–Goodman (`Erdős #1121`)**; **(f) Bugeaud `p`-adic Littlewood (`Prob 10.8`) & Mahler Z-numbers (`Prob 10.9`)**; **(g) Erdős–Hajnal (`Erdős #750`)**; **(h) Moon–Moser (`Erdős #775`)**. | **HIGH-ROI UPGRADE BACKLOG!** Upgrade individually (1 theorem per standalone repo) to `v4.36.0` + matching Mathlib + `module`, pin `formal-conjectures@c77fdd446d` statement in `Challenge.lean`, exclude all 74 routine OEIS lemmas. Blekherman–Teitler & Gowers–Long jump straight to **Tier 1** once ported to `v4.36.0`! |
| 4 | **`incentre-lattices` PR `#121`** (`d1b1e414bde4...`) — Six-cube double bridge $L \ge 1797945/3219178 > 1-1/\sqrt{5}$ | Zero Lean files (certified in pure $\mathbb{Z}$/Python). | Port 414,720-facet-pair integer certificate to Pure-`Init` Lean `v4.36.0` with `module` -> strong Tier 1! |
| 5 | **`rigid-realizations` L880 all-880-real** (PR `#14@af32f535...`) | Zero Lean on `main`; exact rational/Maple-style certificate pending independent Lean proof. | Formalize Sturm/Krawczyk real-root certification & complex-root exclusion inside Lean. |
| 6 | **`relative-equilibria` PR `#16`** (`d1fb6e713b08...`) — 8/9/10 equal-mass existence certs | Zero Lean on `main`; completeness unproved. | Port Krawczyk existence/uniqueness + Morse index to Lean; claim existence only (never completeness). |
| 7 | **`certified-orbits`** (`main@f3b86e7ea798...`, PRs `#10/#11/#12`) | No orbit certified yet; PR `#12` explicitly rejects proofs. | Build rigorous $C^1$ integrator + symmetry reduction + Krawczyk figure-eight certificate + Lean replay (else Exclude). |
| 8 | **`gfq-codes` `main`** (`results/gf7-upper-bounds`) & **PR `#19`** (`7310a39ef5b0...`) | `[55,10,40]_7` exclusion & 1,519 Delsarte table scan certs are Python-exact, not Lean. | Formalize top 3–5 improved dual LP certificates in Lean `v4.36.0` (analogous to T1 #9). |
| 9 | **`finite-state-proofs`** (`main@fd300ba16aab...`, PR `#5@dd810d40...`) | Zero Lean on `main`; Python transfer-matrix proofs. | Port transfer-matrix model, induction, and square-law theorem to Lean `v4.36.0`. |
| 10 | **`math0` PR `#97`** (`5e0bcbbe5119...`) — `statements_only/` | **41 files with `sorry=1` each**, unproved, outside Lake. | No Palomar path until genuinely proved & licensed (never claim `abc`/Vojta/ERH solved!). |
| 11 | **`optifab`** (`main@b37bbdf08a37...`, `formal/PlantGate/Spec.lean`) | **24 `sorry`s**, `v4.35.0`, `LICENSE:OTHER`. | Eliminate all 24 sorries, upgrade to `v4.36.0`/`module`, standard root license (or exclude file). |
| 12 | **`formal-claims-audit`** (`main@ca65003542d0...`, `boltzmann-lumpability-metashield`) | **`MetaObserverShield.lean` has `4 native_decide`**. | Replace all 4 `native_decide` with kernel proofs (or remove file) and re-audit 212 theorems. |
| 13 | **`weft-loom` PR `#53`** (`c307f109ebde...`, `OrthogonalForgettingCert.lean`) | `243`-file monorepo, mixed `v4.35.0`, no `module`. | Extract single study (`264` thms), port to `v4.36.0`/`module`, bridge cleared Gram algebra to `Int`. |
| 14 | **`braid` PRs `#1` (`038568eb...`) & `#3`** | Zero Lean on `main`; PRs open (`75 []` Hodge/Borromean/Cayley–Menger). | Merge/pin standalone `module` repo; curate concise `Challenge.lean`. |
| 15 | **`cave-expedition`** (`main@4d5f6d0edacc...`, `GaugeShadow.lean`) | `218 L` / `24` thms; finite witness insufficient for self-claimed `N2`. | Prove general-family obstruction + full tomography prior-art audit before submission. |
| 16 | **`bayt-al-hikma`** (`main@b6e008cddf75...`) — al-Kāshī, Sharaf al-Ṭūsī, Ibn Sahl | Mostly `N0` classical/historical formalizations. | Frame around a general structural theorem (e.g., all-aperture Ibn Sahl TIR immunity) + primary-source historical scholarship (else Exclude as `N0`). |
| 17 | **`optifab` PR `#38`** (`c3c98603a548...`, `339 []` Morse/heritage) | Bundles strong Morse-inertia theorem with `N0` al-Bīrūnī identities; `LICENSE:OTHER`. | Split out exact rational Morse inertia / Sylvester congruence into standalone Apache-2.0 repo. |
| 18 | **`math0` PR `#63`** (`5e8323f9cfb5...`, `MesaNetAnd2DCA.lean`) | **`10,849 L > 10,000 L` Palomar per-file cap** + monorepo + `mod=0`. | Split into 2+ modules `< 6,000 L` each, add `module`, expose 20 headline SPD/CG & 2-DCA Eckart–Young theorems. |
| 19 | **`works` PRs `#42` & `#43`** (`35` + `35` Lean thms) | **`MISSING_LICENSE`** at repo root; engineering framing. | Extract standalone licensed `module` repo focusing purely on equivariant Dekker determinant / Kuramoto Wilkinson theorem. |
| 20 | **`aska-physical/{fibral-rigidity, graph-fab, funi-floors, venturi-collars, cfrp-strengthening}`** | **`MISSING_LICENSE`** (or ambiguous `LICENSE:CC`); zero Lean files (Python/C11 exact-$\mathbb{Q}$ certificates). | Port exact Sturm–Habicht / Schur-box / Krawczyk / Bloch theorems to Lean `v4.36.0` with clean SPDX `LICENSE`. |
| 21 | **`Foundation-0/gravity` PRs `#37/#38`** (`v4.35.0`, `120`/`28` thms) | Thin integer arithmetic; known-framework MOND/Jeans scope. | Requires standalone deep spectral/ODE theorem; otherwise Exclude. |
| 22 | **`math0` PRs `#109` (`29` pub) & `#111` (`40` pub)** — qLDPC Weight-6 & BP+OSD | Small standalone certificate suites (`390 L` / `629 L`); best grouped in **G5**. | Bundle with `gfq-codes#22/#23` into **G5** (`CSSBound` unified family). |
| 23 | **`math0` PR `#96`** (`abd98beb...`, `exact-formal-conjectures`, `20` pub thms) | Small `418 L` multi-topic cert (`Conway`, `Dittert`, `Golay`). | Strengthen one target into a general theorem or fold `Golay` into **G6**. |
| 24 | **`point-charges` PRs `#38` & `#39`** (Riesz minima / Atiyah–Sutcliffe / OQP40) | **Zero Lean files** (live diff confirms `0` `.lean` files — pure exact-$\mathbb{Q}$ Python/C). | Formalize exact Atiyah–Sutcliffe or Riesz energy-crossing certificates in Lean `v4.36.0`. |
| 25 | **`rigid-realizations` PR `#28`** (`120` thms `WilkinsonRigidityGuard`) | Applied numerical-conditioning guard (`ConnellyStressMatrix` + `K33ConicPureCondition`). | Extract pure Connelly stress-matrix / $K_{3,3}$ conic rigidity theorem into **G8** (drop binary64 guard framing). |

---

## 6. Exclude — Do Not Submit to Palomar (16 Taxonomy Classes)

1. **All 74 Routine OEIS Lemmas (`math0/results/oeis-*`):** Independently assessed inside `math0/RESULTS.md` as *"0 substantial and 74 routine"*. Grouping routine lemmas does NOT cure Notability `< 4`. *(Exception: PR `#112` All-$r$ Fuss–Catalan Quasimodular + Weierstrass–Padic is Tier 1 #1!)*
2. **Classical/Textbook `N0` Identities & Known-Framework Physics:** `gravity` (`GravityClaims`, `Wave10..12`), elementary `bayt-al-hikma` arithmetic tables, `continuum` small arithmetic witnesses.
3. **Engineering, CUDA/PTX, Hardware, Benchmark, Harness, Governance & SOP Lean:** `silikernels`, `holoemit`, `aletheia` (`Law2bTransformRescue`, `Sop12ZeroDrop`, `TangentialApertureGate`, `CognitiveDiversityGate`), `ground0` F1/horology/vehicle/aero-maritime operator packages, `ground0#52` engineering packages (`honex24-causal-controller`, `batched-dual-proj-honex`, `k8v4-softmax-tube-law`, `orbital-conjunction-wilkinson`, `binary64-cliff-atlas`, `hist0ria-dead-branch-certs`, `cad-truss-equivariant-dekker`, `powergrid-kuramoto-wilkinson`), `silisense`, `silistack`, `abios`, `weft`.
4. **Unproved `statements_only` (`math0#97`):** 41 files with `:= sorry`, including unproved `abc`/Bombieri–Lang/Vojta/ERH statements.
5. **Misformalization Reports (`math0` 7 entries):** `bugeaud06-problem-10-6-variant-1`, `erdos142` (2x), `erdos319`, `erdos409`, `green44`, `erdos1180` (upstream bug reports, not proofs).
6. **External-Author Forks (48 public forks excluded at discovery):** Including `virtual-human`, `warp-drive`, `ahrazzle/{conway-99, erdos-875-carry-lemmas, gf2m-circuits, mobius-x1, integer-mult-bounds, integer-factoring, quasi-rh-hillclimb, radius-three-parity, yang-mills-mass-gap-auto-research}`, and upstream `Proven-Commons` imports.
7. **Private Repositories (`PRIV=0`):** Unconditionally excluded (empty set in this audit).
8. **`sorry > 0` Subtrees:** `optifab/formal/PlantGate/Spec.lean` (`24`), `math0#97` (`41`), third-party `formal-claims-audit/notes/pinned-sources`.
9. **`native_decide > 0` Subtrees:** `formal-claims-audit/.../MetaObserverShield.lean` (`nd=4`).
10. **Missing/Ambiguous Root `LICENSE`:** `aska-physical/{fibral-rigidity, works, graph-fab, funi-floors, funi-frame, venturi-collars}`, `optifab` (`OTHER`), `cfrp-strengthening` (`CC`).
11. **Below-Minimum Toolchains:** `math0/lean` (`v4.33.1`), `point-charges/formal` (`v4.18.0`).
12. **Monorepos, Missing `module`, & Over-Cap Files:** No monorepo may be submitted directly; `MesaNetAnd2DCA.lean` (`10,849 L`) exceeds 10,000 L cap.
13. **Zero-Lean Main Repositories:** `certified-orbits`, `relative-equilibria`, `fractals`, `braid`, `weft`, `abios`, `sililoop`, `silitrain`, `silisense`, `silistack`, `funi-frame`, `core-init`, `physics0`.
14. **Overclaimed Famous Conjectures / Known-Framework Physics:** Never submit unproved `abc`/Vojta/ERH or 2D YM / MOND framework reproductions as solved breakthroughs.
15. **Duplicated Primitives / Infrastructure Anthologies:** Standalone `RatQ`/`FieldQ`/`IntDiffRing`, `core-init`, `Proven-Commons` parser anthology (`v4.35.0`).
16. **Empirical ML Releases & Benchmarks:** HF model checkpoints (`SiliQwen`/`SiliGemma`/`SiliGoedel`), Blackwell kernel benchmarks, controller ablations without a standalone mathematical theorem.

---

## 7. Complete 47-Repository Coverage Matrix (Live-Corrected)

| # | Repository (All Public, `isPrivate=false`, `isFork=false`) | Verified Anchor (40-char / Short SHA) | Best Candidate(s) | Best Tier | Disposition / Key Blocker |
|---:|---|---|---|---|---|
| 1 | `Foundation-0/math0` | `main@39ac8160b5ed...`; `#112@98cc62adb088...`; `#87@98292fa17a0d...`; `#101@d8058dd880f5...` | All-$r$ Fuss–Catalan + Weierstrass–Padic (**T1 #1**); Graph Rayleigh 4-Vertex (**T1 #4**); Strassen Catalytic (**T1 #7**); General-$q$ Incidence/Matroid (**T1 #11**); non-OEIS `v4.33.1` proofs (T3) | **T1** | Monorepo; 74 routine OEIS + 41 `statements_only` excluded; `MesaNetAnd2DCA` `10,849 L`. |
| 2 | `Foundation-0/continuum` | `main@627d439d8fff...`; `#60@4b6d4179d40c...`; `#65@3cb2ccc41c21...` | Leech $\pi$-Defect (**T1 #2**); Coxeter Non-ADE (**T1 #5**); $\pi$ Dichotomy (**T1 #6**); Kähler–Schur–PT–Krein (**T1 #8**); **G1** anchor; `#65/#64/#63` (T3) | **T1** | Monorepo; `module` + `CReal`/`RatQ` bridge; `#65` Lean is abstract matrix soundness only. |
| 3 | `Foundation-0/ground0` | `main@5c05b8c83903...`; `#52@5865e3bfaf74...` | Barba Dyadic (**T1 #3**, pure `Int`, `[]`); GF(7) Delsarte mirror (**T1 #9**); Hone $S^3$ mirror (**T1 #10**); Kissing 10D & `d=17..23` (T2 / **G4**) | **T1** | Monorepo; `main` README has merge markers (fixed in `#52`); engineering packages excluded. |
| 4 | `Foundation-0/gfq-codes` | `main@b58d382eace3...`; `#21@be5f94cb67f4...`; `#22@ad802f52ad0d...` | GF(7) Delsarte Wall (**T1 #9**); `#22` Wall-Break (T2 / **G6**); `#19`/main Python certs (T3) | **T1** | Clean Apache-2.0; add MacWilliams lemma for full code-size closure. |
| 5 | `Moissanite-Labs/hone` | `main@14b99ef60533...` (`#7` MERGED `06d7723e...`) | Universal $F_4$ $S^3$ Minimax + 600-Cell Deep Hole (**T1 #10**) | **T1** | Extract `SphereCoveringS3.lean` only; drop ML/RoPE/byte-footprint files. |
| 6 | `Foundation-0/point-charges` | `main@98e7f8cd79bf...` (`#40` MERGED `d043dba4...`); `#38`, `#39` | Maxwell `n=4` soundness lemmas (**T3** — octree ran in C/Python); `#38/#39` (0 Lean, T3) | **T3** | Downgraded from T1 on live Statement-Alignment check; exclude `v4.18.0` `formal/`. |
| 7 | `Foundation-0/f0` | `f0#86@d10425d2ff7c` | Breakthrough tracker (`146` verified, `9,257` core thms) | **Exclude** | Hub/tracker only; no standalone math theorem package. |
| 8 | `Foundation-0/incentre-lattices` | `main@b5fe513609e2`; `#118/#119/#120/#123` | `#118` elasticity (`84`), `#119` signless Laplacian (`147`), `#120` TKNN (`184`), `#123` $\mathbb{Q}(\sqrt{7})$ (`27`); `#121` six-cube (T3, 0 Lean) | **T2** | MIT; open PRs need line-by-line audit & standalone extraction. |
| 9 | `Foundation-0/rigid-realizations` | `main@7efc241188e8`; `#27`, `#28`, `#14` | `#27` `HarmonicPoincareHopf` (`310` Lean, T2); `#28` Wilkinson (`120` Lean, T3); L880 (0 Lean, T3) | **T2** | Main has 0 Lean; `#27` is strong T2 / **G8** candidate. |
| 10 | `aska-physical/fibral-rigidity` *(org fixed)* | `main@95908460d17e` | `#12` Bloch double-bridge; `#11` prestress inertia | **T3** | `MISSING_LICENSE`; 0 Lean on `main` (C11/exact-$\mathbb{Q}$). |
| 11 | `Foundation-0/gravity` | `main@6ace5ee42eac` | `#37` multi-fluid Jeans (`120` Lean); `#38` orbital Wilkinson (`28`) | **T3** | `v4.35.0`; thin arithmetic; known-framework MOND scope. |
| 12 | `Foundation-0/quotient-lp-bounds` | `main@0b490a456caf` | `CleanRoomTimeCutDuality.lean` ($N_{\min}=18$, `30` thms) | **T2** | Apache-2.0; compact & clean finite separation. |
| 13 | `Foundation-0/cave-expedition` | `main@4d5f6d0edacc` | `GaugeShadow.lean` (`24` thms) | **T3** | Finite witness; needs general-family proof & prior-art check. |
| 14 | `Foundation-0/bayt-al-hikma` | `main@b6e008cddf75` | al-Kāshī, Sharaf al-Ṭūsī, Ibn Sahl heritage operators | **T3** | Mostly `N0` classical/historical; needs general theorem or Exclude. |
| 15 | `Foundation-0/fractals` | `main@2d2836d2f902` | None on `main` | **Exclude** | 0 Lean on `main`; empirical/calibration PRs. |
| 16 | `Foundation-0/verge` | `main@4d22f22ca9e0` | `VergeCore` (`103/103 []`); `#13` (`152 []`) | **T2** | Proof-system infrastructure; verify Notability `>= 4`. |
| 17 | `Foundation-0/braid` | `main@16fc64e2f8bb`; `#1`, `#3` | `#1` `BraidCore` (`75 []`); `#3` Hodge complexes | **T3** | 0 Lean on `main`; merge/pin open PRs first. |
| 18 | `Foundation-0/spectral-inertia` | `main@5483bcc55d7a`; `#6`, `#7`, `#8` | `#8` (`152 []`), `#7` `CurlSchur` (`222`), `#6` Krawczyk–Morse (`115`) | **T2** | Apache-2.0; best grouped in **G8**. |
| 19 | `Foundation-0/core-init` | `main@2fc1f16c22ff` | `#1` `CoreInit` (`234 []`) | **Exclude** | Duplicated arithmetic primitives, not a research theorem. |
| 20 | `Foundation-0/certified-orbits` | `main@f3b86e7ea798` | Draft PRs `#10/#11/#12` | **T3** | No orbit certified yet; PR `#12` explicitly rejects proofs. |
| 21 | `Foundation-0/relative-equilibria` | `main@d63d6ff066f0`; `#16` | 8/9/10 equal-mass existence certs | **T3** | 0 Lean; exact-$\mathbb{Q}$ Python certs only. |
| 22 | `Foundation-0/silic0n` | `main@e9de1cfff2e8` | `HBRIIntertwiner` (`353`), `FlowCutConservation` (`104`) | **T2** | Large frontier-spec monorepo; needs curation. |
| 23 | `Foundation-0/finite-state-proofs` | `main@fd300ba16aab`; `#5` | 11 recurrences + 211 certs + square-law | **T3** | 0 Lean on `main`; Python finite-state proofs. |
| 24 | `Foundation-0/formal-claims-audit` | `main@ca65003542d0` | `boltzmann-lumpability-metashield` (`212` thms) | **T3** | `MetaObserverShield.lean` has `nd=4`; fix before submission. |
| 25 | `Foundation-0/quantum` | `main@f48242594efb`; `#3` | `CavityQedTrkCert` (`25` thms) | **T2** | Small; best bundled in **G7**. |
| 26 | `Foundation-0/physics0` | `main@a83b24953312` | Hub only | **Exclude** | 0 Lean on `main`. |
| 27 | `Foundation-0/aletheia` | `main@304cdf9c4a3e` | 58 SOP/governance Lean files | **Exclude** | Methodology/governance gates, not research mathematics. |
| 28 | `Foundation-0/proven-commons` | `main@07f007699cee` | 18 parser/codec packages (`v4.35.0`) | **Exclude** | Engineering parser anthology. |
| 29 | `Moissanite-Labs/siliquant` | `main@016bb3bc4645`; `#178` | `#178` chiral `Had.16.3` (`95` thms) | **T2** | ML quantization monorepo; fold `#178` into **G6**. |
| 30 | `Moissanite-Labs/silikernels` | `main@6f6548e693b3` | `ProximityBarrierSilicon`, `SixHundredCellPacketLUT` | **Exclude** | CUDA/silicon kernel benchmarks. |
| 31 | `Moissanite-Labs/transverse-interp` | `main@da341045ac52`; `#13` | `GLGauge` (`315`), `Polymer` (`400`), `SpectralPhase` (`32`) | **T2** | Mixed ML/math monorepo; extract pure math core. |
| 32 | `Moissanite-Labs/weft` | `main@675d7ea10f08` | Software runtime PRs | **Exclude** | 0 Lean on `main`. |
| 33 | `Moissanite-Labs/weft-loom` | `main@f9b86e6ca566`; `#53` | `#53` `OrthogonalForgettingCert` (`264` thms) | **T3** | 243-file monorepo, mostly `v4.35.0`; extract & port. |
| 34 | `Moissanite-Labs/holosphere` | `main@c8b3713b3696` | Cayley $SO(3)$ cover, `QuatStrang`, `HoloSphereInvariants` | **T2** | Mixed ML/geometry; extract single geometric theorem. |
| 35 | `Moissanite-Labs/holoemit` | `main@0fa2b73db568` | Verified PTX/AVX-512 compiler (16 Lean files) | **Exclude** | Compiler/silicon engineering. |
| 36 | `Moissanite-Labs/abios` | `main@b352baf5bff4` | Wire protocol spec | **Exclude** | 0 Lean. |
| 37 | `Moissanite-Labs/sililoop` | `main@bfad53c5f938` | ML runtime | **Exclude** | 0 Lean. |
| 38 | `Moissanite-Labs/silitrain` | `main@732a7b6296f6` | Training library | **Exclude** | 0 Lean. |
| 39 | `Moissanite-Labs/silisense` | `main@60a5be1210af` | Telemetry/airlock | **Exclude** | 0 Lean. |
| 40 | `Moissanite-Labs/silistack` | `main@e04d4cc48c80` | Manifest/DAG planner | **Exclude** | 0 Lean. |
| 41 | `aska-physical/optifab` | `main@b37bbdf08a37`; `#31`, `#38` | `#31` $\mathbb{Q}[i]$ Cayley–Schur (`225 []`, T2); `#38` Morse (`339 []`, T3); `PlantGate` (`24 sorry`, Exclude) | **T2** | `LICENSE:OTHER` at root; extract `#31`/`#38` standalone with Apache-2.0. |
| 42 | `aska-physical/works` | `main@d316642c36b8`; `#42`, `#43` | `#42` Dekker (`35` Lean); `#43` Kuramoto (`35` Lean) | **T3** | `MISSING_LICENSE` at root; engineering framing. |
| 43 | `aska-physical/graph-fab` | `main@d669f233212e`; `#3` | Sturm–Habicht spectral certifier | **T3** | `MISSING_LICENSE`; 0 Lean (Python/C11). |
| 44 | `aska-physical/funi-floors` | `main@c1c1c4cd4045`; `#15` | Schur-box checkerboard inertia | **T3** | `MISSING_LICENSE`; 0 Lean (exact-$\mathbb{Q}$). |
| 45 | `aska-physical/funi-frame` | `main@17d05bb376d0` | Thermal/engineering model | **Exclude** | `MISSING_LICENSE`; 0 Lean. |
| 46 | `aska-physical/venturi-collars` | `main@34fa64f86a3e`; `#10` | Exact sqrt cavitation enclosure | **T3** | `MISSING_LICENSE`; 0 Lean. |
| 47 | `aska-physical/cfrp-strengthening` | `main@217220a77924`; `#24` | Row-Lipschitz Krawczyk | **T3** | Ambiguous `LICENSE:CC`; 0 Lean. |
