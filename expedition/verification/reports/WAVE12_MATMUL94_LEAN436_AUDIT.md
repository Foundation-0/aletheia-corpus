# Wave-12 Cold Kernel Replay & `W4-OBS-2` Audit: `lukehutch/matmul-9-ov-4` (`3ab70665c4`) on `Lean 4.36.0`

**Audit ID:** `WAVE12-MATMUL94-LEAN436-AUDIT` (`EXP-Q28c`)  
**Mode:** Full local cold scrubbed replay (`Lean 4.36.0` + `leanchecker --fresh` + `AxiomAudit.lean` + 3-mode Python `-I` parity + `dag_check.py` + `aletheia audit-check --lean-audit`, CPU-only, `0` GPU touch, `0` pushes)  
**Target Audited:** `https://github.com/lukehutch/matmul-9-ov-4` @ `3ab70665c47dd9a9d32b1ab4cbde0eb06c9a6a6f` (`Lean v4.36.0`, zero-Mathlib / `packages: []`, `7,623` Lean LoC across `7` `.lean` files, `85` public theorems)

---

## 1. Executive Verdict (`W4-OBS-2`: Statement-Fidelity, Kernel-Validity & Reuse Hygiene)

| Audit Gate | Result | Quantitative / Verbatim Receipt |
|---|---|---|
| **Cold `Lean 4.36.0` Build (`lake build`)** | **`PASS`** | `14/14` jobs built from clean `.lake`-free state under `env -i` (`CUDA_VISIBLE_DEVICES=""`, `OPENBLAS_NUM_THREADS=1`), `EC=0`, `0` warnings, **`25.928s`**. |
| **Fresh Kernel Replay (`leanchecker --fresh MatMul94`)** | **`PASS`** | Full environment re-typechecked from scratch in a fresh `Lean 4.36.0` kernel instance (`EC=0`, **`63.590s`**), ruling out `.olean` corruption or environment mutation. |
| **Axiom Surface (`AxiomAudit.lean`, `85/85` theorems)** | **`PASS (Zero Unsound Axioms)`** | `0/85` `sorryAx`, `0/85` `Lean.ofReduceBool` (`native_decide`), `0/85` custom `axiom`/`opaque`. Exact split: **`3/85` `[]`** (zero axioms), **`32/85` `[propext, Quot.sound]`** (`0` `Classical.choice`, including **all `16/16`** `Log2Bracket` Pass constructive witnesses), **`50/85` `[propext, Classical.choice, Quot.sound]`** (standard Lean classical, traced strictly to `by_cases` and `grind` over decidable `Nat`/`Int`). |
| **3-Mode Pure-Python Verifier (`matmul_9_4_constant_check.py`)** | **`PASS (Bit-Identical)`** | `python3 -I -B -W error`, `-I -B`, and `-I -O -B` all exit `0` (`31.598s` total / `~10.53s` per run) with bit-identical stdout (`SHA-256 = d9bbbce128af1f087cd55c87fcc6f90308c16996f7905f0f5a90072adac87412`), **`333/333 checks PASSED, 0 FAILED`** (exact `PolyQ` over $\mathbb{Q}$ + 44-digit outward-rounded `Decimal` interval B&B + paired negative-control mutants). |
| **Backward-DAG Verifier (`dag_check.py`)** | **`PASS` (1 minor `-W error` note)** | `python3 -I -B` exits `0` in **`0.056s`** (`122` `.tex` labels, `287` refs, `77` ascending equation blocks, `0` forward-DAG violations). Under `-W error`, still exits `0` after emitting two finalizer `ResourceWarning`s (`open(...).read()` without `with` at lines `100` and `150`). |
| **`aletheia audit-check --lean-audit --json`** | **`0` Soundness Defects / `10` Default Import Flags** | Scanned all `7` `.lean` files: `crlf=0`, `leak=0`, `lean_notices=0`, `0` `sorry`/`axiom`/`native_decide`/`unsafe`/`extern`. Default `--lean-audit` reported `10` `LEAN4_NON_INIT_IMPORT` findings solely on intra-package `import MatMul94.*` lines (handled by `--allow-project-import MatMul94` once `"packages": []` is verified); the zero-import root module `MatMul94/Log2Bracket.lean` (`1,048` LoC) passed with **`0` findings and `0` notices**. |
| **`W4-OBS-2` Statement Fidelity** | **`PASS (Honest Integer Scope)`** | Exact integer recurrences (`L_pass`, `P_seq`, `schonhageRank`, `ValidPassTriple`, `ValidPostBini` vs. `ValidPostBiniUpper`) match Pass (2026) and Schönhage (1981) with zero proxy smuggling, and `README.md:116` / Paper Table 5 explicitly disclose the analytical/tensor-level claims verified in text/Python rather than Lean. |
| **License & Reuse Hygiene (`LICENSE` Gate)** | **`CAUTION: UNLICENSED (`licenseInfo: null`)`** | **No `LICENSE` file or SPDX header** exists in `lukehutch/matmul-9-ov-4` (default all-rights-reserved copyright). **Do NOT copy code verbatim** into `aletheia` or `holosphere`; only clean-room re-derive general mathematical patterns with explicit citation. |

**Overall Law-4 Status:** **`GENUINE_PURE_KERNEL_LEAN436_VERIFIED_ARTIFACT` (`UNLICENSED_UPSTREAM_CLEAN_ROOM_ONLY`)**

---

## 2. Repository Inventory & Cold Replay Receipts

### 2.1 Pinned Tree & Line Counts (`3ab70665c47dd9a9d32b1ab4cbde0eb06c9a6a6f`)
- **Toolchain & Manifest:** `verification/lean/lean-toolchain` pins `leanprover/lean4:v4.36.0`; `verification/lean/lake-manifest.json` specifies `"packages": []` (zero Mathlib, zero Std4/Batteries, zero C FFI). Note that no `.github/workflows` CI directory is shipped upstream, making independent local cold replay mandatory.
- **Exact Line Counts (`wc -l`):**
  - **Lean Formalization (`7,623` LoC across `7` files):**
    - `MatMul94/Log2Bracket.lean`: `1,048` LoC (pure-`Nat` dyadic `Log2Ge`/`Log2Le` calculus + `Q = 2^32` verified squaring engine + Euler sandwich + quadratic/cubic AM-GM)
    - `MatMul94/LayerConstraints.lean`: `1,244` LoC (formal `Int` polynomial algebra `Poly := Nat -> Int`, Layer 1–5 identities, `openai_5M_tight_eps_deg`, `exact_Lk_sandwich`, `pole_cascade_exact`, `finite_schonhage`)
    - `MatMul94/UniversalBounds.lean`: `3,633` LoC (`ValidPassTriple`, `ValidPostBini`, unimodality `f_mono_{inc,dec}_range`, 9-band + tail fixed-point `d_boot` universal lower bounds across `9` exponents)
    - `MatMul94/ConstructiveWitnesses.lean`: `1,069` LoC (`16` pre/post-Bini constructive Pass witnesses + `4` `Str_3^{⊗N}` direct-sum and single-matrix Schönhage witnesses)
    - `MatMul94/GeneralLimits.lean`: `508` LoC (Remark 4.5 meta-family universality, `general_bini_deg_horizon`, Strassen/Pan/`Str_3` counterexamples, `supermultiplicative_bound_le_9_4`, $V=16$ and $V=81$ small-$V$ consistency witnesses)
    - `MatMul94.lean`: `14` LoC; `AxiomAudit.lean`: `107` LoC (`85` `#print axioms` commands)
  - **Manuscript & Python Companion (`4,202` LoC):** `matmul_9_4_constant.tex` (`1,107` L), `matmul_9_4_constant.bib` (`258` L), `README.md` (`150` L), `verification/matmul_9_4_constant_check.py` (`1,884` L), `verification/dag_check.py` (`217` L), `verification/plot_bounds.py` (`573` L), build configs (`13` L) — **`11,825` total lines**.

### 2.2 `aletheia audit-check` Behavior on Multi-File Pure-`Init` Lake Packages
Running `aletheia audit-check .../verification/lean --lean-audit --json` scanned all `10` files (`7` `.lean` files) and confirmed:
- `crlf_count = 0`, `leak_count = 0`, `lean_notices_count = 0`, `path_findings_count = 0`, `symlink_count = 0`.
- **Zero soundness or escape-hatch triggers** (`0` `sorry`, `0` `axiom`, `0` `native_decide`, `0` `unsafe`, `0` `@[extern]` / `@[implemented_by]`).
- All `10` `lean_findings` had code `LEAN4_NON_INIT_IMPORT` on intra-package module imports (`MatMul94`, `MatMul94.Log2Bracket`, `MatMul94.LayerConstraints`, `MatMul94.UniversalBounds`, `MatMul94.ConstructiveWitnesses`, `MatMul94.GeneralLimits`), whereas the root module **`MatMul94/Log2Bracket.lean` produced `0` findings and `0` notices**. Because `lake-manifest.json` has `"packages": []` and `Log2Bracket.lean` has zero `import` lines, the entire 7-file DAG is transitively pure-`Init`.

---

## 3. Exact `85`-Theorem `#print axioms` Breakdown vs. `holosphere` (`51/51`)

Executing `lake env lean AxiomAudit.lean` (`0.247s`, `EC=0`) after `lake env leanchecker --fresh MatMul94` (`63.590s`, `EC=0`) yielded `85` theorem entries with **`0` `sorryAx` and `0` `Lean.ofReduceBool`**:

| Module (`LoC`) | Audited Theorems | `[]` (`0` Axioms) | `[propext, Quot.sound]` (`0` `Classical.choice`) | `[propext, Classical.choice, Quot.sound]` |
|---|---:|---:|---:|---:|
| `MatMul94/Log2Bracket.lean` (`1,048`) | `7` | `0` | `4` (`pow10_301_le_pow2_1000`, `pow2_1000_le_pow10_302`, `pow10_1000_le_pow2_3322`, `pow2_3321_le_pow10_1000`) | `3` (`add_two_pow_lt_eight`, `add_two_div_sub_one_pow_lt_22`, `sixteen_mul_sub_one_pow_le`) |
| `MatMul94/LayerConstraints.lean` (`1,244`) | `18` | `0` | `10` (`pure_telescoping_zero_gain`, `primal_telescoping_identity`, `gap_window_disjoint`, `lagrange_uncoupling_constraints`, `inner_eta_pole_clearing_necessity`, `slabbing_barrier`, `exact_Lk_sandwich`, `pole_cascade_exact`, `hidden_constant_bounds`, `finite_schonhage`) | `8` (`effort_surplus_positive`, `same_slot_multi_eps_collision`, `cubic_rate_gap`, `pass_rate_strictly_above_9_4`, `c_min_polynomial_bound`, `cauchy_schwarz_balanced_words`, `openai_5M_tight_eps_deg`, `multivariate_bini_worse`) |
| `MatMul94/UniversalBounds.lean` (`3,633`) | `23`* | `0` | `1` (`ValidPostBiniUpper.to_ValidPostBini`) | `22` (`universal_round_necessary`, `w18_vk9_lt_Ek4`, `universal_vk_pow_gt_w_pow`, `universal_c_min_all`, `9` `universal_vk_lb_*`, `9` `universal_post_bini_lb_*`) |
| `MatMul94/ConstructiveWitnesses.lean` (`1,069`) | `21` | `0` | **`16` (all `8` `witness_pre_*` + all `8` `witness_post_*`)** | `5` (`natChoose_central_bounds`, `4` `witness_str3_*`) |
| `MatMul94/GeneralLimits.lean` (`508`) | `16` | `3` (`exact_V_16_witness_9_4`, `exact_V_81_witness_9_4`, `blaser_excludes_16_allows_81`) | `1` (`counterexample_strassen_1969`) | `12` (`remark45_*`, `general_bini_deg_horizon`, `counterexample_pan_1978`, `3` `counterexample_str3_*`, `supermultiplicative_bound_le_9_4`, `bernoulli_add_one_lt_two`, `small_V_*`) |
| **Total (`7,623` LoC)** | **`85`** | **`3` (`3.5%`)** | **`32` (`37.6%`)** | **`50` (`58.8%`)** |

*\*Note: `AxiomAudit.lean` groups `22` theorems under Section 3 and places `ValidPostBiniUpper.to_ValidPostBini` (`UniversalBounds.lean:39`) on line `107` (`7 + 18 + 22 + 21 + 17 = 85`).*

### Why `35/85` Are `0`-`Classical.choice` While `50/85` Pull In `Classical.choice` (vs. `holosphere` `51/51`)
- **All `16` Pass constructive pre/post-Bini witnesses (`witness_pre_*`, `witness_post_*`), the entire `Log2Ge`/`Log2Le` squaring engine (`Log2Bracket.lean:64–500`), `primal_telescoping_identity`, `exact_Lk_sandwich`, `pole_cascade_exact`, and `finite_schonhage` (`35/85` total) are already `100%` free of `Classical.choice`!**
- All `50` `Classical.choice` dependencies stem from **two purely tactical Lean 4.36.0 idioms** over decidable `Nat`/`Int` propositions (zero mathematical non-constructivity):
  1. **`by_cases` instead of `if h : ...` (`dite`):** In `Log2Bracket.lean:54,60`, the 5-line helper `lt_of_pow_lt_pow_left` (`a^n < b^n -> a < b`) splits via `by_cases h : a < b` (`Classical.em`), infecting `universal_round_necessary` (`UniversalBounds.lean:138`) and all `22` downstream universal lower bounds (`universal_vk_lb_*`, `universal_post_bini_lb_*`), as well as `GeneralLimits.lean:313` (`supermultiplicative_bound_le_9_4`). Replacing `by_cases h : a < b` with `if h : a < b then exact h else ...` (`Nat.decLt`) eliminates `Classical.choice` identically to `HoloSphereCrossSpineBridges.lean`.
  2. **`by grind` on `Int` polynomial identities:** Used in `Log2Bracket.lean:534,1027,1041` and `LayerConstraints.lean:930,1159` (`cubic_rate_gap`, `openai_5M_tight_eps_deg`, `multivariate_bini_worse`); `grind`'s internal proof reconstruction in `Lean 4.36.0` emits `Classical.choice`, whereas explicit `Int` ring rewrites stay in `[propext]` / `[propext, Quot.sound]`.

---

## 4. `W4-OBS-2` Statement-Fidelity & Epistemic Scope Check

1. **Exact Integer Parameter & Recurrence Fidelity (`UniversalBounds.lean:17–38`, `LayerConstraints.lean:947,1120,1194`):**
   - `w_pass c d = ⌊(c+2)^{2d}/(d+1)⌋`, `u_pass c d = c^{2d}`, `Lambda_pass c d = ⌊w/u⌋^2`, `v_k_pass c d k = w^2 * Lambda^k`, `E_k_pass c d k = 64^k * w^9 * (2 * L_pass c k - 1)^{6d}`, where `L_pass` implements exact ceiling division `(3 * L - 1 + (c - 2)) / (c - 1)`.
   - **Soundness Polarity Across Bini Conversion:** Universal **lower** bounds (`universal_post_bini_lb_*`) assume the **weaker** predicate `ValidPostBini` (using Pass Lemma 2.9's tracked formal degree $S^{2k-1}$), whereas constructive **upper** witnesses (`witness_post_*`) inhabit the **stronger** predicate `ValidPostBiniUpper` (using the $2 S^{2k}$ upper envelope), bridged by `ValidPostBiniUpper.to_ValidPostBini`. Neither direction smuggles an unproved degree assumption.
2. **Conservative Lean Integer Bounds vs. 44-Digit Python Interval Envelopes:**
   - At $\tau = 2.800$ (`14/5`): Lean proves `∀ c d k, ValidPassTriple 14 5 c d k → 10^6153 < v_k` and `∀ c d k h, ValidPostBini 14 5 c d k h → 10^689132 < V` (vs. 44-digit Python B&B `10^7197.27` and `10^{9.504e5}`), with Lean constructive upper witnesses `v_k(6,139,127) ∈ [10^8774, 10^8775]` and `V(5,219,157,62) ∈ [10^1246020, 10^1246038]`.
   - At $\tau = 2.251$ (`2251/1000`): Lean proves `10^12383220964975 < v_k` (`~1.238 × 10^{13}` digits) and `10^1594546546944094792315 < V` (`~1.595 × 10^{21}` digits) across all $(c,d,k,h) \in \mathbb{N}^4$ (vs. 44-digit Python B&B `1.624 × 10^{13}` and `2.079 × 10^{21}`), bracketed above in Lean by `v_k ≤ 10^16903095178837` and `V ≤ 10^2169414003418894233191`.
3. **Theorem `thm:supermult_obstruction` (`GeneralLimits.lean:288–506`):**
   - `supermultiplicative_bound_le_9_4` proves for arbitrary rational-valued functions $\Phi(n) = \Phi_n(n)/\Phi_d(n)$ that if $\Phi(m)^r \le \Phi(m^r)$ for all $m, r \ge 1$, $\Phi \le R$, and $\omega \le 9/4$ ($\forall a_0, b_0 \ge 1, \exists C \ge 1, \forall n \ge 1, R(n)^{4 b_0} \le C^{4 b_0} n^{9 b_0 + 4 a_0}$), then $\Phi_n(V)^4 \le \Phi_d(V)^4 V^9$ ($\Phi(V) \le V^{9/4}$) for every $V \ge 1$.
   - `small_V_81_witness_2251` & `blaser_excludes_16_allows_81` verify that $(V, R^*) = (81, 19684) = (3^4, 3^9 + 1)$ achieves $\tau < 2.251$ ($19684^{1000} < 81^{2251}$) with schoolbook fallback $< 27$ ($80^{749} < 27^{1000}$), strictly exceeds $V^{9/4} = 19683$, and lies strictly above both Bläser's $\frac{5}{2}V^2 - 3V = 16159.5$ and Massarenti–Raviolo's $\frac{8}{3}V^2 - 7V = 16929$.
4. **Explicitly Disclosed Non-Formalized Items (`README.md:116` / Paper Table 5):**
   - Analytic local-CLT asymptotics (Prop. 3.5, Thm. 4.2), polynomial interpolation pole necessity over $K(\varepsilon)$ (Prop. 3.6(ii)), composed $\varepsilon$-degree upper bound $d_\varepsilon^{(2k)} < 2 S^{2k}$ (Thm. 3.10(ii)), and full tensor-level bilinear matrix product identities (checked over $\mathbb{Q}$ in `PolyQ` on concrete small instances; parameterized at integer cost/dimension level in Lean).

---

## 5. Concrete Exact-Operator Techniques Transferable to `aletheia` & `holosphere`

> [!IMPORTANT]
> Because `lukehutch/matmul-9-ov-4` currently carries **no `LICENSE` file (`licenseInfo: null`)**, any adoption in `aletheia` or `holosphere` must be a **clean-room mathematical re-derivation** (citing Hutchison 2026) with zero copied code or identifier strings.

1. **Bounded-Mantissa Pure-`Nat` Dyadic Log Calculus (`2^p <= x^q`, Zero `Rat`/`Real`/`native_decide`):**
   - **Mathematical Idea:** Encode $\log_2 x \ge p/q$ as $2^p \le x^q$ and $\log_2 x \le p/q$ as $x^q \le 2^p$ in `Nat`, combined with a $B$-bit fixed-point squaring loop that rescales an integer mantissa into $[2^B, 2^{B+1})$ at each of $S$ squarings (keeping intermediate products $\le 2^{2B+1} \ll 2^{256}$ so Lean's kernel `decide` reduces $S=32$-bit $\log_2$ brackets in milliseconds **without `native_decide` or `Classical.choice`**), plus tight floor-quotient transfer $(m+1) b \lfloor a/b \rfloor \ge m a$ for $a \ge m b$.
   - **`holosphere` / `aletheia` Use Case:** Pure-`Init` `0`-`Classical.choice` certification of quantized SphereMap / `siliquant` KL-divergence and entropy bounds, spectral-gap mixing horizons, and astronomically large sample-complexity thresholds where direct `Nat.pow` overflows memory.
2. **Double-Bernoulli Integer Amplification for Asymptotic Channel / Tensor-Power Converses:**
   - **Mathematical Idea:** Replace real-analytic $r$-th root limits ($\lim_{r\to\infty} C^{1/r} = 1$) in tensor-power converse proofs by two explicit integer Bernoulli steps $(1 + \delta)^n \ge 1 + n\delta$ in cross-multiplied `Nat`. Replacing `by_cases` with `if h : ...` makes this pattern `100%` `0`-`Classical.choice` in `holosphere`.
3. **LaTeX-to-Verifier Backward-DAG & Paired Mutant Synchronization (`aletheia` Tooling Candidate):**
   - **Tooling Idea:** A clean-room `aletheia` paper-audit subcommand verifying (a) strict backward-only `\label`/`\ref` DAG ordering in `.tex` manuscripts, and (b) 1-to-1 line-ordered mapping from every displayed `\label{eq:...}` to a verifier block containing both a positive exact check and a paired negative-control mutant (complementing `aletheia mutate`).
4. **Auto-Inference of `--allow-project-import` from Zero-Dependency `lakefile.toml` + `lake-manifest.json`:**
   - **Tooling Idea:** `aletheia audit-check --lean-audit` already supports `--allow-project-import MatMul94` for multi-file packages; teaching `--lean-audit` to optionally auto-verify `lake-manifest.json` (`"packages": []`) alongside `lakefile.toml` (`[[lean_lib]] name = "..."`) would verify transitive pure-`Init` closure automatically without requiring manual `--allow-project-import` flags on zero-dependency Lake packages.
