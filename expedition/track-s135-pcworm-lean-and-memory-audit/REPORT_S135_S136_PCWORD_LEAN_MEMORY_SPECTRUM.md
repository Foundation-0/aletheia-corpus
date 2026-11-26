# `Track S135` (`EXP-Q32c`) & `Track S136` (`EXP-Q32d`) — Cold `Lean 4.36.0` + R13b Audit of `pCwOrM` Formal Suite & Law-5 `hermes-fractal-memory` vs. `HoloSphere` / `NuNER` Compact Intelligence Spectrum

- **Preregistration Lock:** `notes/portals_wave16_2026_11_26/PREREG_W16_FNS_CONVERGENCE.md` (`W16-OBS-2`, `W16-OBS-3`, `W16-OBS-4`)
- **Execution Mode:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OPENBLAS_NUM_THREADS=1`, `OMP_NUM_THREADS=1`), pure Python 3 standard library (`0` third-party deps), zero laptop energy/power claims per Standing Owner Energy Policy (`2026-11-26`).
- **License Isolation (`W16-OBS-4`):** Local `fractal-neural-synthesis` (`BSL-1.1` + `TR 2026/016285`) was inspected strictly read-only (`0` bytes modified, `0` `BSL-1.1` code copied into Apache-2.0 packages). Only `pCwOrM/hermes-fractal-memory/memory_core.py` (`MIT` + `LICENSE`) is mirrored read-only in `external_ref/hermes_fractal_memory/` for reproducible exact-operator benchmarking.

---

## 1. Part A (`EXP-Q32c`): Cold `Lean 4.36.0` + R13b (`W13-OBS-BVDECIDE`) Audit of the `pCwOrM` Formal Suite

### 1.1 Complete `15`-File Static & `W4-OBS-2` / `W16-OBS-2` Fidelity Table

All `6` local `.lean` files inside `fractal-neural-synthesis @ be57087b`, plus upstream `pCwOrM/niemeier-a8-umbral-moonshine @ 4ede9045` (`Apache-2.0`) and `pCwOrM/gap-lean4-port @ 7d2c31a0` (`Apache-2.0`, `8` files), were audited under `aletheia audit-check --lean-audit` and checked for `sorry`, custom `axiom`, `bv_decide`, `bv_check`, `native_decide`, `Classical.choice`, and theorem-statement fidelity:

| Repo / Commit | File(s) | SHA-256 (12) | Lines | Thms | Custom `axiom` | `sorry` | `bv_decide` / `native_decide` | `Mathlib` Imports | `W16-OBS-2` Fidelity Verdict |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| `fractal-neural-synthesis @ be57087b` | `zenodo_lean4_package/WerracleProof.lean` | `35a6a1b75f60` | `204` | `11` | `0` | `0` | `0` | `3` | **`GENUINE_UNIVERSAL_MATHLIB`** — Real universal proofs over `ZMod 9`, structural-induction fuel halting, `Q16.16` `int64` bound, and EVM gas ceiling (`v4.34.1` + Mathlib). |
| `fractal-neural-synthesis @ be57087b` | `zenodo_lean4_package/Verify.lean` | `9efe4ef23795` | `12` | `0` | `0` | `0` | `0` | `1` | **`AXIOM_PRINT_HARNESS`** — `#print axioms` rollup on `10` theorems in `WerracleProof`. |
| `fractal-neural-synthesis @ be57087b` | `k3_umbral_niemeier/NiemeierA8UmbralMoonshine.lean` | `2c4b0ccf4fb2` | `159` | `15` | `0` | `0` | `0` | `7` | **`W16_OBS2_UNCOMPILABLE_FALSE_UNIVERSAL`** — `chi_K3_eq_24 (t : K3Topology)`, `chi_K3_equals_niemeier_rank (t)`, and `k3_hodge_sum (h : K3Hodge)` are **mathematically FALSE** for arbitrary `t`/`h` (`t := ⟨0,0,0,0,0⟩` gives `0 ≠ 24`) and **FAIL TO COMPILE** on `Lean 4.36.0` (`Tactic rfl failed`, `RC=1`). |
| `niemeier-a8-umbral-moonshine @ 4ede9045` | `NiemeierA8UmbralMoonshine.lean` | `110bd190d9af` | `164` | `15` | `0` | `0` | `0` | `7` | **`W16_OBS2_SCALAR_CONSTANT_ARITHMETIC_ONLY`** — Upstream fixed the compile bug via `def canonicalK3Topology := {}`, exposing that **all `15/15` theorems are 0-variable closed scalar arithmetic** (`8*9=72`, `1-0+22-0+1=24`, `8/9+8/9+20/9=4`; `0` Cartan matrices, `0` cohomology, `0` mock modular forms). |
| `fractal-neural-synthesis @ be57087b` | `docs/general_divisor_theorem/GeneralDivisorTheorem.lean` | `a5c705763106` | `149` | `6` | **`8`** | `0` | `0` | `8` | **`UNPROVEN_AXIOM_STUB`** — Declares **`8` unproven custom `axiom`s** (`inadmissible_empty_criterion`, `indicator_factorization`, `T_min_is_period`, `T_min_eq_lcm`, `exponent_blindness`, `C_factor_prime_product`, `specialization_unitary`, `specialization_primorial`); its only general theorem invokes `axiom exponent_blindness`. |
| `fractal-neural-synthesis @ be57087b` | `docs/general_divisor_theorem/VolkanBridge.lean` | `cff2c21dacc6` | `191` | `10` | `0` | **`7`** | `0` | `9` | **`INCOMPLETE_7_SORRY_STUB`** — All **`7` general equivalence theorems** (`d_param_agrees`..`bridge_periodic`) are literal `sorry`; only `3` concrete arithmetic instances are proved. |
| `fractal-neural-synthesis @ be57087b` | `docs/principia_wrpm_formalization/Relations.lean` | `1ac93cfa6cf7` | `163` | `19` | `0` | `0` | `0` | `1` | **`GENUINE_EXTENSIONAL_MATHLIB`** — Clean `0`-sorry formalization of Principia `*21` over Mathlib `Set (α × β)` (honestly documents extensional absorption of ramified types). |
| `gap-lean4-port @ 7d2c31a0` | `RequestProject/{Verify,Main,Gap/*}.lean` (`8` files) | `67793bffd8a5` (`Stbc`) | `1,839` | `75` | `0` | `0` | `0` | `21` | **`GENUINE_ALGORITHMIC_MATHLIB`** — `Apache-2.0` v0.2.0 (`Lean v4.28.0` + Mathlib): `0` `sorry`, `0` custom axioms, `0` `bv_decide`/`native_decide`; proves genuine Schreier–Sims sifting invariants (`Stbc.lean`), `GapPerm` multiplication homomorphism (`Permutation.lean`), ordered partition splitting (`Partitio.lean`), `ZModnZObj` units (`Zmodnz.lean`), and ATLAS group orders (`Atlas.lean`); `Verify.lean` audits `[propext, Classical.choice, Quot.sound]`. |

**`W16-OBS-2` Ruling: `CONFIRMED`.** Across all `15` audited files, `0` files used `bv_decide`/`bv_check`/`native_decide`, while `GeneralDivisorTheorem.lean` (`8` custom axioms), `VolkanBridge.lean` (`7` literal `sorry`), and the local `NiemeierA8UmbralMoonshine.lean` (`3` uncompilable false universal claims; `15/15` closed scalar arithmetic upstream) sharply separate from genuine algorithmic formalizations (`WerracleProof.lean`, `Relations.lean`, and `gap-lean4-port`).

### 1.2 Clean-Room Pure-`Init` `Lean 4.36.0` Package (`lean_fns_clean/`)

Built from scratch with **zero Mathlib** (`lake-manifest.json` `"packages": []`, `lean-toolchain = leanprover/lean4:v4.36.0`), compiled cold under `env -i PATH="$TC_BIN:/usr/bin:/bin" HOME=/nonexistent`:

- **`env -i lake build`:** **`EC = 0`** (`0` warnings, `4` jobs)
- **`env -i lake env leanchecker --fresh LeanFnsClean`:** **`EC = 0`**
- **`aletheia audit-check lean_fns_clean --lean-audit --strict-ancestors --safety-scan`:** **`PASS`** (`lean_findings_count = 0`, `lean_notices_count = 0`)
- **`18 / 18` Theorems Audited via `#print axioms` (`0` `Classical.choice`, `0` `sorryAx`, `0` `bv_decide`, `0` `native_decide`, `0` `Lean.ofReduceBool`):**
  1. **`ZMod 9` (`Fin 9`) Resonant Sub-Ideal $I_3 = \{0, 3, 6\}$ (`5` theorems, ALL `[]` zero axioms):** `zmod9_resonant_iff_mod3`, `zmod9_resonant_add_closed`, `zmod9_resonant_ideal_absorb`, `zmod9_triadic_projection`, `zmod9_partition_3_6`.
  2. **Universal `Q16.16` `int64` Non-Overflow ($|z| \le 2.0$) & Fuel-Bounded Escape Halting (`7` theorems):**
     - `q16_16_square_no_int64_overflow` ($z^2 \le 17{,}179{,}869{,}184 < \text{INT64\_MAX}$), `q16_16_radius_sq_no_int64_overflow` ($z_x^2 + z_y^2 \le 34{,}359{,}738{,}368 < \text{INT64\_MAX}$), `q16_16_cross_term_no_int64_overflow` ($|2 z_x z_y| \le 34{,}359{,}738{,}368$) (`[propext, Quot.sound]` only, ZERO `Classical.choice`!).
     - `iterate_escape_fuel_le_max`, `escape_zmod9_le_9`, `escape_werracle_le_12`, `escape_zmod9_non_constant_spectrum` (`[]` zero axioms!).
  3. **Exact `A_8^3` 27-Element Niemeier Glue Code vs. `A_16` `[16, 11, 4]` Extended Hamming SECDED & `W16-OBS-2` Counterexample (`6` theorems):**
     - `a8_weight_symmetry`, `a8_cubed_glue_gen_norm4` ($8/9 + 8/9 + 20/9 = 36/9 = 4$), and the genuine universal 27-element glue-code theorem **`a8_cubed_all_27_glue_even_and_min_norm4`** (`∀ a : Fin 9, ∀ b : Fin 3`, every glue vector has even integer squared norm and all `26` nonzero glue vectors satisfy $\|g\|^2 \ge 4$, adding `0` norm-2 roots — `[]` zero axioms!).
     - `a16_hamming_sec_unique` (`16/16` distinct non-zero 5-bit syndromes, `[propext]`) and `a16_hamming_ded_disjoint` (`120/120` 2-bit pairs non-zero with overall parity `0`, strictly disjoint from 1-bit parity `1`, matching $d_{\min} = 4$ of $A_8^3$, `[propext]`).
     - `w16_obs2_k3_unconstrained_counterexample` (`k3Chi ⟨0,0,0,0,0⟩ = 0 ≠ 24`, `[]` zero axioms!).

---

## 2. Part B (`EXP-Q32d`): Law-5 Exact-Operator Audit of `hermes-fractal-memory` (`MIT`) vs. `HoloSphere` `S_fast`/`V_ring` & `NuNER` Compact Spectrum

### 2.1 Structural Audit of `pCwOrM/hermes-fractal-memory/memory_core.py` (`cb005a5a`, `MIT`)

Inspecting and executing `external_ref/hermes_fractal_memory/memory_core.py` (`SHA-256 = c0a6163775f7b562e97d3794618a0b5d93cea1dcc7d1ee06352a8e04f4328d7c`) exposed **4 concrete mathematical/systems discrepancies** between its prose framing and its actual executable operator:

1. **SHA-256 Cryptographic Avalanche Destroys Coordinate Locality (`N = 2,000` probes):** `FractalCoordinateProjector.project_text` hashes strings via SHA-256 into `[-2.0, 0.5] × [-1.2, 1.2]` (`0` exact 6-decimal collisions across `2,000` strings). Editing **1 single character** (`token_0 -> token_0s`) moves `(cx, cy)` by mean Euclidean distance **`1.2786`** vs **`1.2900`** for two completely unrelated strings (**avalanche ratio `0.9912`** — statistically indistinguishable from uniform random noise!).
2. **Mandelbrot Interior Hash-Lottery Bias (`28.25%` of keys get a `2.0×` score boost):** In `recall()`, `stability = 0.5 + 0.5 * (escape_time / 30.0)` gives the **`28.25%`** of strings whose SHA-256 hash happens to fall inside the Mandelbrot set (`escape_time = 30`) a **`2.0×` score multiplier** over fast-escaping items purely by hash luck, independent of semantic relevance.
3. **`O(N)` Linear Scan + Full-File `os.fsync()` Rewrite on Every Call (NOT `O(1)` Retrieval):** Only `project_text` is `O(1)`; `recall()` linearly scans every stored item (`O(N)`), and both `remember()` and `recall()` serialize the entire manifold JSON (`339.14 B/item`) and invoke `os.fsync()` on every call.
4. **Unenforced `CAP_TASK` / `CAP_INVARIANT` & Turn Decay:** `CAP_SENSORY = 64` is enforced (`80` inserts -> `64` retained), whereas `CAP_TASK = 128` is **never enforced** (`150` inserts -> **`150` retained**). Under `step_decay()`, sensory (`salience = 0.45`, `0.82^t`) falls below `0.35` at **turn `2`**, task (`0.70`, `0.96^t`) falls below `0.21` at **turn `30`**, and invariant (`0.90`, `1.00^t`) remains **`0.900000`** at turn `40`.

### 2.2 Matched Memory-Byte Budget Benchmark (`3` Seeds `[42, 137, 2026]`)

Comparing `HermesFractalMemory` (exact `memory_core.py` scoring: `0.55 * lex + 0.45 * geom_sha256` × `stability`), **`HermesLexicalOnly`** (ablation removing the SHA-256 Mandelbrot term & hash-lottery stability), and **`HoloSphere` `S_fast` Woodbury + `V_ring`** (`O(1)` matrix + spherical slot associative memory) under exact matched memory-byte budgets (`8 KiB`, `16 KiB`, `32 KiB`):

| Matched Budget (`B`) | Regime | `Hermes` Full (`memory_core.py`) | `Hermes` Lexical-Only Ablation | Fractal Term $\Delta$ | `HoloSphere` `S_fast` Only | `HoloSphere` `S_fast + V_ring` |
| :---: | :--- | :---: | :---: | :---: | :---: | :---: |
| **`8 KiB`** (`d=32, V=16, N=26, 12` chains) | Partial Lexical P@1 | `41.03%` | **`73.08%`** | **`-32.05 pp`** | — | — |
| **`8 KiB`** | Zero-Overlap Paraphrase P@1 (`cos=0.85`) | `2.56%` | `3.85%` (chance) | `-1.29 pp` | **`83.33%`** | **`83.33%`** |
| **`8 KiB`** | 2-Hop Chain (`A -> B -> C`) | `0.00%` | **`100.00%`** (lex) | `-100.0 pp` | **`97.22%`** (cont.) | **`97.22%`** (cont.) |
| **`16 KiB`** (`d=32, V=48, N=48, 24` chains) | Partial Lexical P@1 | `26.39%` | **`54.86%`** | **`-28.47 pp`** | — | — |
| **`16 KiB`** | Zero-Overlap Paraphrase P@1 (`cos=0.85`) | `2.08%` | `2.08%` (chance) | `0.00 pp` | `56.25%` ($N>d$ cliff) | **`100.00%`** |
| **`16 KiB`** | 2-Hop Chain (`A -> B -> C`) | `4.17%` | **`100.00%`** (lex) | `-95.83 pp` | `54.17%` ($2C>d$ cliff) | **`100.00%`** |
| **`32 KiB`** (`d=64, V=32, N=64, 32` chains) | Partial Lexical P@1 | `23.44%` | **`45.31%`** | **`-21.87 pp`** | — | — |
| **`32 KiB`** | Zero-Overlap Paraphrase P@1 (`cos=0.85`) | `1.04%` | `1.56%` (chance) | `-0.52 pp` | `85.94%` | **`86.98%`** |
| **`32 KiB`** | 2-Hop Chain (`A -> B -> C`) | `6.25%` | **`100.00%`** (lex) | `-93.75 pp` | **`85.42%`** (cont.) | **`85.42%`** (cont.) |

**Honest Mechanistic Conclusions:**
- **Finding 1 (Harmful Fractal-Noise Term in `hermes-fractal-memory`):** Removing `Hermes`'s SHA-256 Mandelbrot coordinate & escape-time multiplier (`HermesLexicalOnly`) **improves** Partial Lexical P@1 by **`+21.87 to +32.05 pp`** and lifts 2-hop lexical chain recall from **`0.00%–6.25%` to `100.00%`**! The SHA-256 coordinate term adds pure random noise (`avalanche_ratio = 0.9912`), while the `2.0×` Mandelbrot interior lottery overrides true lexical matches.
- **Finding 2 (`HoloSphere` Continuous Recall + `S_fast` Interference Cliff Cured by `V_ring`):** On zero-lexical-overlap paraphrases (`0` shared tokens, `0` shared character trigrams, `cos = 0.85`), lexical systems sit at exact `1/N` chance (`1.56%–3.85%`), whereas `HoloSphere` reaches **`83.33%–100.00%`** in $O(1)$ state. Crucially, the `16 KiB` row exposes `S_fast`'s linear capacity cliff honestly (`56.25%` P@1 / `54.17%` 2-hop when `N = 48 > d = 32`) and shows how reallocating budget to `V_ring` (`48` slots within the same `16 KiB`) restores **`100.00%`** on both!

### 2.3 Verified 3-Tier Compact Intelligence Pareto Spectrum & `W16-OBS-3` Separation

| Tier | System & License | Storage Footprint | Parameters / Structure | Verified Operating Regime & Honest Limit |
| :--- | :--- | :---: | :--- | :--- |
| **Tier 1 (System-1 Procedural Seed)** | **FNS** (`pCwOrM/fractal-neural-synthesis`, `BSL-1.1` + `TR 2026/016285`, license-isolated) | **`24 B`** (`<= 192` bits) | `3 × float64` `(c_x, c_y, ell)` | Constant-size procedural hidden-weight seed; limited by `W16-OBS-1` IEEE-754 `float64` 53-bit mantissa cliff for `ell >= 14..15` and fixed-frequency baseline confounds. |
| **Tier 2 (Geometric Backbone)** | **`HoloSphere-V3`** (`Moissanite-Labs/holosphere`, `Apache-2.0`) | **`8.55 MiB`** (`8,963,044 B` `model.safetensors`; `~8.80 MiB` release bundle) | `15.23M` params, `4.50 bpw` lossless `A_16` `[16,11,4]` SECDED (`0/945,280` syndrome errs) | Continuous $S^{d-1}$/$SU(2)$ sequence backbone with `O(1)` `S_fast + V_ring` state (`T=8192`) and `16 B` `Weft` $\Pi_{t_0}$ rollback; `S_fast` interferes when $K > d$ without `V_ring`. |
| **Tier 3 (System-2 Semantic Encoder)** | **`NuNER`** (Bogdanov et al., EMNLP 2024, `2024.emnlp-main.660`, `MIT`) | **`~500 MB`** FP32 (`~250 MB` FP16) | `125M` RoBERTa encoder (**`56×` smaller than `7B` UniversalNER**) | Pre-trained on `1M` filtered (`1.35M` raw) GPT-3.5-annotated C4 sentences (`4.38M` annotations, `200k` concepts); matches `7B` UniversalNER few-shot micro-F1 (`58.75 ± 0.93` vs `57.89 ± 4.34` at `k=8~16`; `70.30 ± 0.35` vs `71.02 ± 1.53` at `k=64~128`, `< $0.0001/ex` vs `~$0.1/ex` GPT-4); few-shot encoder (not standalone zero-shot generator). |

**`W16-OBS-3` Epistemic Quarantine (Zero Language Smuggling):**
- **Verified Executable Operators:** `Fin 9` resonant ideal $I_3$, `Q16.16` `int64` non-overflow & fuel halting, `A_8^3` 27-element glue code (`min_norm = 4`), `A_16` `[16, 11, 4]` SEC/DED disjoint syndromes (`LeanFnsClean.lean`, `18/18` theorems, `leanchecker --fresh EC=0`), `HoloSphere` `S_fast + V_ring` associative recall, and `NuNER` `125M` few-shot NER encoder.
- **Quarantined `N0 / UNVERIFIED_ANALOGY` Metaphors (excluded from all formal claims):** `"zinc spark ignition"`, `"20–40 nm synaptic cleft"`, `"enteric gut reflex"`, `"TAMAMe Horizon Complementarity"`, and `"speech/comma acoustics on the bright rim of ∂M / gunes-dili"` (none backed by a coordinate-free operator map or permutation null test).

---

## 3. Artifact Provenance & Verification Receipts

- `lean_fns_clean/LeanFnsClean.lean`: `18/18` pure-`Init` `Lean 4.36.0` theorems (`13` zero-axiom, `5` `propext`/`Quot.sound`, `0` `Classical.choice`/`bv_decide`/`sorryAx`), `env -i lake build EC=0`, `lake env leanchecker --fresh EC=0`.
- `verify_s135_s136_audit.py` + `test_s135_s136_audit_r5.py`: 3-mode `-I` deterministic stdout SHA-256 `1660539af216b7be639e0efd328c87cf34ce58407b659c269d99a67ec694f182` ×3, `4/4 OK ×3 -I`.
- `s135_s136_audit_receipt.json`: live-Lean signed canonical JSON receipt (`payload_sha256 = 18ef9f1a2342236949c515608d0a4e41583c3e451650c484f20214835169af75`).
