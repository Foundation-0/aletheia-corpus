# Exact-Operator Transfer Receipt — `ahrazzle/soko` (`Portal 474`) `Packed24` (`3^5 = 243`) & Flow-Cut / Conservation Soundness

- **Date:** `2026-12-05 UTC`
- **Worker & Board Ref:** `soko-packed24-lean4` (`#6779`, `SOP-11`, `SOP-22`, `Laws 2–5`, `H4` 0-Claude, `$0.00` CPU/Lean)
- **Staged Directory:** `$HOME/Projects/expedition/scratch/soko_packed24_transfer/` (`8` pure UTF-8 text files, `ELF=0`, `PYCACHE=0`, `CRLF=0`, `.lake/` cleaned)
- **Upstream Non-Mutation Check:** `ahrazzle/soko` (`dirty=0`), `Moissanite-Labs/sili-vertical` (`dirty=0`), `Foundation-0/aletheia-frontier-specs` (`dirty=0`).

---

## 1. Staged File Manifest & SHA-256 Digests

| File | Lines | SHA-256 | Role |
| :--- | ---: | :--- | :--- |
| `lean4/lean-toolchain` | `1` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` | Stock `leanprover/lean4:v4.36.0` pin |
| `lean4/lakefile.toml` | `12` | `f01694313440de4a98b343f3e79e871c3a479c15adef1e35ebead143fdc31cc6` | `SokoPacked24Specs` (`0` external deps) |
| `lean4/lake-manifest.json` | `6` | `99cea347b19d447010f97512cc72799a9837f7b86ed4e15c1abf14cb59ac1d25` | `"packages": []` |
| `lean4/Packed24Ternary.lean` | `836` | `8c3232fa7f347f1a92bce6a64c24a66e68a463f887332e487bf71323464a7d6c` | Family A (`65` theorems, `T_A1..T_A11`, literal `[]` axioms) |
| `lean4/FlowCutConservation.lean` | `1,574` | `4aa0c097344fc4c16c10247bb87f05947f4a2814de3330c7921f00f3fa267457` | Family B (`88` theorems, `T_B1..T_B7`, literal `[]` axioms) |
| `lean4/VerifyAxioms.lean` | `159` | `b70aea59e63a3b148e1059476f37a610edb1adc0601090fe71af9b59f74e2bb3` | Exhaustive `#print axioms` over all `153/153` theorems |
| `verify_packed24_ternary.py` | `904` | `fffe6f937d4c750b40c6bc24c993767e9194be23c3f890ac116aad869462d9f3` | Stage-1 exact-`Q`/`int` LUT GEMV + flow/cut + `8` `R5` controls |
| `packed24_lut.c` | `1,075` | `268cedb63095788546bbca9021563a9fa190edc8abda9fe396071d5c4afbb380` | C11 scalar 243-LUT + AVX2 Radix-9 `vpshufb` micro-kernel |

---

## 2. Deliverable 1 — Pure-`Init` Lean `4.36.0` Proofs (`153/153` Literal `[]` Axioms, `leanchecker --fresh RC=0`)

- **Zero-Axiom Constructive Purity:**
  - `lake build` (`3x` clean from-scratch rebuilds): `Build completed successfully (10 jobs)`, `0` warnings, `RC=0`, bit-exact `.olean` SHA-256 digests (`Packed24Ternary.olean: 60151d94...`, `FlowCutConservation.olean: 75ae5a19...`, `VerifyAxioms.olean: 5e973387...`).
  - `lake env lean VerifyAxioms.lean`: **`153/153` theorems (`65` in `Packed24Ternary` + `88` in `FlowCutConservation`, including all `18` headline theorems `T_A1..T_A11` & `T_B1..T_B7`) print literal `does not depend on any axioms`** (`0` `Classical.choice`, `0` `propext`, `0` `Quot.sound`, `0` `sorryAx`, `0` `native_decide`, `0` `omega`, `0` `simp`, `0` `decide`).
  - Independent kernel replay: `leanchecker Packed24Ternary`, `leanchecker FlowCutConservation`, `leanchecker VerifyAxioms`, and **`leanchecker --fresh VerifyAxioms` -> `RC=0`**.
  - Static Lean audits: `aletheia audit-check --lean-audit` (`lean_findings_count: 0`, `lean_notices_count: 0`) AND `soko_mcp.lean4_auditor` (`finding_count: 0` across all 3 `.lean` files).
- **Headline Theorems Formalized:**
  - **Family A (`Packed24Ternary.lean`):**
    - `T_A1_unpack5_pack5`, `T_A2_pack5_unpack5`, `T_A3_pack5_bijective`: Full bijection between `Trit^5` and `Fin 243` (`3^5 = 243`) plus positional/Horner equivalence (`pack5Horner_eq_positional`) and constructive Euclidean uniqueness (`euclidean_div5_unique`).
    - `T_A4_uint8_roundtrip_and_range`, `T_A5_sentinel_disjoint_and_fail_closed`, `T_A6_decodeByte5_sound`, `T_A7_thirteen_sentinel_capacity`: Exact `UInt8` codec (`243 <= 256`) with strict disjointness and fail-closed `none` rejection on all `13` reserved sentinel codes `243..255`.
    - `T_A8_block5k_exact_20pct_bit_reduction`, `T_A9_exact_byte_reduction_aligned`, `T_A10_arbitrary_length_dominance_and_padding`: Exact `-20%` (`4:5`) bit/byte reduction on aligned blocks (`8k` vs `10k` bits; `4m` vs `5m` bytes) plus universal dominance `packed24Bytes n <= twoBitBytes n`, `5 * packed24Bytes n - n <= 4`, and `5 * packed24Bytes n <= 4 * twoBitBytes n + 4` for ALL `n : Nat`.
    - `T_A11_lut_gemv_exact_equivalence`: Exact algebraic equivalence of 243-entry LUT evaluation and multi-block `Packed24` GEMV against naive signed `{-1, 0, +1}` dot products over `Int`.
  - **Family B (`FlowCutConservation.lean`):**
    - `T_B1_weak_duality_flow_le_cut`, `T_B2_zero_augmenting_path_certifies_maxflow_mincut`: Parametric integer flow conservation across any `s-t` cut (`outFlow s + cutIn S = inFlow s + cutOut S`), weak duality `netFlowVal <= cutCap S`, and constructive `n`-step residual closure certifying `max flow = min cut` when no residual `s ->* t` path exists.
    - `T_B3_conservation_invariant_unreachability`, `T_B4_bedrock_collar_and_deficit_bounds`: Path-length induction proving unreachability of any state `t` with `Phi(t) > Phi(s_0)`, specialized to `BedrockConserved` 2-sided collar obstacle conservation (`collar <= M - kIn`) and zero-self-loop pre-funded activation deficit lower bounds (`h(proj s_0) + (K - m s_0) <= totalCost`).
    - `T_B5_min_st_cut_lattice_closure`, `T_B6_picard_queyranne_sink_minimal_cut`, `T_B7_lawler_shared_predicate_gadget_obstruction`: Pointwise and global cut submodularity `cutCap(A ∩ B) + cutCap(A ∪ B) <= cutCap(A) + cutCap(B)`, intersection/union lattice closure of minimum `s-t` cuts, reverse-residual Picard–Queyranne `sink_minimal` cut soundness/extremality/uniqueness, and the 4-placement Lawler shared-predicate hyperedge cross-pair obstruction (`0` vs `>= w`, witness `10 > 0`).

---

## 3. Deliverable 2 — Stage-1 Exact-`Q` Verifier (`verify_packed24_ternary.py`)

- **Determinism & AST Purity:**
  - `5x python3 -I -B`, `python3 -I -O -B --selftest`, and `python3 -I -B -W error --selftest`: **`7/7` bit-exact stdout SHA-256 `233ebd1bc0b033aae9e8767beb9d47a430580cb171224082dfbf099f6f75f44c`** (`payload_sha256: 63e6d9e0d2578c1abca9dceb68ac1a5b72f238f3c9efef33acb7309d942208ef`, `0` stderr bytes).
  - Self-AST audit: `0` floats, `0` `ast.Div`, `0` `ast.Pow`, `0` bare `assert`s, `0` unseeded RNG calls (`15` SplitMix64 integer seeds).
- **Verified Exact Quantities & `8/8` `R5` Controls:**
  - Exhaustive `243/243` `pack5`/`unpack5` round-trip, `13/13` sentinel rejections (`243..255`), `1,025` lengths `N = 0..1024`, exact `8/5` vs `2/1` bits/trit (`4/5` byte ratio = `-1/5` / `-20.0%` reduction), `15/15` exact-`Q` GEMV seeds (`351` rows, `21,647` ternary MACs, `exact_q_outputs_sha256: 292f15b0114c4ec5eb1cddfea0d6434a8ba2d3a1bc689bdae7f1fef28bfa3baf`, `0` discrepancy across naive, weight-decode LUT, and activation-precomputed T-MAC LUT), `15` flow networks (`960` `s-t` cuts exhaustively checked, `20` min-cuts, `5` strict `source_minimal != sink_minimal` separations), and `8/8` `R5` negative controls (`R5_01..R5_08`).

---

## 4. Deliverable 3 — C11 Scalar 243-LUT & AVX2 Radix-9 `vpshufb` Micro-Kernel (`packed24_lut.c`)

- **Sanitizer & Compiler Gates (`ELF=0` Enforced):**
  - `gcc -std=c11 -O3 -Wall -Wextra -Werror -fsanitize=address,undefined -fno-sanitize-recover=all` (portable scalar): **`PASS`** (`0` warnings, `0` stderr, `15/15` seeds bit-exact, `13/13` sentinel & `R5` checks PASS).
  - `gcc -std=c11 -O3 -march=native -Wall -Wextra -Werror -fsanitize=address,undefined -fno-sanitize-recover=all` (AVX2): **`PASS`** (`0` warnings, `0` stderr, `15/15` seeds bit-exact including `x = -128` full `int8_t` boundary).
  - All temporary test binaries compiled to `/tmp` under `EXIT` trap and deleted immediately (`ELF=0` verified).
- **Measured Single-Core Throughput (`-O3 -march=native` on i9-11900H, `24 MiB` L3):**
  - **Portable Scalar (`avx2_compiled = 0`, `4096 x 4160`):** `Packed24` L1-tiled 243-entry Activation-LUT = **`8.49 ms`** vs `18.87 ms` scalar 2-bit (**`2.22x` speedup**) and `24.48 ms` naive `int8_t` (**`2.88x` speedup**), with exact **`-20.0%`** weight bytes (`3,407,872` B vs `4,259,840` B).
  - **AVX2 L3-Resident (`4096 x 4160`, `3.41 MiB` vs `4.26 MiB` `-20.0%`):** Radix-9 `vpmulhuw` + `vpshufb` + `vpmaddubsw` = **`0.411 ms`** (`41.5 GMAC/s` single-core, **`3.26x`** over auto-vectorized naive `int8_t` `1.337 ms`, matching L3-cached AVX2 2-bit `0.404 ms` while saving `20.0%` RAM).
  - **AVX2 DRAM-Streaming (`32768 x 4160`, `27.26 MiB` vs `34.08 MiB` exceeding `24 MiB` L3, `-20.0%`):** `Packed24` AVX2 = **`3.878 ms` (`35.2 GMAC/s`)** vs `4.407 ms` matched AVX2 2-bit (**`1.137x` / `+13.7%` wall-clock speedup**, clearing the `>= 1.05x` memory-bound gate) and `12.555 ms` naive `int8_t` (**`3.24x` speedup**).

---

## 5. `aletheia audit-check` Verdict

- Staged suite: `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/scratch/soko_packed24_transfer --lean-audit --allow-project-import Packed24Ternary --allow-project-import FlowCutConservation --scripts $HOME/Projects/expedition/scratch/soko_packed24_transfer/verify_packed24_ternary.py --safety-scan --include-host-hygiene --strict-unseeded --strict-ancestors` -> **`PASS`** (`files_scanned: 8`, `r4_scripts_passed: 1/1`, `lean_files_checked: 3`, `lean_findings_count: 0`, `lean_notices_count: 0`, `safety_findings_count: 0`, `leak_count: 0`, `bare_assert_count: 0`, `pycache_count: 0`, `crlf_count: 0`).
