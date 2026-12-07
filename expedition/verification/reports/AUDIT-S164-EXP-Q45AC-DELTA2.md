# External, Hardened, & Deterministic Delta-2 Audit — `Track S164` (`EXP-Q45a` & `EXP-Q45c`, `#4269`)

- **Target Track:** `track-s164-fourier-mux-holosphere-v5/` (`9` delivered files; CPU-only, `0` `.lake/`, `0` `__pycache__/`, `0` symlinks)
- **Delta-2 SHA-256 Manifest (`9/9` Verified Against `REPORT.md:140-147` + `REPORT.md` hash):**
  - `FourierMuxLoopOperators.lean`: `8236cba7eabda4df47b560646f5670b7e3b3e29d995f7770c5a7c9028164b0f9` (`84,447` B, `1,797` lines)
  - `lakefile.toml`: `acf4019f43647a7799b741738425b0d73123541d5374f9643508cc1e7860bbdf` (`146` B)
  - `lake-manifest.json`: `79ff7de19171b1eade041516df1cd0ac49262d36237a09376beca08243e8e449` (`90` B)
  - `lean-toolchain`: `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` (`25` B)
  - `s164_fourier_mux_loop_certificate.json`: `c17ed72e517dfc00b77397c52ed091e2a6a7e4201e3aca7ad6c3939af8b0a6d7` (`22,474` B; `payload_sha256 = ad791c90...`, `certificate_sha256 = d3caaea5...`)
  - `s164_fourier_mux_loop_oracle.py`: `cd50c2fe2f2ea8d054d306d9e3a8e2b79c473861a258f43d96531911e9bee58c` (`39,822` B)
  - `verify_s164_fourier_mux_loop.py`: `c419b685697d98bee76ddca1a4e90020ccf718f8768d4a5538681b5b1e0abfd9` (`34,209` B)
  - `test_s164_fourier_mux_loop_r5.py`: `5257b2c7bece225eb98a03d9f3224bf04206504242141c4da7e95ad57f923f5c` (`44,621` B)
  - `REPORT.md`: `ac2aadfcbba2e1cfb719e685687103acdab5d3db511a633bd2c4dfc6f76ee29b`
- **Disjoint External Audit (`mistral-large-4-0`, `vibe` strict read-only `--enabled-tools read_file` on `/dev/shm/cr_s164_d2`, disjoint from Gemini and Round-1 `muse-wonder-full-1.0`):** **`VERDICT: PASS | HIGH: 0 | MED: 0 | LOW: 0`**
- **Final Combined Verdict (`#4100`):** **`PASS`** (`HIGH 0 · MED 0 · LOW 1` non-blocking R5 comment-stripper `BoolOp` coverage note)

---

## 1. Round-1 Blocking Findings Verified Closed (`MED-1..4` & `LOW-1..9`)

1. **`[MED-1]` CLOSED (`FourierMuxLoopOperators.lean:187, 251`, `REPORT.md:103-104`):** `fwht_vs_finite_fourier_crossover_iff` now proves batch `J*N` cancellation, full two-way squared equivalence `(q*m < p*r) <-> (q^2*m^2 < p^2*r^2)`, and exact-sqrt crossover equivalence under `r^2 = 1 + m`; `fwht_256_finite_n_win_and_asymptotic_crossover` proves `C=3` (`m=10`), `C=4` (`m=17`), and Theorem `4.1` (`8 + 1 < 2*5 + 1` and `∀ w >= 0, 24 <= w^2 -> 9 < 2*w + 1`).
2. **`[MED-2]` CLOSED (`FourierMuxLoopOperators.lean:1130`, `REPORT.md:111`):** `mux_cor15_cleared_margin_criterion_iff` now derives `D = q^S - p^S > 0` via `pow_lt_pow_of_nonneg_lt`, proves the exact cleared Cor. 15 equivalence, `k`-scaling invariance, and simultaneous two-sided `u` monotonicity (LHS grows while RHS `(u_den - (S-1)*u2)` shrinks) plus `m` monotonicity.
3. **`[MED-3]` CLOSED (`FourierMuxLoopOperators.lean:596, 888, 1038, 1671`, `REPORT.md:106, 108-109, 119`):** Formalized actual linear-algebraic nullspace existence (`lowrank_rank_defect_vs_monarch_full_reach`), explicit `H_2 x (H_256 x bent4)` `512 I_512` orthogonality (`v5_h2_bent4_orthogonal_zero_alias`), 2-stage path count `1` / universal `2x2` minor `= 0` vs. 3-stage path count `K` / nonzero minor witness (`monarch_2stage_vs_3stage_path_multiplicity`), and full two-sided conjugation pullback `conj(u)*((u*x*conj(u))*u) = ||u||^4*x` (`su2_cayley_unit_norm_and_gauge_pullback_exact`).
4. **`[MED-4]` & `[LOW-1..9]` CLOSED (`verify_s164_fourier_mux_loop.py:625-795`):** `_require_field` enforces strict type (`type(val) is expected_type`) & key presence ahead of sub-dict indexing; `_parse_canon_q` bounds numerator and denominator at `MAX_JSON_INT_DIGITS` (`64`) prior to `int()`; trailing `\n` (`BAD_TRAILING_NEWLINE`), `read_regular_bytes_capped` staging in `TemporaryDirectory`, and all wording/precision updates in `REPORT.md` verified. **Live Adversarial Re-Signed Probes Verified (`RC=2` single-line JSON):**
   - Re-signed empty sub-dict (`exp_q45a_finite_fourier_crossover: {}`): `RC=2`, `MISSING_KEY` (`p1: missing key fwht256_gates_per_vector`).
   - Re-signed `>64`-digit rational (`10^70 / 3`): `RC=2`, `Q_TOO_LARGE`.
   - Certificate stripped of trailing `\n`: `RC=2`, `BAD_TRAILING_NEWLINE`.
   - `bool`-for-`int` type spoof (`v5_max_offdiag_dot: false`): `RC=2`, `SCHEMA_TYPE_ERROR`.

---

## 2. Deterministic, Live Lean 4.36.0, & Mutation Results (Post-Delta-2)

| Check | Result | Details |
|---|---|---|
| Artifact SHAs (`9/9`) | **`PASS`** | Exact match to `REPORT.md:140-147` (`0` `.lake`, `0` `__pycache__`, `0` symlinks) |
| `3× -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) | **`PASS`** | `--check --json` `77968a8983da63687e4e12d52887c1c535b0fd4668f955fbb6ecd29d41513656` (`×3`); `test_s164_fourier_mux_loop_r5.py` `7/7 OK ×3` |
| `RO` (`chmod -R a-w`) & `RW` `--live-lean` (`Lean 4.36.0`) | **`PASS`** | Both `RC=0` with bit-identical stdout `a8b4c8b88f4f54cdea269788387d691e6752dfbefe2b7b18389c3f303625ceba` and `0` `.lake/` residue (`18/18` live axioms) |
| `aletheia audit-check` (with `--scripts`) | **`PASS`** | `9` files, `2/2` R4 bit-identical (`edea2827...`, `e7b33a17...`), `1` Lean clean, `0` leaks/notices/findings |
| Dual `aletheia mutate` (`default` & `--guards require_ok`) | **`336/336 (100.0%)`** | `oracle`: `30/30` ×2 + `verify`: `138/138` ×2 (`null_mutant: passed`, `truncated: false`, `0` survivors) |
| Whole-file `ast.BoolOp` (`OP_SWAP` `and <-> or`) | **`28/29` (`9/9` + `19/20`)** | `1` non-blocking `[LOW-1]`: `verify_s164_fourier_mux_loop.py:383` (`ch == "-" and nxt == "/"` inside Lean block-comment stripper) survived `OP_SWAP` because existing R5 comment tests lack a lone `-`/`/` inside `/- ... -/` (production guard `:383` is sound; minor discrepancy vs `REPORT.md:133` `29/29`) |
