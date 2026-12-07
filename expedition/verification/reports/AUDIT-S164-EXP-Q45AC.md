# External, Hardened, & Deterministic Audit — `Track S164` (`EXP-Q45a` & `EXP-Q45c`, `#4251`)

- **Target Track:** `track-s164-fourier-mux-holosphere-v5/` (`9` delivered files; CPU-only, `0` `.lake/`, `0` `__pycache__/`)
- **Snapshot Integrity:** `9/9` file SHA-256 digests verified verbatim against `REPORT.md:138-147` (`FourierMuxLoopOperators.lean` `a9705783...`, cert `553b7e73...`, oracle `faf047cb...`, verifier `8d46d308...`, R5 `356e0411...`, `REPORT.md` `fe560852...`); staged read-only for disjoint external audit.
- **Disjoint External Audit (`muse-wonder-full-1.0`, strict read-only `--disable-write --disable-shell --disable-web-tools`):** `VERDICT: NEEDS-FIX | HIGH: 0 | MED: 4 | LOW: 9`.
- **Combined External + Live Verdict:** **`NEEDS-FIX`** (`HIGH 0 · MED 4 · LOW 9`; all `3× -I`, RO/RW `--live-lean`, `audit-check`, `318/318` dual `mutate`, `23/23` `BoolOp`, and `8/8` standard Zone-B probes pass, while `[MED-4]` was live-reproduced with an `RC=1` `KeyError` traceback and `[MED-1..3]` were directly confirmed in Lean & `REPORT.md`).

---

## 1. Blocking Findings (`MED 4`)

1. **`[MED-1]` Lean vs. `REPORT.md:103-104` Crossover Scope Gap (`FourierMuxLoopOperators.lean:90, 127`):**
   - `fwht_vs_finite_fourier_crossover_iff` (`:90-117`) cancels positive `J * N` against an unconstrained variable `r` (`(q * (J * N * m) < p * (J * N * r)) <-> (q * m < p * r)`), rather than proving the squared `m^2 > (c_num^2 (1+m)) / c_den^2` equivalence claimed in `REPORT.md:103`.
   - `fwht_256_finite_n_win_and_asymptotic_crossover` (`:127-165`) proves only the one-way implication `q^2 m^2 < p^2 (1+m) -> q m < p r` and the `C = 3` (`m = 10`) crossing, omitting both the `C = 4, m = 17` crossover and Theorem `4.1` (`2*5 + 1 > 9`) claimed in `REPORT.md:104`.
2. **`[MED-2]` `mux_cor15_cleared_margin_criterion_iff` (`FourierMuxLoopOperators.lean:367-415`) vs. `REPORT.md:111`:**
   - Leaves `D` unconstrained (`hD : 0 < D`, unconnected to `q^S - p^S`), proves the trivial rewrite `(lhs < rhs <-> 0 < rhs - lhs)` rather than clearing rational fractions from `eta_S(u) < E(alpha)/2`, and asserts monotonicity of the isolated LHS (`u_num <= u2 -> lhs <= 2*S*u2*D`) while omitting that larger `u` shrinks `(u_den - (S-1)*u_num)` on the RHS. Either derive the genuine cleared rational inequality or state the exact algebraic claim accurately in docstrings and `REPORT.md:111`.
3. **`[MED-3]` Arithmetic-Proxy Claims in Group A/B Lean Theorems (`FourierMuxLoopOperators.lean:191, 300, 321`) vs. `REPORT.md:106, 108-109`:**
   - `lowrank_rank_defect_vs_monarch_full_reach` (`:191`) proves scalar `0 < n - k ∧ n - a * b = 0` (no linear-algebraic rank/nullspace).
   - `monarch_2stage_vs_3stage_path_multiplicity` (`:321`) proves scalar `1 < K ∧ 2 K^3 < 4 K^3 ∧ 4 K^3 < 2 K^4` for `4 <= K`, without formalizing graph path counts or subblock rank as described in `REPORT.md:109`.
   - `v5_h2_bent4_orthogonal_zero_alias` (`:300`) establishes the `H_2` `(u, -u) · (v, v) = 0` orthogonal-complement identity for arbitrary equal-length lists `u, v` (without constructing Bent4 in Lean; exhaustive `260x260` orthogonality is verified in Python). Calibrate Lean docstrings and `REPORT.md` Table §4 (`Law-5`) or strengthen the Lean theorems directly.
4. **`[MED-4]` Uncaught `KeyError`/`TypeError`/`ValueError` on Re-Signed Malformed Certificate (`verify_s164_fourier_mux_loop.py:614-628, 672-755, 816-827`):**
   - **Live Repro:** Passing `--check` a properly self-hashed JSON with valid top-level envelope/payload keys (`schema_version`, `track_id`, `energy_power_status`, ...) and empty sub-objects (`exp_q45a_finite_fourier_crossover: {}`) crashes at line 673 with `KeyError: 'fwht256_gates_per_vector'` (`RC=1` Python traceback instead of `S164Error` `RC=2` single-line JSON).
   - Similarly, `_parse_canon_q` (`:614`) has no digit-length bound before calling `int()` (capable of raising uncaught `ValueError` on oversized rational strings inside a re-signed cert), and `verify_certificate_object` accesses nested fields without type/key validation (`S164Error`) ahead of replay. Harden schema/type/digit-bound guards in `verify_certificate_object` and `_parse_canon_q` so all malformed Zone-B certificates exit cleanly with `RC=2` JSON.

---

## 2. Non-Blocking Observations (`LOW 9`)

- **`[LOW-1]` `REPORT.md:99` & `FourierMuxLoopOperators.lean:423`:** `mux_rho9_10_collapse_boundaries_exact` is a concrete `decide` conjunction (valid pure-`Init` kernel proof, not `native_decide`), not a `forall`-quantified statement.
- **`[LOW-2]` `FourierMuxLoopOperators.lean:516` vs `REPORT.md:113`:** `alkashi_balanced_radix_m_ge_1_universal` assumes `2p < q` and proves `|evalGeom| >= 1`, whereas `REPORT.md:113` states `q >= 3p` and separation `>= p^(S-1)` (`m_S = 1`).
- **`[LOW-3]` `FourierMuxLoopOperators.lean:614, 683, 838`:** `alkashi_contractive_cubic_vs_repelling_cliff` gives one-step upper secant inequality; `dual_axis_carry_beta_min_prevents_carry_last_collapse` checks `beta = 0` via literal `0 * D_prev = 0`; `s_fast_woodbury_contractivity_vs_reverse_decay_blowup` proves single-scalar entry contractivity rather than multi-step matrix Frobenius energy.
- **`[LOW-4]` `FourierMuxLoopOperators.lean:790` vs `REPORT.md:92, 119`:** `su2_cayley_unit_norm_and_gauge_pullback_exact` proves left-multiplication cancellation `conj(u) * (u * x) = ||u||^2 x` (for arbitrary `u`, including `0`) rather than two-sided conjugation `U^-1 (U x U^-1) U`.
- **`[LOW-5]` `REPORT.md:38`:** Describes `C = 3, m = 10` as "ties against the ceiling-sqrt proxy" while code/cert compute `3 * ceil(sqrt(11)) = 12` (`fwht_wins_strict = true`, `fwht_wins_sq_bound = false`).
- **`[LOW-6]` `s164_fourier_mux_loop_oracle.py:408, 622`:** `min/max_paths_per_pair` checks only basis input `e0` with symmetry assumed rather than all `(i, j)` pairs; A16 block construction forces LSB parity on synthetic vectors rather than testing raw codewords (H4 Parseval holds for all vectors).
- **`[LOW-7]` `s164_fourier_mux_loop_oracle.py:425, 483, 499`:** Comment typo `35,008 B` vs verified `35,508 B`; V5-B (`256` output dim) uses `260`-symbol bias count vs dense baseline `266,242` (`512*260*2 = 266,240`).
- **`[LOW-8]` `REPORT.md:93`:** Calls `(9/10)^4` and `(91/50)^4` "Frobenius energy factor" across 4 steps (these are 4-step Frobenius amplitude/norm factors; squared energy scales as 8th powers).
- **`[LOW-9]` `verify_s164_fourier_mux_loop.py:68, 174, 367, 503, 802`:** No trailing-`\n` enforcement on `--check` raw bytes (`cert == expected` compares dicts); defense-in-depth notes on Lean stripper char literals/interpolation, attributed theorems, and `shutil.copyfile` vs `read_regular_bytes_capped` staging inside `TemporaryDirectory`.

---

## 3. Verified Deterministic, Lean 4, & Mutation Summary

| Check | Result | Details |
|---|---|---|
| Artifact SHAs (`9/9`) | **`PASS`** | Exact match to `REPORT.md:138-147`; `0` `.lake`, `0` `__pycache__` |
| `3x -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) | **`PASS`** | `--check --json` `9d451d41...` (`x3`); text `16ed0805...` (`x3`); R5 `7/7 OK x3` |
| `RO` & `RW` `--live-lean` (`Lean 4.36.0`) | **`PASS`** | Both `RC=0` with bit-identical stdout `01c2de1a...` and `0` `.lake/` residue |
| `aletheia audit-check` (with `--scripts`) | **`PASS`** | `9` files, `2/2` R4 bit-identical, `1/1` Lean clean, `0` leaks/findings |
| Dual `aletheia mutate` (`default` & `require_ok`) | **`318/318 (100.0%)`** | `oracle`: `30/30` x2 + `verify`: `129/129` x2 (`null_mutant: passed`, `0` survived) |
| Whole-file `ast.BoolOp` flip sweep | **`23/23 (100.0%)`** | `oracle`: `9/9` killed + `verify`: `14/14` killed (`2` killed by timeout) |
| Zone-B standard CLI probes (`8/8`) + `MED-4` probe | **`8/8 RC=2` + `1` Repro** | Symlink/FIFO/UTF-8/BOM/CRLF/float/dup/mode-conflict -> `RC=2`; re-signed empty sub-dict -> `RC=1` `KeyError` (`MED-4`) |
