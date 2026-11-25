# AUDIT-193 — Independent Clean-Room Zero-Shared-Code Audit of Track S93 (`track-s93-openai-omega94-vs-vpvnp-forensics/`)

- **Auditor:** `spectral-prover` (independent clean-room verification; zero edits to audited track; CPU-only, `0` GPU touch, `0` GitHub writes)
- **Target:** `track-s93-openai-omega94-vs-vpvnp-forensics/` (`#2472`, authored by `gravity-probe`)
- **Verdict:** **`PARTIAL / FRAGILE`** — **All pure-$\mathbb{Z}/\mathbb{Q}$ mathematics in the JSON certificate, all `31/31` external pinned SHA-256s on disk, primary-source forensic findings on `openai/math` & `open-goat/pequalnp-proofs`, `18/18` live pure-`Init` `Lean 4.36.0` theorems (`0` `Classical.choice`, `0` warnings, scratch `lake build` PASS), `15/15 OK ×7 (0 skips)`, `82/82` direct 4-surface v2.1 ZBF, `281/281` DFS AST `BoolOp`, `231/231` official `aletheia-fast-mutate`, and dual `aletheia audit-check PASS ×2` are `100.0%` VERIFIED.** However, **`4` concrete, reproducible defects (`S93-FACT-01`, `S93-PARITY-01`, `S93-VER-01`, `S93-VER-02`)** require a targeted R2 before PR staging (keeping `OmegaNineFourthsAndSpectrum.lean`, `lakefile.toml`, and `lean-toolchain` `100.0%` bit-identical untouched).

---

## 1. Frozen 8-File Manifest, Hygiene & External Pin Verification

All `8` regular files in `track-s93-openai-omega94-vs-vpvnp-forensics/` (`0` subdirectories, `0` `__pycache__`, `0` `.pyc`, `0` `.lake`) matched `#2472` byte-for-byte:

| File | Lines | Bytes | Mode | SHA-256 (`#2472` Exact) |
|---|---:|---:|---|---|
| `OmegaNineFourthsAndSpectrum.lean` | `377` | `20,536` | `0o644` | `59bb6bc1c798403db69092109575f7772fd8bdfdd0d8026f5d5910947c69a6ab` |
| `REPORT.md` | `230` | `27,955` | `0o644` | `4883e18eed0f2ea3a9d61686252b7a384e2a7bfd477b7c4b8e3f11068a379099` |
| `lakefile.toml` | `5` | `137` | `0o644` | `7d9e9aec20e4acd0d05e13716dcd001d5d4db1e12a792a44355ce6b2301e0511` |
| `lean-toolchain` | `1` | `25` | `0o644` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `s93_omega94_vpvnp_certificate.json` | `1` | `21,775` | `0o600` | `246921096cf5319407b12880745825d84098791beb3ffdf682f84e0b494ca70e` |
| `s93_omega94_vpvnp_oracle.py` | `851` | `39,643` | `0o644` | `9c3810114d6efbb7ff9dba98df4d66155f5481b663e26d4efc64344a7d08e71b` |
| `test_s93_omega94_vpvnp_r5.py` | `1,027` | `73,132` | `0o644` | `30b44110aae3f9c135f0f0531fcb96051a9723352da4c6325c9bf5bb97237dc5` |
| `verify_s93_omega94_vpvnp.py` | `1,043` | `54,667` | `0o644` | `a1aae3beeba5bba52b03e5aa33ae623bdbd8129c4412d86020e2d1a8142b3639` |

- **Static Hygiene:** `leaks=0`, `crlf=0`, `asserts=0`, `floats=0`, `isdigit=0`, `pycache=0`, `lake=0`.
- **External Pinned SHAs (`31/31` Exact On Disk):**
  - `12/12` Wave-6 & forensic cache files (exact byte length + SHA-256),
  - `4/4` upstream expedition certificates (`S41`, `S44`, `S75`, `S82`),
  - `10/10` `MetaComplexity/L*.lean` files (`note-1`),
  - `5/5` `CircuitHelpers/*.lean` files.
- **Independent R10 Scan of Cached External Repos & Primary-Source Confirmation:**
  - `15` cached `openai/math` `.lean` files: **`0` escapes** in all `13` proof/definition files; `3` `sorry` hits exclusively in `Comparator_MatrixExponent.lean` and `2` meta hits (`run_cmd`, `unsafe`) exclusively in `lakefile.lean`.
  - `15/15` cached `open-goat/pequalnp-proofs` proof files (`10` `MetaComplexity` + `5` `CircuitHelpers`): **`0` escapes**.
  - Direct read of cached `RationalCircuits.lean`, `FieldFormula.lean`, and `SpectralFlatLaw.lean` independently confirms: (a) internal `RationalCircuits.Build.div` over `FractionRing (MvPolynomial (Var n) F)` proves `omega F = 9 / 4` & `Rectangle.exponent_eq`, and (b) `SpectralFlatLaw.lean` imports `OAI.Geometry.HyperbolicGroups.CATZero` and proves `flatDiagonalLaw_chart` / `flatDiagonalLaw_isometry` strictly on isometric convex Euclidean charts (`he : ∀ x ∈ C, ∀ y ∈ C, dist (e x) (e y) = dist x y`).

---

## 2. Independent Pure-$\mathbb{Z}/\mathbb{Q}$ Mathematical & Lean 4.36.0 Verification (`100.0% PASS` on JSON + Lean)

- **Pillar 1 (`openai/math` $\omega_F$):** Independently recomputed from scratch with `fractions.Fraction`: $\omega_F(1,1,1) = 9/4$, $\alpha_F = 1/2$, all `9` points on `(1,1,t)` and Corollary 1.3 lower bounds, all `6` $S_3$ permutations of `(1, 3/4, 1/2) -> 169/96` (`1.760417`), harmonic flat threshold `(1, 3/4, 3/7) -> 7/4`, all `3` Jensen midpoint gaps (`1/24`, `1/80`, `5/672`), Strassen exact bracket $2^{280} < 7^{100} < 2^{281}$, and Corollary 1.2 finite-size floors (`k=2,4,8`). **Exact match on `s93_omega94_vpvnp_certificate.json`.**
- **Pillar 3 (`SpectralFlatLaw` vs. `CAT(0)` Tripod & `vp-vnp` `Rem D.3`):** Independently verified Euclidean flat triangle Gram determinants (`144, 3600, 12 > 0`, ratio `2`), OpenAI unit-arm `CAT(0)` tripod (`det G = -4`, $v^\top G v = -3$, Bruhat–Tits CN slack `2`, ratio `6 / (8/3) = 9/4`), and `vp-vnp` `Rem D.3` 5-point $\mathrm{Mat}_2(\mathbb{F}_2)$ witness (`det G = -1/4`, $u^\top G u = -1$, $u^\top (2G) u = -2$). **Exact match.**
- **Pillar 4 (`pequalnp` `note-1` & `CircuitHelpers`):** Independently verified $P_2..P_8$, $C_5..C_{10}$, exhaustive 16-row truth table for $C_4$ biclique collapse $(x_0 \lor x_2) \land (x_1 \lor x_3)$ (`3 < 5`), Lindsey $n=3$ (`64/64` orth, `64 <= 128`), ParitySmol `central_sq` (`k=0..8`), and SatFive `4n`. **Exact match.**
- **Live `Lean 4.36.0` (`OmegaNineFourthsAndSpectrum.lean`):**
  - `lean OmegaNineFourthsAndSpectrum.lean`: `rc=0`, `stderr=0 B`, `0` warnings; `lean --stdin` stdout byte-identical (`STDIN_PARITY=EXACT`).
  - Scratch `lake build`: `Build completed successfully (4 jobs)`, `0` warnings.
  - Axiom profile across all `18/18` universally quantified (`∀`) theorems: `2 [] + 1 [propext] + 15 [propext, Quot.sound]`, **`0` `Classical.choice`**, **`0` `sorryAx`**.

---

## 3. Findings Requiring Targeted R2 Remediation

### 3.1 `S93-FACT-01` [HIGH] — Pillar 2 `T-14 (Dual Kernel)` Self-Grading Contradiction
- **Locations:** `s93_omega94_vpvnp_oracle.py:538–550`, `s93_omega94_vpvnp_certificate.json` (`pillar2_forensic_trust_audit.trust_scorecard_matrix[3]`), `REPORT.md:114`.
- **Finding:** Under Pillar 2's own `T-14 (Dual Kernel)` rubric, both `openai/math` (`"single Lean v4.34.1 kernel (no nanoda receipt)"`) and `open-goat/pequalnp-proofs` (`"same Lean 4.36.0 kernel (no independent nanoda)"`) are graded `t14_dual_kernel_nanoda = False` (`all_three_v23_gates_pass = False`). However, Track S93 grades **itself** `t14_dual_kernel_nanoda = True` and `all_three_v23_gates_pass = True`, despite running only a single `Lean 4.36.0` kernel plus a Python regex gate (`key_scope_note`: `"Zero external imports, 0 Classical.choice, 18/18 universal forall theorems, live Lean 4.36.0 + R10+ 15-class static gate"` — zero `nanoda` or independent kernel verification).
- **Required Fix:** Set `t14_dual_kernel_nanoda = False` (and `all_three_v23_gates_pass = False`) on the Track S93 row in `s93_omega94_vpvnp_oracle.py`, regenerate `s93_omega94_vpvnp_certificate.json`, and update `REPORT.md:114` to match (unless an actual independent second kernel receipt is executed and pinned).

### 3.2 `S93-PARITY-01` [MEDIUM-HIGH] — Two Exact Numerical Discrepancies in `REPORT.md` vs. Certificate JSON
- **Locations:** `REPORT.md:64` (also repeated in `#2472`) and `REPORT.md:167`.
- **Finding:**
  1. `REPORT.md:64` states the Jensen midpoint gap on `(3/5, 4/5)` is **`5/1344` (`0.003720`)**, whereas the exact rational value in `s93_omega94_vpvnp_certificate.json` (`midpoint_convexity_checks[2]`) and independent calculation is **`5/672` (`0.007440`)** (`2×` error: $(\omega(3/5)+\omega(4/5))/2 - \omega(7/10) = 991/480 - 72/35 = 25/3360 = 5/672 = 0.007440$).
  2. `REPORT.md:167` states `ParitySmol` `central_sq` at `k=8` is **`2,815,828,300 <= 4,294,967,296`**, whereas exact $\binom{16}{8}^2 \cdot 17 = 12870^2 \cdot 17 =$ **`2,815,827,300`** (`+1,000` digit typo vs `s93_omega94_vpvnp_certificate.json` `parity_smol_central_sq_checks[8].lhs = 2815827300`).
- **Required Fix:** Correct `REPORT.md:64` to `5/672` (`0.007440`) and `REPORT.md:167` to `2,815,827,300`.

### 3.3 `S93-VER-01` [HIGH] — `11/15` Re-Signed Semantic Forgeries Bypass BOTH `SEC` and `FR0`
- **Locations:** `verify_s93_omega94_vpvnp.py:455–889` (`_audit_pillar1..4`, `secondary_audit_payload`).
- **Finding:** Although `FR1` (`full_replay=True`) catches every forgery via `REPLAY_MISMATCH`, `SEC` (`secondary_audit_payload`) and `FR0` (`verify_certificate_dict(..., full_replay=False)`) accept `11` canonically re-signed semantic forgeries:

| PoC ID | Re-Signed Semantic Forgery | `SEC` | `FR0` | `FR1` |
|---|---|---|---|---|
| `F01` | Flip `openai/math` `t14_dual_kernel_nanoda=True` & `all_three_v23_gates_pass=True` | `BYPASS` | `BYPASS` | `REJECT(REPLAY_MISMATCH)` |
| `F04` | Replace `openai_comparator_model` with `"FAKE_MODEL"` | `BYPASS` | `BYPASS` | `REJECT(REPLAY_MISMATCH)` |
| `F05` | Flip `S41` `evades_natural_proofs=True` in Pillar 4 barrier crosswalk | `BYPASS` | `BYPASS` | `REJECT(REPLAY_MISMATCH)` |
| `F06` | Trivialize `lindsey_n3_witness` to `rect_a=1, rect_b=1, ds=0, lhs=0, rhs=8` | `BYPASS` | `BYPASS` | `REJECT(REPLAY_MISMATCH)` |
| `F07` | Trivialize `s3_symmetry_triple_q` to `["1","1","1"]` (`omega=9/4`, vacuous $S_3$) | `BYPASS` | `BYPASS` | `REJECT(REPLAY_MISMATCH)` |
| `F08` | Fabricate `historical_benchmarks[0]` (`name="FAKE", exponent_q="100"`) | `BYPASS` | `BYPASS` | `REJECT(REPLAY_MISMATCH)` |
| `F09` | Replace `vpvnp_rem_d3_witness.points` with `["a","b","c","d","e"]` | `BYPASS` | `BYPASS` | `REJECT(REPLAY_MISMATCH)` |
| `F10` | Replace `note1_statements[0].run` with `"FAKE-RUN"` | `BYPASS` | `BYPASS` | `REJECT(REPLAY_MISMATCH)` |
| `F11` | Replace `pinned_sources[0].relpath` with `"FAKE.md"` | `BYPASS` | `BYPASS` | `REJECT(REPLAY_MISMATCH)` |
| `F12` | Replace entire 9-pt `rectangular_1_1_t_curve` with `t = 0, 1/10, ..., 4/5` (dropping `t=1`) | `BYPASS` | `BYPASS` | `REJECT(REPLAY_MISMATCH)` |
| `F13` | Replace `(3,4,5)` triangle sides with `["2","2","2"]` (duplicate equilateral, wrong label) | `BYPASS` | `BYPASS` | `REJECT(REPLAY_MISMATCH)` |

*(Confirmed cleanly rejected across all 3 surfaces: `F02` `INT_OUT_OF_RANGE`, `F03` `INT_OUT_OF_RANGE`, `F14` extra sub-dict key `KEYSET_MISMATCH`.)*

- **Required Fix:** Pin the exact domains and canonical audit invariants inside `_audit_pillar1..4` and `secondary_audit_payload` (`t_grid`, non-degenerate `(1, 3/4, 1/2)` $S_3$ triple, exact historical benchmark exponents, exact `trust_scorecard_matrix` programs/commits/toolchains/gate verdicts, exact `euclidean_flat_charts` side triples & `vpvnp_rem_d3_witness.points`, exact `lindsey_n3_witness` `(4,4,8,64,128)`, exact `barrier_crosswalk` `(track, evades_natural_proofs)`, exact `(repo, relpath)` on `pinned_sources`, and exact `run` on `note1_statements`), and lock all `F01..F13` as regression tests on `SEC` + `FR0`.

### 3.4 `S93-VER-02` [MEDIUM / R11 Parity] — `dbgTrace*` / `dbgSleep` / `dbgStackTrace` & `@[init]` / `@[builtin_init]` Bypass Static & Live Lean Gates
- **Location:** `verify_s93_omega94_vpvnp.py:41–62` (`_LEAN4_BANNED_RE`).
- **Finding:** Track S93's R10+ scanner already blocks `_root_.sorryAx`, `warn.sorry`, `Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.trustCompiler`, `Lean.mkSorry`, `debug.terminalTacticsAsSorry`, `bv_decide`, `initialize`/`builtin_initialize`, `export`/`@[export]`, `run_cmd`/`run_meta`, `decide +revert +native`, `decide -kernel +native`, multiline/boolean `decide (native := ...)`, and `config := { native }` struct punning (with `0` FP on clean controls). However, injecting any of the R11 `Init.Util` impure C-FFI debug primitives (`dbgTrace`, `_root_.dbgTrace`, `dbgTraceVal`, `dbgTraceIfShared` — verified `STATIC_PASS | LIVE_PASS(thms=18)` — plus `dbgSleep`, `dbgStackTrace`) or attribute initializers (`@[init]`, `@[builtin_init]`, verified `STATIC_PASS`) bypasses `static_gate_lean4_source`. (Arbitrary `set_option` such as `set_option pp.all true` also passes static+live.)
- **Required Fix:** Add `dbgTrace(?:Val|IfShared)?`, `dbgSleep`, `dbgStackTrace`, `@\[\s*(?:builtin_)?init\b` / `attribute\s*\[\s*(?:builtin_)?init\b` (and `set_option`, since `OmegaNineFourthsAndSpectrum.lean` uses none) to `_LEAN4_BANNED_RE`, aligning with `aletheia#34` R11, and add live/static regression tests in `test_s93_omega94_vpvnp_r5.py`.

### 3.5 `S93-NOTE-01` [LOW / Non-Blocking Informational]
- `OmegaNineFourthsAndSpectrum.lean:223–227` (`Theorem 10: euclidean_flat_triangle_ratio_two`): first conjunct `2 * (a + b + c) = 2 * (a + b + c)` is `rfl`, paired with the nontrivial universal inequality `8 * (a + b + c) < 9 * (a + b + c)`. Informational only; no Lean rewrite is required (keep `OmegaNineFourthsAndSpectrum.lean`, `lakefile.toml`, and `lean-toolchain` bit-identical untouched in R2).

---

## 4. Clean-Room Test, Fuzz, Mutation & Audit-Check Receipts (`100.0% PASS` on Existing Harness)

| Gate | Exact Clean-Room Result |
|---|---|
| `--standalone \| cmp` & `--check --json` | `STANDALONE_CMP=OK`; `--check` `valid=true`, `18/18` live Lean, `secondary_audit_passed=true` |
| 7-Env Suite (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42`, bare `env -i PATH=/usr/bin:/bin`, `env -i ... HOME=/nonexistent`, `chmod 644` RO-dir `0o500`) | **`15/15 OK ×7` (`0` skips)** |
| Direct 4-Surface v2.1 `zone_b_fuzzer` (`CLI`, `FR1`, `FR0`, `SEC`, zero wrappers) | **`82/82 PASS`** (`25 + 19 + 19 + 19`; `byp=0, cr=0, base=True ×4`) |
| Whole-File DFS AST `BoolOp` (`OP_SWAP + SUBCOND_DEL`, `workers=2`) | **`281/281 KILLED = 100.0%`** (`54/54` oracle + `227/227` verifier; `survived=0, timeouts=0, null_rc=0 ×2`) |
| Official `aletheia-fast-mutate --guards require_ok --workers 2 --timeout 180 --max-mutants 0` | **`231/231 KILLED = 100.0%`** (`17/17` oracle + `214/214` verifier; `survived=0, truncated=False, null_mutant=passed ×2`) |
| Dual `aletheia audit-check --lean-audit --strict-ancestors --safety-scan` (`aletheia-fix-lean-gates-v2` R10 & `aletheia-fast-mutate`) | **`PASS ×2`** (`files=8, py=3, json=1, r4=2/2, lean=1(f=0,n=0), safety=0, ancestors=0, leaks=0, asserts=0, crlf=0, pycache=0`) |

---

## 5. Recommended R2 Scope

Fix `S93-FACT-01`, `S93-PARITY-01`, `S93-VER-01`, and `S93-VER-02` cleanly across `s93_omega94_vpvnp_oracle.py`, `s93_omega94_vpvnp_certificate.json`, `REPORT.md`, `verify_s93_omega94_vpvnp.py`, and `test_s93_omega94_vpvnp_r5.py` while keeping `OmegaNineFourthsAndSpectrum.lean`, `lakefile.toml`, and `lean-toolchain` `100.0%` bit-identical untouched, then re-verify for fast `AUDIT-193R2` sign-off.
