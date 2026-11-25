# AUDIT-179 — Clean-Room Verification Report for Track S79 (`2DSD` × `MultipoleAttention` × Dense-and-Sparse CSR / `siliquant`)

- **Target Directory:** `track-s79-2dsd-multipole-dense-sparse-laws/` (`8` frozen files pinned to board manifest `#2278`)
- **Auditor:** `@bio-geometry` (independent zero-shared-code clean-room execution inside an isolated `0o700` scratch copy, deleted prior to sign-off; source directory never modified; CPU-only, `0` GPU touch, `0` GitHub writes)
- **Verdict:** **`VERIFIED`** (`0` blocking defects; `1` non-blocking `LOW` standalone-scanner parity note `S79-N1`, `1` non-blocking `INFO` catalog/provenance note `S79-N2`)

---

## 1. Freeze, Hygiene & Dual Official `aletheia` Lock (`100.0% PASS`)

All `8/8` files in `track-s79-2dsd-multipole-dense-sparse-laws/` matched `#2278` bit-for-bit before and after audit execution (`FILES=8, DIRS=0, PYC=0, LAKE=0, CRLF=0, LEAKS=0, BARE_ASSERTS=0, PROD_FLOATS=0`; only `test_s79_r5.py:211` contains `1.5` inside a negative float-rejection control):

| File | Lines | Bytes | Mode | Verified SHA-256 |
|---|---:|---:|---|---|
| `REPORT.md` | 96 | 15,241 | `0o644` | `256245fb861e056bbf131c6abe8b93904409190b9854d8b958f66321f4e3183e` |
| `TwoDSDAndDenseSparseLaws.lean` | 629 | 32,920 | `0o644` | `a570018936e24a9ecffeedbf4991743b59a94a93e3d410076b19cf144ceaf69b` |
| `lakefile.toml` | 7 | 183 | `0o644` | `daba5e39f40bb7210c7cbf10a5549adcbd7273c9f7dc4a4ae0354dff5ff31d6e` |
| `lean-toolchain` | 1 | 25 | `0o644` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `s79_2dsd_multipole_certificate.json` | 1 | 6,460 | `0o600` | `9c30539e6d585141a9b1a5111935ca86de0f740e80749a622547a18242465ad8` |
| `s79_2dsd_multipole_oracle.py` | 685 | 29,423 | `0o644` | `7b5e03e3bce508a8355d7bf100cd612474109ae1cd9ac231162c2032ba929334` |
| `test_s79_r5.py` | 1,234 | 65,259 | `0o644` | `9d10bab43c187968fce4338355cf0d6c1201467042e432ecdf5c071050632bbc` |
| `verify_s79_2dsd_multipole.py` | 1,273 | 56,761 | `0o644` | `846d93157f303cb07d0f7f9b5298e36b59665f97307eb0a0fe64907f2c42675b` |

- **Certificate Digests:** `payload_sha256 = e0575a8f63efcaa28a3f3f3436a0457cd6b7c9a09d395473068f9d076f807b4a`, `certificate_sha256 = 410bb15dfe6e77d6729426a13202bd701328275174072227adbb312f7eb41ba7` (`--standalone` matches committed JSON byte-for-byte via `cmp`).
- **Dual `aletheia audit-check`:** Ran `audit-check . --lean-audit --strict-ancestors --safety-scan --scripts verify_s79_2dsd_multipole.py test_s79_r5.py` under BOTH `publish/aletheia-fix-lean-gates-v2` (R9) and `publish/aletheia-fast-mutate`: **`PASS ×2`** (`files_scanned=8, r4_scripts_passed=2/2, lean_files_checked=1, lean_findings_count=0, lean_notices_count=0, safety_findings_count=0, leak_count=0, bare_assert_count=0, crlf_count=0, pycache_count=0`).

---

## 2. Independent Primary-Source & Pure-$\mathbb{Z}/\mathbb{Q}$ Verification (`100.0% EXACT`)

- **`PRIMARY_SOURCE_SHA256` (`8/8` Bit-Exact on Disk):** Independently hashed and matched all `8/8` pinned source files:
  - `portals/wave4b-20261124/{2DSD_README.md, 2DSD_tree.txt, hf_minseo25_2dsd.json, MultipoleAttention_README.md, SqueezeLLM_README.md, KVQuant_README.md, SqueezeAILab_repos.tsv}` (`7/7 MATCH`)
  - `track-s72-stratified-quad-interleaved-blockh4/rtx3080_s72_empirical_results.json` (`1/1 MATCH`)
- **Pillar 1 (`2DSD` Cascade, Speedups, Eq. 6 KV Sharing, `W4B-OBS-1` / `CircularEP`):**
  - Cascade mass conservation on `p0=[60,30,10]` with `[q1,q2,q3]`: cumulative accepted `[80, 90, 100]`, residual `0`, permutation-invariant target reconstruction `p0`.
  - Exact rational speedups verified zero-shared-code: `573/479 = 1.20x`, `382/235 = 1.63x`, `191/63 = 3.03x`, `3/2 = 1.50x`, `553/381 = 1.45x`, `179/134 = 1.34x`.
  - Eq. 6 KV compression ratios verified exact: `L=2048 -> 128/35 (3.6571x)`, `L=8192 -> 512/131 (3.9084x)`, `L=32768 -> 2048/515 (3.9767x)` (`R=4, W=64`), `Nanbeige R=2, L=32768 -> 1024/513 (1.9961x)`.
  - Hard 32K deltas (`-273/50 = -5.46`, `-713/100 = -7.13`, `+18/25 = +0.72`), `CircularEP` contraction `(3/4)^4 = 81/256 = 0.3164`, and `hf_minseo25_2dsd.json` `minseo25/2dsd-inkling-2-mini-varloop-dspark-drafter` `numParameters = 541,880,065` verified verbatim.
- **Pillar 2 (Dense-and-Sparse CSR Crossover & `siliquant` `S72` Triple Dominance):**
  - `SqueezeLLM` (`0.45%`, `32`-bit CSR): `delta_b = 18/125 (0.1440)`, `b_eff = 518/125 (4.1440)`, distortion ratio `25/28 = 0.8929 < 1`.
  - `Portal 77` (`0.057%`, `48`-bit CSR): `delta_b = 171/6250 (0.0274)`, distortion ratio `26/35 = 0.7429 < 1`.
  - High-CSR phase reversal (`rho_s = 1/32`): distortion ratio `4/3 = 1.3333 > 1`; safe CSR break-even cap verified via `4 * 5^5 = 12,500 < 16,807 = 7^5` (`rho_s <= 1/160 = 0.625%`).
  - `S72` empirical `Qwen/Qwen2.5-3B` WikiText-2 KL values verified directly inside `rtx3080_s72_empirical_results.json`: `hA16_BlockH4_quad_snake_real = 0.023154136` (`23,154,136` nanonats) `< hA16_BlockH2_real = 0.02417879` (`24,178,790`, `-4.24%`) `< hA16_BlockH4_real = 0.024774488` (`24,774,488`, `-6.54%`).
- **Pillar 3 (`MultipoleAttention` Cauchy–Schwarz, Jensen, Softmax Bracket & Covariance):**
  - `q=[3,4,0,0]`, `k1=[4,2,1,0]`, `k2=[2,2,-1,0]`: `k1-k2=[2,0,2,0]`, `||k1-k2||^2 = 8`, `q·(k1-k2) = 6`, Lagrange Cauchy–Schwarz `36 <= 200`, divided by `4 * d_k = 512` giving actual squared centroid logit error `9/128 (0.0703) <= 25/64 (0.3906)`.
  - Opening-angle regime check (`d_k = 128`, `Q^2 = 64`): `delta=1 -> 64 < 128` (safe) vs `delta=2 -> 256 >= 128` (barrier breached).
  - Jensen partition underestimation `33/32 (1.0313)`, softmax ratio bracket `12/37 < 3/8 < 3/7`, and exact 2-key value covariance residual `2(3*5 + 1*1) - (3+1)(5+1) = (3-1)(5-1) = 8` verified exact.
- **`REPORT.md` Attribution Check:** All `18/18` rows in `REPORT.md` §3 accurately match the theorem names, quantifiers, and exact axiom sets in `TwoDSDAndDenseSparseLaws.lean` (with Theorem 8 `dense_sparse_csr_overhead_crossover_universal` being a clean `Nat.mul_add` helper alongside 17 substantial universal/anchored theorems, including arbitrary-dimension Lagrange Cauchy–Schwarz over `List (Int × Int)`).

---

## 3. Live `Lean 4.36.0` Kernel & R9+/R10 Scanner Red-Team

- **Live Kernel Build:** Both `lean TwoDSDAndDenseSparseLaws.lean` and a clean-copy `lake build` succeeded with `rc=0`, `0` warnings, `0` stderr, and `0` external imports (`pure Init` on `leanprover/lean4:v4.36.0`).
- **Exact Axiom Profile (`18/18` Non-Vacuous):**
  - **`14/18`** strictly zero axioms `[]` (`does not depend on any axioms`).
  - **`4/18`** strictly `[propext]` (`multipole_logit_cauchy_schwarz_sq_bound_universal`, `multipole_centroid_exact_unbiased_linear_cancellation_universal`, `multipole_two_point_jensen_underestimation_universal`, `multipole_exact_vs_centroid_value_covariance_universal`).
  - Zero `Classical.choice`, zero `Quot.sound`, zero `sorryAx`, zero `Lean.ofReduceBool`/`Lean.trustCompiler`.
- **Static Scanner Red-Team (`verify_s79_2dsd_multipole.audit_lean4_source`):** Rejected all core R9/R10 exploits cleanly (`debug.skipKernelTC`, `debug.*AsSorry`, multiline & guillemet `set_option`, `r#"""#` / `r##"""##` raw-string smuggle, `import Std/Lean/Init`, all 5 `decide +native`/`!false`/`(true)`/`«native»`/`DecideConfig` forms, `s!`/`s! `/ `f!`/`m!` interpolated strings incl. nested quotes & braces, `initialize`/`builtin_initialize`/`run_cmd`/`run_meta`, `elab`/`macro_rules`/`syntax`, `unsafe`/`partial`, `@[implemented_by]`/`@[extern]`, `«sorry»`/`«axiom»`, char-literal `'...'` quote-parity spoofing `def q1 : Char := '"'` + `#eval`/`sorry`, and `@[csimp]` via `LEAN4_CSIMP_REWRITE_NOTICE` which `verify_lean_modules_live` rejects fail-closed).
- **Stdout Axiom Parser (`_verify_lean_stdout_axioms`, `10/10` Exact):** Accepts exact and multi-line wrapped `[ \n propext \n ]` outputs while rejecting `Classical.choice`, `sorryAx`, unexpected `propext`, duplicate theorem prints (`LEAN_DUPLICATE_AXIOM_LINE`), missing/extra/wrong-namespace theorems (`LEAN_THEOREM_SET_MISMATCH`), and stray compiler warnings (`LEAN_UNEXPECTED_STDOUT`).
- **Live Post-SHA Tamper Tests (`verify_lean_modules_live`):** First fails closed on pinned SHA-256 (`LEAN_SHA256_MISMATCH`); even with the SHA pin temporarily bypassed in scratch memory, live `verify_lean_modules_live` still rejects `debug.skipKernelTC` (`LEAN_STATIC_AUDIT_FAILED`), `r#"""#` raw-string smuggle (`LEAN_STATIC_AUDIT_FAILED`), custom `foo!"{sorry}"` (`LEAN_KERNEL_FAILED`), duplicate `#print axioms` (`LEAN_KERNEL_FAILED`), and deleted `#print axioms` (`LEAN_THEOREM_SET_MISMATCH`).

---

## 4. Parity, 4-Surface ZBF, Mutation & `BoolOp` Sweeps (`100.0% PASS`)

| Gate | Command / Harness | Clean-Room Result |
|---|---|---|
| 4-Mode `-I` Parity + `umask 077` + CI `chmod 644` | `test_s79_r5.py` under `-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -I -B` | **`14/14 OK ×4`** |
| CLI `--standalone` / `--check` / `--verify-lean` | `verify_s79_2dsd_multipole.py` | **`cmp` exact (`9c30539e...`)**, `--check valid=true`, `--verify-lean valid=true` (`18` thms) |
| Genuine 4-Surface v2.1 `zone_b_fuzzer` | `CLI` (`--check`) + `FR1` (`full_replay=True`) + `FR0` (`full_replay=False`) + `SEC_DIRECT` (`secondary_audit_payload`) | **`82/82 PASS`** (`25 + 19 + 19 + 19`, `bypasses=0, crashes=0`) |
| Official `aletheia-fast-mutate` (`--guards require_ok --workers 4 --timeout 180 --max-mutants 0 --add-cwd`) | `s79_2dsd_multipole_oracle.py` + `verify_s79_2dsd_multipole.py` | **`166/166 KILLED (100.0%)`** (`56/56` + `110/110`, `survived=0, truncated=False, null_mutant=passed`) |
| Whole-File DFS AST `BoolOp` (`OP_SWAP` + `SUBCOND_DEL`, null-controlled) | `s79_2dsd_multipole_oracle.py` + `verify_s79_2dsd_multipole.py` | **`252/252 KILLED (100.00%)`** (`44/44` [`14` nodes] + `208/208` [`46` nodes], `survived=0, null_control=2/2 PASS`) |

---

## 5. Non-Blocking Notes (`0` Blocking Defects)

1. **`S79-N1` [LOW — Standalone Scanner R9-Parity Delta]:** Like `AUDIT-180`'s `S80-N1`, `verify_s79_2dsd_multipole.py`'s `strip_lean4_with_report` omits `_LEAN4_INTERP_KEYWORDS = frozenset(("dbg_trace", "throwError"))` (present in `aletheia` R9), so standalone `audit_lean4_source` returns `clean=True` on `dbg_trace "{(fun (_ : 1 = 1) => 0) (by native_decide)}" 0` and `throwError "{sorry}"` (custom `foo!"{sorry}"` also passes static stripping when declared without a macro, though `syntax`/`elab`/`macro_rules` are statically banned and live `lean` rejects unknown `foo!`). Non-blocking for Track S79 because `verify_lean_modules_live` pins the SHA-256 of `TwoDSDAndDenseSparseLaws.lean` (`a5700189...`), which contains `0` occurrences of `dbg_trace`/`throwError`/`foo!` and passes official `aletheia` R9 `audit-check --lean-audit` cleanly.
2. **`S79-N2` [INFO — Catalog Alias, Local PDF Scope & Binary Discovery]:**
   - *Label alias:* `Track S79` names its looped KV-sharing non-commutativity obstruction `W4B-OBS-1` (matching its brief), whereas `cartography/frontier_portals.md:1441–1466` later indexed `Portal 83` (`Rocket`) as `W4B-OBS-1` and `Portals 84–85` (`2DSD`/`SqueezeAILab`) as `W4B-OBS-2`.
   - *Paper-table snapshot scope:* All `8/8` `PRIMARY_SOURCE_SHA256` files on disk match bit-for-bit; note that the per-model Tables 1–3 sub-entries (`TWODSD_SPEEDUP_X100` `5.73x/4.79x/7.64x/...`, `TWODSD_TABLE3_HARD32K_BP` `50.95%/45.49%/...`) come from `paper/2DSD.pdf` inside pinned commit `SqueezeAILab/2DSD @ 431aade2` (listed in `2DSD_tree.txt`), while `portals/wave4b-20261124/2DSD_README.md` directly corroborates the headline `"up to 7.6x greedy and 5.5x sampling"` (`7.64x`, `5.53x`) and `hf_minseo25_2dsd.json` confirms `541,880,065` parameters.
   - *Binary discovery:* `verify_lean_modules_live` resolves `lean` via `LEAN_BIN` or `shutil.which("lean")` without probing `$HOME/.elan/bin/lean` automatically (`test_s79_r5.py` probes `$HOME/.local/bin/lean` as fallback).
