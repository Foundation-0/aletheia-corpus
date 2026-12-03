# R2 Adversarial Verification Audit — `EXP-P387-BW16-HAD16`

Read-only audit completed: all 9 artifacts inspected in full (Lean 1,748 L in 4 slices, Python 1,755 L in 4 slices, receipt, `results.json` key slices + targeted greps, REPORT, build config). Build/kernel replay, multi-flag parity, and file-hash gates are checked independently per the audit protocol; everything below is from exact implementation lines.

## 1. R1 Closure Matrix (20/20)

| ID | Status | Evidence (`file:line`) |
|---|---|---|
| P1-1 | **CLOSED** | `REPORT.md:107` quotes `23.337559` = `results.json:1521` (fwht16) & `:1797` (none); RM14 shift `23.302708`/`23.284433` also matches (`results.json:1841,1556`) |
| P1-2 | **CLOSED** | `verify_bw16_had16.py:1119-1280` `run_cvp_verification_tests`: 64 fixed-points (`:1180-1192`), 16 Voronoi `0.45·d_min` (`:1194-1203`), 256 membership + 16 equivariance (`:1205-1218`), 32 dyadic + 4 f64 exact-Q optimality (`:1220-1250`), R5 A/B/C (`:1252-1268`); `results.json:198-249` PASS, 180 proofs |
| P1-3 | **CLOSED** | Receipt vendored (`vendor/…receipt.json:6-13`: 18.2072/18.4166/5.4103/5.4726); loader `py:134-208` SHA-pin (`:76,141-145`), derives `623/10000`, `1047/5000`, `1/5000`, 209.4 MB (`results.json:160-176`); attribution hedged "consistent with … within rounding" (`py:199-203`, `REPORT.md:36-40`) |
| P1-4 | **CLOSED** | Pins before `import numpy` (`py:24-33` → `:46`); fail-closed gate `py:1699`; `results.json:2666` `peak_rss_mib: 59.22 ≤ 100`; repro uses `env -u` (`REPORT.md:151-154`). Caveat: pin is conditional (`py:31`) → see new P2-NEW-2 |
| P1-5 | **CLOSED** | Real search: `py:621-678` FP min-shell; `d2`/`tau` asserted **against searched values** `py:846-858`; combinatorial cross-check `py:869-876`; R5 stretched-Z16 `tau=30` `py:890-894`; `results.json:44-135` `min_shell_verification: exact_q_lll_fincke_pohst` + node counts |
| P2-1 | **CLOSED** | `REPORT.md:103` ranges = `results.json:2251-2628`: INT4 22.457307–22.509507, NVFP4 20.47405–20.524351, E8 23.132262–23.163448, RM14 23.292447–23.320955, BW16 23.33863–23.370577 (span 0.031947→0.032), RM24 23.238923–23.298843 — all 6 cells match |
| P2-2 | **CLOSED** | `REPORT.md:75` Z16 row prints measured `0.08325 ± 0.00015`, `+0.0043 dB` *(theory 0.0000 dB, 1/12)*; `results.json:2655-2660` |
| P2-3 | **CLOSED** | `REPORT.md:123` `1.85x` with `0.102873/0.055688 = 1.8473`; `results.json:872,787`; 1.84731→1.85 correct |
| P2-4 | **CLOSED** | `BW16Hadamard.lean:1692-1700` §7 docstring anchors `d_min²` to §5 theorems and `vol`/`tau` to exact-Q Gauss–Jordan + Fincke–Pohst in `verify_bw16_had16.py`; `Nat` checks `:1719-1747` labeled as arithmetic |
| P2-5 | **CLOSED** | `REPORT.md:24` "similar (×√2)"; Λ16 = "canonical **even** … vol=16, det(Gram)=256" (no "unimodular-shell"); `:81` dual-tower row "(similar ×√2)" |
| P2-6 | **CLOSED** | `py:1346` comment "right/column sign-flip (H_64 / 8) * diag(+-1)" matches `py:1350` `gsr64 = h64 * signs[None, :]` |
| P2-7 | **CLOSED** | `py:796` `had163_in_rm24 == list(range(16))`; `py:449-455` exhaustive `rref_span == rm24_set` (2048 words) |
| P2-8 | **CLOSED** | `py:1577-1590` comment + `_require` chain `G(BW16) < G(RM14) < G(RM24) < G(E8²) < G(Z16)` — all 5 lattices included |
| P2-9 | **CLOSED** | `py:1283-1287` `n_samples=16384`; `py:1602-1609` fail-closed `z ≥ 3.0` gate; `results.json:2662` `z=4.76`; `REPORT.md:28` "4.76σ" |
| P2-10 | **CLOSED** | `REPORT.md:95` header "Nominal 4.0 bpw Lattices / 4.5 bpw NVFP4*" + `:105` footnote (idealized f64 `amax/6` scale, 4b+8b/16 vs E4M3, nominal budgets ≠ empirical entropy) |
| P2-11 | **CLOSED** | `py:1381-1384` docstring (pre-clip exact CVP + tracking), `:1459-1468` clip stats; `REPORT.md:118` fractions = `results.json:780-781` (0.000195/0.003125=4/1280), `:676-677` (0.000439/0.007031=9/1280), others 0.0 |
| P2-12 | **CLOSED** | `BW16Hadamard.lean:1590-1595` docstring: inclusion only, surjectivity from `H16_automorphism_BW16_involutive`; `LambdaA_RM24_neg` proved `:888-903` (mod-2 congruence + `sum16_mod2_congr` + `omega`), covered `VerifyAxioms.lean:50` |
| P2-13 | **CLOSED** | `REPORT.md:141-161` full commands: `lake build` + `lean VerifyAxioms` + 2× `leanchecker --fresh`, 3× `-I` parity loop with `env -u`, `aletheia audit-check` gate |
| P2-14 | **CLOSED** | `REPORT.md:122` "**Untested follow-up hypothesis** … (not benchmarked in `results.json`)" — no optimality claim |
| P2-15 | **CLOSED** | `py:1376-1380` docstring `delta = amax / 7.0`, clip `±7.5·vol^(1/16)` = implementation `py:1409,1436` (`amax/7.0`) and `:1462` (`bound = 7.5*vol_root`) |

## 2. 58-Theorem Lean Audit Summary

| Section (theorems) | Lines | Status |
|---|---|---|
| §1–2 H4/H16/Had.16.3 (16) | 387–505 | SOUND — kernel `decide` on finite matrices + constructive `sum`/`omega` lifting to universal `∀ x : Fin n → Int`; `perturbed_H4_not_orthog` neg-control valid |
| §3 RM14 ↔ ±H16 ↔ GeoRefine (17) | 520–675 | SOUND — exhaustive 32×16 `decide` bijections in natural index order; WE 1/30/1, d=8, self-orthogonality; masks verified bit-for-bit |
| §4 subgroup closure (12) | 720–941 | SOUND — incl. **`LambdaA_RM24_neg` (888–903)**: `(-v)%2` congruence per generator case + `sum16_mod2_congr`, no axiom use; `BW16_add` genuinely uses `RM14_overlap_sum_mod2`; `InBW16_iff_mod2_and_sum_mod4` both directions exact (Int division parity via `omega`) |
| §5 min-norm/shell separation (7) | 1055–1553 | SOUND — universal lower bounds over all `Z^16` (case split u=0 vs nonzero coset; even-sum ⇒ normSq z even ⇒ ≥8 for BW16; RM24 wt∈{0}∪[4,∞) via coordinate-injectivity) + sharp witnesses; `minimal_eq_axes` iff both directions; index-2 via coset dichotomy + `2e0 ∉ BW16` |
| §6 Q16 automorphism (3) | 1596–1690 | SOUND — closed-form `D16` expansion with `qz = sum z / 2`, finite `decide` lemma `H16_rm14_div4` over all 32 codewords, involution from `H16²=16I`; breaking witness `Q16(2e0)=½·1` |
| §7 Hermite Nat checks (3) | 1719–1747 | SOUND — exact Nat arithmetic (all divisions exact), docstring now anchored to §5 + exact-Q oracle (P2-4) |

- **Loophole scan:** `sorry|admit|axiom|opaque|native_decide|ofReduceBool|Classical|trustCompiler|partial|unsafe|extern` → only the header docstring mention (`BW16Hadamard.lean:4`). Zero occurrences in code. All `decide` uses are kernel-checked.
- **Coverage:** 58 `^theorem` declarations ↔ 58 `#print axioms` entries (`VerifyAxioms.lean:8-65`), names identical 1-to-1 in order. Axiom histogram claim 9+19+30=58 consistent (replay checked independently). `lakefile.toml`/`lake-manifest.json` (`packages: []`)/`lean-toolchain v4.36.0` consistent with Pure-Init claim.
- **Exact-Q core rigor (adversarial re-derivation):** `_lll_reduce_q` (`py:560-597`) uses δ=99/100 (valid Lovász δ∈(¼,1); prompt's ¾ not required), exact GS recompute per step, self-verifies U integral, |det U|=1, U·B=B_lll, GS orthogonality + reconstruction; terminating, no row loss. `_exact_int_interval_for_sq` (`py:600-618`) is provably exact: no integer lies in `(rad, den·√rhs]` since `rad=⌊den√rhs⌋`, so floor/ceil bounds are tight for negative `Fraction` centers too; runtime tightness `_require`s backstop. `_exact_fincke_pohst_min_shell` (`py:621-678`): highest-index-positive symmetry breaking counts each ± pair once, zero vector excluded, dynamic-bound pruning cannot miss final-minimum vectors (prefix ≤ total ≤ current bound), witness norm re-verified; matches R5 stretched control τ=30. `_exact_cvp_prove_optimal` (`py:681-737`): exact `t=B⁻ᵀx`, diff-coordinates, **strict `<` at leaves** (ties correctly not flagged — proves "no strictly closer point"), complete for the strict-improvement search; `Fraction(float)` conversion exact (`py:1110-1116`). No vacuous checks: 1e-9 tolerances apply only to exact decoder outputs on the integer/half-integer grid.
- **Security/FS/JSON:** `_read_regular_file_nofollow` (`py:98-131`) walks **every** component with `O_DIRECTORY|O_NOFOLLOW`, rejects `./..//`, leaf `S_ISREG` + pre/post inode/dev identity; receipt loader rejects dup keys, NaN/Infinity, bools (`type(val) in (int,float)`), pins SHA-256, rejects CRLF; `_write_bytes_atomic_nofollow` (`py:1650-1672`) `O_EXCL|O_NOFOLLOW` + fsync + `os.replace` with cleanup; VmHWM gate fails closed **before** JSON write. No set-iteration or `hash()` leaks into output → `-I/-O/-W error` parity-safe (zero `assert`s).
- **Parity:** every REPORT table cell checked against `results.json` — matched-covolume Gaussian (24 cells + 6-decimal automorphism claims incl. heavy-tail `23.346839/0.042947/0.225399` at `:1891,2167`), clipped heavy-tail (24 cells + out/ww/cos), all 7 lattice rows (vols, d², τ, FP nodes 153/564/1470/1697/7721/15839/14115, γ¹⁶, δ), NSM 5 rows, z=4.76, rss=59.22, `canonical_sha256 fbf5cc91…` (`results.json:2`), receipt SHA `6cebd32d…` — all match except the two items below.

## 3. New Findings

**[P0]** None.

**[P1]**
- **P1-NEW-1 — Unverified "22.31 dB" clip-tightening claim.** `REPORT.md:118`: "Tightening lattice clipping to `±7.0 · vol^(1/16)` only increases `BW_16 + FWHT64` to `22.31 dB`, confirming `+0.87 dB` over `INT4` is conservative." No such experiment exists in `results.json` (grep `22.31|tighten|bound` → 0 matches) and no code path can produce it: `bound = 7.5 * vol_root` is hardcoded (`py:1462`) with no CLI variant. This is an unbacked numeric constant supporting a robustness conclusion (same class as R1's P1-3 unverified figures). The primary `+0.87 dB` claim itself **is** verified (`22.268523 − 21.401838`). Fix: remove the sentence or add the variant run to `results.json`.

**[P2]**
- **P2-NEW-1 — `+4.5155 dB` double-rounding.** `REPORT.md:26,80,81`: exact value `10·log10(2²⁴)/16 = 4.51544993…` rounds to **4.5154** at 4 decimals; REPORT shows 4.5155 (rounded from the stored 6-decimal `4.51545`, `results.json:58,82`). 0.0001 dB cosmetic mismatch; all other coding-gain cells (1.8814/2.6340/3.0103/4.1392) round correctly.
- **P2-NEW-2 — BLAS-pin comment overstates semantics.** `py:24-25` says "Pin BLAS/OpenMP thread pools to 1", but `py:31` (`if not os.environ.get(...)`) only sets **unset/empty** vars; a pre-set large override (e.g. `OPENBLAS_NUM_THREADS=64`) is respected. Non-blocking: the fail-closed VmHWM gate (`py:1699`) prevents silent budget violation and the documented repro unsets the vars (`REPORT.md:151-154`); comment should state the conditional semantics.

*Limitations (not findings):* file-level SHA-256s in `REPORT.md:130-139`, `lake build`/`#print axioms`/`leanchecker` replay, and 3× `-I` parity (≤66 MiB claim) require execution and are covered by the independent gates; GeoRefine C/CU sources are not vendored (mask transcription rests on commit+file-SHA pins, but the masks are independently verified equal to generator-constructed RM(1,4)).

## 4. Verdict

All 20 R1 findings closed; Lean 58/58 sound with full axiom coverage; exact-Q LLL/FP/CVP machinery mathematically rigorous; one unverified report constant remains.

VERDICT: NEEDS-FIX (P0: 0 | P1: 1 | P2: 2)
