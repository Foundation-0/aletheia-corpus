# Blinded External Panel Verbatim Critiques — `astra-braid-wave3` (`290/290` Pure-`Init` Lean `4.36.0`: `B1/B2`)

- **Audit Round:** `AUDIT-ASTRA-BRAID-W3-DEC05` (`2026-12-06T04:23Z`, `$0.00` GPU/API spend, CPU-Only, `H4` Zero-Claude Enforced)
- **Blinded Prompt:** `$HOME/.gemini/antigravity-cli/brain/52051fb0-d22d-4568-a041-ff4033f2c906/scratch/PROMPT_BLIND_BRAID_W3.md` (`55` lines, `sha256:fd8f04d49ff60d4f718bffbe94132910fb39cf1289133de240f81f8f210a301a`, zero model/vendor/tier/CLI/host-path tokens)
- **Target Snapshot:** `$HOME/.cache/aletheia-snaps/braid_w3_audit/` (`16` read-only `0444` files / `0555` dirs matching `$HOME/Projects/expedition/studies/astra-braid-wave3/` with `diff -rq` = `0`; `aletheia audit-check` `PASS` on snapshot, deleted post-verdict -> `SNAP_GONE=1`, `PYCACHE=0`)
- **Panel Selection (`SOP-11` / `H4`):**
  1. **Panel A (`vibe`):** `mistral-large-4-0` (`ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360`, `--enabled-tools read_file`, `--max-turns 48`, `route=PASS`, `h4=PASS`, `rc=0`, `87.9s`, `7` assistant turns / `8` reasoning entries, `22` completed `file_system.read_file` calls / `1` denied `file_system.bash` policy check, `407,434 B` JSON log `sha256:aca7f5813e5626256ebeaa7cbed891fec4f451c00e01a3888cf0afd89ada6e02`, extracted `5,564 B` / `44` lines critique `sha256:b8e615c46f233ce40786c6b8f1ba7d4f37110e1efad7e96bb517f7a1ba7f7d52`, `homing=CONVERGING p_fail=0.11 score=+0.77` -> **`PASS`** `P0: 0 | P1: 0 | P2: 0`)
  2. **Panel B (`hermes`):** `deepseek/deepseek-v4.1-flash-1017` (`ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 720`, `route=PASS`, `h4=PASS`, `rc=0`, `539.8s`, `12,737 B` / `93` lines log `sha256:043dda31ba8715e4f5ecff9d42707c3f997bfe46516be2f9c0f9bf29f34e016d`, `homing=ORBITING p_fail=0.20 score=+0.60` -> **`PASS`** `P0: 0 | P1: 0 | P2: 4`)

---

## Panel A — `vibe` (`mistral-large-4-0`) Verbatim Critique

~~~~text
All 16 files have been read. Both JSON files are single-line and my reader returned only the first ~59.5 KB of each, which I disclose explicitly below. Here is the audit.

## 1. Files and exact ranges read

**Methodology disclosure:** Strictly static, read-only inspection via file-reading tools only. No shell command, build, `lake`, kernel replay, `leanchecker`, or Python execution was run by me. The one `bash` attempt (a directory listing) was denied by policy and not executed. SHA-256 digests and `#print axioms` output distributions quoted in the summaries are therefore reported as claims, not re-verified.

| File | Ranges read | Coverage |
|---|---|---|
| `b1_chantless_feistel/B1_SUMMARY.md` | lines 1–124 (7,416 B) | full |
| `b1_chantless_feistel/ChantlessFeistelCert.lean` | lines 1–350, 350–700, 700–1050, 1050–1379 | full, 1,379 lines |
| `b1_chantless_feistel/VerifyAxioms.lean` | lines 1–144 (8,261 B); 142 `#print axioms` | full |
| `b1_chantless_feistel/verify_b1_crossover.py` | lines 1–816 (34,879 B) | full |
| `b1_chantless_feistel/b1_results.json` | single line; **bytes 1–59,467 of 400,268 returned; remainder NOT read** | truncated by reader |
| `b1_chantless_feistel/lakefile.toml` | lines 1–8 (170 B) | full |
| `b1_chantless_feistel/lake-manifest.json` | lines 1–6 (158 B); `"packages": []` | full |
| `b1_chantless_feistel/lean-toolchain` | line 1: `leanprover/lean4:v4.36.0` | full |
| `b2_orthnull_gate_white/B2_SUMMARY.md` | lines 1–73 (7,580 B) | full |
| `b2_orthnull_gate_white/OrthGateWhiteCert.lean` | lines 1–340, 340–680, 680–1020, 1020–1293 | full, 1,293 lines |
| `b2_orthnull_gate_white/VerifyAxioms.lean` | lines 1–149 (7,887 B); 148 `#print axioms` | full |
| `b2_orthnull_gate_white/verify_b2_orthgate.py` | lines 1–654 (30,156 B) | full |
| `b2_orthnull_gate_white/b2_results.json` | single line; **bytes 1–59,470 of 414,628 returned; remainder NOT read** | truncated by reader |
| `b2_orthnull_gate_white/lakefile.toml` | lines 1–8 (159 B) | full |
| `b2_orthnull_gate_white/lake-manifest.json` | lines 1–6 (149 B); `"packages": []` | full |
| `b2_orthnull_gate_white/lean-toolchain` | line 1: `leanprover/lean4:v4.36.0` | full |

## 2. Findings

**P0: None.** No vacuous theorem statements, no contradictory or smuggled hypotheses, no oracle substitution. All B1 theorems are universally quantified over `Int`/`Nat`/`Vec` with explicit side conditions; all concrete claims are `decide`-checked witnesses (e.g. `ChantlessFeistelCert.lean:1315` `perm32_vectors`, `:352-362` storage exacts). B2's projector lemmas carry the Gram hypothesis `hg` and use it; `leakage_zero_iff_diagMask_commutes` (`OrthGateWhiteCert.lean:581`) uses `hg` in the reverse direction, so no unused-premise defect.

**P1: None.** Bit budgets check out arithmetically: `16·4·16·32 = 32,768` payload; pruned `32,768+4,096+32 = 36,896`, full `40,960`, totmatched `32,768+4,096+0 = 36,864 ≤ 36,896` (`ChantlessFeistelCert.lean:352-363`, `verify_b1_crossover.py:88-95`, visible JSON `budgets` block). Crossover witnesses verified by hand: `(1/10−1/16)/(1−1/10) = 1/24`, `(1/4−1/16)/(3/4) = 1/4` (`verify_b1_crossover.py:160-166`). B2 budget boundary: `2000·8 < 16384`, `2000·9 ≮ 16384`, `2000·1 ≮ 2000`, `2000·1 < 2001` (`OrthGateWhiteCert.lean:740-748`). Lean↔Python `perm32` vectors agree with JSON (`0x5665C205 = 1449509381` etc.). Both Python files use only seeded `random.Random(...)`, `require`/`check` raising `ValueError` (no bare `assert`), no host paths, no silent fallbacks; 6 + 12 = 18 R5 controls present in code and in the visible JSON `rejected`/`negative_controls_passed` arrays. Scope honesty holds: both summaries explicitly label the setup synthetic with no live-model claims.

**P2: None.** No banned keywords (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `opaque`, `noncomputable`, `set_option`, etc.) in either cert; sole import is `Init` in both.

## 3. Verified invariants & cross-artifact reconciliation

- **Declaration counts:** B1 `VerifyAxioms.lean` has exactly 142 `#print axioms` (144 lines − import − blank); B2 has exactly 148 (149 − 1). Every listed name appears exactly once as a `theorem` in the corresponding cert file (I read both certs end-to-end). 142 + 148 = 290.
- **B1 visible-JSON ↔ summary parity:** seed 101 A-vs-D bracket `[5515508493306283775/29692858071430845693, 23165135671886391855/117671696801596314413] ≈ [.18575, .19686]` and `predicted_rho_star ≈ .08629` match `B1_SUMMARY.md` exactly; switch decile `sqnr_db: 0.0` and `kept_gate_mass: "0"` for A/B/B_EF confirm the 0 dB erasure claim; dead regime shows `no_tail_routes: true`, `zero_net_tail_signal: true`, `measured_winner: "A"`.
- **B2 visible-JSON ↔ summary parity:** oracle block matches all quoted fractions (`25/49`, `16/49`, `3796/11025`, `0`, PR `3`→`12`, `1845/4096`, `755561/296208`); storage table `192 B`, `768` vs `16,384` matches; uniform expected suppression `(8/16384)·(14400/169) = 225/5408` confirmed; seed-113 sweeps show localized `first_full_rank_prefix_nnz: 6` (reached) and delocalized `20` (`not_reached_under_budget`), consistent with the summary's `20, 11, 10, 16, 20` claim pattern.
- **Not independently verifiable from my reads (disclosed, not defects):** the unread JSON tails (~340 KB each), the 5-seed aggregate means behind summary tables (21/19/19 of 45, 26/9, 123/135, 6/60, 80.00796% etc.), the SHA-256 digests, and the axiom-usage breakdown (42/35/2/63).

```
VERDICT: PASS
COUNTS: P0=0 | P1=0 | P2=0
```
~~~~

---

## Panel B — `hermes` (`deepseek/deepseek-v4.1-flash-1017`) Verbatim Critique

~~~~text
1. FILES AND EXACT READ COVERAGE

Static-only disclosure: I ran no build, no `lake`, no `lean`, no `leanchecker`, no Python, and no theorem-prover command. All content inspection used read_file and search_files. A single read-only directory listing (`pwd; ls; find`) was used only to confirm the 16-file inventory; it read no file contents and modified nothing.

Track B1:
- b1_chantless_feistel/B1_SUMMARY.md: lines 1-124 (complete, 7,416 B).
- b1_chantless_feistel/ChantlessFeistelCert.lean: lines 1-360, 361-720, 721-1080, 1081-1379 (complete, 1,379 lines).
- b1_chantless_feistel/VerifyAxioms.lean: lines 1-144 (complete, 8,261 B).
- b1_chantless_feistel/verify_b1_crossover.py: lines 1-816 (complete, 34,879 B).
- b1_chantless_feistel/b1_results.json: line 1 only. read_file returned the prefix from byte 0 through the `conventions.sd` value, ending in the observed literal `"sd":"sample standard devia...`; file_size is 400,268 B. The tool exposes no byte offset for the single-line truncation point, so I do not claim coverage beyond that observed prefix. Later fields were checked only by targeted literal searches, not by full-line reading.
- b1_chantless_feistel/lakefile.toml: lines 1-8 (complete).
- b1_chantless_feistel/lake-manifest.json: lines 1-6 (complete).
- b1_chantless_feistel/lean-toolchain: line 1 (complete).

Track B2:
- b2_orthnull_gate_white/B2_SUMMARY.md: lines 1-73 (complete, 7,580 B).
- b2_orthnull_gate_white/OrthGateWhiteCert.lean: lines 1-340, 341-680, 681-1020, 1021-1293 (complete, 1,293 lines).
- b2_orthnull_gate_white/VerifyAxioms.lean: lines 1-149 (complete, 7,887 B).
- b2_orthnull_gate_white/verify_b2_orthgate.py: lines 1-654 (complete, 30,156 B).
- b2_orthnull_gate_white/b2_results.json: line 1 only. read_file returned the prefix from byte 0 through the `protocol.random_controls` value, ending at `"random_controls":"32 unifo...`; file_size is 414,628 B. The `oracle` object is fully present in that prefix. The later `seeds` array was not read; no extrapolation is made from it.
- b2_orthnull_gate_white/lakefile.toml: lines 1-8 (complete).
- b2_orthnull_gate_white/lake-manifest.json: lines 1-6 (complete).
- b2_orthnull_gate_white/lean-toolchain: line 1 (complete).

2. FINDINGS

P0: None. I found no verified blocking soundness, vacuity, oracle-smuggling, or false mathematical claim.

P1: None. The central Lean statements are non-vacuous and match the intended algebra; the Python oracle/exact-fraction checks are structurally consistent with the prose.

P2 findings:

P2-1. RSS ceiling is misstated in B2.
- b2_orthnull_gate_white/B2_SUMMARY.md:68 says the sampled VmHWM was “below 250 MiB.”
- b2_orthnull_gate_white/verify_b2_orthgate.py:646 enforces `resource.getrusage(...).ru_maxrss < 200*1024` KiB, i.e. below 200 MiB.
- Evidence: the measured 29 MiB is below both, so the empirical measurement is not false; the documented guard ceiling is inconsistent with the code.
- Fix: change the summary to 200 MiB, or change the guard and its error string to 250 MiB, but make the code and prose agree.

P2-2. B1 writes its result before enforcing the RSS guard.
- b1_chantless_feistel/verify_b1_crossover.py:800-802 constructs `blob` and writes `args.out`.
- b1_chantless_feistel/verify_b1_crossover.py:803-804 only then measures RSS and raises if `rss >= 200*1024`.
- Evidence: `with open(args.out,"wb") as f: f.write(blob)` precedes `require(rss < 200*1024, "ORACLE_RSS_LIMIT")`. A memory-guard failure can leave a complete-looking 400,268 B JSON written by a run that exits nonzero.
- Fix: measure and check RSS before opening the output, or write to a temporary file and rename only after the guard passes.

P2-3. The headline D_totmatched win counts are not computed by the B1 harness.
- b1_chantless_feistel/B1_SUMMARY.md:3-5 states that at the pruned budget “keeping every expert wins on all five uniform-routing seeds,” loses on dead/near-dead, and wins switch comparisons on three of five seeds.
- b1_chantless_feistel/verify_b1_crossover.py:547 builds `pairs` only for `arm in pk`, where `pk` is `dict.fromkeys(PRUNED, 0)` (line 485). D_totmatched is never a crossover/full comparison arm.
- b1_chantless_feistel/verify_b1_crossover.py:633-645 likewise aggregates only `for arm in PRUNED`; there is no D_totmatched win counter or JSON summary field.
- Evidence: per-seed D_totmatched metrics do exist in `runs`, so the prose counts are derivable by custom processing, but the harness does not assert or emit the 5/5, 3/5, 0/5 claims. This is a coverage/defense-in-depth gap, not a demonstrated false result.
- Fix: add D_totmatched as an explicit comparison arm (or a dedicated `totmatched_wins` block) and assert/emit the per-seed win counts in `b1_results.json`.

P2-4. Dead definition in the B2 certificate.
- b2_orthnull_gate_white/OrthGateWhiteCert.lean:678-679 defines `maskBudgetOk`.
- A static search finds only that definition; no theorem or proof references it. The used budget predicate is `elemMaskBudgetOk` (lines 684-719) and the raw boundary lemmas (lines 721-730).
- Evidence: `maskBudgetOk` is unreferenced dead code.
- Fix: remove it, or connect it to the one-dimensional budget boundary theorem if it is intended as a public API.

3. VERIFIED INVARIANTS AND CROSS-ARTIFACT RECONCILIATION

Track B1:
- Declaration count: `ChantlessFeistelCert.lean` has exactly 142 `theorem` declarations; `VerifyAxioms.lean` has exactly 142 `#print axioms ChantlessFeistelCert.*` lines. No `lemma`, `example`, `private`, or duplicate-looking theorem declarations were found. No forbidden Lean keyword was found (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `opaque`, `noncomputable`, `implemented_by`, `macro`, `syntax`, `elab`, `set_option`); the certificate imports only `Init`.
- Exact bit budgets: ChantlessFeistelCert.lean:349-364 proves 36,896 (pruned), 40,960 (full), 36,864 (totmatched), and 36,864 ≤ 36,896. The Python `budget`/`layout` path (verify_b1_crossover.py:65-72, 435-436, 705-707) uses the same 16×4, 32×2, and 32×2 pair-scale layouts. The fully-read JSON prefix shows `total: 36896` for A/B/B_EF, `40960` for C/D/D_noEF, and `36864` for D_totmatched. The summary table at B1_SUMMARY.md:12-16 matches.
- Crossover algebra: ChantlessFeistelCert.lean:374-386 proves `full_lt_prune_iff` and `full_eq_prune_iff`; lines 542-556 prove the common-product form under `CrossoverRates`; lines 558-578 instantiate `1/16`, `1/10`, and `1/4`; the concrete witnesses give 1/24 and 1/4. The Python exact oracle (verify_b1_crossover.py:173-181) checks the same thresholds, and the JSON prefix contains `"witnesses":{"1/10":"1/24","1/4":"1/4"}`.
- Hadamard/Feistel: ChantlessFeistelCert.lean:985-1011 proves row/column Gram, non-symmetry, and the negative control; 1035-1147 proves Parseval, spike output, output-square, and peak-energy identities; 1214-1317 proves the packed `BitVec 32` bijection and five vectors. The Python `check_h` and `exact_oracle` (verify_b1_crossover.py:58-62, 147-170) check the same switched matrix, spike energy, 512 random roundtrips, and the five vectors. The summary’s 142-theorem and five-vector statements match the static counts.
- R5 controls: the six codes `R5_B1_BUDGET_MISMATCH`, `R5_B1_HAD163_CORRUPT`, `R5_B1_FEISTEL_EVEN_MULT`, `R5_B1_CALIB_LEAKAGE`, `R5_B1_CAUCHY_SCHWARZ_BROKEN`, and `R5_B1_DEAD_TAIL_INVERSION` are all present in the code path (verify_b1_crossover.py:201-208, 754-758) and all six literal codes are present in b1_results.json. The dead-tail control is wired to a measured inversion (lines 752-758).
- Scope: B1_SUMMARY.md:8 and the Python constants (E=32, DIN=32, DOUT=16, N=128, top-2) agree with `shape` in the JSON prefix. The report explicitly says synthetic top-2 layer, not task accuracy. `pack_model`/`unpack_model` enforce exact packed size and trailing-byte checks (verify_b1_crossover.py:453, 477); all losses use unpacked models.
- Hygiene: no bare `assert` statements; RNGs are seeded via `random.Random`; no host-path literals or environment-dependent reads; the only file write is the requested `--out` result.
- Limitation: the unread `runs`/`summary` sections were not fully inspected. I did not independently recompute 123/135, 26/9, 6/60, or the per-seed D_totmatched win counts from the truncated single-line JSON; those are reconciled only at the code-path and literal-presence level.

Track B2:
- Declaration count: `OrthGateWhiteCert.lean` has exactly 148 `theorem` declarations; `VerifyAxioms.lean` has exactly 148 `#print axioms OrthGateWhiteCert.*` lines. No `lemma`, `example`, `private`, or forbidden keywords; the certificate imports only `Init`.
- Oracle exact values: the fully-read JSON `oracle` object contains exactly `raw_leak_sq=25/49`, `naive_element_leak_sq=16/49`, `post_repair_remask_leak_sq=16/49`, `naive_row_leak_sq=3796/11025`, `commuting_row_leak_sq=0`, `repaired_left/right=0`, `full_rank_pr=3`, `white_pr=12`, `stale_projector_white_leak_sq_q=1845/4096`, and `repaired_white_edit_energy_q=755561/296208`. These match B2_SUMMARY.md:56.
- Budget: OrthGateWhiteCert.lean:684-730 defines `elemMaskBudgetOk` and proves 1/2000 rejected, 1/2001 passes, 8/16384 passes, 9/16384 rejected. The Python `mask_budget` (verify_b2_orthgate.py:114-128) uses the same strict `2000*n < size` convention. The JSON `strict_budget_cases` contains the matching four booleans, and B2_SUMMARY.md:7 states the same 2,000/2,001 boundary.
- Same-input energy/leak separation: OrthGateWhiteCert.lean:1055-1114 proves full difference energy 32, mask-after-null 16, mask-before-null 12, naive leak 4, and repaired leak 0 for `colE0MinusE1` and `firstMask4`. The names and values match B2_SUMMARY.md:58.
- Rectangular Pythagorean split: OrthGateWhiteCert.lean:842-887 proves `projector_energy_split` for arbitrary `upd` and its Hadamard-mask specialization. The split is not restricted to updates already in the null space; the proof uses the zero cross term from `pNull_mul_pAllow_update`.
- 4-D positive-definite witness: OrthGateWhiteCert.lean:1128-1179 proves `sigma4` positivity, whitened covariance 16I, raw Gram 17, white Gram 32, stale leak -12 ≠ 0, repaired leak 0, and positive repaired energy. This matches the summary’s qualitative claim.
- 128-D experiment: verify_b2_orthgate.py:311, 487-501 use six strengths (26,23,19,16,13,10), budget `(d*d-1)//2000` (2 at 64-D, 8 at 128-D), and the 5/13 ALLOW overlap. Lines 548 and 573 compute the dense suppression `14400/169` (85.2071%) and the exact uniform expected value; the JSON prefix contains `"uniform_expected_suppression_pct_q":"225/5408"` and the exact PR literal `48622729/15925309`. The summary’s 80.00796/0.39961/85.20710 table is consistent with the code’s repaired/dense paths; the aggregate averages themselves are not stored in the read prefix.
- Storage: verify_b2_orthgate.py:589-606 computes 8 base + 36 correction scalars, 8 uint16 site indices, 192 bytes; 1,536 factored rank-6 slots, 6,144 bytes; 768 additional U slots, 3,072 bytes; 16,384 dense entries, 65,536 bytes. B2_SUMMARY.md:43-48 matches.
- R5 controls: the oracle JSON `negative_controls_passed` has 12 entries, all `R5_B2_*`; the code constructs 12 negative cases at verify_b2_orthgate.py:220-235, including the nine-site mask, equality boundary, singular Gram/covariance, shape mismatches, nonbinary mask, zero-mask collapse, and post-projection erased edit. All 12 literal codes are present.
- Scope: B2 protocol in the JSON prefix says `Synthetic linearized FFN gate projection; ... No model or dataset loaded`; B2_SUMMARY.md:3 says the interventions are linear and not measurements on a trained model. This matches.
- Hygiene: no bare `assert`; RNGs are seeded (`random.Random(seed)`, `random.Random(seed*1000+d)`); exact `Fraction` arithmetic is used for the oracle; no host-path reads or environment-dependent behavior; the only write is the requested `--out`.

Axiom/hygiene reconciliation:
- Both `lean-toolchain` files contain exactly `leanprover/lean4:v4.36.0`.
- Both `lakefile.toml` files declare the certificate and `VerifyAxioms` targets; both `lake-manifest.json` files contain `"packages": []`.
- The expected 290 total public theorems reconcile as 142 + 148; both VerifyAxioms files have exactly matching print counts.
- No banned Lean keyword or bare Python `assert` was found in either track.
- The B1 JSON `file_size` 400,268 B exactly matches B1_SUMMARY.md:113. The B2 JSON `file_size` is 414,628 B; its SHA-256 and the reported stdout/SHA, Lean build, Leanchecker, and VmHWM runtime claims cannot be independently confirmed in this read-only static inspection.

VERDICT: PASS
COUNTS: P0=0 | P1=0 | P2=4

session_id: local-20310bfc3a408052dfb22df6a68721ff8f43f2a47eb431548728ecfbd3b2ca44
~~~~
