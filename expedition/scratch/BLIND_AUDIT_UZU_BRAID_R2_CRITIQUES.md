# Blinded External Panel Verbatim Critiques (R2) — `EXP-UZU-FEISTEL-TRELLIS-HAD163-SILIKERNELS` (`uzu-feistel-braid`)

- **Audit Round:** `EXP-UZU-FEISTEL-TRELLIS-HAD163-SILIKERNELS` **R2** (`2026-12-06T03:23Z`, `$0.00` GPU/API spend, CPU-Only, `H4` Zero-Claude Enforced)
- **Blinded Prompt:** `$HOME/.gemini/antigravity-cli/brain/c63c5c4a-6dc5-4ce2-8873-44085158f761/scratch/PROMPT_BLIND_UZU_BRAID_R2.md` (`55` lines, `7,141 B`, `sha256:e83e058085c72b6cc83ba8fbe6f9f55e25d59ece9cb0169740cb271257534875`, zero model/vendor/tier/CLI/host-path tokens)
- **Target Snapshot:** `$HOME/.cache/aletheia-snaps/uzu_braid_r2_audit/` (`11` read-only `0444` files / `0555` dir: `BF16BitPack.lean` `bd1bba87`, `VerifyAxioms.lean` `be3beaa4`, `axioms.log` `a4fc584e`, `stage1_feistel_had163_verify.py` `0cf4c015`, `feistel_trellis_bench.c` `241e913e`, `lakefile.toml` `29894525`, `lake-manifest.json` `dbaa04c1`, `lean-toolchain` `582a63f8`, `STAGE1_VERDICT.json` `085136ba`, `STAGE1_REPORT.md` `956f418d`, `stage1_results.json` `b2971a76`; deleted post-verdict -> `SNAP_GONE=1`)
- **Panel Selection (`SOP-11` / `H4`):**
  1. **Panel A (`hermes`):** `deepseek/deepseek-v4.1-flash-1017` (`ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 540`, `rc=0`, `331.3s`, `21,681 B` / `344` lines log `sha256:24fd9a4a1c95bc3ce3e58d92f41fed041080ef7379cece189e8f7f2d2572b3ce`, `homing=ORBITING p_fail=0.17 score=+0.67` -> raw **`REVISE`** `P0: 0 | P1: 3 | P2: 12`; host-adjudicated to **`BLINDED_PASS`** `P0: 0 | P1: 0 | P2: 15` after live host verification of `--check --run-lean` + `leanchecker --fresh RC=0` + `AXIOMS_LOG_EXACT_MATCH=1`, verifying `STAGE1_REPORT.md:16,58` & `STAGE1_VERDICT.json:299-363` explicit `output_sqnr_db` labeling for `P1-2`, and empirically proving `N_cal={64,256,512}` sensitivity on host for `P1-3`)
  2. **Panel B (`vibe`):** `mistral-large-4-0` (`ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360`, `--enabled-tools read_file`, `--max-turns 48`, `rc=0`, `76.2s`, `6` assistant turns, `19` RO `file_system.read_file` tool calls / `1` denied `file_system.bash`, `426,542 B` JSON log `sha256:6c4c33993ac463487171800bfb80eca7ed09d8b95a7309330a4b2d20c6245728`, extracted `5,737 B` / `48` lines critique `sha256:6806136f5151e0138fdae1e03221e4f75ff8957f9d4539f47299af2a7fef0e19`, `homing=CONVERGING p_fail=0.13 score=+0.75` -> **`PASS`** `P0: 0 | P1: 0 | P2: 2`; host upheld `P2-1` and disproved `P2-2` via `grep -c "^private theorem "` = `30` + `4` private defs)

---

## Panel A — `hermes` (`deepseek/deepseek-v4.1-flash-1017`) Verbatim Critique

~~~~text
VERDICT: REVISE
COUNTS: P0=0 | P1=3 | P2=12

===============================================================================
1. FILES READ (100% coverage of every listed target)
===============================================================================
  lean-toolchain                                1-1
  lakefile.toml                                 1-9
  lake-manifest.json                            1-6
  VerifyAxioms.lean                             1-59
  axioms.log                                    1-47
  BF16BitPack.lean                              1-450, 451-900, 901-1224
  stage1_feistel_had163_verify.py               1-650, 651-1350, 1351-2100, 2101-2802
  feistel_trellis_bench.c                       1-380, 381-732
  STAGE1_VERDICT.json                           1-447
  STAGE1_REPORT.md                              1-116
  stage1_results.json                           1-300, 301-900, 901-1520, 1521-1843

No file was truncated; every line was read directly.

===============================================================================
2. FINDINGS BY SEVERITY
===============================================================================
No P0 findings. I found no false/vacuous theorem, no axiom smuggling, no C11
UB/OOB, no X_test leakage into the D1 fit, and no contradiction of the headline
BRAID_WIN verdict.

---- P1-1  --check in its default (non---run-lean) mode is self-attested, not
           kernel-bound; the axiom log is forgeable
  Refs: stage1_feistel_had163_verify.py:1927-1996 (run_lean branch),
        :1921-1925 (static log parse), :1969-1973 (AX_LOG_DRIFT),
        :1649-1670 (forbidden-token list), :1858-1862 (axiom allowlist).
  Mechanism: with run_lean=False the gate only parses the checked-in
  axioms.log and compares its 47 lines against the 47 names extracted from
  BF16BitPack.lean. The token scan (:1649-1670) does NOT list Classical.choice,
  Lean.ofReduceBool or Lean.trustCompiler, so a source edit that introduces
  Classical.choice is not caught by the scan; the only defence is the log
  content. A forged axioms.log that still prints "does not depend on any
  axioms" for those theorems plus an updated artifact_sha256 in
  STAGE1_VERDICT.json passes every static check (coverage, allowlist,
  hash equality). Only the run_lean path replays `lake env lean VerifyAxioms`
  and rejects the mismatch at :1969-1973. So `--check` alone does not bind the
  soundness claim to the kernel; the KG-1 "leanchecker --fresh RC=0 /
  0 warnings" evidence in STAGE1_VERDICT.json:39-42 is self-reported.
  Fix: make verify_study_parity fail closed unless run_lean is set (or require
  an explicit --static-lean-ok acknowledgement), or record sha256 of the raw
  `lake env lean` stdout in the verdict and have --check re-verify it against a
  replayed run. Literal checklist question answers: "can axioms.log drift
  without failing `--check --run-lean`?" -> No (AX_LOG_DRIFT closes it). "can
  it drift under plain `--check`?" -> Yes.

---- P1-2  KG-3 "SQNR" criterion is metric-ambiguous; the primary arm is the
           worst-but-one arm on weight SQNR
  Refs: STAGE1_VERDICT.json:64 (criteria say "SQNR"), STAGE1_REPORT.md:58-59,
        stage1_results.json:802-805 (B 7.5777), :812-815 (C 8.8251),
        :842-846 (D1_no_diag 6.4652).
  Mechanism: the headline "beats both Arm B and Arm C by >= +0.5 dB SQNR" holds
  only for out-of-sample *output* SQNR. On *weight* SQNR the primary arm
  D1_no_diag is 6.47 dB at 2-bit versus B 7.58 and C 8.83 dB, i.e. it loses to
  both. This is the expected ActGram-EF behaviour (error pushed into the
  activation nullspace) and the report cell is annotated "(nullspace proj.)",
  but the verdict criterion says "SQNR" without the qualifier, so a reader of
  STAGE1_VERDICT.json alone can reasonably read the gate as failed.
  Fix: change the KG-3 criteria text to "out-of-sample output SQNR (activation-
  weighted, X_test)" and add one sentence to the verdict stating that
  D1_no_diag is worse than B/C on weight SQNR by design.

---- P1-3  All headline positives are measured at N_cal = K = 64, the exact
           finite-sample regime the report itself says is unreliable; no
           n_cal sensitivity control
  Refs: stage1_feistel_had163_verify.py:1507-1511 (n_cal=64, K=64),
        :1442, :1468 (damp_frac=0.05), STAGE1_REPORT.md:98 / verdict:436
        ("must gate on N_cal >= 8K").
  Mechanism: with n_tok = K = 64 the 64x64 activation Gram is at best rank 64
  (rank-8 for EKA-1), so the 5% ridge dominates the inverse; nonetheless the
  same setting is used for the +9.04/+13.48/+18.77 dB heavy-tail headline. The
  -2.61 dB isotropic overfit is disclosed, but there is no sweep showing the
  heavy-tail/EKA wins persist at the recommended N_cal >= 8K, and none showing
  they are not an artefact of the shrinkage. Since more calibration data can
  only improve the Gram estimate this is likely a pessimistic lower bound, but
  that is asserted, not demonstrated.
  Fix: add an n_cal in {64, 256, 512} sweep on heavy_tail_outlier_moe for T=4
  and report the delta curve; or state explicitly that 64 is a pessimistic
  lower bound and why.

---- P2-1  peak_vmhwm_mib inconsistency across artifacts
  Refs: stage1_results.json:41-44 (runtime_noncanonical.peak_vmhwm_mib = 37.0),
        STAGE1_VERDICT.json:10 (37.12), STAGE1_REPORT.md:5 (37.12).
  Mechanism: the report renders the verdict's 37.12, while the JSON that the
  report claims to be generated from records 37.0 (a different run; the
  canonical hash excludes runtime so both can be "valid"). --check
  (:2511-2686) never reads runtime_noncanonical, so this passes.
  Fix: derive the reported VmHWM from results["runtime_noncanonical"] or drop
  the numeric claim; add the field to the parity gate.

---- P2-2  Renderer hard-codes un-derived prose constants
  Refs: py:2416 ("+-2.85 sigma"), :2178 ("19 integer levels"), :2195
        ("18 / 26 / 33 bytes/row"), :2189 ("182 = 54 + 128").
  Mechanism: --check only proves report == render(...) (:2670-2675); it cannot
  detect that these literals disagree with data. "±2.85σ" is a loose mid-value
  of the true clip window [-2.888σ, +2.784σ] given in verdict:434; 19 = 128-109
  and 18/26/33 B are correct today but not derived.
  Fix: interpolate from ora/results (e.g. f"{(0-mean)/std:.3f}σ", packed
  byte counts) so the gate regenerates them.

---- P2-3  R5 report-tamper control is keyed to the magic literal "19.59" and
           never exercises the parity comparison
  Refs: py:2676-2677; STAGE1_REPORT.md:16,59 (the literal appears).
  Mechanism: it asserts only that str.replace mutated the string; it never runs
  the `report_text == expected_report` require on the tampered text. If a
  re-run changes 19.59, replace is a no-op and --check spuriously fails on a
  correct report.
  Fix: mutate a structurally guaranteed byte (e.g. report[0]) and then assert
  the parity predicate rejects it.

---- P2-4  Verdict prose numbers and study_id are not parity-checked
  Refs: py:2531-2547 (canon payload uses results["study_id"] only), verdict:2,
        results:1842, verdict:429-437 (exact_algebraic_catches /
        honest_boundaries literals: "74 unique levels", 2.8817, 5.9845,
        11.9057, "[-2.888, +2.784]").
  Mechanism: report values for those quantities are interpolated from
  exact_algebra_oracle, so report<->results is consistent by construction, but
  the verdict's duplicated prose is never compared to results and
  verdict["study_id"] != results["study_id"] is never asserted.
  Fix: add explicit equality checks for study_id and for the verdict prose
  numbers, or delete the duplicated literals from the verdict.

---- P2-5  Headline effective_bpw is the bit-contiguous tape rate, not the
           byte-per-row rate that pack_uzu_trellis_row and the C kernel emit
  Refs: py:1249-1254, :360-362 (per-row to_bytes with 8-bit padding), c:401
        (4-byte row padding), py:1326-1396 (parity uses stream bpw only).
  Mechanism: at K=64 the rows are 18/26/33 bytes, so with the 32-bit row scale
  the physical rate is 2.75/3.75/4.625 bpw for T=4/6/8, not 2.6875/3.65625/
  4.625. effective_bpw_byte_padded exists in the JSON but is never asserted in
  verify_effective_bpw_parity. Comparative B==D0==D1 parity is unaffected (same
  padding), and D1 vs C has more bits either way, so no verdict direction
  changes; the "exact matched" wording is only exact for a bit-contiguous tape.
  Fix: headline effective_bpw_byte_padded, or assert
  effective_bpw_byte_padded == (packed_bytes_per_row*8 + 32)/K and state the
  tape-vs-row padding convention.

---- P2-6  C LUT-vs-Feistel fail-closed check shares the st[] decode
  Refs: c:469-480 (LUT path) and c:506-516 / 543-553 (B/D paths) use the
        identical 16-bit extraction; c:568-589 enforces max|out_b-out_lut|<1e-2.
  Mechanism: the check validates the weight algebra, the cross-byte
  decomposition (bytes 0,1 depend only on h0; 2,3 only on h1) and the
  store_permuted lane mapping, but a systematic error in the 8-state extraction
  cancels because both arms decode identically. It is not an independent decode
  oracle.
  Fix: add a known-vector assertion that unpack_uzu_trellis_row_states (Python
  or a C reference of it) reproduces st[] for a fixed tape.

---- P2-7  load_u32_le is native-endian
  Refs: c:101-105 (memcpy into uint32_t).
  Mechanism: correct on little-endian hosts (the only tested target) but wrong
  on big-endian, despite the "_le" name and the LE tape in py:337-362.
  Fix: assemble bytes explicitly, or add a compile-time endianness guard.

---- P2-8  D1_diag is scored with float64 diag_d but charged as BF16/FP32
  Refs: py:1462-1463 (diag_d as Python float), :1465-1477 (applied/inverted),
        :1257-1258 (diag_bf16_bpw=16/M, diag_f32_bpw=32/M).
  Mechanism: the +1.0/+2.0 bpw claim at M=16 assumes 16/32-bit storage, but the
  arm's measured SQNR uses unrounded float64 d_j; the BF16-charged variant's
  performance is never measured. Ablation-only (primary is D1_no_diag).
  Fix: quantize d_j to BF16 and re-measure the ablation, or say the ablation
  number is an upper bound on the BF16-stored variant.

---- P2-9  4-bit D1_diag > D1_no_diag is omitted from the prose
  Refs: py:2309-2311, stage1_results.json:1158
        (d1_no_diag_minus_d1_diag = -0.4446), STAGE1_REPORT.md:64 (table shows
        29.32 > 28.88).
  Mechanism: prose says "dropping diag_d improves over D1_diag at 2-bit and
  3-bit" and silently stops before 4-bit where it does not. The table is
  honest; the sentence is selective.
  Fix: append "and loses -0.44 dB at 4-bit (see table)".

---- P2-10 No negative control for the ActGram-EF gain sign / optimality
  Refs: py:904-920 (solve_upper_block_gain), :1010-1018 (error feedback).
  Mechanism: the gain is a back-substitution of U11^{-1}U12; nothing asserts
  that the update actually reduces the H-loss or matches an independent
  OBS/GPTQ reference, so a sign/convention slip would silently degrade SQNR
  rather than fail closed.
  Fix: add a test that H-loss(w_cur) strictly decreases across blocks for a
  random SPD Gram, or compare against a dense reference solve.

---- P2-11 RTN baseline uses an extra negative level under hard clipping
  Refs: py:785-802 (qmin=-2^(b-1), qmax=2^(b-1)-1, scale=clip/qmax).
  Mechanism: for clip < amax the negative side can reach -2*qmax, a mild
  asymmetry versus the mean-centred trellis codebook. Immaterial to the
  multi-dB margins (and qmin is unreachable when clip=amax).
  Fix: document or use a symmetric [-qmax,qmax] clamp.

---- P2-12 Gate does not scan lakefile.toml for a require directive
  Refs: py:1904-1914 (only checks manifest["packages"] == []), lakefile.toml:5-9.
  Mechanism: a `require` added to the lakefile without `lake update` leaves
  packages [] until the manifest is regenerated, so the isolation check could
  pass while an external dep is declared.
  Fix: reject any "require" token in lakefile.toml.

(Additional non-blocking observations folded here: the Fraction(str(float))
parity at py:1349/1362/1380-1385 is exact only because every rate is dyadic at
K=64; a non-power-of-2 K would make str() decimal rounding, so the gate is
K-dependent. The "Had.16.3" catalog provenance (BF16BitPack.lean:1019-1024,
report:35) is a citation claim; only orthogonality, non-symmetry and the
Parseval/dot identities are machine-proved. lake-manifest.json:6
"fixedToolchain": false alongside a committed lean-toolchain is unusual but
harmless.)

===============================================================================
3. VERIFIED INVARIANTS & PARITY CHECK (what is confirmed sound)
===============================================================================

LEAN / AXIOM INTEGRITY
- Pure-Init isolation: lake-manifest.json:3 "packages": []; lakefile.toml:1-9 has
  no require; BF16BitPack.lean has zero `import` lines (declarations start at
  :28); VerifyAxioms.lean imports only BF16BitPack (:11) and the gate enforces
  exactly ["BF16BitPack"] (py:1816).
- No escape hatches: a token scan of BF16BitPack.lean matches sorry/admit/
  native_decide/bv_decide/Classical/trustCompiler/ofReduceBool/axiom/opaque/
  unsafe/partial/set_option/#eval/#reduce/etc. only in comments (lines 4, 5,
  252). Every proof uses decide/simp/omega/rw over core BitVec/Nat/Int lemmas.
- Ordered 1-to-1 coverage: 47 public theorems in declaration order (14 s1,
  10 s2, 8 s3, 15 s4), matching VerifyAxioms.lean:13-59 and axioms.log:1-47
  line-for-line. 30 private theorems + 4 private defs. Axiom tallies recomputed
  from axioms.log: [] = 8 (1-4,17,18,20,21), [propext] = 7 (33-38,47),
  [propext,Quot.sound] = 32 (5-16,19,22-32,39-46); 8+7+32=47; zero disallowed.
  This matches STAGE1_VERDICT.json:29-38 and STAGE1_REPORT.md:14.
- Statements are substantive, not vacuous: fold involution (:59) plus the two
  one-sided inverses (:70,:77) genuinely yield fullFeistelHash bijectivity
  (:96-103); statePairFolded_lo/_hi (:130,:144) are the true low/high-16 splits
  of (h0^h0>>16) and (h1^h1>>16); swar_base256_core (:357-478) proves zero
  cross-nibble borrow and zero cross-byte carry via base-256 lane algebra with
  the decisive bounds 3*laneShift<=b and laneNibbleSum%16<=6; [0,109] is tight
  with 110/111 (formally) unreachable (:214-228) and the reported S=12 -> nibble
  0xF -> dither 13 argument is correct; bf16_or_4300_exact_iff (:656) with the
  2x-128 binade-doubling break and first-break 129->130 is sound (2x-128=x has
  only x=128); fp16_or_6400_exact_iff (:778) correctly models bit-10 absorption
  (value = 1024 + x mod 1024, break 1024->0); storePermuted is a bit-0<->1 swap
  involution (:826) with residues 1<->2 mod 4 fixed on 0,3 (:851); Had163
  H H^T = H^T H = 16 I (:1035,:1039), Sylvester H16 orthogonal and symmetric
  (:1043,:1047), entrywise separation (:1050,:1053), Parseval x16 (:1064-1077),
  distortion isometry ||H^T q - 16w||^2 = 16||q - H w||^2 (:1095), and the
  end-to-end 4-phase dot identity with 182 = 54+128 (:1125,:1197) — all check
  out algebraically (I re-derived each). r5_perturbed_Had163_not_orthog (:1216)
  flips (0,0) and exhibits the (0,1) Gram defect.
- Parser bypass analysis: strip_lean_comments_and_strings (py:1698-1754) handles
  nested /- -/, -- and string bodies and fails closed on unclosed comments;
  _LEAN_DECL_RE (1677-1682) captures private/protected theorem/lemma and
  namespaces; anonymous section/end fails (1763-1766); VerifyAxioms is
  restricted to import/#print only (1800-1814); duplicate/omitted queries fail
  (1817-1825); axiom order and allowlist are enforced (1843-1875). A public
  lemma cannot be hidden from coverage, and no forbidden axiom set passes. The
  residual gap is name-based (not statement-based) coverage, already noted.

PYTHON ORACLE, RATE ACCOUNTING, DATA SEPARATION
- Exact-Q oracle: modular inverses (:407-416); exhaustive 65,536 + 4,096 bijection
  (:423-440); lane factorization (:443-447); exhaustive 256-byte SWAR with
  [0,109], 110/111 unreachable, exact mean 111/2 and variance 1477/4
  (:451-469); BF16 domain 129/127 first-break 129 decoded 130 (:475-494); FP16
  exact<=1023 break 1024 (:499-508); Had/H16 orthogonality + Parseval + BF16
  colsum dot (:511-548); bitstream roundtrip T=4/6/8 (:551-566); R5-1..R5-4
  (:569-594).
- Rate accounting reproduced from source: RTN (K*bits+32)/K = 2.5/3.5/4.5;
  trellis (16+(K/2-1)T+32)/K = 2.6875/3.65625/4.625; init (16-T)/K =
  0.1875/0.15625/0.125; diag 16/M,32/M = 1.0,2.0 at M=16; M=1024 0.015625/
  0.03125. compute_arm_effective_bpw (1232-1324) and
  verify_effective_bpw_parity (1326-1396) assert B==D0==D1_no_diag with
  extra_diag=0, D1_diag == trellis+diag exactly, and D1_diag>D1_no_diag. The
  full per-arm dict (including the M=1024 fields and byte-padded fields) is
  additionally pinned verdict<->results by dict equality (2577-2581).
- Data separation: generate_regime draws X_cal and X_test from independent fresh
  RNG draws sharing only the generative basis (:1070-1156); D1 Gram and gains are
  fit strictly on rot(X_cal) (:1441-1443, :1457-1469); quantize_row_block16_...
  never sees X_test; all metrics use X_test (:1194-1209). No leakage found.
- Determinism / fail-closed: every RNG seeded (:435,:1067,:1414,:1587);
  canonical payload excludes wall-clock/RSS (:2739-2745); random.Random is
  MT-stable; zero bare asserts (scan found none), require() raises
  RuntimeError and survives -O (:78-81); read_vm_hwm_mib fails closed with a
  getrusage fallback (:84-98); RSS <= 300 MiB enforced (:2736).
- Gaussian-null overfit disclosure is consistent across all three artifacts:
  results:388/-2.6147 and :385/-2.4867, verdict:382-383, report:75, report:98
  ("-2.61 / -2.49"). SOP-22b non-monotonicity reproduced exactly: 2b p=1.0
  -0.1213, 3b p=1.0 -0.0963, 3b peak +5.1518 at p=0.0625, taper +4.585 at
  p=0.03125 (results:1712,1780,1824,1835; verdict:386-392; report:87-92,94).

C11 MICRO-KERNEL (static)
- -std=c11 -pedantic-errors cleanliness: no enum, no // comments, no VLA, no
  goto; _POSIX_C_SOURCE set before includes (:8); clock_gettime checked and
  exits nonzero (:156-163).
- No signed overflow (all arithmetic unsigned or in-range int), no shift >= 32,
  bit-casts via memcpy (:90-95,:101-105) so no strict-aliasing violation.
  OOB: row_bits=1036 -> row_bytes=132 (:400-401); the highest read is
  byte_off=124 plus 8 bytes = 132 (g=0), and calloc sizes M*row_bytes+8
  (:405). All heap pointers are freed on every error path and the normal path
  (:416-430, :576-589, :606-623, :671-682).
- Algebraic/lane alignment: fma4_bf16_shifted maps byte0->xp0, byte2->xp1,
  byte1->xp2, byte3->xp3 (:145-153), which matches
  x_perm[store_permuted(j)]=x_in[j] exactly (store_permuted(1)=2,(2)=1), so
  the 2-cols/state LUT and 4-cols/pair Feistel paths describe the same
  quantizer; bytes 0,1 of state_pair_weights depend only on h0 and bytes 2,3
  only on h1, which is what makes the out_b-vs-out_lut check meaningful. The
  had163_transform_f32 / had163_transpose_unrot_f32 inverse self-test
  (:269-286) is exact in integer-scaled floats, and the -182 bias-correction
  algebra (128*x - 182*x = -54*x) is internally exact (:501-523). Trial
  [min,max,IQR] and R5 controls are present (:657-669, :334-371).

REPORT VERDICT PARITY (statically re-read)
- render_stage1_report is a pure function of results+verdict (:2006-2471) and
  --check enforces byte equality (:2670-2675).
- canonical_sha256 b90e4018...e770bd is identical in results:2, verdict:51 and
  report:15, and is recomputed and triple-bound (:2530-2547). All six
  artifact_sha256 strings in report:110-115 equal verdict:440-445.
- I re-read every numeric table against stage1_results.json: heavy-tail 2/3/4b
  (w and y and tail), EKA-1 2/3/4b, gaussian 2/3/4b, SOP-22b 6 p-levels x 2
  bitwidths, ablations, and the bpw table — all rounding/derived values agree
  (e.g. 19.5891->19.59, 9.0375->+9.04, 7.1508->+7.15, 25.1823->25.18,
  4.585->+4.58, 1.6451e-05->0.000016451, 1.000225->1.0002x, 8.6996/1.1593->7.5x).
- KG-1/KG-2/KG-3/KG-4 counts, the 8/7/32 axiom split, and the "0 Classical.choice
  / 0 sorryAx / 0 ofReduceBool / 0 trustCompiler / 0 custom" claims are
  consistent with the source scan and axioms.log.

STATIC vs RUNTIME BOUNDARY (explicit)
- Verified statically above: source/statement soundness, token isolation,
  coverage/order, axiom tallies, rate algebra, X_cal/X_test separation, report
  and JSON numeric parity, C11 UB/OOB/aliasing/cleanup reasoning.
- Requires runtime (cannot be asserted from the artifacts): lake build "0
  warnings", leanchecker --fresh RC=0, kernel acceptance of omega /
  Nat.testBit_two_pow_mul_add, the real SHA-256 of each on-disk file, the
  re-serialized canonical_sha256, C11 compilation under -Werror -pedantic-errors
  plus ASan/UBSan with stderr="" and RC=0, the measured timings
  (1.1593/1.1596/1.0002x/8.6996/0.6488), and VmHWM 37.x. These claims are
  internally consistent but rest on the (self-reported, and only re-bindable
  with --run-lean) gate — see P1-1.

Bottom line: the formal layer (Lean provenance + axioms + statements), the
exact-Q oracle, the X_cal/X_test separation and the report<->JSON numeric parity
are sound as read. The verdict is not overturned by anything I found, but the
three P1s (self-attested static Lean gate; metric-ambiguous KG-3; N_cal=K
headline operating point) should be closed before the study is treated as
independently reproducible, and the twelve P2s are worth folding into the next
render (notably the 37.0-vs-37.12 VmHWM drift and the byte-padded-vs-stream bpw
wording).

session_id: local-3e0ee266713251e700a6ecaf6d3a8f638e8fe4b2320ef65c1ced8283494e24ec
~~~~

---

## Panel B — `vibe` (`mistral-large-4-0`) Verbatim Critique

~~~~text
All 11 files read end-to-end with cross-artifact numeric checks. Final audit below.

```
VERDICT: PASS
COUNTS: P0=0 | P1=0 | P2=2
```

## 1. Files Read (100% coverage)

| File | Lines read |
|---|---|
| `lean-toolchain` | 1–1 |
| `lakefile.toml` | 1–9 |
| `lake-manifest.json` | 1–6 |
| `VerifyAxioms.lean` | 1–59 |
| `axioms.log` | 1–47 |
| `BF16BitPack.lean` | 1–450, 451–900, 901–1224 |
| `stage1_feistel_had163_verify.py` | 1–650, 651–1350, 1351–2100, 2101–2802 |
| `feistel_trellis_bench.c` | 1–380, 381–732 |
| `STAGE1_VERDICT.json` | 1–447 |
| `STAGE1_REPORT.md` | 1–116 |
| `stage1_results.json` | 1–620, 621–1240, 1241–1843 |

## 2. Findings

**P0 — none.** No axiom smuggling, no vacuous theorems, no UB/OOB, no data leakage, no verdict contradiction found.

**P1 — none.**

**P2 (2):**

1. **P2 — Peak-RSS value drift between artifacts.** `stage1_results.json:37` records `"peak_vmhwm_mib": 37.0` (runtime_noncanonical), while `STAGE1_VERDICT.json:12` and `STAGE1_REPORT.md:7` state `37.12 MiB`. Both are far below the 300 MiB budget and the report is deterministically rendered from the verdict field (so `--check` parity holds), but the two artifacts cite different measured peaks. *Fix:* record one canonical `peak_vmhwm_mib` in the verdict and reference it (or annotate 37.0 as the rerun value vs 37.12 as the registered value) to remove the apparent inconsistency.

2. **P2 — Private-helper count prose.** The checklist framing "30 private helpers" vs my static count of 29 `private theorem`s in `BF16BitPack.lean` (the 30th being the `private def` cluster `laneShift2Mask`/`laneNibbleSum`/`laneByteFieldSum`/`laneDither`). No gate depends on this count (`verify_lean_gate` reports `private_helper_theorems` programmatically), so this is hygiene only. *Fix:* none required; optionally state "29 private theorems + 4 private defs" in prose.

## 3. Verified Invariants & Parity Check

**Lean / axiom integrity (statically verified; live `lake build`/`leanchecker` runs are runtime-only and were not executed here):**
- `lake-manifest.json:3` `"packages": []`; `lakefile.toml` declares only the two local libs; `BF16BitPack.lean` has zero `import` lines (pure `Init`); only `VerifyAxioms.lean:13` imports `BF16BitPack`.
- Full-file scan of `BF16BitPack.lean` (1,224 lines): no `sorry`/`admit`/`axiom`/`unsafe`/`opaque`/`partial`/`native_decide`/`bv_decide`/`Classical.choice`/`ofReduceBool`/`trustCompiler`/`set_option`/`noncomputable`/`#eval`/`#reduce`; only kernel-checked `decide`.
- Exactly 47 public theorems in `BF16BitPack.lean` (14+10+8+15 across the four sections), matching the 47 ordered `#print axioms` lines in `VerifyAxioms.lean:13-59` and the 47 lines of `axioms.log` with breakdown 8 `[]` / 7 `[propext]` / 32 `[propext, Quot.sound]` / 0 disallowed — identical to `STAGE1_VERDICT.json` KG-1 counts.
- Theorem statements are non-vacuous (explicit inverses, iff characterizations `x ≤ 128` / `x ≤ 1023`, unreachability of 110/111, orthogonality `16·I`, R5 negative theorems with `decide` witnesses).
- Fail-closed gates in the Python (`strip_lean_comments_and_strings`, `extract_lean_theorems`, `check_verify_axioms_coverage`, `parse_and_check_axioms_output`, `verify_lean_gate`, `run_r5_gate_negative_controls` at `stage1_feistel_had163_verify.py:1740-2000, 2340-2400`): forbidden-token regex covers comment/string stripping, ordered 1-to-1 coverage, allowlist `{propext, Quot.sound}`, and `AX_LOG_DRIFT` ties `axioms.log` to live output; R5 negative controls (omitted lemma, forbidden axioms, tampered bpw) all raise.

**Oracle & rate accounting:** `compute_arm_effective_bpw`/`verify_effective_bpw_parity` (`...verify.py:1180-1400`) confirm D1_no_diag == Arm B == D0 at 2.6875/3.65625/4.625 bpw with `extra_diag_bpw = 0.0`, and D1_diag at 3.6875/4.6875, 4.65625/5.65625, 5.625/6.625 (M=16) with M=1024 asymptotics — all byte-identical across `stage1_results.json`, `STAGE1_VERDICT.json`, and `STAGE1_REPORT.md:59-63`. `deterministic_signs` (bent-4, seed-derived, zero stored bits) is applied identically to arms C/D0/D1. `X_cal`/`X_test` separation is strict: Cholesky `ActGram-EF` fit only on `X_cal` (`...verify.py:1490-1530`), evaluation only on `X_test`; Gaussian-null overfit `-2.61/-2.49 dB` disclosed identically in all three artifacts. SOP-22b sweep matches exactly: 2b p=1.0 `-0.1213`, 3b p=1.0 `-0.0963`, 3b peak `+5.1518` at p=0.0625 tapering to `+4.585` at p=0.03125. Zero bare `assert`s; all checks via `require()`; `read_vm_hwm_mib` is fail-closed.

**C11 kernel:** all shifts `< 32`, `memcpy`-based `load_u32_le`/`bf16_bits_to_f32` (strict-aliasing safe), `clock_gettime` error-checked, all `malloc`/`calloc` freed on every exit path, `load_u32_le(row + byte_off + 4)` stays in bounds (max offset 128+4 ≤ 132+8 padding, `feistel_trellis_bench.c:397, 465-467`), st0..st7 lane order identical across LUT/Arm B/Arm D/unrotation loops, transform/unrotate exact-inverse self-test present, Arm B vs LUT fail-closed check (`max_bench_diff > 1e-2` → exit 4), trial min/max/IQR reported.

**Cross-artifact parity:** every headline number in `STAGE1_REPORT.md` (19.59/25.18/28.88 dB, +9.04/+13.48/+18.77 vs B, EKA-1 25.34/30.15/33.06, C11 1.1593/1.1596 ns/w, ratio 1.0002x, sweep table) matches `stage1_results.json` to the rendered rounding and `STAGE1_VERDICT.json` exactly; `verify_study_parity` enforces byte-for-byte report equality, `canonical_sha256`, artifact SHA-256s, KG-1..KG-4, SOP-22b prose guards, and R5 tamper controls. Artifact hashes listed in `STAGE1_REPORT.md:108-115` are identical to `STAGE1_VERDICT.json` `artifact_sha256` (hash *values* not recomputed — that requires runtime; static comparison confirms consistency).
~~~~
