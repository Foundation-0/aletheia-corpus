# Blinded External Panel Verbatim Critiques — `EXP-UZU-FEISTEL-TRELLIS-HAD163-SILIKERNELS` (`uzu-feistel-braid`)

- **Audit Round:** `EXP-UZU-FEISTEL-TRELLIS-HAD163-SILIKERNELS` (`2026-12-06T02:47Z`, `$0.00` GPU/API spend, CPU-Only, `H4` Zero-Claude Enforced)
- **Blinded Prompt:** `$HOME/.gemini/antigravity-cli/brain/6df3b63e-d25d-4bf9-b3c8-76f246834111/scratch/PROMPT_BLIND_UZU_BRAID.md` (`60` lines, `7,774 B`, `sha256:8d14535237aed6c38e13b03520cd1d87dcebaef2673bf768473d49daf988abee`, zero model/vendor/tier/CLI/host-path tokens)
- **Target Snapshot:** `$HOME/.cache/aletheia-snaps/uzu_braid_audit/` (`10` read-only `0444` files / `0555` dir: `BF16BitPack.lean` `bd1bba87`, `VerifyAxioms.lean` `807d0692`, `stage1_feistel_had163_verify.py` `d4e872e7`, `feistel_trellis_bench.c` `9c5904a1`, `lakefile.toml` `29894525`, `lake-manifest.json` `dbaa04c1`, `lean-toolchain` `582a63f8`, `STAGE1_VERDICT.json` `245edab6`, `STAGE1_REPORT.md` `d00b8b5f`, `stage1_results.json` `f7b60e9d`; deleted post-verdict -> `SNAP_GONE=1`)
- **Panel Selection (`SOP-11` / `H4`):**
  1. **Panel A (`hermes`):** `deepseek/deepseek-v4.1-flash-1017` (`ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 540`, `rc=0`, `368.9s`, `25,766 B` / `428` lines log `sha256:d84a409073d4bedf13dd425a4c3b36d304ad6a60805f4823754b911865607ece`, `homing=ORBITING p_fail=0.17 score=+0.65` -> **`REVISE`** `P0: 1 | P1: 4 | P2: 13`; host-adjudicated to `P0: 0 | P1: 3 | P2: 16` after downgrading `P0-1` -> `P1-1` via live `D1(no_diag)` ablation + `Arm D0` rate survival, disproving `P1-1` via `diff=0.0` C<->Python parity, and downgrading `P1-3` -> `P2-14`)
  2. **Panel B (`vibe`):** `mistral-large-4-0` (`ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360`, `--enabled-tools read_file`, `--max-turns 48`, `rc=0`, `56.4s`, `4` assistant turns, `16` RO `file_system.read_file` tool calls / `0` bash/writes, `271,588 B` JSON log `sha256:c02b00db88172252825d30b9ee9e8bc84d30ac6cad180f3d5a3895ae472411eb`, extracted `6,174 B` / `59` lines critique `sha256:4671b2b869a68b4d7c321caebd2e7b5544a1ab9b1d3a539804ce2c07ca0ba37f`, `homing=ORBITING p_fail=0.22 score=+0.56` -> **`PASS`** `P0: 0 | P1: 0 | P2: 3`)

---

## Panel A — `hermes` (`deepseek/deepseek-v4.1-flash-1017`) Verbatim Critique

~~~~text
```
VERDICT: REVISE
COUNTS: P0=1 | P1=4 | P2=13
```

Audit mode: strictly read-only. No command was executed, nothing was built, nothing was written. Every statement below is either (a) a static property I read out of the sources, (b) arithmetic I re-derived by hand from the source, or (c) an explicitly labelled runtime claim belonging to the artifacts that I could not execute.

--------------------------------------------------------------------------------
1. FILES READ (100% coverage)
--------------------------------------------------------------------------------
lean-toolchain                        1-1     (1/1)
lakefile.toml                         1-9     (9/9)
lake-manifest.json                    1-6     (6/6)
VerifyAxioms.lean                     1-55    (55/55)
BF16BitPack.lean                      1-450, 451-900, 901-1224  (1224/1224)
stage1_feistel_had163_verify.py       1-500, 501-1000, 1001-1480 (1480/1480)
feistel_trellis_bench.c               1-350, 351-634 (634/634)
STAGE1_VERDICT.json                   1-157   (157/157)
STAGE1_REPORT.md                      1-106   (106/106)
stage1_results.json                   1-300, 301-600, 601-872 (872/872)

--------------------------------------------------------------------------------
2. FINDINGS
--------------------------------------------------------------------------------

P0-1  "Matched bpw" is false for Arm D1: its per-channel diagonal scale is
      side information that is charged to no arm, and rate-matching reverses
      the D1 result.

      Mechanism.  stage1_feistel_had163_verify.py:1251-1259 derives
      `act_rms` and `diag_d` (length K=64) from X_cal, and :1261-1272 makes
      those K floats part of the codec: w_pre = w*diag_d before quantisation
      and `q_unrot[j]*diag_inv[j]` after dequantisation.  The decode side
      therefore needs K additional per-column values that are *not*
      recomputable from the bitstream.  The published rate formula counts
      none of them:

        :1339-1341  amortized_bpw = ((16 + (K/2-1)*T) + 32)/K

      i.e. 16-bit initial state + transitions + one 32-bit per-row scale only.
      A K-vector stored as bf16 costs 16*K bits = 1.0 bit/weight at
      M=16 rows (32 bits each => 2.0 bit/weight for f32), because the matrix
      is only 16x64 = 1024 weights.  So Arm D1 at "2-bit" really costs

        payload 2.0 + trellis framing 0.6875 + bf16 diag 1.0 = 3.6875 bpw
        (4.6875 bpw if the ±1 sign vector is also transmitted literally)

      against Arm C at 2-bit = 2.0 + 0.5 (f32 row scale) + ~0.03 (32-bit
      sign seed) = 2.53 bpw, and Arm C at 3-bit = 3.6562 bpw
      (stage1_results.json:374).

      Rate-matched consequence (heavy_tail_outlier_moe, out-of-sample):
        Arm C @3-bit  = 20.4775 dB at 3.6562 bpw   (results:374,401)
        Arm D1 @2-bit = 18.4755 dB at 3.6875 bpw   (results:287,354)
      Arm D1 is *strictly dominated*: it spends more bits and returns 2.0 dB
      less than simply widening the RTN arm by one bit.  Same at 3-bit-D1
      (24.594 @ 4.66) versus 4-bit-C (27.1178 @ 4.625).  The gate text at
      STAGE1_VERDICT.json:58 and STAGE1_REPORT.md:15 ("beats both Arm B and
      Arm C ... at matched bpw") and the table header at REPORT:47
      ("2.0 / 2.69 bpw" for every arm in the row) are therefore false for
      D1; only the Arm D0 claims survive rate matching (D0 @3-bit = 21.4774
      at 2.6875+0.03 = 2.72 bpw versus C @3-bit 20.4775 at 3.6562 — a real
      win, but D0 is *cheaper*, not matched).

      Note this is not data leakage: diag_d and h_mat are built from X_cal
      only (:1251-1265) and evaluation uses X_test only (:1275-1279).
      It is pure rate-accounting asymmetry, amplified by the unrealistically
      small M=16 shape (:1302) where one per-column vector costs 2 bpw.

      Minimal fix.  Either (a) publish a per-arm `true_bpw` that adds
      `16*K/(M*K)` for diag_d and `K/(M*K)` (or 32/(M*K) if seeded) for the
      sign mask, and re-run KG-3 against the rate-matched Arm C/D0; or
      (b) set diag_d to all-ones and drop Arm D1; or (c) if D1 is kept,
      report it at M>=1024 where the per-channel term falls to 0.03 bpw and
      state that the M=16 numbers are not rate-comparable.

P1-1  The C GEMV assembles each 16-column block in reverse state order, and
      contradicts the dequant path in the same file; no test would catch it.

      Mechanism.  The uzu tape places state s_j at bit (N-1-j)*T
      (stage1_feistel_had163_verify.py:321-346), and state j owns columns
      2j,2j+1 (:374-380, `base = p*2`).  For group g the C code loads
      bits 992-32g.. and labels them st[7]..st[0]
      (feistel_trellis_bench.c:419-429), so st[i] = s_{8g+i} and st[0] is
      the state at the *highest* bit position (= s_{8g}, columns 16g,16g+1).
      The GEMV then pairs them backwards:

        c:467-470  fma4(state_pair_weights(s7,s6), xp+0)
                   fma4(state_pair_weights(s5,s4), xp+4)
                   fma4(state_pair_weights(s3,s2), xp+8)
                   fma4(state_pair_weights(s1,s0), xp+12)

      whereas the dequant path in the very same function does it correctly:
      c:555-563 `wb = state_pair_weights(st[2p], st[2p+1])` with p ascending
      into tmp_row[g*16+4p+...].  Two code paths in one file disagree, and
      the one used for the timed kernel is the wrong one.  The computed
      quantity is sum_k w_{pi(k)} x_k for a non-trivial permutation pi inside
      every 16-block, not the quantised matmul.  Timing is unaffected, but
      the file header claims "Clean-room C11 reference matching trymirai/uzu"
      (c:3-5) and the whole point of a reference is that it computes the same
      thing.  Nothing in `run_exact_self_tests` exercises the byte-offset /
      st[] extraction path (test 4 at :268-296 builds `w4` directly from
      states, bypassing the tape), which is why this survives.

      Minimal fix.  Invert the four calls to
      fma4(state_pair_weights(s1,s0), xp+0), (s3,s2)->xp+4, (s5,s4)->xp+8,
      (s7,s6)->xp+12, and add a self-test that dequantises the bench bytes
      via the c:555 path and compares against the GEMV result bit-for-bit.

P1-2  The SOP-22b conclusion "D0-B grows monotonically from +0.55 to +5.15 dB"
      is contradicted by the report's own table and by the JSON.

      Mechanism.  stage1_results.json:738-741 gives D0-B = -0.1213 dB at
      p_nnz=1.0 (2-bit) and :806-809 gives -0.0963 dB (3-bit); the 3-bit
      series ends 4.5183 (:842) -> 5.1518 (:853) -> 4.5850 (:864), i.e. it
      falls at the last point, and the 2-bit series tops out at 3.0237
      (:796).  STAGE1_REPORT.md:85 and STAGE1_VERDICT.json:146 assert
      monotonic growth over a range (+0.55..+5.15) that spans two different
      bit-widths and omits the negative start.  The genuinely supported
      statement is "D0-B is -0.12/-0.10 dB at p=1, rises to +3.02 dB (2-bit)
      and +5.15 dB (3-bit, non-monotone after p=0.0625)".

      Minimal fix.  Replace the sentence with the two per-bitwidth series and
      delete "monotonically" (or restrict it to p_nnz <= 0.10 at 2-bit).

P1-3  The Arm D1 headline range (+2.30..+8.85 dB) is stated unconditionally
      although it is produced by a construction that deliberately makes the
      calibration Hessian transferable, and the same code loses 2.4-2.5 dB
      on the isotropic null.

      Mechanism.  n_cal = 64 = k_cols = 64 (:1302-1304), so H is estimated at
      the Marchenko-Pastur edge (aspect ratio 1), and in both "winning"
      regimes X_cal and X_test are drawn from the *same* rank-8 basis
      (`basis` at :1076-1093, `v_f` at :1099-1123), so the sample-null
      directions of H_cal are (near)null for X_test as well.  That is exactly
      why the weight SQNR of D1 collapses to 3.14 dB while the output SQNR
      rises (results:354-357): the error is parked in directions the
      generator makes cheap.  The report discloses the isotropic failure
      (REPORT:89, -2.49 dB) but STAGE1_VERDICT.json:15 still quotes
      "+2.30..+8.85 dB across 2-4 bit" without the condition.  The
      mechanism itself is mathematically sound — I verified that the
      preconditioning is a similarity transform that preserves <w,x>
      (:1261-1272) and that minimising e_pre^T H_pre e_pre equals minimising
      the true output error — so this is a scope/overstatement issue, not a
      fake result.

      Minimal fix.  Qualify the range as "on low-rank/heavy-tailed slabs with
      N_cal=K and a shared activation subspace"; do not present it as a
      general property.

P1-4  The "automated axiom audit" is not automated and not fail-closed, and
      no build or `#print axioms` log is present in the artifact set.

      Mechanism.  VerifyAxioms.lean:3-5 claims every public theorem "must
      depend on at most [propext, Quot.sound]", but :9-55 are 47 bare
      `#print axioms` commands.  `#print axioms` only prints; nothing in the
      file fails the build if a theorem acquires `sorryAx` or
      `Classical.choice`, and nothing detects a *new* theorem added to
      BF16BitPack.lean that is never listed.  KG-1's PASS
      (STAGE1_VERDICT.json:22-38: "lake_build_errors 0", "warnings 0",
      "leanchecker rc 0", "aletheia findings 0") is therefore a transcription
      of output that this artifact set does not contain and that I cannot
      reproduce read-only.  I did verify by hand that the current list is
      exactly 1:1 with the 47 public theorems (Section 2 below), so the
      snapshot is consistent; the mechanism is what is weak.

      Minimal fix.  Add a `run_cmd`/`#guard_msgs` block (or a small
      `Lean.collectAxioms` driver) that asserts
      `axioms t ⊆ {propext, Quot.sound}` for an explicitly enumerated list,
      and assert the enumeration equals the set of exported theorems
      (e.g. by walking `Environment.constants`); attach the raw
      `lake build` + `#print axioms` log to the artifact set.

P2-1  feistel_trellis_bench.c:142-146 - `clock_gettime` return value is
      discarded; on failure `ts` is indeterminate and the timing is UB.
      Fix: `if (clock_gettime(...) != 0) { perror(...); exit(3); }`.

P2-2  feistel_trellis_bench.c:20-28 - `UZU_HASH_MUL` (0xCFCCB83F),
      `UZU_HASH_AVALANCHE` (0x85EBCA6B) and `UZU_HASH_AVALANCHE_INV`
      (0xA5CB9243 = 2,781,585,987) are enumerators whose values are not
      representable as `int`; C11 6.7.2.2p2 makes that a constraint
      violation.  GCC accepts it as an extension under `-std=c11
      -Wall -Wextra` (hence a clean RC=0 is plausible) but `-pedantic-errors`
      would reject the TU.  Fix: `static const uint32_t`.

P2-3  feistel_trellis_bench.c:565 calls `had163_transform_f32(tmp_row, ...)`
      to "unrotate", but that function (:110-126) applies
      (1/4)*H*diag(s); the inverse of y = (1/4)*H*diag(s)*x is
      (1/4)*diag(s)*H^T*y, and H is provably not symmetric
      (BF16BitPack.lean:1053).  The Python does it correctly
      (stage1_...py:262-273: H^T then signs).  Only the timing (11.17 ns/w)
      is used, so the number stands, but the code is not the transform it
      claims.  Fix: apply signs after the transform, using HAD163_T_NORM.

P2-4  feistel_trellis_bench.c:379-383 fills the 132-byte rows with raw LCG
      bytes, so the "trellis" states are not transition-valid; combined with
      P1-1 there is no point at which the benchmark's arithmetic output is
      compared to a reference.  Fix: generate real states
      (s_{j+1} = (s_j<<4 | u) & 0xFFFF) and check the first row's output
      against a scalar dequant.

P2-5  feistel_trellis_bench.c:517-529 sorts 5 trials and :571-575 prints only
      the median; the spread is discarded, yet the verdict quotes the ratio
      to six digits (`0.994346`, STAGE1_VERDICT.json:125).  Arm D performs
      strictly more work than Arm B (rotation + permute + col_sums, :481-487)
      so a measured 0.6% *speed-up* is noise, not a result.  Fix: print
      min/max or IQR of the 5 trials alongside the median.

P2-6  STAGE1_REPORT.md:93 asserts the 65536x2 FP32 LUT (512 KiB, allocated at
      c:371) is "L2 resident" and runs at 0.5360 ns/w, but no CPU model or
      cache size is disclosed anywhere, and the 132 KiB code array (c:362)
      plus the LUT do not co-reside in a 512 KiB L2.  Fix: state the host
      CPU and L2/L3 sizes, or report the LUT arm across two table sizes.

P2-7  stage1_feistel_had163_verify.py:11 says "FP16 | 0x6400 boundary
      (x <= 1024)" while the theorem, the oracle and the JSON all say
      x <= 1023 (BF16BitPack.lean:778-779, py:486, results:29).  Docstring
      drift.  Fix: 1023.

P2-8  stage1_feistel_had163_verify.py:835 claims the U^T U residual is
      "verified fail-closed to <1e-7" but the check at :884 uses 1e-6
      (which is what REPORT:43 quotes).  Fix the docstring.

P2-9  stage1_feistel_had163_verify.py:128-129 masks `s0`/`s1` with MASK16
      before hashing, so the Python `state_pair_weights` is a different
      function from the Lean theorem (BF16BitPack.lean:130, for all
      BitVec 32) and from C (feistel_trellis_bench.c:84-90).  No test in the
      file exercises an input >= 2^16.  Not a bug for the trellis (states are
      16-bit) but the oracle does not verify the stated theorem's domain.
      Fix: drop the mask, or state the 16-bit restriction in the Lean-facing
      claim.

P2-10 BF16BitPack.lean:1050 `Had163_ne_H16` witnesses one differing entry
      (9,1); REPORT:35 calls this "separation from Sylvester H_16", which a
      single entry does not establish (row/column permutation or sign
      equivalence is not excluded).  Fix: either weaken the prose to "not
      entrywise equal to H_16", or prove non-equivalence under the monomial
      group.

P2-11 REPORT:47 shows one amortized rate per row (2.69 bpw) although Arm A is
      2.0 + 32/64 = 2.5 bpw and Arm B/D0 are 2.6875+ (see P0-1).  The table
      therefore hides a small rate advantage of Arm A.  Fix: per-arm rate
      column.

P2-12 stage1_feistel_had163_verify.py:72-82 - `read_vm_hwm_mib` returns 0.0
      on OSError, so the 300 MiB gate at :1438 passes silently if /proc is
      unavailable.  Fix: raise instead of returning 0.0.

P2-13 stage1_feistel_had163_verify.py:1362-1370 re-draws W independently for
      every p_nnz (the `rng.random() < p_nnz` test consumes the stream), so
      the six sweep points are six independent matrices rather than a nested
      masking of one matrix.  This weakens the "crossover" reading
      (3 seeds per point).  Fix: draw a dense W once and apply a fixed
      random mask of the requested density.

--------------------------------------------------------------------------------
3. VERIFIED INVARIANTS & PARITY CHECK
--------------------------------------------------------------------------------

Lean / axiom integrity (static)
  - Pure Init confirmed: lake-manifest.json:2-5 has `"packages": []`;
    lakefile.toml:1-9 has no `require`; BF16BitPack.lean has no `import`
    line at all (only the header comment at :4-5 mentions the forbidden
    names) and VerifyAxioms.lean imports only BF16BitPack (:7).
  - Forbidden-token sweep over BF16BitPack.lean returned exactly 2 hits, both
    in the licence header (:4, :5).  Zero `sorry`, `admit`, `axiom`,
    `constant`, `unsafe`, `opaque`, `partial`, `native_decide`,
    `Classical.choice`, `Lean.ofReduceBool`, `Lean.trustCompiler`,
    `set_option`, `elab`, `syntax`, `macro`, `run_cmd`, `noncomputable`,
    `#eval`, `#reduce`.
  - Theorem census: 47 public + 30 private = 77 `theorem` declarations, zero
    `lemma`, zero `example`, zero `def ... : Prop`.  Section split is
    14 / 10 / 8 / 15, matching REPORT:24,27,30,34 and summing to 47.
  - VerifyAxioms.lean:9-55 has exactly 47 `#print axioms` lines, one per
    public theorem, same names, no duplicates, no omissions (checked name by
    name).  Private lemmas are not exported, and any axiom they carried would
    propagate into the printed public theorems, so they cannot be used as an
    escape hatch.
  - The 8/7/32 breakdown sums to 47 and is consistent with the tactic mix
    (bare `decide` on closed BitVec/Nat goals vs `getLsbD`/`omega` proofs),
    but it is a runtime property of `#print axioms`.  I could not verify it,
    and no captured log exists in the artifact set (see P1-4).

Theorem statements (mathematical review, all non-vacuous)
  - statePairFolded_lo / _hi: verified by hand.  With h0,h1 the unfolded
    hashes, lowHalves ^ highHalves has low16 = h0.lo^h0.hi and high16 =
    h1.lo^h1.hi, which is exactly the low half of feistelFold h0 and h1
    respectively (BF16BitPack.lean:112-117 vs :130-145).  No vacuity: both
    are universally quantified over BitVec 32.
  - evenMultiplier_collision (:174-176) is a genuine non-injectivity witness
    and, because the statement includes 0#32 != 0x80000000#32, it cannot be
    satisfied trivially.
  - biasedWeightNat moments: I re-derived them independently.  With
    b = 16*hi+lo and f(x) = (x&3)+(x>>2), value = g(lo) + 8*f(hi),
    g(lo) = 8*f(lo) + (3*lo mod 16).  E = 8*(3+3)+7.5 = 55.5 = 111/2 and
    Var = Var(g) + 64*Var(f) = (64*2.5 + 21.25 + 2*8*1.75) + 160 = 369.25
    = 1477/4, matching :241-249 and results:14,18.  64*256*369.25 = 378112 =
    4*256*369.25, so the "centred doubled" sum at :245-249 is consistent.
    Level count: the set {g+8j : j=0..6} over the 16 values of g partitions
    by residue mod 8 into 10+8+10+10+8+10+10+8 = 74 distinct levels with
    minimum 0 and maximum 61+48 = 109 — this confirms the "74 unique levels"
    and "[0,109]" claims (results:13,16) and the unreachability of 110/111
    independently of `decide`.
  - BF16 | 0x4300: verified by hand.  bits 0x4300+x give exp 134 for x<=127,
    exp 135/mant 0 at x=128 (value 256 = 128+128), and exp 135 for x>=129
    (value 2x, so value-128 = 2x-128 and the first break is 129 -> 130).
    Non-vacuous; `bf16_or_4300_exact_piecewise` also proves the full dyadic
    decode agrees with bf16ExactNat, not just the boundary.
  - FP16 | 0x6400: verified by hand.  Bit 10 is already set in the mask, so
    `|` absorbs the 11th bit: mant = x mod 1024, exp stays 25, value =
    1024 + (x mod 1024), hence value-1024 = x iff x <= 1023 and the first
    break is 1024 -> 0.  Matches :778-820, py:480-492 and results:27-31.
  - storePermuted_*: definition swaps bits 0 and 1 only (:823-824);
    involution and the ∀i>=2 preservation (:851-874) are exactly right, as is
    the "1<->2 mod 4" residue statement.
  - Had.16.3 block: H H^T = 16I and H^T H = 16I are both proved
    (:1035-1041) by kernel `decide` over Fin16 x Fin16 x Fin16, so H/4 is
    orthogonal (needed at py:229-230).  I spot-checked rows 0-3 and row 9
    against row 8 by hand; consistent.  Had163_trellis_distortion_isometry is
    genuinely true: ||H^T q - 16w||^2 = ||H^T(q - Hw)||^2 = 16||q-Hw||^2 by
    H^T H = 16I, which is exactly how :1098-1115 proves it.
  - trellis_bf16_bias_correction_exact: the algebraic core
    (sc*(bi-54)+ci)*xi = sc*(bi+128)*xi + (ci - 182*sc)*xi with
    182 = 54+128 and bf16(x|0x4300) = x+128 for x <= 109 is correct
    (:1139-1150), and the 4-phase phaseColSum decomposition (:1151-1186) is
    correct.  Had163_trellis_bf16_end_to_end_dot then follows by adjointness
    (:1207-1210).  No index/transpose/domain misalignment found.
  - r5_perturbed_Had163_not_orthog (:1216-1222) is a real negative control.

Python oracle
  - Genuinely exact-rational: bf16/fp16 decode use `Fraction`
    (py:139-170); the mean/variance/moments are Fraction (:448-453); the
    Parseval check (:517-523) and the BF16 4-phase dot identity (:527-532)
    are computed in Fractions against integer vectors, with no float
    coercion of the quantities being compared.  The only float comparisons
    are `Fraction(f_val) == q_val` (:467), which converts an IEEE double
    exactly, and the decode roundtrip (:545-550), where every intermediate
    is an exact dyadic of magnitude < 2^24, so exact `==` is legitimate.
  - Bit-packing: `pack_uzu_trellis_row` / `unpack_uzu_trellis_row_states`
    are mutual inverses by construction (:321-359), the transition
    constraint is enforced fail-closed (:337-341), and the T=4/6/8 roundtrip
    including `decode_uzu_trellis_row_bf16` is checked (:534-550).
  - R5 controls are 4 and non-trivial: sign flip -> Gram -2 (:554-557),
    misaligned shift -> 253/256 mismatches (:559-568), even multiplier ->
    collision (:570-574), BF16 129 -> 130 (:576-578).  None is a tautology.
  - No leakage: diag_d, x_cal_rot, h_mat, u_inv and block_gains are all
    built from X_cal (:1251-1265); w_d1 is evaluated only on X_test
    (:1279).  generate_regime draws W, then X_cal, then X_test from one
    stream with no reuse of W in X (:1054-1140).  The shared rank-8 basis is
    a modelling choice, disclosed, not leakage of test data.
  - Cholesky/OBQ algebra verified symbolically: H = L L^T, H^{-1} =
    L^{-T}L^{-1} (:855-865), U = L_g^T so U^T U = H^{-1} (:867-884, check at
    :876-884 is correct given U upper triangular), G = U11^{-1}U12 with
    correct back-substitution (:897-903).  With H^{-1} = U^T U one gets
    H22^{-1}H21 = -U12^T U11^{-T}, and the code applies
    w_rem -= (G^T e) = -(U12^T U11^{-T}) e = +H22^{-1}H21 e — i.e. the sign
    and transpose are correct for the true OBQ update.  Also verified that
    the diagonal preconditioning is a similarity transform that preserves
    <w,x> and that minimising e_pre^T H_pre e_pre is exactly minimising the
    output error, so the "low weight SQNR / high output SQNR" split is real
    Hessian weighting, not a coding artifact.
  - Determinism: all RNG seeded (py:419, :1051, :1301, :1369); no dependence
    on set/hash iteration order (only `sorted(set(...))` at :444); zero bare
    `assert` (grep confirms), all checks go through `require` (:66-69),
    which is not stripped by `-O`.

C11
  - No OOB: with K=512, states=256, T=4, row_bits = 1036 and
    row_bytes = 132 (c:357-358); byte_off = (248-8g)*4/8 = 124-4g, so the
    maximum access is row+124..row+131 for g=0 — inside 132, and the +8 slack
    in the calloc (:362) is never needed.  No size_t underflow for g<=15
    (128 >= 0).  The st[] shifts (28,24,20,16,12,8,4,0) are all < 32 and the
    padding bits above 1035 are masked off, so the LCG garbage beyond the row
    is never read into a state.
  - No strict-aliasing violation (`memcpy` in `load_u32_le` and
    `bf16_bits_to_f32`, c:92-107); all arithmetic is unsigned or double, so
    no signed overflow; no uninitialised reads (`tmp[16]`, `st[8]` fully
    written); all allocations freed on the normal path (:578-589); the
    `exit(2)` error path leaks nothing that matters (process exit).
  - Anti-DCE: `volatile double sink` (:406) accumulates values read from the
    heap outputs through a dynamic index (:438,474,511,566), so the stores
    cannot be eliminated.
  - Algebraic fidelity of `state_pair_weights`, `biased_weights_swar`,
    `fma4_bf16_shifted` (including the 0,2,1,3 lane order vs the permuted
    x), `trellis_store_permuted`, the `182 = 54+128` column-sum correction
    (:282-291) and the Hadamard Gram check (:235-250) is correct.  The exact
    self-test 4 will compare bit-for-bit (all quantities are dyadic
    multiples of 1/8 below 2^24).  Defects are confined to P1-1 (state
    pairing), P2-3 (unrotation) and P2-4 (input data).

Cross-artifact parity
  - Checked ~45 numbers across VERDICT / REPORT / results / source.  All
    match, including: 8.342, 7.5777, 8.8251, 10.5766, 2.9989, 1.7515,
    10.5516, 12.4383, 16.1727, 18.4755, 7.9239, 6.0372 (VERDICT:59-76 vs
    results:309-368); the 3/4-bit heavy-tail cells (REPORT:52-55 vs
    results:373-506); the EKA-1 and Gaussian tables (REPORT:61-68 vs
    results:508-730); all 48 SOP-22b cells (REPORT:76-83 vs
    results:733-868); the ablation numbers (7.036/11.3719, 11.534/15.9803);
    the 74-level / 111-2 / 1477-4 / 2.881667 / 5.984462 / 11.905743 block
    (REPORT:26-29 vs results:12-25); and 41345/65536 = 0.630875.
  - Derived arithmetic checks: 172/64 = 2.6875, 234/64 = 3.65625,
    296/64 = 4.625 (py:1339-1341 vs results:64,151,218);
    (55.5-0)/19.216 = 2.888 sigma and (109-55.5)/19.216 = 2.784 sigma
    (VERDICT:145); 128-109 = 19 levels of BF16 headroom (REPORT:31);
    3.7568/1.6422 = 2.29x tail cut (REPORT:51).
  - Line counts all correct (1224 / 55 / 1480 / 634 / 872 / 106 / 157), and
    results.json carries exactly the two top-level keys the script emits
    (`canonical_sha256`, `exact_algebra_oracle`, `stage1_benchmark`,
    `runtime_noncanonical`, `study_id`), with canonical_sha256 identical to
    VERDICT:47.
  - Not verifiable statically, by construction: the five SHA-256 digests
    (VERDICT:150-156, REPORT:101-105), `lake build` error/warning counts,
    `leanchecker --fresh` RCs, the three `python3 -I` byte-identity of the
    canonical hash, the ASan/UBSan RC and stderr size, and every
    ns/weight figure.  These are runtime attestations; nothing in the
    artifact set is a captured log of them.

Bottom line: the formal core is sound as far as static inspection can
establish — no axiom smuggling, no vacuity, 47/47 coverage, and the
hard mathematics (base-256 SWAR algebra, IEEE-754 boundaries, Hadamard
orthogonality, OBQ sign/transpose) all check out by hand.  The empirical
headline does not: Arm D1's per-channel diagonal is unaccounted side
information that costs 1-2 bpw at the benchmark's M=16 shape, and at that
true rate D1 is strictly dominated by one extra bit of plain INT RTN.  The
Arm D0 result (2-bit and 3-bit) survives rate matching and is the claim
worth keeping.

session_id: local-8d98fd4a560f101d09924ebb632146e205114047770e5c880e99baadb6b65690
~~~~

---

## Panel B — `vibe` (`mistral-large-4-0`) Verbatim Critique

~~~~text
I'll perform this read-only audit systematically, starting with the small files and then chunking the large ones.

Small files read. Now the large source files in chunks.

Now the C benchmark and the results JSON.

All ten files read end-to-end. Here is the audit.

```
VERDICT: PASS
COUNTS: P0=0 | P1=0 | P2=3
```

## 1. Files Read (100% coverage)

| File | Ranges read |
|---|---|
| `lean-toolchain` | 1–1 |
| `lakefile.toml` | 1–9 |
| `lake-manifest.json` | 1–6 |
| `VerifyAxioms.lean` | 1–55 |
| `BF16BitPack.lean` | 1–450, 451–900, 901–1224 |
| `stage1_feistel_had163_verify.py` | 1–500, 501–1000, 1001–1480 |
| `feistel_trellis_bench.c` | 1–350, 351–634 |
| `STAGE1_VERDICT.json` | 1–157 |
| `STAGE1_REPORT.md` | 1–106 |
| `stage1_results.json` | 1–440, 441–872 |

## 2. Findings by Severity

**P0 — none.** No axiom smuggling, vacuous proofs, C11 UB/OOB, benchmark leakage, or headline contradiction found.

**P1 — none.** Calibration/test separation is strict (see §3 below); all cross-artifact metrics reconcile.

**P2 — non-blocking hygiene:**

- **P2-1** `feistel_trellis_bench.c:148-151` — `clock_gettime(CLOCK_MONOTONIC, &ts)` return value unchecked in `now_ns()`. If it ever failed, `ts` would be uninitialized (UB-adjacent). Fix: `if (clock_gettime(...) != 0) { perror(...); exit(2); }`.
- **P2-2** `feistel_trellis_bench.c:375-379` and `:527-530` — `exit(2)` on allocation failure leaks all prior `malloc`/`calloc` blocks. Cosmetic on an error-exit path. Fix: `free` before `exit`, or use a cleanup label.
- **P2-3** `stage1_feistel_had163_verify.py:10` — module docstring says "FP16 | 0x6400 boundary (x <= 1024)"; the exact domain is `x <= 1023` with first break at 1024 (correctly stated at lines 480-482 and in the Lean theorem `fp16_or_6400_exact_iff`). Prose drift only. Fix: change docstring to "exact iff x <= 1023".

**Not statically verifiable (stated, not findings):** the SHA-256 digests in `STAGE1_VERDICT.json:147-153` / `STAGE1_REPORT.md:100-106`, the `47/47` axiom distribution (`8 []`, `7 [propext]`, `32 [propext, Quot.sound]`), `lake build` RC=0, the `canonical_sha256`, and the C11 throughput numbers all require execution; the source supports them structurally but I did not run anything per the read-only constraint.

## 3. Verified Invariants & Parity Check

**Lean (static):**
- Pure-`Init` isolation: `lake-manifest.json:3` `"packages": []`; `lakefile.toml` declares no dependencies; `BF16BitPack.lean` has zero `import` lines. Confirmed.
- Escape-hatch scan of all 1,224 lines: no `sorry`, `admit`, `axiom`, `constant`, `unsafe`, `opaque`, `partial`, `native_decide`, `Classical.choice`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `set_option`, `elab`, `syntax`, `run_cmd`, `macro`, `noncomputable`, `#eval`, `#reduce`. Only kernel-checked `decide` and ordinary tactics. `private theorem`/`private def` helpers (e.g. `BF16BitPack.lean:128-131`) are not public and are legitimately outside `#print axioms` scope.
- Theorem count: 14 (Sec. 1) + 10 (Sec. 2) + 8 (Sec. 3) + 15 (Sec. 4) = **47 public theorems**, exactly matching the 47 `#print axioms` lines in `VerifyAxioms.lean:10-55` — 1:1, no omissions/duplicates, matching the `47/47` claim. Statements are non-vacuous (e.g. `evenMultiplier_collision` at `BF16BitPack.lean:186-189` carries a genuine `0 ≠ 0x80000000` conjunct; `r5_perturbed_Had163_not_orthog` at `:1218-1224` is a real negation proved by `decide`).
- `182 = 54 + 128` bias alignment is explicit in `trellis_bf16_bias_correction_exact` (`BF16BitPack.lean:1136`).

**Python (static):**
- `verify_exact_algebra` (`stage1_feistel_had163_verify.py:446-600`) uses `Fraction` throughout the exact checks; the only float use is guarded by `require(Fraction(f_val) == q_val, "BF16_F32_PARITY", ...)` at line 489. No bare `assert` anywhere; all checks go through fail-closed `require()` (`:72-75`). R5-1..R5-4 controls present (`:561-583`).
- No leakage: `eval_all_arms_one_seed` (`:1160-1217`) computes `diag_d`, `h_mat`, `u_inv`, `block_gains` strictly from `x_cal` (`:1186-1193`); evaluation is exclusively on `x_test` via `evaluate_matrix_metrics`. `generate_regime` (`:1027-1118`) draws `W`, `X_cal`, `X_test` as sequential independent samples from one seeded `random.Random` — no coupling.
- Arm D1's low weight SQNR / high output SQNR is mechanistically real, not an artifact: H-weighted optimal scale `alpha_opt` and block error feedback minimize `err^T H err` (`:1007-1016`), which deliberately trades weight-domain error for output-domain error; the `N_cal = K = 64` overfit on the isotropic null is honestly disclosed (`STAGE1_VERDICT.json:113-114`, results `-2.4867` at `stage1_results.json` gaussian `2bit_T4`).
- Bit-width accounting: payload `T/2` bpw; amortized `(16 + 31*T + 32)/64` = 2.6875 / 3.6562 / 4.625 — matches `stage1_results.json` exactly.

**C11 (static):** all shifts `< 32`; unsigned arithmetic only in hot paths (no signed overflow); `byte_off = ((256 - g*8 - 8)*4)>>3` ranges 0–124, and `byte_off + 4 ≤ 128 < row_bytes = 132`, with `codes` allocated `M*row_bytes + 8` (`feistel_trellis_bench.c:356-380`) — no OOB. `trellis_store_permuted` is a bit-0/1 swap, hence a bijection, so the `x_perm` scatter (`:281-283`) fully initializes the array. `volatile double sink` (`:409`) defeats DCE; Arm D timing genuinely includes `had163_transform_f32` + `x_perm` + `col_sums` + GEMV (`:478-507`). Algebraic fidelity to Lean/Python confirmed line-by-line (`state_pair_weights` `:85-91` vs `BF16BitPack.lean:110-116`; `biased_weights_swar` `:60-67` vs `:178-183`).

**Cross-artifact parity:** every spot-checked number reconciles across `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, and `stage1_results.json` — e.g. heavy-tail 2-bit `d0_minus_b_w = 2.9989`, `d1_minus_b_y = 7.9239`, 4-bit `d0_minus_c_w = -2.242`; Gaussian `d1_minus_b_y = -2.4867`; entropies 11.905743/5.984462 bits; 41,345/65,536 = 63.0875%; sparsity crossovers `p* ∈ (0.0625, 0.10)` at 2-bit and `(0.20, 0.50)` at 3-bit all consistent with the sweep rows; throughput 0.9788/0.9733/0.994346/11.1695/0.536 match; file line counts (1224/55/1480/634/872) match the actual files.
~~~~
