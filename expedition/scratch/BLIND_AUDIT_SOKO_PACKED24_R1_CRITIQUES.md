# Blinded External Panel Verbatim Critiques — `ahrazzle/soko` `Packed24` + Flow-Cut Transfer (`R1`)

- **Audit Round:** `soko` `Packed24` + Flow-Cut Transfer R1 (`2026-12-05T17:45Z`, `$0.00`, CPU-Only, `H4` Zero-Claude Enforced)
- **Blinded Prompt:** `$HOME/.gemini/antigravity-cli/brain/bc619072-da42-4b3e-883a-2b33943ab142/scratch/PROMPT_BLIND_SOKO_PACK_R1.md` (`50` lines, `4,823 B`, `sha256:2ad92da71d7fc24ebe62ed26ccb2efa5f41926ddc108c300e09c058c8797e4d5`, zero model/vendor/CLI/tier/host-path tokens)
- **Target Snapshot:** `$HOME/.cache/aletheia-snaps/soko_pack_r1_audit/` (`9` read-only `0444`/`0555` files: `lean4/lean-toolchain` `582a63f8`, `lean4/lakefile.toml` `f0169431`, `lean4/lake-manifest.json` `99cea347`, `lean4/Packed24Ternary.lean` `8c3232fa`, `lean4/FlowCutConservation.lean` `4aa0c097`, `lean4/VerifyAxioms.lean` `b70aea59`, `verify_packed24_ternary.py` `fffe6f93`, `packed24_lut.c` `268cedb6`, and blinded `CLAIMS_SUMMARY.md` `20169637`, deleted + `rmdir`'d post-verdict -> `SNAP_GONE=1`)
- **Panel Selection (`SOP-11` / `H4`):**
  1. **Panel A (`hermes`):** `deepseek/deepseek-v4.1-flash-1017` (`ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 540`, `rc=0`, `216.8s`, `21,080 B` / `183L` log `sha256:d5929ceaa5737b357feab339973f2f5e00776e7c57b35fcda81adf238010687a`, `homing=UNCERTAIN p_fail=0.31 score=+0.38` -> **`REVISE_STAGE1`** `P0: 2 | P1: 9 | P2: 12`)
  2. **Panel B (`vibe`):** `mistral-large-4-0` (`ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360`, `rc=0`, `172.1s`, `3` assistant turns, `10` RO `file_system.read_file` tool calls / `0` shell/writes, `256,885 B` JSON log `sha256:a608019312b4186c90e37b3d3e8a541daef9d7df7f15fd7405ad76891704e9eb`, extracted `5,401 B` / `43L` critique `sha256:1dff8741449ab822dd1a155db6613b42bb4b04fb1e77b094515ca4350518500b`, `homing=CONVERGING p_fail=0.12 score=+0.77` -> **`REVISE_STAGE1`** `P0: 0 | P1: 1 | P2: 4`)

---

## Panel A — `hermes` (`deepseek/deepseek-v4.1-flash-1017`) Verbatim Critique

~~~~text
VERDICT: REVISE_STAGE1
COUNTS: P0=2 | P1=9 | P2=12

---

## 1. Files Read (100% coverage, 4,591 lines total)

    lean4/lean-toolchain                1-1      (1 line)
    lean4/lakefile.toml                 1-12     (12 lines)
    lean4/lake-manifest.json            1-6      (6 lines)
    lean4/VerifyAxioms.lean             1-159    (159 lines)
    lean4/Packed24Ternary.lean          1-836    (836 lines)
    lean4/FlowCutConservation.lean      1-1574   (1574 lines)
    verify_packed24_ternary.py          1-904    (904 lines)
    packed24_lut.c                      1-1075   (1075 lines)
    CLAIMS_SUMMARY.md                   1-24     (24 lines)

All 9 files read end-to-end in 3 parallel batches; `search_files` used (read-only) to confirm token presence/absence and exact theorem counts. Nothing was executed, compiled, or written.

---

## 2. Findings by Severity

### P0 — Blocking

**P0-1 — `T_A11` is a definitional tautology, not a LUT-equivalence proof**
`lean4/Packed24Ternary.lean:785-787` defines the "LUT" *in terms of the reference*:

    def lutDot5 (x0..x4 : Int) (code : Fin 243) : Int :=
      match unpack5 code with | (t0,..,t4) => naiveDot5 t0 t1 t2 t3 t4 x0..x4

`lean4/Packed24Ternary.lean:816-827` then proves `lutDot5 x (pack5 t) = naiveDot5 t x` by `unfold lutDot5; rw [T_A1_unpack5_pack5]`.

Failure mechanism: the theorem reduces to `naiveDot5 (unpack5 (pack5 t)) x = naiveDot5 t x`, i.e. it is exactly `T_A1` restated. There is **no 243-entry table anywhere in the Lean** (no `Array`, no `List` of precomputed sums, no connection to `g_dec5_trits` or Python `DEC5_LUT`). The "243-entry LUT equivalence" is vacuous: any implementation, including a deliberately wrong table, would satisfy it if it were stated this way.

Impact: the headline Family-A claim ("exact 243-entry LUT equivalence", `CLAIMS_SUMMARY.md:12`) is unproven. The C `tile_lut` (int16) and Python `ACT_LUT` (Fraction) are never modelled.

Minimal fix: define the table extensionally — `def decTable : Array (Trit×Trit×Trit×Trit×Trit) := (List.range 243).map ...` — define `lutDot5` as `table[code].1 * x0 + ...`, and prove `table = (List.range 243).map (fun c => unpack5 ⟨c, _⟩)` plus `∀ code, lutDot5 x code = naiveDot5 (unpack5 code) x`. Alternatively delete/re-scope the claim to "codec-equivalence" and stop calling it a LUT theorem.

**P0-2 — The Python "conservation invariant" test is a tautology that cannot fail**
`verify_packed24_ternary.py:733-748`. The "2-sided collar state" reachability check is:

    init_phi = 9
    for delta in (0, -1, -2): nxt_p = cur_p + delta ...
    require_ok(visited_max_phi <= init_phi and 10 not in seen_phi, ...)

Mechanism: the frontier starts at 9 and only ever moves by `≤ 0`; hence `max ≤ 9` and `10 ∉ seen` hold by construction for *any* implementation of anything. No state, no `Step`, no `Phi`, no graph — it is a loop over integers descending from 9. It backs the T_B3/T_B4 claims and models nothing.

Impact: the suite can report PASS with a completely broken `Reachable`/potential implementation; this is a fabricated cross-check for the conservation family.

Minimal fix: implement an actual `Step` relation over a real soko-like state (or a small explicit graph), compute reachability with `Reachable` semantics, and assert both a positive (reachable) and negative (provably unreachable `Phi(t) > Phi(s0)`) instance, including a case where a buggy `Phi` update *would* be caught.

---

### P1 — Material gaps / overstatements

**P1-1 — `BedrockConserved` is asserted but never defined; `T_B4` is a generic potential lemma**
`lean4/FlowCutConservation.lean:14, 1139, 1192-1193` and `CLAIMS_SUMMARY.md:15` describe `T_B4` as a specialization to `BedrockConserved` / `BedrockConservedSwitch3x3_15PDB`. A token search finds `BedrockConserved` **only in comments** — there is no `def`/`structure` of that name in either `.lean` file.
Mechanism: `T_B4` (lines 1203-1223) quantifies over arbitrary `Step`, `Phi`, `kIn`, `inc0/.blk0/.inc1/.blk1/.inc2/.blk2` with hypothesis `kIn s + collar s ≤ Phi s`, which is *exactly* the premise needed for the conclusion. Nothing about 2-sided collars, 3×3 switches, room geometry, or `nbud` is formalized.
Impact: "specialized to `BedrockConserved`" is an overstatement; the proof is a correct but entirely abstract potential argument.
Fix: either define `BedrockConserved` (state type, `Step`, `Phi`, collar decomposition) and instantiate, or reword the claim/docstring to "abstract tolerance lemma".

**P1-2 — Lean proves exactness over `Int`; the C kernels use `int16`/`int32`. No bridge lemma, no overflow proof**
`lean4/Packed24Ternary.lean:775-783` (all quantities `Int`, unbounded) vs `packed24_lut.c:431-437` (`int16_t` tile LUT) and `:335, :637` (`int32` accumulation).
Mechanism: exactness of the C path depends on unproven numeric bounds — block sum ≤ 5·128 = 640 (fits int16) and row sum ≤ 4160·128 = 532,480 (fits int32). These are true but established only by informal comment/inspection; the Lean says nothing about machine integers, and `T_A11` says nothing about per-block `int16` truncation.
Impact: "bit-for-bit identical" is proven only in `Int`; the C claim rests on unverified informal arithmetic.
Fix: add a Lean lemma `|naiveDot5 ...| ≤ 5*B` for `|x_i| ≤ B`, and an `Int`→`int32`/`int16` no-wrap lemma at the stated dimensions; or explicitly scope the Lean claim to `Int` and the C claim to "empirically checked".

**P1-3 — Min-cut / strict-separation counts in the claims are never asserted**
`verify_packed24_ternary.py:688-689, 705-710, 750-757`. `min_cuts_enumerated` and `strict_pq_expansions` are only *counted and reported*; there is no `require_ok(... >= k)`. `CLAIMS_SUMMARY.md:20` asserts "`20` min-cuts, `5` strict `source_minimal != sink_minimal` separations".
Mechanism: if every generated graph had a unique min cut (or if the max-flow solver degenerated), both counters would be 0 and the suite would still emit `"status":"PASS"`.
Impact: a headline quantitative claim is unpinned; a regression to zero coverage is silent.
Fix: `require_ok(min_cuts_enumerated >= 15, ...)` and `require_ok(strict_pq_expansions >= 1, ...)`, plus at least one hand-built graph with a known non-unique min-cut family.

**P1-4 — Lawler "counterexample" re-derives the theorem's own fixed tuple**
`verify_packed24_ternary.py:712-731`: `orig_cost = 0` is a literal, and the four placements are tested with the boolean constants `True`/`False` hardcoded in the `if` conditions (`if True and not in_src`, `if False and not in_src`, `if out_src and not True`, ...).
Mechanism: the code does not construct a cut partition `S = {s,u1,v1}` and evaluate a shared-predicate cost function; it transcribes `T_B7`'s four cases. `orig_cost = 0` is asserted only in a comment.
Impact: no independent check of the gadget — a wrong `sharedPredTrueCost` would not be detected.
Fix: build `S` as a set, compute `sharedPredTrueCost` from it and from the graph arcs, and compute gadget costs from an actual arc list.

**P1-5 — The "auto-vectorized naive `int8_t`" baseline cannot be auto-vectorized**
`packed24_lut.c:251-257`: the inner loop contains a data-dependent early `return -2;` inside the hot loop. GCC/Clang cannot vectorize a loop with a conditional `return` in the body. `CLAIMS_SUMMARY.md:23` quotes `2.88x` / `3.26x` "vs auto-vectorized naive `int8_t`".
Mechanism: the baseline is a scalar, branch-per-element loop; the comparison is against a crippled reference.
Impact: the reported speedups are inflated and the claim is factually wrong about vectorization.
Fix: hoist validation out of the inner loop (validate once into a flag, or use a separate `check` pass), then compare against the genuinely auto-vectorized loop; report both.

**P1-6 — The AVX2 2-bit baseline is not register-blocked, while the packed24 LUT kernel is 4-row blocked**
`packed24_lut.c:294-342` (2-bit: one row, one `v_acc32`, decode recomputed per row) vs `packed24_lut.c:447-495` (p24 LUT: four accumulators `a0..a3`, and the 243-entry tile table built once per 160-column tile and reused for 4 rows).
Mechanism: the p24 kernel amortizes table construction across 4 rows *and* gets 4 independent accumulator chains; the 2-bit baseline pays loop overhead and decode per row with 1 accumulator. Part of that gap is legitimate (that is the point of T-MAC), but the ILP/loop-overhead asymmetry is not.
Impact: the "matching AVX2 2-bit" claim (`CLAIMS_SUMMARY.md:23`) is measured against an un-tuned baseline.
Fix: give the 2-bit baseline 4-row blocking with 4 independent `v_acc32` accumulators and hoist `x_abs`/`x` loads per superblock, so only the format differs.

**P1-7 — Benchmark loop is hoist-friendly; no DCE/opaque barrier**
`packed24_lut.c:952-981`: inputs are identical on every iteration, no `__attribute__((noinline))`, no `asm volatile` barrier, no input mutation. `sink ^= y[it % rows]` is a volatile *read*, which does not prevent loop-invariant code motion of the call itself.
Mechanism: with `-O3` + full inlining, the compiler may hoist a static, pure-ish kernel out of the timing loop, so `ns_*` measures loop overhead rather than the kernel.
Impact: throughput numbers are not defensible as-is.
Fix: mark kernels `noinline`, add `__asm__ __volatile__("" ::: "memory")` inside the timed loop, and vary `x` (e.g. `x[0] ^= it & 1`) so each call has a distinct input.

**P1-8 — No speedup assertion; `"status":"PASS"` is emitted unconditionally**
`packed24_lut.c:1039-1052` prints `"status": "PASS"` and every throughput claim (`41.5 GMAC/s`, `1.137x`, "clearing `>= 1.05x`") is prose in `CLAIMS_SUMMARY.md:23`. `main` returns 0 regardless of measured ratios.
Mechanism: the artifact cannot fail on a performance regression, and the numbers in the summary are not reproducible from the artifact's exit status.
Impact: benchmark claims are unverifiable-by-construction.
Fix: compute `speedup_q = (ns_twobit * 1000) / ns_avx2` and `require >= 1050‰`, exit non-zero otherwise; emit measured ratios, not constants.

**P1-9 — No shared golden vectors: C and Python "parity" is per-language only**
`verify_packed24_ternary.py:46-62, 613-627` (SplitMix64 seeded from `SEEDS_15`, shapes `(32,65),(24,60),(19,64),(17,53)`, rational `x`) vs `packed24_lut.c:772-799` (seed `0x243F6A88... ^ (s+1)*0x9E37...`, shapes `(64,320),(53,325),(47,333),(39,159),(32,481)`, `int8` `x`).
Mechanism: the two suites share no inputs, no expected outputs, and different numeric domains (`Fraction` vs `int8`). "Parity between C11 kernels, Python verifier, Lean theorems" is therefore an assertion about intent, not a checked property.
Impact: a divergence between the reference implementations would not be caught.
Fix: emit a fixed 3-vector matrix + `x` + expected `y` (integer) from Python as a golden fixture and assert the C kernels reproduce it byte-for-byte.

---

### P2 — Hygiene / non-blocking

**P2-1** `packed24_lut.c:1026, 1030, 1034`: comments say `3.41 MiB` / `4.26 MiB` / `11.93 MiB` / `27.26 MiB`, but those are decimal MB (`3,407,872 B = 3.25 MiB`, `4,259,840 B = 4.06 MiB`). Relabel MB or recompute in MiB.

**P2-2** `packed24_lut.c:1050-1052`: `bijection_codes_verified: 243`, `sentinel_codes_rejected: 13`, `seeds_bit_exact_verified: 15` are hardcoded `printf` literals, not derived counters. Emit actual loop counters.

**P2-3** `verify_packed24_ternary.py:486-508` AST gate blind spots: `pow` is banned only as a bare `Name` (an `Attribute` call such as `math.pow` passes); imports are not vetted (`import random`, `import time`, `import os` would pass); `eval`/`exec`/`compile`/`os.environ` are not banned; and nothing verifies that every verification branch actually calls `require_ok`.

**P2-4** `verify_packed24_ternary.py:795-797`: comment says "code 173" but the packed code is `2+0+9+54+162 = 227`. Comment/code mismatch (harmless, misleading).

**P2-5** `verify_packed24_ternary.py:641-650`: `aligned_p24_bytes` starts at 0 and only accumulates for `cols % 20 == 0`; if the `shapes` tuple changed so no shape qualified, `5*0 == 4*0` would pass vacuously. Add `require_ok(aligned_p24_bytes > 0, ...)`.

**P2-6** `verify_packed24_ternary.py:959, 966, 973, 980` (and the C analogue at `packed24_lut.c:959-980`): divide by `iters` with no `iters > 0` guard. Latent `ZeroDivisionError` / SIGFPE if a caller passes 0.

**P2-7** Coverage holes: no C test for `cols == 0` / `rows == 0`; no negative control for the 2-bit reserved code `3`; no negative control for `ERR_BAD_LUT_SIZE`, `ERR_ACT_LUT_BLOCKS`, `ERR_PACKED_ROW_BYTES`, `ERR_INPUT_LEN_MISMATCH`, `ERR_EMPTY_SHAPE`. `pairwise` guard paths are unreachable from the R5 set.

**P2-8** `packed24_lut.c:53-59`: `monotonic_ns` returns `0` on `clock_gettime` failure, so a failed timer silently reports `0 ns` instead of failing closed.

**P2-9** `verify_packed24_ternary.py:257-367`: the naive, weight-LUT and activation-LUT paths all derive from the same `dec_lut`; only the naive path is independent. Document the dependency, or add a second independent table source.

**P2-10** `lean4/FlowCutConservation.lean:400-401, 604, 1109`: `netFlowVal` is *truncated* `Nat` subtraction, so it is not additive and collapses to `0` when `inFlow > outFlow`. "Global flow optimality" for every `f'` is true but weak for such `f'`. Either state the semantic caveat in the docstring or define a signed value.

**P2-11** `lean4/FlowCutConservation.lean:1428-1430`: `T_B6`'s "uniqueness" hypothesis ("`S'` contains every minimum cut's source side") nearly restates the conclusion; combined with extremality it is a two-line antisymmetry. Reword as "maximal min cut is unique" rather than a general uniqueness theorem.

**P2-12** `packed24_lut.c:463-466` vs `:582 + :696`: the LUT kernel aborts at the first offending block; the AVX2 kernel accumulates `v_bad` and returns `-1` only after all rows, having already written garbage into `y_out` for every row. Same return code, different observable side effects. Hoist the `v_bad` test into the row loop (or zero `y_out` on error).

---

## 3. Verified Invariants (audited and confirmed sound)

Configuration / purity
- Toolchain is exactly `leanprover/lean4:v4.36.0` (`lean4/lean-toolchain:1`); `lakefile.toml:1-12` contains no `require`; `lake-manifest.json:3` is `"packages": []`.
- `Packed24Ternary.lean` and `FlowCutConservation.lean` have **no imports at all** (pure `Init`); `VerifyAxioms.lean:1-2` imports only the two local libraries.
- Zero `sorry`, `admit`, `axiom`, `opaque`, `partial`, `unsafe`, `native_decide`, `omega`, `simp`, `decide`, `Classical.choice`, `propext`, `Quot.sound`, `elab`, `syntax`, `macro`, `run_cmd`, `#eval`, `set_option`, `@[implemented_by]`, `extern` — token scan returns only prose mentions in the header comments plus `dsimp only` (a core tactic; adds no axioms).
- Every declaration is a transparent `def`/`structure`/`inductive` (50 total) — there is no opaque/axiomatic escape hatch.
- Theorem count is exactly **153** (65 + 88, `search_files` count), and `VerifyAxioms.lean` contains exactly **153** `#print axioms` lines (`:5-159`) with **no** theorem skipped; the named sets match one-for-one.

Lean math
- `pack5`/`unpack5` are mutually inverse (`:449`, `:469`) and jointly bijective (`:504`); Horner equals positional (`:401`); `5 * 8k = 4 * 10k` (`:646`); byte dominance and `≤ 4` padding hold for all `n : Nat` (`:715`).
- Sentinel codec is parametric and fail-closed: `243 ≤ b.toNat ⇒ decodeByte5? b = none ∧ ∀t, encodeByte5 t ≠ b` (`:580`), and success implies re-encodability (`:594`). `T_A7` (`:623`) is `rfl`-decided over the 13 literals — concrete, not parametric, but sound and consistent with `T_A5`.
- Flow balance across any `s-t` cut (`:509`), weak duality (`:605`), residual-closed ⇒ saturated/tight (`:678`, `:728`), and tight cut ⇒ residual-closed (`:748`) are all genuinely proven for arbitrary `n`, `cap`, `f` with no contradictory hypotheses.
- Strong duality certificate (`:1110`) is conditional on absence of a residual `s→*t` path (an honest, non-vacuous hypothesis); `AdjPath.refl` cannot make it vacuous because `ValidFlow` supplies `s ≠ t`.
- Reachability fixed-point closure is fuel-bounded by `n` and proven sound *and* complete (`:1024`, `:1054`, `:1079`); no unsound monotone assumption.
- Cut submodularity is exhaustively case-checked over all 16 boolean inputs (`:1312`) and lifted to `cutCap` (`:1351`); intersection/union lattice closure follows by antisymmetry (`:1380-1397`).
- `T_B6` extremality is proven by induction along the reverse-residual path (`:1489-1515`) and is consistent with the exhaustive Python enumeration.

Python verifier
- No float/complex literals, no `ast.Div`, no `ast.Pow`, no bare `assert`; only deterministic stdlib imports (`ast, hashlib, json, sys, deque, Fraction, Path, typing`) — no `random`, `time`, `os`, `secrets`.
- SplitMix64 is integer-only with explicit `MASK64` masking; all arithmetic is exact `int`/`Fraction`; `require_ok` enforces `type(cond) is bool` and `require_strict_int` rejects `bool` masquerading as `int`.
- Codec is exhaustively verified `243/243` both directions plus 13/13 sentinel rejections (`:511-539`); `N = 0..1024` dominance/padding checked (`:542-547`).
- `certify_st_cut_independent` (`:450-478`) recomputes cut capacity from `cap` alone — genuinely independent of the solver — and is applied to both `source_minimal` and `sink_minimal` (`:685-686`).
- All 64 `s-t` cuts per graph are enumerated and weak duality `maxflow ≤ cut` plus `source_minimal ⊆ C ⊆ pq_src` and `pq_sink ⊆ C̄` are asserted for every minimum cut (`:693-710`) — the strongest and most genuine part of the Python suite.
- Negative controls R5_01..R5_08 each fail for the intended mathematical reason (sentinel range, LUT+1 divergence, wrong rational scale, non-ternary `+2`, nonzero tail pad, nonpositive scale, out-of-uint8, spoofed capacity), and R5_02/R5_03 are written so that *masking* the corruption turns into `ERR_R5_CONTROL_ESCAPED` (`:771-775`) rather than a false pass.
- Reported counts are arithmetically consistent with the code: 351 rows and 21,647 MACs (`4·32+4·24+4·19+3·17 = 351`; `4·2080+4·1440+4·1216+3·901 = 21,647`), 960 cuts (`15·64`), 1,025 lengths.

C11 kernels
- Sentinel handling is fail-closed on **every** path: LUT full blocks (`:463-466`), LUT tail (`:477-479`, `:510-512`), AVX2 full superblocks via `_mm256_subs_epu8(vb, 242)` (`:582`) tested with `_mm256_testz` (`:696`), AVX2 tail (`:668-673`), and the non-AVX2 fallbacks (`:351`, `:651`). `g_dec5_trits[243..255]` is never read without a preceding range check.
- Tail-pad rejection (`-3`) is implemented identically in both kernels (`:480-485`/`:513-517` vs `:677-686`) and exercised on `cols=333` (`:856-873`).
- `vpmaddubsw` pair saturation cannot occur: `|x| ≤ 128` and the signed operand is `t·sign(x) ∈ {-1,0,1}`, so any pair sum is `≤ 256`; the five-way int16 sum is `≤ 1280`, far inside int16, and the int32 accumulation is `≤ 532,480` at the benchmarked dimensions.
- `x = -128` is handled correctly: `-v` is computed after promotion to `int` (`:284-285`, `:549-550`), so no `int8` negate overflow; `|−128| = 128` is representable as `uint8_t`.
- Bounds are exact at every AVX2 load: p24 loads reach `full_sb·160 − 1 ≤ cols − 1`; 2-bit loads reach `full_sb·128 − 1 ≤ cols − 1`; `pack_matrix_*` lanes stay `< cols` (`:152-163`, `:208-217`); tail readers guard `base + k < cols`.
- Reciprocal radix decode is exhaustively validated (`:741-759`: `(b·7282)>>16 == b/9`, `(b·810)>>16 == b/81` for all `0..242`) and the digit reconstruction matches `g_dec5_trits` bit-for-bit; `vpshufb` index domains `rem01, rem23 ∈ 0..8` are correct, and `packus_epi16` is lane-local so `q2_8`/`q4_8` stay byte-aligned with `vb`.
- 4-row and 1-row remainder paths (`:447-521`) correctly cover `rows % 4 ≠ 0` (shapes 53, 47, 39) and partial tiles (`rbytes` 65/67/97 with tail 32).
- Codec parity across all three implementations is exact: `toDigit` neg/zero/pos → 0/1/2 and `toDigit + 3·… + 81·…` in Lean, `POW3_5 = (1,3,9,27,81)` in Python, and `d = q % 3; trit = d − 1` in C decode the same byte order.
- `pack5_checked` rejects non-ternary and unpopulated table entries (`0xFF` sentinel from `memset`) identically in row-major and SIMD packers (`:76-87`, `:717-720`).

---

Summary of the blocking picture: the Lean artifacts are genuinely axiom-clean and the flow/cut family (B1–B7) is a real, non-vacuous development; the Python flow suite is the strongest verifier in the bundle. The stage fails because (a) `T_A11` — the only formal link between the codec and the GEMV kernel — is a one-line definitional restatement, (b) the Python conservation check is a test that cannot fail, and (c) the C throughput claims rest on a crippled naive baseline, an un-blocked 2-bit baseline, a hoistable timing loop, and performance assertions that are never checked.

session_id: local-0098fe2a126f8a17921f084d424fa17298732a7aa9163c394f91a10c82b4535c
~~~~

---

## Panel B — `vibe` (`mistral-large-4-0`) Verbatim Critique

~~~~text
All 9 files read in full (100% coverage, including the truncated tail of `FlowCutConservation.lean` lines 1481–1574). Audit complete.

```
VERDICT: REVISE_STAGE1
COUNTS: P0=0 | P1=1 | P2=4
```

## 1. Files Read (100% coverage)

| File | Lines read |
|---|---|
| `lean4/lean-toolchain` | 1/1 |
| `lean4/lakefile.toml` | 12/12 |
| `lean4/lake-manifest.json` | 6/6 |
| `lean4/VerifyAxioms.lean` | 159/159 |
| `lean4/Packed24Ternary.lean` | 836/836 |
| `lean4/FlowCutConservation.lean` | 1574/1574 (initial read truncated at 1481; remainder read separately) |
| `verify_packed24_ternary.py` | 904/904 |
| `packed24_lut.c` | 1075/1075 |
| `CLAIMS_SUMMARY.md` | 24/24 |

## 2. Findings

**P0 — none.** No vacuous theorems, no axiom exploits, no UB/OOB/saturation bugs, no sentinel bypass, no circular tests found.

**P1**

- `lean4/VerifyAxioms.lean:5-159` — `#print axioms` is **print-only, not enforced**. Every one of the 153 names is listed (I counted exactly 65 theorems in `Packed24Ternary.lean` and 88 in `FlowCutConservation.lean`, matching the 65+88=153 `#print axioms` lines, so none is skipped), but `#print axioms` never fails the build: if a theorem secretly depended on `sorryAx`/`propext`, the file would still compile and exit 0. The file's sole purpose is axiom verification, yet it cannot fail. *Impact:* the "literal `[]` axioms" claim is asserted in comments, not checked. *Fix:* pair each with `#guard_msgs` on expected output `[]`, or elaborate a command that inspects `getConstInfo` axiom deps and throws on non-empty, so CI actually gates on it.

**P2**

- `verify_packed24_ternary.py` (`_ctrl_corrupted_lut`, ~line 730) — comment says "perturbation on code 173" but the code mutates `target_code = p_rows[0][0]` (= 227 for the given weights). The control itself is genuine (corrupted activation-LUT entry does trigger `ERR_LUT_PARITY_MISMATCH` against the naive reference), but the stale comment misdescribes the mechanism. *Fix:* correct comment to the computed code.
- `verify_packed24_ternary.py` (`verify_self_ast_purity`, ~line 470) — self-AST gate bans float literals/`ast.Div`/`ast.Pow`/bare `assert`/`float()`/`complex()`/`pow()`, but has blind spots: no ban on `eval`/`exec`/`__import__`, no ban on `random`/`math`/`os` imports, no ban on file I/O other than the self-read. *Fix:* add import allowlist and ban `ast.Call` to `eval`/`exec`/`open`.
- `packed24_lut.c` (`gemv_packed24_avx2_i8`, ~line 620-700) — AVX2 sentinel detection (`v_bad` via `_mm256_subs_epu8(vb, v_242)`) is correct and fail-closed (returns -1, verified by `testz`), but it is deferred until after all rows are processed, so sentinel bytes are decoded and accumulated into `y_out` before rejection. Scalar paths reject immediately. Contract is still uniform (both return -1, callers discard), so this is hygiene, not soundness. *Fix:* early-exit per superblock or document that `y_out` is indeterminate on `rc != 0`.
- `packed24_lut.c` (`gemv_naive_ref_i8` and accumulators, ~line 250; `gemv_packed24_lut_tiled_i8` ~line 400) — `int32_t` accumulators are exact for all audited shapes (max |acc| ≈ cols·128 ≈ 5.3e5 at cols=4160), but would overflow signed int32 (UB) for cols ≳ 2^24. Out of scope for claimed workloads. *Fix:* document the cols bound or use int64 accumulators.

## 3. Verified Invariants

- **Zero external packages:** `lake-manifest.json:3` `"packages": []`; `lakefile.toml` declares only local libs. Toolchain pinned `leanprover/lean4:v4.36.0` (`lean4/lean-toolchain:1`).
- **No banned constructs in proofs:** both `.lean` files contain no `sorry`/`admit`/`unsafe`/`opaque`/`axiom`/`native_decide`/`omega`/`simp`/`decide`/`set_option`/`elab`/`syntax`/`run_cmd`/`Classical.choice`/`propext`/`Quot.sound`/`Grind.BVDecide`/`import Lean` — confirmed by full-line read. `VerifyAxioms.lean` covers all 153 theorems by name (65 + 88, hand-counted against source).
- **No vacuity:** `T_A1..T_A11`, `T_B1..T_B7` are parametric over `Trit`, `Nat`, `Int`, arbitrary `n`/`cap`/`f`/`S`, and arbitrary `State`/`Step`; concrete `rfl` proofs (`T_A7`, `T_B7`'s `10` witness) are true finite computations, backed by parametric statements (`T_A5`, `T_B7` general `w ≤ M`).
- **Python exactness:** `verify_packed24_ternary.py` uses only `int`/`Fraction`, no `/` (uses `//` on ints only), no `**`, no bare `assert`, no floats, seeded SplitMix64 (15 fixed seeds); counts in `CLAIMS_SUMMARY.md` verified against code: 351 rows = 4·32+4·24+4·19+3·17, 21,647 MACs = 4·2080+4·1440+4·1216+3·901, 960 cuts = 15·2^6.
- **Negative controls genuine:** `R5_01..R5_08` all mutate domain-valid inputs and fail for the intended mathematical reason (sentinel injection, LUT corruption vs naive reference, wrong scale, non-ternary weight, nonzero tail pad, zero scale, byte 256, spoofed cut capacity 1≠2) — no self-throw or schema-guard masking.
- **C11 UB audit clean:** `x=-128` handled via `int` promotion before negation (no `-INT8_MIN` UB); `vpmaddubsw` operands bounded (|x|≤128, |t|≤1, pair sums ≤256 — no int16 saturation); all loads `loadu` (unaligned-safe); tails `N%5`, `N%32`, `cols<160`, `cols=0` all handled; sentinel check identical contract (`-1`) in scalar, LUT, and AVX2 paths; 2-bit baseline is genuinely AVX2-vectorized with matched superblocking/accumulator width; benchmark has warmup, parity check, volatile-sink DCE guard, and integer-divided timings.
~~~~
