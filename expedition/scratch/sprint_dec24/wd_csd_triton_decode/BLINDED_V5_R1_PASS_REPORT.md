All verification pillars are complete. My independent adversarial stress passed (3,335 checks, 0 violations), and the reconstructed Phase A+B payload digest is **bit-exact** against the receipt (`4ca43afc7642...`). Consolidating the referee report.

**Audit summary of what was independently executed/verified:** `sha256sum -c` (5/5 OK) + self-digest; oracle run (payload matches receipt, 16/16 faults); bench `--dry-run` (Dory snapshot found); Phase A offline sm_86 compile (46/46, 0 spills, 0 `b8`, ≤96 regs, 3× `LDG.E.128`); Phase B interpret suite from a temp copy (24/24 CEs, all GQA/mode/BC combos, fuzzer — 0 violations, payload bit-exact); independent 3,335-case `lo_mean` adversarial stress with my own generator; full line-by-line math audit of the Mode B chain, 3-term bound, union bitmasking, INT4-V packing, CUDA-graph safety, and benchmark integrity.

---

VERDICT: PASS_WITH_MINOR_NOTES

**Digests:** `sha256sum -c SHA256SUMS` = 5/5 OK; `sha256sum SHA256SUMS` = `742230e9b1a7c5880b264174d9556dc9cf08ba5bb76b0d9d8727618e90cfc7e4`. Oracle payload `ad71ca1c1c0f…70b1f9` and Phase A+B composite `4ca43afc7642…90934c` both reproduced **bit-exact** vs `V5_FINDINGS.md` receipts.

**1. Math (Mode B `lo_mean` + 3-term) — SOUND, 0 violations.**
- Per-dim BF16 error `≤ (1/255)|mu_bf16| + 2^-126` holds incl. FP64→FP32→BF16 double rounding (midpoint-tie perturbation ≤2⁻²⁴·2ᵉ ≪ 1/255 slack ≈2⁻¹⁶·2ᵉ; probes at `verify_v5_exact_bound.py:507-519`) and subnormal/FTZ (CE8a). FP64 centroid-sum error is absorbed by `pad=16·D·2⁻²³·(1+mag)` via Cauchy-Schwarz (`mean_t|q·k|₁ ≤ width+abs_dot = mag`); final-subtract rounding is dominated by `(1/255)·abs_dot`. `mean_valid` (`wd_csd_v5_triton.py:136`) is exact: full-live, `length==N` tail-partial (build zero-pads pre-centroid, `:988-989,1011-1013`), strict `lo_min` fallback (CE8b, `verify:546-554`).
- 3-term bound: TV lemma exact (`tanh`), pruning TV≡p_drop, Higham dot term covers pivot-shifted operands (`k_span` triangle, `wd:1027-1028`), micro-tile `l_accum=16+2·s_tile+n_splits+8` (`wd:1224`) correct (per-tile 16-chains aggregate), `s_tile` worst-case proven exhaustively over **all** `u_count` (`verify:615-625`). CE1–CE8 + 256 exact-Q: 0 violations; 16/16 planted faults caught. My independent 3,335-case stress (fresh RNG: BF16-midpoint keys, ±2⁴⁹ cancellation, subnormals, FTZ, ±γ₆₅ sum bias): **0 violations**, 190 strict tightenings.
- GQA union: exact G-bit masks, bit-exact per-head inactivity (`wd:336-343`), 0 extra clusters dropped; G∈{1,3,4,8} verified. Split-half INT4-V pack(`wd:892`)↔kernel(`:355-360`)↔unpack(`:744-750`)↔cert(`:794-795`) bit-consistent.

**2. Triton/CUDA-Graph — VERIFIED (my re-runs).** Phase A: 46/46 sm_86, 0 spills, 0 `ld.global.b8`, gather ≤96 regs + 3× `ld.global.v4.b32`, screen ≤117/compact ≤64/reduce ≤40, 0 `__assertfail`/wmma/tf32, fp-fusion off. Phase B: 24/24 CE (both modes), N=257×4 modes×2 anchors, G=3/8·D=128·BC=64, tamper/alias/AST/bench fuzzer — all 0 violations. Hot path: 0 `.item()`/syncs/allocs (grep+AST); graph-safe (device-side dynamic loops, all 13 workspace buffers fully rewritten per run, warmup precedes capture, engine-owned `q_buf`/`lens_buf`); bind-time MAC + pairwise byte-disjointness; O(1) `_version` guard watch-set complete.

**3. Bench/telemetry — SOUND.** FLASH-only baseline (`bench:567`, no fallback), `no_grad` tracking (engine rejects inference tensors `wd:509-511`), 5 isfinite-guarded counters × both modes + apriori (`bench:453-467`), bit-exact eager/graph parity (`:614-619`), 100 Hz deadline-anchored NVML ≥95 Hz/95%/0-fail fail-closed (`:216-223`), <50 MiB VRAM pre/post + zero teardown alloc (`:533,675-677,754-761`), symlink-safe mkstemp post-exit publish + path confinement (`:64-75,503-522`), 0 bare asserts (grep, all 4 files).

**Minor notes (none block the live run):**
1. PTX audit covers only N=131072 specs (`test:158,173,209`); live bench JIT-compiles N∈{8192…65536} variants outside the audited set (N feeds only compare immediates — negligible risk; compile all 5 N in v5.1).
2. Phase B can't re-run inside the read-only snapshot (`test:755` `TemporaryDirectory(dir=HERE)`); receipts reproduced bit-exact from a temp copy.
3. `certify_output_bound` uses float64 `scale` (`wd:1201-1214`) vs kernels' binary32 value — ~1/(d+2) relative gap on `tv_dot` for non-binary32 scales; bench pre-rounds scale (`bench:565`), so live run unaffected.
4. `measured_hz` counts 2 bookend samples (`bench:213,217`) — ~+1 Hz cosmetic; hit_rate separately enforced.
5. Dory arm imports unaudited `wd_csd_calibrator` (`bench:46,312`) for input prep only (certificate still binds outputs); `check_guard` path `HERE.parents[3]` (`bench:89`) resolves only in deployment layout — fail-closed elsewhere.
6. Q base-pointer 16-byte alignment not enforced (unlike K/V, `wd:494-502`) — perf-only edge for pathological callers.

**Bottom line:** every mathematical, kernel, graph, telemetry, and fairness claim I could execute or derive checked out, and all three receipt digests matched bit-exact. Safe to spend GPU time; notes 1/3/6 are worth a v5.1 touch-up.
