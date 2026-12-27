# SOP-27 Why-Peel & Bare-Operator Transfer Study: `anomalyco/blood` (`dev@9c199f5`)

**Target:** Portal 818 — `anomalyco/blood` (MIT, commit `9c199f52c61b9f4cc9f679d05c6592e3bbcfb00f`, branch `dev`).
**Policy (`SOP-23`):** Read-only external study (`README.md:240`: *"We're not taking outside pull requests."*). Every actionable PR candidate below targets our **own** repositories (`aletheia`, `weft-c11-port`, `silikernels`, `math0`).
**Scope:** Strictly CPU-only T0 primary-source audit and executable bare-operator falsification (`verify_blood_transfers.py`). Zero GPU execution, zero Lean builds, zero vocabulary smuggling.

---

## 1. SOP-27 Bedrock Sieve (`T1 -> T4`) & Law-5 Bare Operators (`Stage A -> Stage B`)

We peel four high-signal subsystems in `anomalyco/blood` down to their bare mathematical mechanisms (`Stage A`), isolate the exact invariant preventing failure, and map each bare operator onto concrete seams in our own stack (`Stage B`).

### Operator 1: Negative-Dependency Total-Map Cache Key & Sticky `Gap` Semilattice
- **T0 Sources:** `pkg/core/query.blood:1-92`, `pkg/core/cache.blood:1-238`.
- **T1 (Surface Mechanism):** `Reads.observe(selector)` records `Read { selector, seen: Presence }` where `Presence = Absent | Present(ContentDigest)` (`query.blood:20-23`). `CacheKey.unpack` and `judgment()` enforce `reads_canonical`: non-empty, strictly ascending by encoded wire bytes (`cmp_selector_packed`, `cache.blood:134-193`), rejecting duplicate or contradictory observations (`ReadFault.Inconsistent`, `cache.blood:196-220`) without "repairing" non-canonical wire input. Any untracked read marks `Reads.untracked(Gap)` (`Unsealed | UnknownReach`), downgrading the proposal to `Evidence::RunOnly(Gap)` (`query.blood:35, 42, 79-84`: *"Evidence is data, never a permission to serve a hit"*).
- **T2 (Why Naive Caches Fail — Two Orthogonal Unsoundness Modes):**
  1. *Open-World Shadowing:* A cache key that hashes only *present* inputs $D^+ = \{(s, h(v_s)) \mid s \text{ existed}\}$ omits every negative probe ($s \mapsto \bot$). Dropping a new override file (e.g., `chat_template.jinja`, `generation_config.json`, or a local ruleset) leaves $D^+$ invariant, producing a silent **false cache hit**.
  2. *Ambient-IO Monotonicity Collapse:* If an unsealed or partially skipped check returns the same boolean `ok=True` as a fully sealed check, downstream callers cannot distinguish a sound cache hit from a skipped audit.
- **T3 (Algebraic Invariant — Bedrock):**
  - *Closed-World Partial Function Graph:* The dependency set is a canonical map $f: S_{\text{obs}} \to \{\bot\} \cup \mathcal{H}$ serialized in a unique prefix-free total order. Injectivity of wire encoding guarantees $K(f_1) = K(f_2) \iff f_1 = f_2$ (including exact agreement on every probed $\bot$). `cmp_varint_u64_ne` (`cache.blood:12-21`) computes LEB128 lexicographic order without allocation via `(((a ^ b).trailing_zeros() * 147) >> 10) * 7 == floor(tz / 7) * 7` for all $tz \in [0, 64]$.
  - *Two-Point Sticky Join-Semilattice:* $\text{Tracked} \sqsubset \text{RunOnly}(\text{Gap})$ under join $\sqcup$. Any single ambient gap forces $\text{Tracked} \sqcup \text{RunOnly}(g) = \text{RunOnly}(g)$; cacheability can only downgrade, never escalate.
- **T4 (Stage B Target Seam):**
  - **`weft-c11-port/src/weft/binding.py:182-193, 278-343`:** `verify_binding()` checks `live.config != manifest.config_hashes` (catching newly dropped files in `CONFIG_FILES`/`TOKENIZER_FILES`), **but** silently returns indistinguishable `BindingVerification(ok=True)` when `plane1_root=None`, `expected_factor_digest=None`, `expected_certificate_sha256=None`, or `identify_checkpoint(full=False)` skips verification layers. Adding explicit `Presence::Absent` entries and a sticky `EvidenceState = TRACKED | RUN_ONLY(Gap)` closes silent partial-pass spoofing.
  - **`aletheia/audit_check.py`:** Future preflight/audit caching must hash `Presence::Absent` for optional rule/outside-ruling paths and downgrade skipped optional checks to `RunOnly(Unsealed)`.

---

### Operator 2: Exact-Tuple Out-of-Order Fence Lattice & Tombstone-Free Bounded Zero-Alloc Tables
- **T0 Sources:** `pkg/gpu/lease.blood:13-552`, `pkg/gpu/ring.blood:1-116`, `pkg/gpu/budget_tests.blood:207-244`.
- **T1 (Surface Mechanism):** `LeaseTracker` issues generational `ResourceId { slot, epoch, gen, device_gen }` and `Fence { epoch, device_gen, serial }` (`lease.blood:13-45`). All five internal tables (`bindings`, `slot_table`, `live_slot_table`, `flights`, `flight_table`, `uses`, `seen_stamp`, `ready`) are preallocated once in `LeaseTracker.new()` (`lease.blood:124-154`); `exercise_lease_zero_alloc` enforces `@budget(max_heap_allocs: 0)` across bind/submit/retire/complete/reclaim (`budget_tests.blood:207-244`). `complete(fence)` matches **exact** `Fence` equality (`lease.blood:519-544`), never high-water marks. `lease_table_remove` uses **backward-shift deletion** (`lease.blood:241-265`). `FrameRing.grow_active` succeeds only when `!is_active_busy() && cursor == 0` (`ring.blood:83-89`).
- **T2 (Why Naive Async GPU Trackers Fail):**
  1. *High-Water-Mark (HWM) Ordering Fallacy:* Releasing every resource with `last_fence <= completed_serial` assumes strict FIFO completion on a single monotonic timeline. Under **multi-stream CUDA Graphs** or **out-of-order Metal `MTLCommandBuffer` completion**, `serial=2` completing before `serial=1` frees resources still read by `serial=1` (**Use-After-Free**). After a device reset or tracker restart, `serial` resets while stale handles survive (**ABA / cross-epoch UAF**).
  2. *Tombstone Decay Under Steady-State Churn:* Linear-probing tables using tombstones accumulate `DELETED` markers across long decode runs, degrading lookup from $O(1)$ to $O(N)$ unless rehashed (violating zero-allocation hot paths).
  3. *Conflated Logical vs Physical Lifetime:* Rebinding a slot ID while an old physical buffer is still in flight either stalls submission or aliases live and dying memory.
- **T3 (Algebraic Invariant — Bedrock):**
  - *Discrete Equality Equivalence Classes:* In-flight fences form an unordered finite set $F \subset \mathbb{N}^3$ keyed by `(epoch, device_gen, serial)`. Completion removes one exact element $f \in F$ and decrements `held[r]` by $1$ per distinct deduplicated use (`seen_stamp`, $O(1)$ per submit, atomic rollback on `.StaleResource` / `.Capacity`, `lease.blood:475-512`). Physical reclaim occurs iff `retired[r] && held[r] == 0`, delivered once via FIFO `ready` ring.
  - *Backward-Shift Displacement Invariant:* Removing bucket `hole` shifts subsequent entries backward whenever `dist(home, hole) < dist(home, scan)` (`(idx + n - home) & mask`), restoring the exact table state as if the deleted key had never been inserted — **zero tombstones, zero rehashes, $O(1)$ worst-case space**.
  - *Idle-Empty Ring Growth:* `FrameRing` pins pointer/offset stability by forbidding reallocation whenever `cursor > 0` or `fence is Some(_)`.
- **T4 (Stage B Target Seam):**
  - **`silikernels/include/` + `WD-CSD v5.1` CUDA Graphs + `orda-aska` Metal `bytesNoCopy`:** Port `LeaseTracker` + `FrameRing` as a `<250`-LOC header-only C11 library (`silikernels_lease_ring.h`) enforcing zero `malloc` post-init, zero tombstones, exact `(epoch, device_gen, serial)` fence completion, and deferred physical release for async GPU scratchpools and unified-memory zero-copy staging windows.

---

### Operator 3: 5-State Epistemic Verdict Lattice, Identity-Locked Mutation Gate & Monotone Ratchets
- **T0 Sources:** `pkg/verify/model.blood:13-118, 649-690`, `pkg/verify/break_gate.blood:11-192`, `pkg/verify/assert.blood:42-95`, `tools/kaizen-check:172-2838`.
- **T1 (Surface Mechanism):** Every driver in `pkg/verify` returns `Proof<A>` (`Proved | Bounded | Sampled | Violated | Unknown`, `model.blood:675-682`). Folded symmetry spaces can never return `Proved` for liveness (`README.md:90-93`); `Proof.assert_proved` rejects `Sampled`/`Bounded`/`Unknown` (`assert.blood:60-66`). `breaks(mutant, proof, BreakOptions { op, kind })` returns a 3-way `BreakVerdict { Caught | WrongFailure | Survived }` (`break_gate.blood:35-109`), and `all_break([])` fails closed (`break_gate.blood:114-126`). Repo CI (`tools/kaizen-check`, POSIX sh, zero Python) pairs an AWK source lexer (`blood_strip.awk`, `kaizen-check:224-1074`) with Gregorian `<=30d` `expires: YYYY-MM-DD` triggers (`kaizen-check:1156-1340`) and `LC_ALL=C`-sorted monotone `.tsv` cap ratchets (`folder-shape-ratchet.tsv` `>60` hard fail, `std-silent-clone-ratchet.tsv`, `symbol-ratchet.tsv`, `dual-accept-ratchet.tsv`).
- **T2 (Why Naive Verifiers & CI Scripts Drift):**
  1. *Epistemic Conflation:* Boolean `PASS` mixes exhaustive proof with bounded search and randomized trials, violating `Law 4` (`exact` vs `sampled`).
  2. *Untyped Mutation False-Kills:* Marking any nonzero exit code as `KILLED` lets a mutant pass the mutation gate by crashing on an unrelated `TypeError`/`NameError`/timeout instead of tripping the guarded invariant.
  3. *Permanent Waivers & Entropy Ratcheting:* Uncapped exceptions and undated `# TODO` shims turn temporary debt into permanent architecture.
- **T3 (Algebraic Invariant — Bedrock):**
  - *Non-Escalating Epistemic Meet Semilattice:* Total strength order $\text{Violated} \prec \text{Unknown} \prec \text{Sampled} \prec \text{Bounded} \prec \text{Proved}$. Composing independent checks via $\sqcap = \min_\prec$ guarantees **zero epistemic escalation**: $\text{Proved} \sqcap \text{Sampled} = \text{Sampled}$, $\text{Proved} \sqcap \text{Bounded} = \text{Bounded}$, and $\text{Violated}$ is absorbing.
  - *Pinned Counterexample Identity:* Mutation kill requires `id.op == want_op && id.kind == want_kind`; any other failure is `WrongFailure`, and any non-`Violated` proof is `Survived`.
  - *Monotone Debt Lyapunov Function:* Every ratchet file $R(t)$ enforces $\text{count}_d(t+1) \le \text{cap}_d(t)$ (hard fail on growth, non-fatal `warn stale` when $\text{count}_d < \text{cap}_d$ to pull caps down), while every waiver carries a hard Gregorian deadline $\Delta t \in [0, 30]$ days.
- **T4 (Stage B Target Seam):**
  - **`aletheia/mutator.py` & `aletheia/audit_check.py`:** `mutator.py` already enforces `NOT_SHOWN` on `--max-mutants` truncation (`L1385`) and null-mutant control (`L22`), but counts *any* nonzero exit code as `KILLED` (missing `WrongFailure` pinning). `audit_check.py` lacks `expires: YYYY-MM-DD` (`<=30d`) and monotone `.tsv` hygiene ratchets (`folder-shape`, `symbol`, `dual-accept`), and would benefit from mapping all receipt verdicts onto the explicit 5-state non-escalating `Proof` lattice.

---

### Operator 4: Single-Division Exact Binary64 (`div_2by1_norm`) & 63-Bit Lehmer `[u64; 65]` Stack GCD
- **T0 Sources:** `pkg/rational/gcd.blood:80-189, 458-892`.
- **T1 (Surface Mechanism):**
  - `small_ratio_to_f64_exact(neg, a, b) -> (f64, bool)` (`gcd.blood:151-189`) converts any non-zero `u64 / u64` rational to exact round-to-nearest-even IEEE-754 binary64 plus an exactness flag in **one** `div_2by1_norm` (`gcd.blood:80-109`) with zero heap allocations.
  - `gcd_bigint` (`gcd.blood:843-892`) dispatches $\le 64$-bit to Stein `gcd_u64`, $\le 128$-bit to register `gcd_u128`, and $>128$-bit to 63-bit single-register **Lehmer $2\times 2$ cofactor GCD** (`limbs_gcd_step`, `gcd.blood:656-780`) over **four statically-disjoint stack `[u64; 65]` ping-pong buffers** (`0` loop heap allocs up to `4,096` bits), using division-free `q=1` and `q=2` fast paths, fused `limbs_sub_linear` (`ka*a - kb*b`), and Knuth Algorithm D (`limbs_rem_knuth_norm`) fallback on wide bit gaps (`xb - yb >= 31`) or `u01 == 0`.
- **T2 (Why Naive Exact-$\mathbb{Q}$ Implementations Fail or Stall):**
  1. *Double Rounding in `(double)a / (double)b`:* Casting $a, b > 2^{53}$ to `double` rounds numerator and denominator before dividing, producing up to `1.5`-ULP errors, wrong midpoint tie-breaks, and silent loss of exactness.
  2. *Multi-Limb Division Bottleneck & Heap Churn:* Plain multi-limb Euclidean GCD executes $O(n)$ full-precision divisions and heap allocations per step.
- **T3 (Algebraic Invariant — Bedrock):**
  - *Range Closure & Overflow-Free Tie-Break:* For $a, b \in [1, 2^{64}-1]$, $2^{-64} < a/b < 2^{64}$, so the result is **always normal finite** (`exp in [-64, 63]`). MSB alignment $u = a \cdot 2^{\text{lz}(a)}, v = b \cdot 2^{\text{lz}(b)} \in [2^{63}, 2^{64})$ guarantees `(u >> 12) < v` ($u \ge v$) and `(u >> 11) < v` ($u < v$), satisfying `div_2by1_norm`'s precondition unconditionally. Midpoint rounding checks `rem > v - rem || (rem == v - rem && (q & 1) != 0)`, avoiding `2 * rem` overflow.
  - *Interval-Certified Unimodular Reduction + Gauss–Kuzmin Fast Path:* Because $(u \pm \text{cofactor}) / (v \mp \text{cofactor})$ brackets the exact quotient $x / y$, equality $q_{\text{lo}} = q_{\text{hi}}$ certifies the exact multi-precision quotient inside 64-bit registers without touching the limb arrays. By Gauss–Kuzmin, $P(q=1) = \log_2(4/3) \approx 41.50\%$ and $P(q=2) = \log_2(9/8) \approx 16.99\%$ ($\approx 58.50\%$ combined), so branch-subtracting `q=1, 2` eliminates over half of all hardware integer divisions.
- **T4 (Stage B Target Seam):**
  - **`math0` / `silikernels` C11/Rust exact-$\mathbb{Q}$ certifier binaries** (`silikernels/verify/rope_angle_check.c`, `math0` C/Lean4 cross-check engines): Direct drop-in C11 reference for exact `u64/u64 -> (double, bool)` and stack-allocated `<=4096`-bit Lehmer GCD. *(Honest `Law 4` caveat: in CPython scripts, `math.gcd` and `float(Fraction(a, b))` already run compiled C Lehmer/exact-rounding routines, so pure-Python scripts should keep stdlib `math.gcd`/`Fraction` rather than re-implementing Lehmer in interpreted Python.)*

---

## 2. Ranked Cross-Pillar Transfer Matrix (`Stage B`)

| Rank | Bare Operator (`anomalyco/blood` T0) | Target Pillar & Exact Local Seam | Concrete Falsifiable Test / Prototype Spec | Priority / Cost |
|---:|---|---|---|---|
| **1** | 5-state `Proof<A>` lattice + `BreakVerdict` (`WrongFailure`) + `<=30d` `expires:` & monotone `.tsv` ratchets (`pkg/verify/model.blood:675`, `break_gate.blood:35`, `tools/kaizen-check:1156,1699`) | **`Aletheia`** (`aletheia/mutator.py`, `aletheia/audit_check.py`) | Plant unrelated-exception mutant -> must classify `WRONG_FAILURE` (not `KILLED`); `all_break([])` -> fail closed; `meet(PROVED, SAMPLED) == SAMPLED`; Gregorian `expires:` rejects `-1d`, `+31d`, `2026-02-29`; `.tsv` ratchet fails on growth & warns on stale cap. `3x R4` bit-exact. | **P0** (CPU `$0`) |
| **2** | Exact `(epoch, device_gen, serial)` `LeaseTracker` + backward-shift deletion + `FrameRing` (`pkg/gpu/lease.blood:13-552`, `ring.blood:1-116`, `budget_tests.blood:207`) | **`SiliKernels` / `orda-aska` / `WD-CSD v5.1`** (`silikernels/include/silikernels_lease_ring.h`) | C11 header + harness proving: (a) OOO `complete(s=2)` before `s=1` -> `0` premature reclaims (vs HWM UAF); (b) cross-epoch & `device_gen` reset reject stale fences; (c) `100k` bind/retire/reclaim churn -> `0` post-init `malloc`s, `0` tombstones, exact FIFO reclaim; (d) `grow_active` refused while busy or `cursor > 0`. | **P0** (CPU `$0`) |
| **3** | `Presence::Absent` total-map `CacheKey` + sticky `Evidence::RunOnly(Gap)` (`pkg/core/query.blood:20-84`, `cache.blood:187-220`) | **`Weft`** (`weft-c11-port/src/weft/binding.py:182-343`) & **`Aletheia`** audit caches | Drop absent optional override file -> `CacheKey` invalidates (`0` false hits vs present-only poisoning); call `verify_binding(plane1_root=None)` or `full=False` -> returns `RUN_ONLY(UNSEALED)` instead of `TRACKED` pass; non-canonical wire key rejected without repair. | **P1** (CPU `$0`) |
| **4** | `small_ratio_to_f64_exact` (`div_2by1_norm`) + 63-bit Lehmer `[u64; 65]` stack GCD (`pkg/rational/gcd.blood:80-189, 656-892`) | **`math0` / `SiliKernels` C11 certifiers** (`silikernels/verify/rope_angle_check.c`, `math0` C/Lean4 checkers) | Differential oracle vs `Fraction` & `math.gcd` across `2,000+` adversarial `u64/u64` ratios (incl. double-rounding `1`-ULP traps, exact midpoint ties, carry-out `2^53`) and `500+` multi-limb pairs up to `4,096` bits (incl. consecutive Fibonacci `F(2900), F(2901)`). | **P1** (CPU `$0`) |
| **5** | Strict zero-alloc GGUF v2/v3 header/KV/tensor bounds validator (`pkg/gguf/`, `MAX_ARRAY_DEPTH=4`, `MAX_ALIGNMENT=65536`) | **`SiliQuant` / `SOP-13` HF Publisher** | Fuzz/adversarial GGUF headers (depth `>4`, duplicate KV keys, unaligned/overlapping tensor spans, `u64` offset overflow) -> `100%` fail-closed before upload or mmap. | **P2** (CPU `$0`) |

---

## 3. Honest Non-Transfers (`Law 4`)

1. **Zero GPU Kernel / PTX / Metal Codegen:** `pkg/gpu` contains **host-side** linear handle, layout, fence, frame-ring, and LRU metadata primitives only (`caps: []`). It provides zero Triton, PTX, SASS, or MSL kernel generation or register/SMEM scheduling transfers for `WD-CSD v5.1` or `HoloEmit`.
2. **Not a Dependent Theorem Prover (Complement, Not Replacement, to Lean 4):** `compiler/prove/` is a deterministic IR-agnostic abstract-interpretation verifier (`FlowFacts` + `DiffEdge`/`ScaledEdge` + `Mode.Infer`/`Mode.Check` + zero-search `witness_tests.blood` replay), **not** a dependent prover. Rather than replacing Lean 4, it fills the missing middle tier between empirical float tests and Lean 4 for non-Lean-friendly mathematical structures (neural-net directed-rounding enclosures, tensor `PRQ-HKV-01/02` ULP traps, and continuum dissipative Lyapunov/scale-crossing bounds) — see dedicated deep excavation in `COMPILER_PROVE_ABSTRACT_INTERP_STUDY.md` and executable prototype `blood_abstract_interp_proto.py`.
3. **Runtime Contracts, Not Static Proofs:** `requires`/`ensures` clauses (`gcd.blood:81, 152, 460`) are runtime checks (per `.github/SECURITY.md`), not statically discharged proof obligations.
4. **Unaudited Cryptography & Pre-Alpha Ownership Checker:** `std.crypto`, `pkg/tls`, `bls`, and `kzg` are explicitly unaudited pre-alpha; do not import any cryptographic primitives.
5. **No Pure-Python Speedup for Lehmer GCD:** Porting 63-bit Lehmer GCD into *interpreted Python* is strictly slower than CPython's compiled C `math.gcd`; Operator 4 targets C11/Rust/zero-dep certifier binaries and exactness audits only.
6. **No Upstream PRs:** `anomalyco/blood` (`README.md:240`) explicitly declines outside PRs; all implementation PRs below target our own repositories exclusively.

---

## 4. Top 2 Actionable Internal PR Candidates (Own Repos Only)

### PR Candidate #1 — `Aletheia` (`aletheia/mutator.py`, `aletheia/audit_check.py`) + `Weft` (`src/weft/binding.py`)
- **Title:** `feat(verify): WrongFailure mutation pinning, 5-state Proof lattice, <=30d expires/ratchets, and Weft sticky RunOnly(Gap)`
- **Exact Edits:**
  1. `aletheia/mutator.py`: Add optional `--expect-op` / `--expect-kind` (or structured failure-signature matcher) returning `WRONG_FAILURE` instead of `KILLED` when a mutant trips an unrelated exception/timeout; reject `0`-mutant runs cleanly; emit `proof_state` in `{PROVED, BOUNDED, SAMPLED, VIOLATED, UNKNOWN}`.
  2. `aletheia/audit_check.py`: Add Gregorian `expires: YYYY-MM-DD` (`<=30d`, issue ref required on compat waivers) + `LC_ALL=C` monotone `.tsv` cap ratchets (`folder-shape`, `symbol`) with hard fail on growth and non-fatal `warn stale` on surplus cap.
  3. `weft-c11-port/src/weft/binding.py`: Record explicit `Presence::Absent` for missing optional config/tokenizer files in canonical sorted wire form, and replace bare `ok: bool` with `evidence: TRACKED | RUN_ONLY(UNSEALED)` whenever `verify_binding()` omits `plane1_root`, `expected_factor_digest`, `expected_certificate_sha256`, or runs `full=False`.
- **Falsifiable Acceptance Criteria:** All planted faults in `verify_blood_transfers.py` Checks 1 & 3 fail closed (`0` false kills, `0` false cache hits, `0` epistemic escalations, `3x R4` bit-exact, `aletheia audit-check PASS`).

### PR Candidate #2 — `SiliKernels` / `orda-aska` (`silikernels/include/silikernels_lease_ring.h`)
- **Title:** `feat(runtime): zero-alloc C11 LeaseTracker (exact OOO fence + backward-shift tables) and FrameRing for CUDA-Graph / Metal bytesNoCopy`
- **Exact Edits:**
  1. `silikernels/include/silikernels_lease_ring.h`: Header-only C11 (`<stdint.h>`, `<stddef.h>`, `<stdbool.h>`) port of `LeaseTracker` (`ResourceId { slot, epoch, gen, device_gen }`, `Fence { epoch, device_gen, serial }`, backward-shift linear probing with `0` tombstones, `seen_stamp` dedup, atomic rollback on `STALE`/`CAPACITY`, FIFO `ready` ring) and `FrameRing` (idle-empty-only `grow_active`).
  2. `silikernels/verify/test_silikernels_lease_ring.c`: Standalone ASan/UBSan + `malloc`-counter test verifying `0` post-init heap allocations across `100,000` churn ops, out-of-order multi-stream completion (`0` UAF vs planted HWM failure), device-gen reset, and cross-epoch fence isolation.
- **Falsifiable Acceptance Criteria:** Mirrors `verify_blood_transfers.py` Check 2 identically (`0` tombstones, `0` UAF, `0` post-init allocs, exact FIFO reclaim order).

---

## 5. Verification Reference

All four bare operators and their planted-fault counterexamples are executable and verified bit-exact under `3x R4` (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s, `0` GPU) in `verify_blood_transfers.py` in this directory.
