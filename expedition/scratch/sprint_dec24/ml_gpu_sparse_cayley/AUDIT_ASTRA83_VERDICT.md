VERDICT: PASS_WITH_FIXES
P0: 0 | P1: 5 | P2: 5

# Independent Blinded Cross-Family Audit — Sparse Matching-Cayley Transport (SM_86 Triton, Group OOD, Byte LM)

Auditor role: independent adversarial mathematical / kernel / ML-empirical audit with exact rational
replay. CPU-only (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`); snapshot never modified;
all scratch scripts lived in `/tmp` and were deleted after use (see Custody).

---

## 1. Snapshot integrity & independent R4 replay — PASS

- `sha256sum -c SHA256SUMS.txt` before testing: **15/15 OK**. After all testing: **15/15 OK**.
  Snapshot directory is read-only (`dr-xr-xr-x`); no file modified; `find . -name __pycache__ -o -name "*.pyc"` = **0** before and after.
- Independent replay (run twice, second with explicit exit-code capture):
  `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C python3 -I -B run_r4.py --check --jobs 2`
  → output `checks 183723 killed 44 usage 9 PYCACHE=0`, **EXIT=0** both times.
  Confirmed against `R4_RECEIPT.json`: 183,723 checks (sum of `by_tag` re-verified = 183,723 exactly),
  44/44 mutants killed at the predicted first invariant, 0 survivors, 0 misattributed, 0 exception-only,
  3 interpreter modes byte-identical, 9 usage trials (exit 2 + usage text), 0 cache directories.
- Receipt arithmetic independently re-derived: 764 canonical subsets (Σ 2^(d/2), d=2..16), 64 individual
  shifts (Σ d//2), 56 commutator loops, 79 distinct rationals |{F(i,j): i∈[-8,8], j∈[1,7]}| = 79,
  144,000 homomorphism pairs (120²+360²), 815 orthogonal pairs (Σ d(d+1)/2) — all match `by_tag`.

## 2. Independent exact-algebra scrutiny — PASS (all derivations redone from scratch in `/tmp` with `Fraction`/exact integers)

- **Output-side angle derivative**: independently derived via quotient rule on
  z_u = ((1-a²)p − 2aq)/(1+a²): ∂z/∂a = 2Jz/(1+a²) with J=[[0,-1],[1,0]] — verified at 300 random exact
  rational points; midpoint route (I−aJ)∂z/∂a = J(x+z) verified at 200 points. Matches MANUSCRIPT.md
  Theorem 1, `verify_matching_cayley.py` (`pull`, `tangent`) and `triton_matching_cayley.py` kernel algebra.
- **Chain rule t↔θ**: θ = 2 arctan t, dθ/dt = 2/(1+t²), ∂z/∂θ = Jz ⇒ ∂z/∂t = 2Jz/(1+t²) — verified exactly
  (200 points). Consistent.
- **Adjoint**: g_x = Q(−a)r and g_a = 2(r_v z_u − r_u z_v)/(1+a²) = ½(r+g_x)ᵀJ(x+z) — both forms verified
  equal at 300 exact points and equal to snapshot `pull()`; snapshot `tangent()` equals an independent
  analytic directional derivative (200 points). Counterexample verified exactly: a=1, x=r=(1,0) ⇒ z=(0,1),
  true g_a = −1, midpoint-substituted wrong form = −1/2.
- **Lie closure theorem** (g = gcd(d,S), ⊕_{r=1..g} so(d/g), dim = g·C(d/g,2)): proven independently via
  (i) exhaustive exact dense-integer verification of [F_ij,F_jk]=F_ik for all **14,280** distinct triples
  d=3..16; (ii) disjoint-support brackets vanish (2,262 quadruple-pairs, exhaustive d≤9, sampled d≥10);
  (iii) for all **764** subsets: components = cosets of multiples of g, each connected — which with (i)+(ii)
  completes the proof (path shortening generates every intra-component plane; cross-component brackets vanish);
  (iv) dense exact integer BFS closure reproduced the predicted span and dimension on 89 subsets
  (all d≤7, all subsets with ≤10 edges, all single-shift subsets); (v) snapshot `closure()`/`components()`
  match the independent prediction on 60 sampled subsets.
- **Equal-weight 4-cycle counterexample**: [F₀₁+F₂₃, F₁₂+F₃₀] = 0 verified exactly with dense 4×4 integer
  matrices (hand derivation also done: F₀₂+F₁₃−F₁₃−F₀₂ = 0). Pooled first-two-color bracket is zero iff
  m=4, verified densely for all **56** cases with m≥3 (matches the 56 `finite_loop`/`pooled_exception` tags).
- **Theorem 3 (S5↛SO(3)^k, A6↛SO(4)^k)**: independently replayed — group orders 120/360, class sizes
  [1,10,15,20,20,24,30] / [1,40,40,45,72,72,90], character rows orthonormal under the class-weighted inner
  product Σ_C |C|χ(C)ψ(C) = |G|δ, degrees [1,1,4,4,5,5,6] / [1,5,9,10,5]+[8,8], Σd²=|G|, count=#classes,
  A6 simple (normal-size divisors {1,360}), S5 candidates {1,40,60,120} (as the manuscript itself states).
  Consequently S5 has no irreducible of degree 2 or 3 and A6 none of degree 2,3,4 — the block obstruction
  follows. S5 signed-permutation rep faithful in dim 5 with det +1; A6 standard rep preserves Gram I+11ᵀ
  exactly (all 360 elements).

## 3. Adversarial mutation campaign (12 NEW mutations on a `/tmp` copy; snapshot untouched) — 7 killed, 5 SURVIVORS (reported as P1 per audit protocol)

Killed (7): M1 tangent `-2*da*q`→`-da*q` (killed by `grad_a`); M2 tangent `(1-a*a)*dp`→`(1+a*a)*dp`
(`grad_u`); M3 pull g_a full negation (`midpoint_counterexample` — the absolute anchor fires first);
M4 closure `near[a]|near[b]`→`near[a]` (`closure`); M9 commutator word → identity word (`finite_loop`,
negative control works); M10 bracket unit sign (`bracket_sign`); M11 determinant row-swap sign
(`orientation`).

Surviving (5) — see P1 findings below. Note the study's own claim ("all 44 source mutations killed")
remains true; these are new mutations outside the shipped campaign.

## 4. Triton kernel & experimental code audit — PASS with two latent-edge-case notes (P2)

- **Matching kernel forward/backward math** (`triton_matching_cayley.py:41-73`): hand-verified against the
  exact rational formulas. Forward: z_u = p − k(q+ap), z_v = q + k(p−aq) with k=2a/(1+a²) equals
  c·p−s·q, s·p+c·q exactly. Backward: DA = h·Σ(s·p−r·q) = 2(G_v z_u − G_u z_v)/(1+a²) ✓; DX stores equal
  Q(−a)ᵀG exactly; state reconstruction with negated k,a equals the inverse rotation exactly; reverse pass
  iterates passes in reverse order with alternating buffers (no aliasing); partial-gradient reduction
  `parts.sum(1)` over row-tiles is correct; boundary masking (row<N, col<D//2, other=0) is correct.
  Precision: computes in fp32 (fp64 if DOUBLE), stores round to the buffer dtype — bf16 state rounds after
  every pass, as the manuscript states. Empirical cross-checks recorded in JSON (fp64 vs eager < 1.2e-15,
  fp32 < 3.6e-7, 4th-order FD checks) all pass the prespecified gates (recomputed independently).
- **Schedule/edge cases**: `schedule()` raises on odd cycles (fast path is even-cycle-only, as documented);
  m=2 handled with one pass. `exp_group_ood_gpu.py plan()` 3-coloring for d=12 verified by hand for the
  tricky cases (m=4 special coloring `[0,1,0,2][i]+r)%3`, m=3 odd cycles, m=6, m=12) — every color class is
  a perfect matching, balanced (runtime check also present); d=16 gives 2 passes × 8 edges; connected and
  disconnected arms have identical shapes/pass counts (12×4 for d=12, 8×8 for d=16), 4d rotations/token.
- **Cycle (bordered) solver** (`bench_triton_cayley.py:20-100`): factorization recursion matches the
  manuscript's description (border diagonal −bt/p, next diagonal 1+a²/p, border column/row propagation
  plus original contacts at row/col 0 and M−2); forward/back substitution in `_border` verified structurally;
  `Cycle.backward` implements the adjoint midpoint formula exactly (prev = 2(I+B)⁻¹g − g ⇒ h=(g+prev)/2 =
  (I−B)⁻ᵀg; da[k] = Σ_batch (ŷ_{i+s}·mid_i − mid_{i+s}·ŷ_i) gathered by traversal order) — verified
  symbolically; cross-checked against dense double solves at every timed width (recorded worst 3.72e-6 abs,
  grads < 3e-7 rel, gate 1e-4 — recomputed). **Latent m=2 defect** → P2-2.
- **Stage 1 fairness**: 5 warmups + CUDA events + 7 samples + median ✓; TF32 disabled ✓; fresh forward +
  `autograd.grad` for training mode, no optimizer ✓; reps 3 (eager/cycle/dense) vs 12 ✓; identical x/shapes
  across operators; operator differences (cycle = single Cayley solve on the sum, euler = one fused
  first-order step on the summed skew, linear = d² params) are disclosed in the manuscript; euler's summed
  skew matrix verified equal to the matching first-order generator sum at scale 2a ("identical physical
  edges at first-order scale 2a" — confirmed by deriving both B matrices).
- **Stage 2 fairness** (`exp_group_ood_gpu.py`): parameter counts 4d+30d²+d|G| = 5,808 / 13,504 verified for
  all six arms (code asserts equality; JSON matches); identical training batches across arms within seed
  (rng seeded 200+seed inside `fit`, drawn before any arm-dependent consumption) ✓; identical init draws for
  same-shaped arms (manual_seed(seed) before construction) ✓; 3,000 steps × 256 words for all arms ✓;
  train/test split disjoint (first 4,096 permuted words reserved; longer lengths drawn from a common
  seed-417 stream) ✓; raw-Euler evaluated in double ✓; relation diagnostic D formula matches `defect()`
  exactly (mean over (p,a) of ‖T_a U_p − U_{pa}‖²_F, divided by d, square-rooted) ✓; arm rotation
  `(k+2(seed−42))%6` covers all 6 arms per (group,seed) ✓; CUDA-graph capture with 5 warmup updates and
  capturable/fused AdamW ✓; lr cosine 0.003→0.0002 ✓; weight decay 0.001, clip 1.0 ✓.
- **Stage 3 fairness** (`exp_lm_race_gpu.py`): all four arms 3,146,752 params (re-derived from module
  structure; JSON matches) ✓; identical 120 s synchronized clock (all recorded seconds ∈ [120.000, 120.020],
  final step may overrun — disclosed) ✓; fresh init after 6 discarded warmup steps, timed-run rng reseeded
  (1000+seed) identically across arms ✓; arm order reversed for seed 43 ✓; bf16 autocast with fp32
  residuals; custom matching kernel runs fp32 (not an autocast-eligible op) — no arm gains a precision
  advantage in the intervention ✓; eval skips train stream, no validation-based selection ✓; corpus hygiene
  verified in code: trajectory-hash disjointness enforced, 34 cross-split duplicates removed, 128-byte
  aligned-anchor filter (the "any 256-byte match contains an anchor" argument verified: first multiple of
  128 ≥ match start lies within the match) ✓; eval token counts 362,496 / 1,290,240 per context re-derived
  from stream lengths ✓; evaluation trace collected only on the first 8,192 val positions at context 256 ✓.
- **K3 structural explanation vs code**: verified. The absorption argument matches `Layer.forward` exactly:
  non-affine `F.rms_norm` commutes with orthogonal R (scalar stabilizer incl. eps); input projections
  absorb as W→WR, output projections as V→RᵀV; q/k/v (hence RoPE rotations and SDPA) are reproduced
  exactly; residual sums stay in-frame; transport Q updates the running frame to QR; final frame absorbs
  into the head. Transport angles are fixed parameters (input-independent) ✓; zero angles = identity ✓;
  both matching topologies (shift 1 / shift 4, 2 fused passes each) are fixed orthogonal maps ✓. The
  manuscript's caveats (Euler arm's extra normalization, gain control's free scales, optimization/rounding/
  update-count differences) are accurate descriptions of the code.
- **Power/energy accounting** (`gpu_common.py Meter`): nvidia-smi board draw sampled ~every 0.2 s in a
  daemon thread with midpoint timestamps, midpoint-rule integration with endpoint extension; JSON internal
  consistency re-verified (tok_s = tokens/seconds; Wh = W·s/3600; µJ/byte = W·s/tokens; tokens =
  steps·32·256) for all 8 LM runs and all 36 group runs. Honest disclosures present (board-only, no idle
  subtraction, includes other board loads, sparse telemetry on short evals, laptop).

## 5. JSON-to-manuscript & SVG reconciliation — PASS (zero transcription/rounding errors found)

Scripted recomputation from raw JSON (scripts in `/tmp`, since deleted):
- `TRITON_GPU_BENCH.json` → all 6 rows × 8 cols of the §4 numerics table, all 6×4 drift cells, all 5×6×2
  timing medians, all GB/s cells, copy rates, cycle_check values, K1/numerical/first_common/winning_widths,
  and every in-text derived quantity (speedup ranges 2.25–7.57× / 5.38–9.95× / 1.02–2.00× / 1.14–1.95×;
  width-128 forward sample-range overlap — verified from `samples_us`; 2% cycle margin at 1024; worst
  cycle_check 3.72e-6 / <3e-7; 268.4 MB logical state, 0.776 ms estimate vs 2.633 ms observed, ~102 GB/s;
  8.59 GFLOP / 5.97 TFLOP/s; useful_GB/s formulas re-derived). **All match.**
- `GROUP_OOD_GPU.json` (36 runs) → both 12×6 accuracy tables (3-seed means), the meta table (max drift at
  length 256, relation RMS means, wall-second means, peak MiB maxima, per-seed finals), all in-text gaps
  (20.42 / 7.67 / 32.19 / 11.33 points; A6 connected below disconnected at 128; 8–12 hits per A6 seed at
  256; uniform-guess comparisons), param counts. **All match.**
- `LM_RACE_GPU.json` (8 runs) → mean-BPB table (7 columns × 4 arms), PPL = 2^BPB per run, per-run cost
  table (10 columns × 8 runs), layer-norm-ratio means, all in-text gaps (0.0125/0.1004/0.2028; 0.0089/
  0.0563/0.1090; +2.8% energy/byte, −2.7% and −8.6% throughput; Euler seed spread 0.4015 vs mean gap
  0.0022; block-4 ratio 5.03; "disconnected lowest at context 256 in both seeds" — verified true;
  external-corpus orderings), corpus meta (255 shards, 7,219/619 docs, 34 dups, 2,179/201 trajectories,
  5,011,000/363,502/1,290,546 bytes). **All match.**
- `curves.svg` → all **109** plotted points inverted through the axis mappings (gridline-exact) and matched
  to JSON-derived values: panel A 25/25 (training medians), panel B 12/12 (val BPB 2-seed means), panels
  C/D 72/72 (3-seed mean final accuracy). **Zero mismatches.**
- `STUDY_GPU_REPORT.md` → all tables and figures cross-checked against the same JSONs (including its
  Tokens/s and J/token two-seed means). **All match.** K1/K2/K3 negative verdicts re-derived from raw data
  and confirmed honest (K1: numerical gate passes but linear wins every width; K2: connected wins S5 means
  but loses both A6 comparisons at 128 and 256; K3: disconnected lower at all three contexts).

## 6. Data-provenance replay (pure Python; torch unavailable on this CPU box) — PASS with one caveat

- BFS group enumeration replayed exactly: orders 120/360, max shortest word lengths 8/10, multiplication
  tables consistent with right multiplication, generators match the manuscript's cycle notation
  (S5: (12345),(15432),(12),(23); A6: (12345),(15432),(126),(162), all even), labels = cumulative products
  from identity (200 random words), word encoding is a bijection on 4⁸ words.
- Class coverage: enumerated all 4⁸ words; **A6 has exactly 5 classes with no length-≤8 representative**
  (shortest words 9,9,9,9,10) — matching "Five classes have no positive short-word supervision in A6";
  the manuscript's 120/120 and 355/360 claims both equal the structural maxima (120/120 and 355/360).
  Caveat (P2-5): the exact draw-dependent outcome depends on torch's seed-831 permutation, which cannot be
  replayed on this machine (no torch installed); consistency with the structural maximum was verified instead.

## 7. Clean-room & hygiene — PASS with one gap (P2-1)

- Zero `/home/<user>` paths, zero internal tracking IDs, zero AI model/vendor/CLI names across all
  files (grep over .py/.md/.json/.svg for a broad pattern set: clean). Public technical names only
  (Triton, SM_86, nvidia-smi, WikiText-2, AdamW) — appropriate for a systems paper.
- Zero bare `assert`s in verifier/mutator/run_r4 (AST-enforced by run_r4.py:35 and confirmed by grep);
  no float/complex literals or `float()` calls in the three CPU scripts (AST-enforced); stdlib-only imports.
- Honest K1/K2/K3 negative verdicts (re-derived above); honest disclosure of losing arms, seed variance,
  overlapping samples, and measurement limitations.
- **Gap**: no `N0`/`N1_prov` (or any) novelty tags appear anywhere in the bundle → P2-1.

---

## P0 findings

None.

## P1 findings (surviving adversarial mutants — reported per audit protocol; each annotated with actual impact)

- **P1-1** `verify_matching_cayley.py:103` — mutant M5: `for d in range(2,17):` → `range(2,16)` in
  `graphs()` **survives** the verifier+mutator pair (no internal assertion on check counts or coverage
  breadth; the manuscript's "2≤d≤16 / 764 subsets" claim would silently weaken). *Mitigation:*
  `run_r4.py --check` recomputes the full receipt (checks=183,723 and every `by_tag` count) and compares
  byte-for-byte against `R4_RECEIPT.json`, so any coverage change is caught at system level. Fix: assert
  the expected per-tag totals inside the verifier.
- **P1-2** `verify_matching_cayley.py:256` — mutant M7: `for n in [5,6]:` → `[5]` in `representations()`
  **survives** (the A6 half of Theorem 3 would go unverified internally). Same `run_r4` receipt mitigation.
- **P1-3** `verify_matching_cayley.py:195` — mutant M12: rational-parameter range `range(-8,9)` →
  `range(-8,8)` in `algebra()` **survives** (the "79 distinct rational parameters" claim would silently
  drop values). Same `run_r4` receipt mitigation.
- **P1-4** `verify_matching_cayley.py:95` (`pooled`, def at :91) — mutant M6: `bracket(e,f)` →
  `bracket(f,e)` **survives**: every pooled commutator is negated, but `square_cancellation` and
  `pooled_exception` are bool-only, so no check observes the sign. *Impact:* inconsequential to every
  manuscript claim (the claims are "= 0" and "generically nonzero", both sign-invariant), but the verifier
  never pins pooled-bracket signs. Fix: add one signed pooled-bracket identity check.
- **P1-5** `verify_matching_cayley.py:315` — mutant M8: obstruction threshold `>n-2` → `>n-3` **survives**.
  *Impact:* inconsequential — the exact `degrees` check (line ~310) pins the complete degree lists
  ([1,1,4,4,5,5,6] and [1,5,9,10,5,8,8]), which independently establish the Theorem-3 obstruction; the
  weakened threshold is redundant given that pin. Fix: derive the obstruction directly from the pinned
  degrees or assert the threshold against them.

## P2 findings

- **P2-1** Bundle-wide — no `N0`/`N1_prov` novelty tags exist anywhere (MANUSCRIPT.md, STUDY_GPU_REPORT.md,
  JSONs). Nothing dishonest is claimed, but the expected novelty-calibration tagging convention is absent.
- **P2-2** `bench_triton_cayley.py:20-45` (`_factor`) — latent defect for cycle length m=2: the border
  column/row contacts at row 0 (wrap edge, ∓t_{m-1}) and row M−2 (interior edge, ±t_{m-2}) coincide when
  M=2, and the kernel only accounts for the wrap contact (init `top=-A[lo+M-1]`, `extra` only at j=M−3),
  so the factorization is wrong for m=2 unless t₀=0 (true (I−B) has border contacts t₀−t₁ and t₁−t₀).
  **Unexercised**: every in-bundle `Cycle` call has m≥16 (timed widths 64–1024 with shifts 1–4; d=16
  correctness runs never invoke `Cycle`), and the dense double-solve cross-check would catch it if exercised.
- **P2-3** `triton_matching_cayley.py:76-80` — `Matching.forward` validates schedule shapes but not the
  perfect-matching property of `idx`; a non-matching schedule would silently produce wrong results
  (read-modify-write races on shared vertices). All in-bundle callers use `schedule()`, which guarantees
  perfect matchings for even cycles and raises for odd m, so this is robustness-only.
- **P2-4** `run_r4.py:12,28-40` — the AST hygiene scan (bare asserts, inexact literals, stdlib imports)
  covers only the three CPU scripts, and this bundle's `run_r4.py` contains no clean-room/vendor-name scan
  of the manuscript (unlike stricter sibling workflows). Manual grep by this auditor found zero leaks, so
  this is a defense-in-depth gap, not an actual leak.
- **P2-5** Provenance gaps (claims not recorded in the JSON records and not replayable on this CPU-only
  box, hence unverified rather than contradicted): MANUSCRIPT.md §6 "12,490 rows" (parquet row count not in
  `LM_RACE_GPU.json` meta); §4 host guard ("idle device, 10 GiB available, 900-second timeout" — no host-guard
  code in the bundle); §4 "2.15.0 tensor runtime" (torch version not recorded); §7 "final device reading was
  2 MiB" (not recorded); §5 exact draw-dependent class coverage (see §6 above — verified equal to structural
  maxima instead).

## Custody & SHA confirmation

- Snapshot read-only throughout; `sha256sum -c SHA256SUMS.txt` = 15/15 OK **before and after** all tests;
  no `__pycache__`/`.pyc` created (0 before, 0 after); R4 replay run twice independently, both EXIT=0 with
  `checks 183723 killed 44 usage 9 PYCACHE=0`.
- All audit scripts were written under `/tmp/audit/` (plus `/tmp/r4_replay*.log`) and **deleted** after the
  verdict was written; no scratch files remain in `/tmp` and nothing was written inside the snapshot.
- This verdict is the only file written outside `/tmp`: 
  `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/sparse_matching_cayley_gpu_audit_verdict.md`.

## Bottom line

Every manuscript table, figure point, gate verdict, and in-text derived quantity reconciles exactly with
the raw JSON records; the exact algebra (angle derivative, chain rule, adjoint forms, Lie closure, 4-cycle
counterexample, character tables, block obstruction) was independently re-derived and confirmed; the Triton
forward/backward kernel math and the K3 absorption argument match the code; experimental fairness controls
(matched params, identical batches/budgets, split hygiene, honest power accounting, honest negative gates)
are present and correctly implemented. The five P1 items are verifier-hardening gaps in the mutation
campaign's coverage (three mitigated end-to-end by the `run_r4.py` receipt comparison, two inconsequential
to any claim), not errors in the study's results. No P0; no data-integrity or transcription failure found.
