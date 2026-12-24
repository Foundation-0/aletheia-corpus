# Receipt: deep read of top-3 unclaimed `1337isnot1337/solved-conjectures` targets (read-only `gh`)

## #2074 — Constant Degree Hypothesis: quadratic-phase rank of AND (OPEN, label `research`)
- Gap: min τ of quadratic phases `(-1)^{P(x)}`, deg P≤2 over F_2, summing to AND_n. Upper 2^{n/2}; Tsukiji conj. says
  2^{n/2} exact over Z_3; thread result τ(8j) ≤ 3·2^{3j} → exponent ≤ 3/8; identities n≤24 beat 2^{n/2}; n=6 refutes
  Tsukiji as stated. Lower Ω(n²/log n). Open: exponent < 3/8; exponential lower bound (open 30+ yrs).
- Owner explicitly requests a PR **against the `research` branch** (coefficient field, normalization, range of j,
  both checker commands; keep Obara + AI-assistance attribution).
- Files/branches: branches = main, research, review/*. No quadratic-phase/Obara package on `research` yet; package
  (landing page, proof note, 8 JSON identities, C + Python checkers) not pushed. No Lean files.
- Pure-Init vs Mathlib: neither — markdown + C/Python checkers only.
- Collision: 0 PRs mention #2074. Fully unclaimed, owner-invited.

## #2433 — Lean verification of joint Féray cycle laws for free-group words (OPEN)
- Statement: joint convergence of normalized ranked cycle lists for any fixed finite family of nonidentity free-group
  words on the same independent uniform permutations: PD(1) marked partition per shortest-root class, powers share it,
  mass-x/residue-a part splits into gcd(a,d) pieces; separation from short-count events; fixed-label law.
- Files: main has `results/feray-nonpower-words/{JOINT-CYCLES.md, JOINT-AUDIT.md, PROOF.md, check_joint.py,...}`;
  research has `research/feray-nonpower-words/JOINT-LEAN.md`. No JointWord*.lean on main yet.
- Pure-Init vs Mathlib: full Mathlib Lean 4 project (lakefile, ProofAudit, 100+ JointWord* modules).
- Collision: **OPEN PR #2579** (branch `review/feray-2433-joint-cycles`→main, "Closes #2433", +17k lines, 712 theorems)
  plus open PR #2378. Claimed — DO NOT pick.

## #1904 — Erdős 160: min colors, 3 colors on every 4-term progression (OPEN, unclaimed)
- Gap: h(N) = min colors of [1..N] with every nonconstant 4-term AP using ≥3 colors; determine growth of h(N).
  Proved: upper exp(O(log N/log log N)) via at-most-one-repeated-pair coloring (#1892, proves Deng–Tidor–Zhao);
  finite h(98)≤8 + modular-coloring breakpoint table + Fourier cutoff. Open: growth rate / lower bounds.
- Files on main: `results/ruzsa-uniform-progressions/{coloring.md, sources.md,...}` + `erdos-160/{colouring.md, finite.md, progressions.py, verify.py}`.
- Pure-Init vs Mathlib: neither — markdown + Python checkers only.
- Collision: 0 open PRs touch #1904 (closed #2581 covered block-energy bound). Unclaimed, but gap is an open
  growth-rate problem with no single sharpenable constant.

## #1 pick for DeepSeek v4.1 Flash Rung 2 (`commandcode`): **#2074**
Only target that is unclaimed (0 PR collisions), explicitly owner-requested ("PR against the research branch"), and has
a concrete sharpenable constant (beat exponent 3/8; new identities beyond n≤24) with no Lean/Mathlib dependency.
#1904's gap is a hard open growth-rate question; #2433 is collided by open PR #2579.
