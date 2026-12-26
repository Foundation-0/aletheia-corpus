# Track 2 — Generalized `quotient-lp-bounds` Theorem (`$L$-Excursion Deficit Composition`): Lean 4 Formalization, SOP-27 Why-Peel, Repo PR & External Math-Repo Novelty Audit

**Working directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track2_quotient_lp_gen/`
**Canonical repo:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/quotient-lp-bounds-exact-farkas-delsarte` (check `git remote -v` and create a clean isolated worktree `/tmp/wt_qlp_excursion` from `origin/main` on branch `feat/l-excursion-deficit-composition`!).
**Primary source derivation to build on:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_sweep_dec23_b/SOP27_WHY_PEEL_MLC_AND_KROMEMINT_NEON.md` (Part 1, Mech B `KG-MLC-1`).
**Mandatory writing gate:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing ANY README, PR body, or external submission proposal; enforce `LPI-306` Dual-Layer style (plain-English human overview alongside detailed agent/math context), zero `/home/<user>` paths, zero secrets, zero internal IDs in public prose.

## Mission
### Step 1 — Inspect Existing `quotient-lp-bounds` Lean + Python Codebase
1. Fetch `origin/main` in `quotient-lp-bounds` and create `/tmp/wt_qlp_excursion` on branch `feat/l-excursion-deficit-composition`.
2. Read the existing `zeroSelfLoop_deficit_composition` theorem and surrounding Lean 4 definitions/modules, plus Python verifiers and tests.

### Step 2 — Prove & Formalize the Generalized `$L$-Step Bounded-Excursion Deficit Composition Theorem` in Lean 4
1. Generalize `zeroSelfLoop_deficit_composition` ($L=0$) to arbitrary finite excursion horizon $L \in \mathbb{N}$ on a weighted directed quotient graph $Q = (V_Q, E_Q, w)$ (or finite state-to-quotient projection):
   - **Primal/Dual Exact Statement:** A bounded-excursion potential / $L$-step Farkas LP certificate of size $O(L |E_Q|)$ (independent of state-space size $|S|$ and total trajectory length $n$) certifies a uniform deficit/contraction composition bound across all trajectories whose consecutive negative-drift excursions stay bounded by $L$; AND prove the **exact dichotomy / Farkas dual**: whenever the $L$-step LP is infeasible, there exists a finite witness cycle (of length bounded by $|V_Q|$ or an explicit negative-cycle / excursion-violation witness) refuting the bound!
   - Make sure the theorem strictly subsumes the existing $L=0$ theorem as an explicit corollary (`L = 0` recovers `zeroSelfLoop_deficit_composition`)!
   - Keep it **100% axiom-clean (`0 sorry`, standard Lean axioms only: `propext`, `Classical.choice`, `Quot.sound`)**.
2. Wrap `lake build` and `leanchecker --fresh` in `flock /tmp/aletheia_lean_build.lock` so concurrent Lean builds don't contend on RAM. Verify `lake build` + `leanchecker --fresh` exit 0!

### Step 3 — Exact-$\mathbb{Q}$ R4 3-Mode Python Oracle (`KG-MLC-1`)
1. Implement an exact `fractions.Fraction` verifier (zero floats, zero bare `assert`s) testing:
   - Concrete **32-state / $|V_Q|=6$ system with a 2-step $-\delta$ dip**: prove $L=0$ FAILS (no 0-excursion potential exists), while $L=2$ CERTIFIES the exact rational bound via exact-$\mathbb{Q}$ Farkas LP, independent of $|S|$ and path length $n$!
   - Concrete **3-cycle counterexample** where the $L$-excursion LP is infeasible and the exact Farkas dual extracts the refuting negative cycle!
   - Randomized/stress-tested exact-$\mathbb{Q}$ instances verifying Primal == Dual and zero-gap sharpness.
2. Run in all 3 R4 modes via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, `-I -O -B`, `-I -B -W error` (all exit 0, byte-identical receipt).

### Step 4 — SOP-27 Recursive Why-Peel (`SOP27_WHY_PEEL_QUOTIENT_LP_EXCURSION.md`)
Write a deep dual-layer SOP-27 Why-Peel + T1–T4 False-Bedrock Sieve:
- Peel Layers 1–4: Why replacing global horizon $n$ with local excursion depth $1+L$ + cycle-closure dichotomy defeats global period dependence (connecting Jaswal's MLC Mech B, `quotient-lp-bounds`, and `continuum` without smuggling); what is the exact obstruction when $L$ is unbounded (non-uniform / parabolic / zero-cycle limit); why the dual witness has length bounded by $|V_Q|$ rather than $|S|$.
- Explicit T1–T4 certificate (true bedrock + exact open boundary).

### Step 5 — Rigorous Law-4 Prior-Art & External Math-Repo Submission Audit (`EXTERNAL_SUBMISSION_ASSESSMENT.md`)
Perform a genuine, honest, full-text / web-and-code prior-art check (NO title memory! Use `gh` / search / local corpus if available):
- Check overlap with classical literature: Karp's minimum mean-cycle theorem (1978), Bellman–Ford / Howard policy iteration / finite-memory Lyapunov functions / ergodic optimization (Bousch, Jenkinson) / discounted-vs-undiscounted MDP potential functions / `mathlib4` graph/LP/Farkas modules / `teorth` / `openai/math` / `1337isnot1337/solved-conjectures` / `anthropics/crypto-notes`.
- Assign an **honest Law-4 novelty tag (`N0` / `N1` / `N2`)** — distinguishing:
  - What is classical (`N0`: Bellman–Ford / Karp cycle-potential duality on a single graph), vs
  - What is genuinely new or newly formalized (`N1`/`N2`: quotient-projected $L$-step bounded-excursion composition theorem + exact Lean 4 formalization + exact-$\mathbb{Q}$ Farkas dualization independent of lifted state-space size $|S|$).
- Give an **explicit GO / HOLD / REFRAME recommendation** for external math repos:
  - Specifically evaluate: **`leanprover-community/mathlib4`** (is a clean self-contained finite-graph potential / Karp-Farkas / bounded-excursion lemma missing from Mathlib?), **`1337isnot1337/*`** (convergence/complementarity?), **`Foundation-0/math0`** (cross-posting/writeup), and any other active Lean/math repos.
  - **DO NOT open any PR on 3rd-party repos (`mathlib4`, `teorth`, etc.) yet** — prepare the exact verdict & ready-to-file outline so the PI can approve with 1 word!

### Step 6 — Push & Open Clean PR on `Foundation-0/quotient-lp-bounds`
1. Ensure all new Lean modules, tests, Python R4 verifier, `SOP27_WHY_PEEL_QUOTIENT_LP_EXCURSION.md`, and dual-layer (`LPI-306`) `README.md` / `AGENT_CONTEXT.md` updates pass `lake build`, `leanchecker --fresh RC=0`, R4 3-mode Python, zero `/home/` leaks, zero internal IDs, and `apros` voice.
2. Push branch `feat/l-excursion-deficit-composition` and open PR on `Foundation-0/quotient-lp-bounds` (and update Breakthrough Tracker issue if one exists!). Remove `/tmp/wt_qlp_excursion` when finished.

### Step 7 — Write Compact Summary (`SUMMARY_TRACK2_QLP.md`, STRICTLY <= 28 lines!)
Must include: exact Lean theorem names + `leanchecker --fresh RC=0` receipt, `KG-MLC-1` exact-$\mathbb{Q}$ numbers, `Foundation-0/quotient-lp-bounds` PR URL, core SOP-27 Why-Peel bedrock, honest Law-4 tag (`N0`/`N1`/`N2`), and crisp External Math-Repo Submission Recommendation (GO/HOLD + exact targets).
