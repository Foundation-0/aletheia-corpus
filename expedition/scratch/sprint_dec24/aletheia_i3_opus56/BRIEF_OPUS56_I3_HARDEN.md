# Task: Harden Aletheia Invariant I3 (`satisfiable-hypothesis`) Against All Cross-Family Adversarial Bypasses

## Scope & Strict Guardrails
- **Pure Lean 4 / Formal Verification / Static Verifier Engineering ONLY** (zero ML/RL/inference/WSP).
- Working repo: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine` (branch `feat/claims-lock-and-planted-faults`, HEAD `26f3c71`).
- **DO NOT touch, revert, stash, or commit any pre-existing uncommitted files** unrelated to Invariant `I3`. **DO NOT `git commit` or `git push`** — an independent cross-family auditor will re-verify your diff first.
- Keep `PYTHONDONTWRITEBYTECODE=1` (`python3 -I -B`), zero `__pycache__` anywhere under `publish/` or `scratch/`, `WEIGHTS=0`, zero `[REDACTED_SECRET:unix_home_path]` hardcoded paths in repo code/tests.
- Wrap every Lean / `lake` / `ALETHEIA_LEAN_E2E=1` invocation with:
  `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 8 --timeout-seconds 300 -- <cmd>`

## Required Inputs (Read in Full First)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/SOP27_WHY_PEEL_ALETHEIA_I3.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/OPUS56_ALETHEIA_I3_REPORT.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/adversarial_probes/probe_i3.py`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/adversarial_probes/probe_lock_and_source.py`
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/adversarial_probes/probe_results.json`
6. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/adversarial_probes/probe_lock_results.json`

## Required Hardening Fixes (Close Every Bypass Cleanly & Soundly)
Read the full independent audit (`SOP27_WHY_PEEL_ALETHEIA_I3.md`) and close ALL reported bypasses and policy gaps without breaking legitimate theorems (zero false positives on real Mathlib/Init/Std theorems, zero soundness regressions):

1. **Close B1 (External / Imported Project-Local Definition Hiding in `lean` mode):**
   - Currently `PROBE` only unfolds definitions whose module is inside `lean_dir` (`isOwn`), so an imported module in the same Lake project (or any non-stdlib/non-Mathlib helper module outside `lean_dir`) can define `def Evil.Goal : Prop := ∀ n : Nat, n > 10 → n < 5 → n = n + 1` and `theorem proof : Evil.Goal` silently passes `lean` I3!
   - Fix this cleanly at the root in Lean metaprogramming (`PROBE` in `aletheia/hypothesis_witness.py`):
     - Determine cleanly which definitions are safe standard library primitives (`Init`, `Std`, `Lean`, `Mathlib`, `Batteries`, `Qq`, `Aesop`, `ProofWidgets` — or check what `isOwn` / project-package module discovery in Lake actually exposes, and verify carefully whether unfolding non-stdlib definitions whose body reduces to a `∀`/`→` Prop, OR unfolding all `def`/`abbrev` outside standard library roots that reduce a Prop conclusion to `Expr.forallE`, closes B1 WITHOUT falsely unfolding opaque Mathlib predicates like `Continuous`, `IsPrime`, `Measurable`, `Filter.Tendsto`!).
     - Test BOTH:
       (a) Same-project external module `Adv/Evil.lean` outside `lean_dir` (`B1` from `adversarial_probes/work/ExternalDef/`),
       (b) Cross-package local/transitive helper definition hiding a `∀`/`→` contradiction,
       (c) Real Mathlib/Init predicates (`Nat.Prime`, `List.Nodup`, `Function.Injective` etc.) to confirm zero spurious false positives (or document clearly the exact unfolding boundary and prove why it is sound and fails closed where required).
     - Also check if `source` mode has an analogous cross-file/opaque-conclusion gap and document the exact `source` vs `lean` soundness boundary clearly in code/docs/CLI help.

2. **Close B2 (Inner Implication / Quantifier Premises Inside `∧`, `∨`, `∃`, `¬`, etc.):**
   - Currently `conclusions_with_inner_premises` records `inner: true` for theorems like `theorem t : 1 = 1 ∧ ∀ n : Nat, n > 10 → n < 5 → n = n + 1`, yet `lean` mode still returns PASS!
   - Make inner premises inside the conclusion **FAIL-CLOSED (`I3_INNER_PREMISES`)** by default under `--satisfiable-hypotheses lean` (and check `source` mode parity too!), unless either:
     - Every conjunct / inner quantified branch is itself properly witnessed or explicitly resolved, OR
     - Wait: think carefully about false positives on legitimate mathematical theorems whose conclusion is `∀ x, P x → ∃ y, ∀ z, Q x y z` (e.g., an `∃ ... ∧ ∀ ...` postcondition with a genuine non-vacuous conclusion vs `1 = 1 ∧ ∀ n, n > 10 → n < 5 → False`)!
     - Analyze `SOP27_WHY_PEEL_ALETHEIA_I3.md` carefully (including its T2/T3 diagnosis and any A1-A4 recommendations!). Implement the cleanest, soundest fail-closed semantics:
       - At minimum, top-level conjunction splitting (`A ∧ B` -> check EVERY conjunct's leading premise telescope recursively, requiring witnesses for any conjunct with premises — or requiring a witness or explicit `I3_INNER_PREMISES` refusal!), AND handle `P ↔ Q` (`Iff`), `∃ x, ...`, `A ∨ B`, `¬ P` cleanly so a vacuous `∀`/`→` cannot hide behind `1 = 1 ∧ ...`, `False ∨ ...`, `∃ _ : Unit, ...`, etc.!
       - Make sure legitimate theorems like `theorem ex : ∃ n : Nat, n = 0` (no inner `∀`/`→`) or `theorem conj_clean : 1 = 1 ∧ 2 = 2` (no premises in either conjunct) PASS cleanly without false positives!
       - Document and test exact behavior on both vacuous inner-premise attacks (`∧`, `∨`, `∃`, `↔`) and legitimate non-vacuous theorems (`∃`, `∧` with clean conjuncts, `∀ x, P x → Q x`).

3. **Close B3 (Lock Policy Downgrade / Stripping & `private` Renaming Defense):**
   - Review every lock/CLI/audit bypass found in `SOP27_WHY_PEEL_ALETHEIA_I3.md` (`probe_lock_and_source.py` / `probe_lock_results.json`), including:
     - Stripping `satisfiable_hypotheses` from the lockfile and recomputing unkeyed `root_sha256` when `claims-lock verify` runs without `--satisfiable-hypotheses`,
     - Downgrading lock `satisfiable_hypotheses` from `lean` to `source` (or `off`),
     - Hiding a vacuous theorem as `private theorem` (check whether `claims-lock` / `audit-check` catches `private` theorems when a lock covers them or in source/lean scan — check what `SOP27_WHY_PEEL_ALETHEIA_I3.md` specifically proved!).
   - Implement clean, strict CLI/verifier policy enforcement:
     - In `claims-lock verify` and `audit-check`, when `--satisfiable-hypotheses {source,lean}` is passed, STRICTLY require the lockfile's recorded mode to be at least as strong (`lean >= source > off`, rejecting downgrade or missing `satisfiable_hypotheses` with an explicit diagnostic code like `I3_POLICY_DOWNGRADE` / `I3_LOCK_MODE_MISSING`), AND enforce that a lockfile built with `satisfiable_hypotheses: "lean"` cannot silently degrade to `"source"` or `"off"` during `verify`.
     - Add clear CLI/CI policy support (e.g. `--require-satisfiable-hypotheses` or strict `--satisfiable-hypotheses` semantics + clear documentation in `claims_lock.py` / `cli.py` of the trust model for unkeyed locks vs CI-enforced flags).

4. **Expand Planted-Faults & Regression Test Suite:**
   - Add planted faults in `claims-lock planted-faults` covering B1 (external project-local def hiding contradictory premises), B2 (inner conjunction hiding contradictory premises), and B3 (lock policy downgrade / missing I3 mode) alongside existing `contradictory_hyps`.
   - Add comprehensive unit + real Lean E2E tests in `tests/test_hypothesis_witness_i3.py` and `tests/test_claims_lock_r5.py` covering B1, B2 (`∧`, `∨`, `∃`, `↔`), B3, and legitimate non-vacuous theorem non-regression tests.

## Mandatory Verification Before Finishing
1. Run `tests/run_all.py` under full R4 3/3 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) — 100% PASS, identical test counts.
2. Run real Lean 4.36.0 E2E suite (`ALETHEIA_LEAN_E2E=1`) under `host_resource_guard.py --exec --pool lean --min-mem-gib 8 --timeout-seconds 300` — 100% PASS.
3. Re-run the independent auditor's exact bypass probes (`scratch/sprint_dec24/aletheia_i3_opus56/adversarial_probes/probe_i3.py` and `probe_lock_and_source.py`, WITHOUT modifying the auditor's original probe files — copy or invoke read-only and save your verification outputs to `scratch/sprint_dec24/aletheia_i3_opus56/harden_verify/`) to prove B1, B2, and B3 are now ALL strictly refused!
4. Run `claims-lock planted-faults` (both source and real Lean mode) confirming every planted fault is caught.
5. Check `git status --short` and `git diff --stat` confirming ONLY I3-related files were modified/added, zero `__pycache__`, zero `[REDACTED_SECRET:unix_home_path]` strings in repo code/tests.

## Deliverable
Write a crisp, verifiable technical report to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/OPUS56_ALETHEIA_I3_HARDENED_REPORT.md`
Start line 1 with `# VERDICT: PASS_I3_HARDENED` (or `# VERDICT: BLOCKED` if anything fails). Include:
- Exact root-cause fix for B1, B2, B3 (with exact symbol names, line counts, and SHA-256 of every modified/added file),
- Exact before/after results on every bypass vector from `SOP27_WHY_PEEL_ALETHEIA_I3.md`,
- Exact R4 3/3 test counts, Lean 4.36.0 E2E pass counts, and planted-fault kill counts,
- Honest scope / residual soundness boundary statement (Law 4).
