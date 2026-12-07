# Brief: `EXP-DEC05-MATH-1` (`EV=42/1`) — Clean-Room Pure-`Init` Lean `4.36.0` Certificates for `find-1304.0513-sum-or-gap` & `ulas-stern (k=18)` (`astra-sumorgap-lean`)

## Mission (Pre-Reset Devin `fusion` Quota Burn — Resets ~2026-12-06 02:03 CST)
Execute `EXP-DEC05-MATH-1` (`EV=42/1`, highest-EV Dec-05 math portal!) in complete isolation inside `$HOME/Projects/expedition/studies/dec05-sum-or-gap-lean/` (do NOT touch `astra-lean-sprint`, `astra-ws-wave2`, `wc-opti`, or `meta_wave2_synth`).
Use **Devin `fusion`** (`fusion-gpt-6-2-astra-high-sidekick-swe-2-1-medium`) + unlimited **`swe-2-1-xhigh`** via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py` (STRICT `H4` 0-Claude, `$0.00` spend, `<500 MiB` RSS).

## License & Clean-Room Guardrail (MANDATORY)
- `kolinhuang0427/open-math-results/targets/find-1304.0513-sum-or-gap` has **`lic=null`**. Read ONLY our own mathematical summary in `$HOME/Projects/expedition/scratch/PORTAL_DOSSIER_DEC05_MATH.md` (bounded `<=120L` slices) + public arXiv `1304.0513` problem statement; author **100% original clean-room Pure-`Init` Lean `4.36.0` definitions, witnesses, and proofs** (ZERO code copying!).
- `ulas-stern` (`k=18`, `MIT`): likewise author clean-room Pure-`Init` Lean `4.36.0` proofs verified independently with `leanchecker --fresh`.

## Exact Formal Targets (Zero `Mathlib`, Zero `sorry`, Zero Custom Axioms, Zero `native_decide`)
1. **Target A (`SumOrGap.lean` — Clean-Room Disproof of Find et al. `arXiv:1304.0513` Q1 via Watson 5×5 + 24-Rectangle + `PG(2, q >= 157)`):**
   - Formalize cleanly in Pure-`Init` Lean `4.36.0` (`#print axioms` in `{[], [propext], [propext, Quot.sound]}`, ZERO `Classical.choice`/`sorryAx`/`Lean.ofReduceBool`, **`leanchecker --fresh RC=0`**):
     - Exact finite-matrix / Watson 5×5 witness & 24-rectangle decomposition / cover-vs-gap algebraic invariants (`|P| + |Q| = 157` or exact minimal verified witness construction from first principles!).
     - Exact finite-field projective plane `PG(2, q)` point/line incidence cardinality & sum-or-gap separation theorem for prime power `q >= 157` (and exact integer verification of the `615,387,249` gap bound if `q = 157` or exact prime `q`, verifying every single algebraic step without trusting any external oracle!).
   - Pair with a zero-shared-code pure-Python (`int`, `fractions.Fraction`) independent checker (`verify_sum_or_gap.py`) + domain-valid R5 adversarial controls (mutated matrix entry, broken incidence row, wrong prime `q` -> MUST fail closed!).
2. **Target B (`UlasStern18.lean` — Clean-Room `ulas-stern` `k=18` Exact Certificate):**
   - Formalize the exact Stern diatomic / Ulas congruence or witness theorem for `k=18` (check exact statement in `PORTAL_DOSSIER_DEC05_MATH.md`) in Pure-`Init` Lean `4.36.0` (`leanchecker --fresh RC=0`, `0` `native_decide`/`sorryAx`/`Classical.choice`), plus zero-shared-code exact Python `int` verifier + R5 controls!

## Verification & Hygiene Gates
- Every `.lean` file: Pure-`Init` Lean `4.36.0`, `0` warnings, `VerifyAxioms.lean` confirms `0` `sorryAx` / `Lean.ofReduceBool` / `Classical.choice` / custom axioms, **`leanchecker --fresh <Module> RC=0`**.
- Python independent verifiers: `3x python3 -I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s, `0 B` stderr, `PYCACHE=0`.
- Run `aletheia audit-check --lean-audit --safety-scan --include-host-hygiene --strict-ancestors` PASS on all deliverables + receipt.
- Honest Law-4 scope tagging (`N0`/`N1`, exact statement scope, any sub-lemma that remains bounded/parametric clearly tagged).

## Deliverables & Exit (SOP-17, SOP-20)
- Study dir: `$HOME/Projects/expedition/studies/dec05-sum-or-gap-lean/` (`SumOrGap.lean`, `UlasStern18.lean`, `VerifyAxioms.lean`, `verify_sum_or_gap.py`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`).
- Receipt: `$HOME/Projects/expedition/scratch/ASTRA_SUM_OR_GAP_LEAN_RECEIPT.md`.
- Tail-append concise verified summary to `$HOME/Projects/expedition/verification/AUDIT_LOG.md` & `cartography/EXPERIMENTATION_QUEUE.md`.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, theorem counts + `leanchecker --fresh RC`, key certified bounds, receipt path + `sha256`) + `swarm_wait(since=<head>, mentions_only=True)`.
