# Brief: `@fix-q130` — Remediate All `P1` (1) & `P2` (7) Findings in `Track S262 / EXP-Q130`

Load worker profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (and `AGENTS.md` Rules 3, 11, 20).

## Target & Audit Report
- Track directory: `$HOME/Projects/expedition/track-s262-sass-everystate-verifier/`
- Blinded R1 Audit Report (`P0=0 | P1=1 | P2=7`): `$HOME/Projects/expedition/verification/reports/AUDIT_S262_Q130_R1.md` (`sha256:45b9bfc84014487bd72c817a70593f09e132d0e0672f20d735210bfb8fcbbe59`).

## Required Remediations (Read `AUDIT_S262_Q130_R1.md` in `<=120L` slices and close ALL 8 findings!)
1. **`P1-1` (Blocking):** In `lean/S262WorkQueue/Mutations.lean` (around L192–211), prove `Reachable (initState 1 2) mut5_readyAtEpoch1` cleanly in Pure-`Init` Lean 4.36.0 (so `6/6` mutated deadlock/violation witnesses have explicit Lean reachability proofs from `initState`, zero `sorry`/`Classical.choice`/`native_decide`).
2. **All `7` `P2` Findings (`P2-1` through `P2-7`):**
   - `P2-1`: Fix `KG-5` `pass:true` pre-CLI logic so external/CLI audit gates never self-certify before actual audit execution.
   - `P2-2`: Gate 4-bank GPR register-bank conflict checks cleanly (or honestly document + test exact `sm_86` bank-conflict model with R5 witness).
   - `P2-3`: Handle PTX vs SASS `.cg`/`.wt` cache-operator split cleanly without false conflation.
   - `P2-4`: Handle dual-issue instruction splitting beyond `;`-only delimiters accurately.
   - `P2-5`: Align `idle_worker_no_starvation` / `AG EF` fairness wording strictly with what the Lean theorem actually proves (zero overclaim!).
   - `P2-6`: Sync Lean decl count, raw-string parser comments, and `workMeasure_le_three_cap` documentation across `STAGE1_REPORT.md` & verifier.
   - `P2-7`: Handle `.64` (and wide) register-pair expansion accurately in the SASS auditor with a dedicated R5 negative/positive control.

## Hard Verification Gates (CPU-ONLY — ZERO GPU, ZERO `.lake`/`__pycache__`/ELF leftovers!)
1. Build and verify Lean 4.36.0 in a private `/tmp` copy (never leave `.lake/` in `expedition/`!), verifying `VerifyAxioms.lean` RC=0 with `100%` exact declaration count parity (`<= [propext, Quot.sound]`, `0` `Classical.choice`/`sorryAx`/`native_decide`/`ofReduceBool`/`trustCompiler`).
2. Run `3x` `python3 -I -B <verifier> --check --test` (must be bit-identical across all 3 runs, strict JSON parity, ALL R5 controls PASS including new R5 controls for `.64` reg-pairs / dual-issue / bank conflicts).
3. Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s262-sass-everystate-verifier --lean-audit --scripts --safety-scan --include-host-hygiene --strict-ancestors` -> MUST `PASS` (`0` findings).
4. Verify zero stray `/tmp` dirs, zero `.lake`, zero `__pycache__`, zero `.pyc` inside `expedition/`.
5. Update `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, and append a concise remediation receipt to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
6. Close cleanly (`SOP-17`): `post_message` (`<=8` lines / `<=1500 B`, `@coordinator [done]` with updated decl count, all `P1-1`+`P2-1..7` closed, `3x -I` hash, `audit-check PASS`, key SHAs) + `swarm_wait` in the same final turn.
