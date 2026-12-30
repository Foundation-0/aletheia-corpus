# Vibe Flash Extract + Verify + Critique + math0 PR Shipper: Cloud U14 (90-T Exact 36-Wire Feynman `qcla_adder_10` Quantum Circuit Record)

Workspace: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/cloud_u14_quantum_tcount`
Source Report: `CLOUD_U14_REPORT.md` (41.6 KB)

## Part 1: Local Independent Extraction, Verification & Adversarial Critique
1. Read `CLOUD_U14_REPORT.md` in full and extract ALL verbatim Python verification scripts, exact QASM/Clifford+T circuit files, phase-polynomial / path-sum equivalence proofs, and Lean 4.37.1 source code into standalone files in the workspace.
2. **Independent Local 3× R4 Verification**: Run the extracted verifier locally under `-I -B`, `-I -O -B`, `-I -B -W error` (`PYTHONDONTWRITEBYTECODE=1`) confirming byte-identical SHA-256 outputs, exact functional equivalence (zero phase error, zero ancilla garbage!) of the **90-T `qcla_adder_10`** (and EVERY other T-count record in `CLOUD_U14_REPORT.md`), exact T-gate count, and full mutation rejection! (Law 4: exclude any claim lacking a self-contained verifiable circuit!)
3. **Independent Local Lean 4.37.1 Verification**: Build and verify any extracted Lean 4.37.1 proof via `host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc 'lake build && lake env leanchecker --fresh <Module>'` (`RC=0`, `0` sorry/admit/axiom/native_decide/unsafe).
4. Write `PINGPONG_CRITIQUE_U14.md` checking prior-art Feynman T-count benchmarks (Amy/Mosca/Heyfron/Campbell/Vandaele/etc.) and checking whether `meamy/feynman` or another public benchmark repo is a clean candidate for a future upstream PR (do NOT open 3rd-party PRs here — document cleanly).

## Part 2: Ship Verified PR to `Foundation-0/math0`
1. Clone `Foundation-0/math0` cleanly into `$HOME/.cache/pr_stage/math0-u14` (NEVER `/tmp`!). Create branch `feat/quantum-tcount-qcla-adder-exact`.
2. Stage ONLY locally verified deliverables into `studies/quantum-tcount-qcla-adder-exact/` (exclude `*.log`, `.lake/`, `lake-manifest.json`, `PINGPONG_CRITIQUE_U14.md`, `__pycache__`, `CLOUD_U14_REPORT.md`).
3. **Mandatory External Writing (`apros`, SOP-24)**: Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and write `README.md` + PR title/body in Raz's voice with ZERO em dashes (`—`), ZERO `@`-mentions, ZERO internal IDs (`Door *`, `META-*`, `CLOUD_*`, `U14`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`), ZERO `/home/<user>` paths, ZERO model/vendor/CLI names. Run `verify_apros_gate.py --dupes --strict` (`0` failures).
4. Re-verify Lean (`--pool lean --min-mem-gib 10`) on exact staged bytes if Lean exists, delete `.lake/` and `lake-manifest.json`, generate `SHA256SUMS`, commit, push, open PR on `Foundation-0/math0`, verify live PR `apros 0/0`, delete `$HOME/.cache/pr_stage/math0-u14`, and write `MATH0_U14_PR_RECEIPT.md`.
