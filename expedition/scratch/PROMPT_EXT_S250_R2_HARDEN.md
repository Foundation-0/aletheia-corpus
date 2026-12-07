Harden `$HOME/Projects/expedition/track-s250-continuum-core-option2/` (pure mathematics & Lean 4.36.0 constructive continuum formalization — zero ML/RL/inference) to close ALL findings from `$HOME/Projects/expedition/verification/reports/AUDIT-S250-R1-PEER-A.md` and `$HOME/Projects/expedition/verification/reports/AUDIT-S250-R1-PEER-B.md`.

STRICT REQUIREMENTS:
1. Read `verification/reports/AUDIT-S250-R1-PEER-A.md` and `AUDIT-S250-R1-PEER-B.md` completely and resolve EVERY High (`H1`), Medium (`M1..M5`), and Low (`L1..L6`) finding cleanly:
   - Close H1 (`steklovCouplingInterval` sin/Maclaurin enclosure gap) with an exact, rigorously proved constructive rational enclosure in Lean 4.36.0 pure-Init!
   - Close M1..M5 (multi-step Markov lumpability beyond 1-step, non-vacuous non-Unit trajectories in ContinuumBridge, deduplicate verify vs gate drift, tighten scanner/decl checks, strengthen firewall proof beyond toy enum if appropriate while staying strictly `[propext, Quot.sound]` ONLY).
   - Close L1..L6 (clean LICENSE formatting/SPDX, remove any internal tracking IDs like `S243..S250`/`STRIKE-*`/`SOP-*`/`CS-*`, pin tag/provenance cleanly, zero raw home paths).
2. Lean constraints: `leanprover/lean4:v4.36.0`, `"packages": []`, ZERO Mathlib, ZERO `Classical.choice`, ZERO `sorry`, ZERO `native_decide`, ZERO `by_cases`, ZERO warnings. `lake build` MUST pass cleanly and live `VerifyAxioms.lean` MUST prove ALL exported public theorems depend ONLY on `[propext, Quot.sound]`.
3. Verification gates:
   - `python3 -I -B core/verify_continuum_core.py` (run 3x `-I -B`, byte-identical PASS, 0 `float`, 0 bare `assert`, all R5 negative controls killed).
   - `python3 -I -B core/test_continuum_core_r5.py` PASS.
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s250-continuum-core-option2 --safety-scan --lean-audit --allow-project-import ContinuumCore --scripts core/verify_continuum_core.py` -> 0 findings!
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate $HOME/Projects/expedition/track-s250-continuum-core-option2/core/continuum_core_gate.py --test-cmd "python3 -I -B test_continuum_core_r5.py" --max-mutants 0` -> 100% killed (0 survivors)!
4. Write a concise <=12-line receipt to `$HOME/Projects/expedition/scratch/EXT_S250_R2_HARDEN_RECEIPT.md` with theorem count, axiom breakdown, mutate score, audit-check verdict, and SHA-256 hashes of updated files (zero raw home paths).
