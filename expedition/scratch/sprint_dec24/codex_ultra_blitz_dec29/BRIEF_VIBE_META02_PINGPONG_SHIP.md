# Vibe Flash Ping-Pong Critic + math0 PR Shipper: Quantum Holonomy & Zero-Distance-Loss Bilayer qLDPC Codes (`META-02`)

Workspace: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/meta02_quantum_holonomy_circuit_braid`

## Part 1: Mistral-5-Flash Adversarial Ping-Pong Critique (write BEFORE PR packaging)
Read `META02_QUANTUM_HOLONOMY_CIRCUIT_BRAID_REPORT.md`, `QuantumHolonomyCircuitLaw.lean`, and the Python verification files in the workspace.
Write `PINGPONG_CRITIQUE_META02.md` (concise, exact, adversarial) covering:
1. **Exactness & Circuit-Distance Audit**:
   - Verify all 5 zero-distance-loss bilayer (`thickness=2`) constructions (`[[672,12,12]]` $d_{\text{circ}}=12$ depth 6; `[[840,12,14]]` $d_{\text{circ}}=14$ depth 6; `[[1092,16,13]]` $d_{\text{circ}}=13$ depth 6; `[[1638,16,13]]` $d_{\text{circ}}=13$ depth 5; plus the 5th example), the hook-holonomy criterion, `5,212` boundary-hook witnesses, restricted flagged-CSE bound, and `QuantumHolonomyCircuitLaw.lean` (40 pure-`Init` Lean 4.37.1 theorems).
   - Check the exact cross-check against `META-06`'s sharp `672`-data-qubit cyclic-product lower bound!
2. **Unitary Foundation qLDPC Challenge Assessment**:
   - Check whether any of these codes (or `Door 71`'s `[[132, 2, 14]]` $d_{\text{circ}}=12$ depth 5) cleanly fit `unitaryfoundation/qldpc-challenge` submission rules & parameter tracks (note: do NOT open 3rd-party PRs in this task — just specify exact eligibility + noise-model simulation gaps if any).
3. **Surgical Round-2 Amplification Targets (Escaping the `672`-Qubit Cyclic-Product Wall)**:
   - Given that `n=672` is sharp inside cyclic products, give the exact non-Abelian / metacyclic / twisted-lift ansatz (connecting `Door 74` vertex-symmetric Cayley graphs + `META-07` weighing-support Ramanujan Cayley graphs) most likely to hit $n \le 288, k \ge 12, d_{\text{circ}} \ge 12$, depth $\le 6$, thickness `2`!

## Part 2: Ship Verified PR to `Foundation-0/math0`
1. Clone `Foundation-0/math0` cleanly into `$HOME/.cache/pr_stage/math0-meta02` (NEVER `/tmp`!). Create branch `feat/quantum-holonomy-circuit-qldpc`.
2. Inspect existing `studies/` layout in `Foundation-0/math0` and stage ONLY clean study files into `studies/quantum-holonomy-circuit-qldpc/` (include `QuantumHolonomyCircuitLaw.lean`, verification scripts, certificate/witness files, `lakefile.lean`, `lean-toolchain`, `SHA256SUMS`, clean `README.md`; exclude `*.log`, `*.olean`, `.lake/`, `lake-manifest.json`, `PINGPONG_CRITIQUE_META02.md`, `__pycache__`).
3. **Mandatory External Writing (`apros`, SOP-24)**: Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and write `README.md` + PR title/body in Raz's voice with ZERO em dashes (`—`), ZERO `@`-mentions, ZERO internal IDs (`Door *`, `META-*`, `CLOUD_*`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`), ZERO `/home/<user>` paths, ZERO model/vendor/CLI names. Run `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/verify_apros_gate.py" --dupes --strict <files>` and confirm `0` failures! Scrub any internal IDs/host paths inside committed comments/docs (re-verify after edits!).
4. **3× R4 Parity + Lean 4.37.1 Verification (on exact committed bytes)**:
   - Run exact Python verification under `-I -B`, `-I -O -B`, `-I -B -W error` (1 pass each mode).
   - Run Lean build & fresh kernel replay via:
     `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc 'lake build && lake env leanchecker --fresh QuantumHolonomyCircuitLaw'`
     (`RC=0`, `0` sorry/admit/axiom/native_decide/unsafe). Delete `.lake/` and `lake-manifest.json` before `git add`.
   - Regenerate & verify `SHA256SUMS`.
5. Push branch, open PR via `gh pr create --repo Foundation-0/math0`, verify live PR title/body with `verify_apros_gate.py --dupes --strict` (`0` failures), confirm `headRefOid` matches local HEAD, delete `$HOME/.cache/pr_stage/math0-meta02`, and write `MATH0_META02_PR_RECEIPT.md` in the workspace.
