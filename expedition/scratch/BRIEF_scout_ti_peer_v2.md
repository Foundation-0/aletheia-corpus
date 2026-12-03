# Brief: `scout-ti-peer-v2` — Fresh Peer Work Excavation on `Moissanite-Labs/transverse-interp` (Strictly Read-Only)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first (NEVER load from `publish/aletheia-corpus/`). Keep context `<250K`. Strict `H4`: ZERO Claude models/tools. CPU-only.

## Strict Isolation Rules
- **DO NOT touch `$HOME/Projects/transverse-interp`** (another worker is actively using that checkout on branch `feat/exp-ti-scale-01`!).
- Inspect `Moissanite-Labs/transverse-interp` strictly **READ-ONLY** via `gh` API / `gh pr view` / `gh pr diff` / `gh issue list` and/or an isolated temp clone in `$HOME/.cache/aletheia-snaps/ti_peer_v2/` (delete + `rmdir` before finishing!).
- **NEVER** comment on, edit, push to, or merge peer PRs (especially PR `#6`) or Issue `#2`!

## Mission
1. **Enumerate ALL fresh peer activity (`SOP-9`):**
   - Check ALL branches, ALL open & recently updated PRs (especially PR `#6`, any new PRs `#7+`, and new commits/comments since our previous excavation `$HOME/Projects/expedition/scratch/TI_PR6_EXCAVATION.md`), and ALL open issues (e.g. `#3`, `#4`, `#5`, `#7+`; read-only on `#2`).
2. **Deep Technical & Lean Verification:**
   - Diff every new file/commit (especially new Lean files, Gram-Schmidt / unnormalized `H_4` / `H_16` / simplex / Hadamard proofs or Python scripts!).
   - If new Lean files exist, compile them in the isolated temp dir with system Lean 4.36.0 (`lake build` / `lean` + `#print axioms` + `leanchecker --fresh` if feasible) to verify exact theorem inventory, axiom footprint (`Classical.choice`/`sorryAx`), and any subtle gaps or breakthroughs (Law 2 steelman before falsifying!).
3. **Cross-Pollination & Convergence Mapping (Law 5 — Exact Operators Only):**
   - Map every new exact operator / theorem onto:
     (a) **`Foundation-0/wc-opti`** (`OptiEquiv.lean`, `P2a` `FrozenBank`, `H_4`/`H_16` dyadic scaling, `P387 BW_16 <-> H_16`),
     (b) **`Foundation-0/wc-spec`** (`P4` Gauge-Whitened LoRA / `GaugeWhitenedActGRA`, Pure-`Init` Lean corpus, `AntiGoodhartGate`),
     (c) **`EXP-TI-SCALE-01`** (`W_white` & `Arm 3E` `Had.16.3` vs `Block-H4` at `14B-31B`),
     (d) **`EXP-P387-BW16-HAD16`** (`BW_16 = 2Z^16 + RM(1,4)` / `RM(2,4)` <-> unnormalized `H_16`!).
   - Flag concrete, actionable next steps for our teammates in `wc-opti` & `wc-spec` (`0` forced bridges!).
4. **Cleanup, Audit & Receipt:**
   - Delete temp clone `$HOME/.cache/aletheia-snaps/ti_peer_v2/` cleanly.
   - Write full report to `$HOME/Projects/expedition/scratch/TI_PEER_V2_EXCAVATION.md`.
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/scratch/TI_PEER_V2_EXCAVATION.md --safety-scan --include-host-hygiene` (`0` findings).
   - Close your final turn with `post_message` (`<=8L`, `<=1500 B`, `[done]`, exact new PRs/commits/Lean theorems/axioms/convergences + SHA-256) AND `swarm_wait(since=5882)` in the same turn.
