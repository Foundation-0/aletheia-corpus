# Pure-Neon Strike: Local Lean 4.36.0 Verification, SOP-27 Peel, and `Foundation-0/math0` PR for Causal-Reconstruction Saturation Theorem (`cloud5`)

## Strict Rules
- **Pure-Neon Local Execution:** Do NOT invoke external CLIs (`codex`, `vibe`, `hermes`, `claude`, `opencode`, `qwen`, `devin`, `muse`, `commandcode`). Use only your built-in tools, Python (`python3 -I -B`), and native Lean 4.36.0 (`$HOME/.local/bin/lean`, `$HOME/.local/bin/leanchecker`).
- **Zero Leaks & `apros` Prose:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing public `README.md`, `PR_BODY.md`, and `HEADLINER_ENTRY.json`. Zero `[REDACTED_SECRET:unix_home_path]` paths, zero internal IDs (`LPI-*`, `SOP-*`, `CS-*`, `EXP-*`, `cloud5`), zero model/CLI/vendor names, zero `Co-Authored-By` trailers. Author/committer: `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`.
- **Zero Bare Asserts (`R4`):** Verify 0 AST `Assert` nodes in Python and pass `3× R4` (`-I -B`, `-I -O -B`, `-I -B -W error`).

## Input
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud5_spectral_krein_physics/CLOUD_OUTPUT.md` (1,451 lines — contains the Lorentzian interval causal-reconstruction theorem $\Delta(k) = \min\{A+k, B\}$, 130 Pure-Init Lean 4.36.0 declarations, and exact Python oracle).
- Working output dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/cloud5_spectral_krein_physics/verified/`

## Tasks
1. **Extract & Kernel-Verify Locally:**
   - Extract the Lean 4.36.0 source code to `verified/LorentzianCausalReconstruction.lean` and Python oracle to `verified/verify_causal_reconstruction.py`.
   - Compile natively with `$HOME/.local/bin/lean -DwarningAsError=true` (generate `.olean`) and run `$HOME/.local/bin/leanchecker -v`! Fix any minor Lean 4.36.0 syntax friction ONLY without weakening any theorem statement (if a proof has a genuine gap, either prove it cleanly in Lean 4.36.0 or report `FALSIFIED`/`PARTIAL` honestly!).
   - Verify `#print axioms` for all public theorems lies strictly within `[propext, Classical.choice, Quot.sound]`, with 0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `unsafe`.
   - Run `3× R4` on `verified/verify_causal_reconstruction.py` (`-I -B`, `-I -O -B`, `-I -B -W error`) and confirm 0 AST `Assert` nodes and all negative controls rejected.
2. **Honest Novelty Audit & Quick SOP-27 Peel:**
   - Audit whether the main theorem $\Delta(k) = \min\{A+k, B\}$ and its exact error-and-erasure / minimum-redundancy inverse theorem are genuinely non-trivial and mathematically sound (zero vacuity, zero tautology).
   - Peel the core assumption(s) (SOP-27): write a crisp `verified/SOP27_PEEL.md` (identifying true bedrock vs any `FALSE_BEDROCK_SUSPECT` follow-up).
3. **Stage Clean `Foundation-0/math0` PR (ONLY IF VERIFIED_PASS; Do NOT Push):**
   - Clone `Foundation-0/math0` (`--depth 1`) to `/tmp/pr_math0_causal_recon`, create branch `feat/lorentzian-causal-reconstruction-saturation`.
   - Place verified Lean file, Python oracle, and `apros`-voiced `README.md` under `studies/lorentzian-causal-reconstruction/`.
   - Write `verified/PR_BODY.md` and `verified/HEADLINER_ENTRY.json` (valid JSON with `title`, `tex`, `text`, `evidence`, `url`, `problem` matching `math0#200` `site/records.json` `headliners.theorems` schema, `apros` prose, placeholder `url`).
   - Run a zero-leak grep across `/tmp/pr_math0_causal_recon/studies/lorentzian-causal-reconstruction/` + `verified/PR_BODY.md` + `verified/HEADLINER_ENTRY.json`.
   - Commit with `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`. Do NOT push.
4. **Finish Protocol (SOP-17):**
   - Write compact `verified/FINDINGS.md` (`<=30L`, verdict `VERIFIED_PASS`/`FALSIFIED`, exact theorem statements, SHA-256 hashes, `leanchecker -v` count, `3× R4` receipt, branch & commit SHA).
   - Call `post_message` (`<=8L`/`<=1500B` `[done]` with `FINDINGS.md` path + SHA-256 + verdict + commit SHA) AND `swarm_wait` in the same final turn.
