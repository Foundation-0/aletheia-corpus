# Assignment: Portal Excavation & Upstream PR Blueprint — kindelia/kindelia (Dec 05)

## Target Portal
- `https://github.com/kindelia/kindelia` (from the creator of Bend; explicitly inviting community contributions and PRs)

## Required Execution Steps (Aletheia Method Laws 1-5 + SOP-9/10/16/18/19/22b/23)
1. **License, Repo & Author-Graph Excavation (`SOP-9`, `SOP-10`, `SOP-23`):**
   - Check `gh api repos/kindelia/kindelia` (`isPrivate`, `license.spdx_id`, `default_branch`, `archived`, `pushed_at`, `open_issues_count`).
   - **HARD LEGAL GUARDRAIL:** Verify explicit OSI-approved license on `kindelia/kindelia` before inspecting/deriving anything; keep `Bend2` (`license: null`) STRICTLY QUARANTINED (never copy code from unlicensed repos!).
   - Enumerate ALL non-`main` branches, open PRs (`gh pr list -R kindelia/kindelia --state open --limit 50`), recent merged PRs/commits, open issues (`gh issue list -R kindelia/kindelia --state open --limit 50`, especially maintainer call-for-contributions / `CONTRIBUTING.md` / roadmap / bug reports), and `kindelia` org public repos (`SOP-10`).
2. **Codebase Architecture & Exact-Operator Interposition (`SOP-19`):**
   - Clone shallowly into `$HOME/.cache/aletheia-snaps/kindelia_scout/` (NEVER into `expedition/`!) to inspect architecture, Rust/C/CUDA/VM runtime, interaction-net / HVM / cryptographic / consensus / proof layers, test suite, and open issues. Clean up snapshot if large, or keep tiny `<50 MB` shallow clone cleanly outside `expedition/`.
   - Strip labels to raw primitives (Stage A -> Stage B) and run:
     `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "kindelia/kindelia" --text "<primitives>" --json`
     across all 7 pillars — specifically testing exact-operator bridges (zero vocabulary smuggling!) with:
     - `aletheia-frontier-specs` (`38/38 []` Pure-`Init` Lean `4.36.0`, `Tensor-Tile IC` spec, `127b DetReduce` deterministic reduction)
     - `Moissanite-Labs/sili-vertical` (zero-spill CUDA `sm_86`, C11 AVX2, ASan/UBSan parity)
     - `Bayt al-Ḥikma` (`SOP-16`, honest `NO_FORCED_BRIDGE` if none)
     - `cartography/operator_cards.json` (`tools/braid_matcher.py`)
3. **Top 3 Concrete `SOP-23` Upstream PR Targets (Do NOT Submit External PR Yet!):**
   - Identify up to 3 concrete, high-value, non-duplicate (verified against all open PRs & branches per `SOP-9`) upstream contribution targets that maintainers actually want:
     - e.g., real soundness/determinism/overflow/parser/VM bug with minimal failing test (`R5` counterexample), formal invariant or Lean/property test harness, SIMD/GPU/runtime performance bottleneck with exact parity proof, or explicitly requested issue/roadmap milestone.
   - For the #1 best target (if `kindelia/kindelia` has a clear OSI license and builds cleanly locally with Rust/cargo or existing toolchain), verify the exact repro locally in `$HOME/.cache/aletheia-snaps/kindelia_scout/` and record exact file:line, repro command, root cause, minimal patch strategy, and test oracle.
   - **DO NOT open any PR or post any issue comment on `kindelia/kindelia` yet** (`SOP-23` requires blinded audit `PASS` + PI review before external upstream submission).
4. **Ledgers, Blueprint & Clean Handoff:**
   - Save full analysis & PR Strike Blueprint to `$HOME/Projects/expedition/scratch/PORTAL_KINDELIA_PR_BLUEPRINT.md` (include `sha256sum`, license SPDX, branch/PR/issue inventory, interposition hits, and Top 3 ranked PR targets).
   - Append concise dated portal entry to `$HOME/Projects/expedition/cartography/frontier_portals.md` and preregistered Stage-1 experiment/PR strike entry to `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`.
   - Stay `<350K` context (`<=120L` slices, `PYTHONDONTWRITEBYTECODE=1`, 0 secrets/host-path leaks).
   - Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, blueprint path + SHA-256 + license + Top 3 PR targets + build/repro status) AND call `swarm_wait` in the same turn.
