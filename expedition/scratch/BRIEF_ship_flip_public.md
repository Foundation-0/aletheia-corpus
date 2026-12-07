# Flip Private [BLINDED PASS] Repos Public — Mandatory `apros` + Full-History Hygiene Gate

You are a shipper worker (`$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md`).
PI has EXPLICITLY APPROVED flipping BOTH `[BLINDED PASS]` repositories public:
1. `Moissanite-Labs/sili-vertical` (`main @ d092a47bb4f4`)
2. `Foundation-0/aletheia-frontier-specs` (`main @ d0c4fb217ea6`)

**CRITICAL ISOLATION & SAFETY RULES:**
- Do NOT touch any working directory or branch used by Track 2B (`feat/track2b-v5-adapters` on `sili-vertical`) or `wc-*`! Work ONLY inside clean temporary clones under `/tmp/flip_pub_<repo>_$$` (delete before finishing so `WORK_CLONE_GONE=1`).
- **DO NOT flip a repo public until ALL hygiene checks below PASS 100%!**
- **MANDATORY `apros` GATE (SOP-24):** You MUST read `[REDACTED_SECRET:unix_home_path]/.gemini/config/skills/apros/SKILL.md` AND `[REDACTED_SECRET:unix_home_path]/.gemini/config/skills/apros/references/source-examples.md` FIRST and rewrite/polish all public-facing prose (`README.md`, public issue comments, repo descriptions) strictly in Raz's voice (`apros`).

## Step-by-Step Procedure (Per Repo)
1. **Clone `main` cleanly** into `/tmp/flip_pub_<repo>/` (check `gh repo view <owner>/<repo> --json isPrivate,defaultBranchRef,description`).
2. **Full-History & Issue Hygiene Audit (BEFORE flipping public!):**
   - Scan the ENTIRE git tree AND `git log --all -p` (plus all open/closed issues & comments via `gh issue list --state all` / `gh pr list --state all`) for:
     - Any secrets/tokens/keys (`chabi`, `LLM|`, `hf_`, `ghp_`, API keys, `.env`)
     - Any host paths (`[REDACTED_SECRET:unix_home_path]`, `/Users/`, local IPs, machine hostnames)
     - Any internal expedition IDs (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#45xx`, `#6xxx`, `gem-meridian`, swarm worker names, internal `scratch/` paths, `expedition/` paths)
     - Any weight blobs (`.safetensors`, `.slqw`, `.bin`, `.pt`, `.gguf`), ELF binaries, or `__pycache__`
   - Check `aletheia audit-check <clone_dir> --safety-scan --include-host-hygiene` (via `PYTHONPATH=[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check ...`).
   - **Important check on `sili-vertical`:** Verify whether `feat/track2b-v5-adapters` branch exists on remote GitHub — do NOT delete or modify `feat/track2b-v5-adapters`! ONLY inspect if `feat/track2b-v5-adapters` contains any secrets/host paths; if it DOES contain internal IDs or host paths, STOP on `sili-vertical` and report exact blockers instead of leaking them!
   - **Important check on git history & Issues:**
     - If an existing GitHub Issue (e.g., `sili-vertical #1` Breakthrough Tracker) contains internal IDs (`#6519`, `SOP-11b`, `AUDIT_*`, swarm/worker names, host paths), edit/sanitize those issue body/comments using `apros`-polished public-clean text (or close/clean) BEFORE flipping public!
     - If `git log --all` on `main` (or another remote branch) contains ANY secret or `[REDACTED_SECRET:unix_home_path]` path or raw internal swarm/worker chatter that cannot be fixed by a top commit alone, STOP for that repo and report the exact commits so we decide cleanly whether to squash/clean history first — NEVER expose leaks!
     - If history is clean of secrets/host paths and only README/docs need `apros` polish + stripping any internal IDs in `HEAD`, proceed cleanly.
3. **Mandatory `apros` External-Writing Pass (SOP-24):**
   - Polish `README.md` (and any public-facing doc files) on `main` following `apros`: Raz's voice, dense causal connections, honest scope/limits, British spelling where natural, zero stock AI intros, zero internal IDs (`Track 2A`, `SOP-*`, `AUDIT-*`, `KG-*`, `#6519`, etc.), honest `53,216×` vs pure-Python / `1.96×` vs C11 AVX2 / `79.68×` E2E (`11.952 tok/s`, `6.989 GiB` VRAM, `18/18` zero-spill `sm_86`, `17/17 []` Lean `4.36.0`) framing on `sili-vertical`, and honest `38/38 []` Pure-`Init` Lean `4.36.0` framing on `aletheia-frontier-specs`.
   - Re-verify `audit-check --safety-scan --include-host-hygiene`, `3x -I` on Python tests if any touched, and `git diff` cleanliness.
   - Commit & push to `main` (standalone `git -C ... push` commands).
4. **Flip Public & Verify:**
   - Check `gh api repos/<owner>/<repo>/code-scanning/default-setup` (per SOP-14, no duplicate CodeQL issues).
   - Run standalone `gh repo edit <owner>/<repo> --visibility public --accept-visibility-change-consequences`.
   - Also set a concise `apros`-written repo description (`gh repo edit <owner>/<repo> --description "..."`) if currently blank or containing internal IDs.
   - Verify `gh repo view <owner>/<repo> --json isPrivate,url,description,defaultBranchRef` confirms `isPrivate: false` and live HEAD SHA!
5. **Cleanup & Receipt:**
   - Remove `/tmp/flip_pub_*` (`WORK_CLONE_GONE=1`).
   - Write receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FLIP_PUBLIC_RECEIPT_DEC05.md` with exact live URLs, commit SHAs, hygiene scan results, and any blocked repo if a history leak was found.
   - Post `<=8L / <=1,500 B` `[done]` message via `post_message` and immediately call `swarm_wait`. Zero `tool_calls=[]`!
