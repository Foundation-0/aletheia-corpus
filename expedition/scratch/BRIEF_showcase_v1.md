# Brief: `showcase-v1` — Build `Foundation-0/wc-showcase` (`isPrivate=true`) via `claude-opus-5-5` (Pure UI/UX & Interactive Scientific Showcase)

## Mandate
The PI wants **Claude (`claude-opus-5-5`, `--effort high`)** to design, build, and maintain an unforgettable **interactive scientific showcase website** for our HALO competition work (`Foundation-0/wc-opti` + `Foundation-0/wc-spec`) — serving BOTH as a live visual dashboard for teammates right now AND a judge-impressing submission showcase at cutoff (`Dec 10 22:59 UTC`)!

## Load Profiles First
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md`.

## Strict `H4` & Privacy Boundaries (ZERO EXCEPTIONS)
1. **STRICT `H4` SEPARATION:**
   - **YOU (Gemini)** write `scripts/sync_metrics.py` (`3x python3 -I -B`) and generate `data/metrics.json` by reading ONLY the committed verified JSON results & reports in `$HOME/Projects/wc-opti` and `$HOME/Projects/wc-spec` (`experiments/*/results.json`, `docs/SYNTHESIS_ROADMAP.md`, `lean/OptiEquiv.lean` theorem list, `14/14` anti-cheat table).
   - **CLAUDE (`claude-opus-5-5 --effort high`)** operates STRICTLY inside `$HOME/Projects/wc-showcase` on **pure frontend UI/UX, visual design, typography, animations, and interactive SVG/Canvas data visualization** consuming `data/metrics.json` ONLY! Claude must NEVER touch, read, author, or audit ML/RL/quant/inference Python/Triton code!
2. **PRIVATE REPO FIRST (`isPrivate == true`):**
   - Create **`Foundation-0/wc-showcase`** as **`--private`** (`gh repo create Foundation-0/wc-showcase --private ...`, standalone `gh` command; verify `isPrivate == true` BEFORE pushing!). Zero public exposure of our pre-cutoff competition ideas until the user explicitly flips it public for submission!
3. **ZERO Internal IDs / Secrets / Host Paths / Fabricated Numbers:**
   - Strip ALL `Track S*`, `EXP-Q*`, `SOP-*`, `CS-*`, `AUDIT-*`, `[REDACTED_EXCLUDED:peer_doc]`, `#5xxx`, `[REDACTED_SECRET:unix_home_path]`, API keys, and Modal/Nebius credentials!
   - **EVERY SINGLE NUMBER** displayed on the site MUST load dynamically from `data/metrics.json` (traceable to exact committed `results.json` SHAs & commit hashes!) — ZERO hardcoded fake numbers!
   - CPU-only (`CUDA_VISIBLE_DEVICES=""`), `PYTHONDONTWRITEBYTECODE=1`.

## Exact Architecture & Design Bar (`$HOME/Projects/wc-showcase`)
1. **Data Pipeline (Gemini-authored, `3x -I -B` deterministic):**
   - `scripts/sync_metrics.py`: Reads committed verified data from `$HOME/Projects/wc-opti` (`main@6000a0313885`: Day-1 `1.1153x`, Day-2 **`3,564.00 tok/s` `1.3004x` (`+30.04%`), `-25.00 GiB` VRAM, `-21.96%` NVML J/step, `P2a 6.011x` NVFP4, `P2b 2.13–2.49x` Triton, `P3 1.709x` GRPO tree, `P1 1.654x`/`8,521 rows/s` CPU16, `14/14` Pure-`Init` Lean `OptiEquiv.lean`**, exact parity deltas & honest `NO_FORCED_BRIDGE` walls) and `$HOME/Projects/wc-spec` (`main@4cdc08808ba1`: `120`-theorem Lean 4.36.0 eval `0/120 -> 1/120 -> 4/120` `4.0x`, `14/14` R1–R5 anti-cheat = `0.0%` false-pass, `P4` `QR=6.60e-8` & `57.6x` BF16 NS leak cut, `P5` `640` live `R_lex` rollouts + `91` server-free `OfflineGRPO` steps + Riccati `K=2` `60%` saved, honest `200/475` `unknown_identifier` 4B bottleneck motivating `14B–32B` scale-up!) → writes clean, schema-versioned `data/metrics.json` + SHA-256 receipt.
   - Verify `3x python3 -I -B scripts/sync_metrics.py --check` bit-identical!
2. **Frontend Design & Build (Native `claude` CLI — `claude-opus-5-5 --effort high`):**
   - Invoke native `claude -p --model claude-opus-5-5 --effort high` (check `claude --help` first for exact non-interactive write flags, e.g., `--allowedTools Read,Write,Edit,Glob,Grep` — NO Bash needed or minimal static verification, working strictly inside `$HOME/Projects/wc-showcase`!).
   - **Zero-build-friction Static Showcase (`index.html` + modular `assets/css/` + `assets/js/` — works BOTH via direct `python3 -m http.server` AND 1-click GitHub Pages with ZERO npm/webpack fragility!):**
     - **Aesthetic Direction:** High-craft **scientific precision telemetry** (dark obsidian-slate canvas, subtle fine grid, crisp monospace numerical readouts + refined editorial serif/sans pairing, phosphor-emerald/amber/cyan semantic accents — NOT generic purple SaaS gradients!).
     - **6 Interactive Sections Driven Live from `data/metrics.json`:**
       1. **Hero & Executive Scoreboard:** Animated counters for `+30.04%` E2E H200 throughput, `-25.00 GiB` VRAM, `-21.96%` NVML Energy, `6.01×` NVFP4 `FrozenBank`, `4.0×` Lean 4.36.0 `OfflineGRPO` jump, `14/14` Pure-`Init` Lean theorems, `0.0%` anti-cheat false-pass, total cloud spend (`$4.50`), with instant toggle between **Judge View** and **Team Live View**!
       2. **Interactive `HALO ⊗ SiliStack` Synthesis Topology (Animated SVG):** Clickable nodes for `P1`, `P2a`, `P2b`, `P3` (bridge connecting `opt` ↔ `ft`!), `P4`, `P5` showing exact mathematical invariants, speedups, parity deltas, and clickable **Honest Obstructions (`NO_FORCED_BRIDGE`)** drawer!
       3. **Track 1 (`wc-opti`) H200 Waterfall & Energy Charts:** Interactive SVG charts comparing Baseline → Round 1 → Round 2 (`8192×1`, `1024×1`, `P1/P2a/P2b/P3` kernel waterfall, VRAM alloc/reserved, NVML `tok/J` & `J/step`), with exact `dLoss` parity badges & commit links!
       4. **Track 2 (`wc-spec`) Formal Lean 4.36.0 Lab:** Interactive Progression Chart (`ZS 0/120 → SFT 1/120 → OfflineGRPO+P4 4/120`), Behavioral Phase-Shift Matrix (`sorry/Mathlib/prose → 0`, `omega 0→86`, `200/475 unknown_identifier` scaling rationale), **`14/14` Anti-Cheat R1–R5 Interactive Matrix**, and `P4`/`P5` telemetry (`QR=6.60e-8`, `57.6×` BF16 leak fix, `60%` Riccati savings)!
       5. **Formal Verification & Reproducibility Ledger (`weft-loom` Standard):** Interactive table of all committed experimental rounds (`experiments/round_*/`), `OptiEquiv.lean` `14/14` kernel-checked theorems, exact `verify.py` commands, and `payload_sha256` verification badges!
       6. **Teammate Live Workspace & Next Milestones:** Live cards linking `Foundation-0/wc-opti` & `Foundation-0/wc-spec` repos/issues + active `14B–32B` Scale-Up & `PocketRL ActGRA` queue + clear 1-command `scripts/sync_metrics.py` update workflow!
3. **Verification & Quality Gates:**
   - Validate HTML/CSS/JS syntax cleanly, verify `data/metrics.json` loads cleanly via a quick local HTTP smoke test (headless check or curl + JS syntax `node --check` on every `.js` file, zero orphans, zero external broken links!), confirm EVERY displayed metric traces directly to `data/metrics.json`.
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/wc-showcase" --safety-scan --include-host-hygiene` (MUST PASS `0` findings!).
4. **Push & Team Signpost:**
   - Create private repo `Foundation-0/wc-showcase` (`isPrivate == true` verified!), push `main` (standalone `git push`).
   - Post a crisp 3-line pointer on `Foundation-0/wc-opti#1` and `Foundation-0/wc-spec#1` linking `https://github.com/Foundation-0/wc-showcase` + how to preview locally (`python3 -m http.server`) and refresh via `scripts/sync_metrics.py`.
   - Save full receipt to `$HOME/Projects/expedition/scratch/WC_SHOWCASE_V1_RECEIPT.md` (commit SHA, `claude` model/version provenance, file list, JS/HTML/audit-check gates, `sha256sum`) and append 1 concise line to `verification/AUDIT_LOG.md`.
   - Post `<=8`-line / `<=1,500 B` `[done]` summary to `@coordinator` with repo URL, commit SHA, preview command, and receipt path + SHA-256, then call `swarm_wait` in the same final turn!
