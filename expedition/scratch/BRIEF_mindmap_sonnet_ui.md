# Brief: `mindmap-sonnet-ui` — Interactive 4K Mindmap Executive Overview via Claude Sonnet 5.5 (Default CLI)

## Mission
The PI requested:
> "please have a claude (sonnet 5.5 - as already set to default) worker put up a mindmap style overview on the main screen of where we stand overall, both on the white circle hackathon (project execution, reminaing credits, our work's merit compared to the rubric i gave you, etc.) and in general with our work under moissanite-labs and foundation-0"

Your job:
1. Gather 100% verified, up-to-date executive data from our disk receipts, exact HALO judging rubric, compute credits ledger, and `Moissanite-Labs` / `Foundation-0` portfolio summaries into ONE clean executive JSON file (`$HOME/Projects/expedition/scratch/MINDMAP_EXECUTIVE_DATA_DEC11.json`).
2. Invoke **`claude` CLI** (`[REDACTED_SECRET:unix_home_path]/.local/share/mise/command-wrappers/bin/claude`, which ALREADY has `"model": "sonnet"` = Claude Sonnet 5.5 set as default in `~/.claude/settings.json`) to design and build a **world-class, self-contained, zero-CDN interactive 4K HTML/SVG/JS mindmap** at `$HOME/Projects/expedition/scratch/executive_mindmap_dec11.html`.
3. Verify the HTML/JS renders cleanly with zero runtime/syntax errors, and **open it visibly on the MAIN screen (`eDP-1`, `3840x2160`, active workspace `ws=3`)** via Chromium app mode — verifying via `hyprctl clients -j` that the window is actually mapped on `eDP-1` (NOT `DP-3` ScreenPad Plus!).

## Hard Constraints & Hygiene
1. **`H4` Clean Separation:** Pass Claude ONLY the high-level executive dashboard JSON (`MINDMAP_EXECUTIVE_DATA_DEC11.json`: project status, benchmark metrics, rubric assessment, credit balances, repo summaries, cross-org connections). NEVER pass raw RL training scripts, raw Triton/CUDA/quant kernel source files, `chabi/*`, `.env`, API keys, or secrets to Claude!
2. **Authentic Claude Sonnet 5.5 Authorship:** Run `claude` CLI using the PI's default `"model": "sonnet"` (verify model used via `--output-format json` or stream-json `modelUsage` and log exact model name in the receipt!). Do NOT pass `--model opus` or override the default `sonnet` setting unless needed to confirm `sonnet`. If `claude` CLI errors out, diagnose & fix cleanly (check CLI flags with `claude --help` first!) — NEVER fake Claude authorship.
3. **`$0` GPU, `K-06` RAM Safe:** Local RAM is `~3.8 GiB` free; do NOT launch heavy processes or edit any `~/.config/` files. Keep Chromium lightweight (`--app=file://...`).
4. **Honest Law-4 Accuracy:** Every single metric, credit balance, PR/branch status, rubric score, and caveat MUST come verbatim from primary receipts on disk (zero fabricated numbers, zero hidden caveats — include honest notes like `opt-gemma` judged `1.000x`, `ft-gemma` `HOLD_130`, `Hone H14a` falsified, `MC-05` falsified, `Opp A` analytic `measured_live_experiment=false`, and the 2 remaining PI gates for HALO before `2026-12-13 23:59 PT`!).

## Step 1 — Gather Verified Executive Data (`MINDMAP_EXECUTIVE_DATA_DEC11.json`)
Read the relevant primary sources on disk (bounded slices / targeted `rg`):
1. **Exact HALO Judging Rubric & Rules:** Search `$HOME/Projects/expedition/cartography/`, `$HOME/Projects/wc-showcase/`, `$HOME/Projects/wc-spec/`, `$HOME/Projects/wc-opti/`, and `$HOME/Projects/halo-private/` for the exact White Circle / HALO hackathon judging rubric, scoring weights, track weights, bonus criteria, and submission requirements (including acceptance date / Terms §5.1f / social post / writeup / reproducibility requirements).
2. **Exact HALO Execution Status:** Read:
   - `$HOME/Projects/expedition/scratch/FINDINGS_HALO_WAVE2_DEPLOY_DEC11.md`
   - `$HOME/Projects/expedition/scratch/FINDINGS_SPRINT_OPT_GPU_OFFICIAL_DEC10.md`
   - `$HOME/Projects/expedition/scratch/FINDINGS_SPRINT_OPT_GEMMA_OFFICIAL_DEC10.md`
   - `$HOME/Projects/expedition/scratch/FINDINGS_SPRINT_FT_V131_DEC11.md`
   - `$HOME/Projects/expedition/scratch/FINDINGS_WC_SHOWCASE_CHRONICLER_DEC10.md`
   - `$HOME/Projects/wc-showcase/data/dec10_sprint.json` (summary fields)
   - `$HOME/Projects/expedition/scratch/HALO_X_POSTS_DRAFT.md`
3. **Exact Compute Credits & Expiry Radar:** Read `$HOME/Projects/expedition/cartography/COMPUTE_CREDITS.md` plus exact Wave-1 Modal spend (`$108.22` spent / `~$4.37` left), HF Jobs (`~$121.14` left after Hone Scale-1 `$13.43` + Scale-2 `$12.98`), Brev (`~$85.53`), Baseten (`~$99.99`), Nebius (`$25` AI Cloud + `$117.98` Token Factory), Daytona (`$300` sponsor credit awaiting key), Meta (lapsed).
4. **Exact `Moissanite-Labs` & `Foundation-0` Overall Portfolio:** Read:
   - `$HOME/Projects/expedition/scratch/PORTFOLIO_TRIAD_FUSION_MAP_DEC11.md` (summary/repo counts)
   - `$HOME/Projects/expedition/scratch/FINDINGS_HONE_SCALE2_DEC10.md`
   - `$HOME/Projects/expedition/scratch/FINDINGS_CLEANROOM_C11_PORTS_DEC11.md`
   - `$HOME/Projects/expedition/scratch/FINDINGS_CLEANROOM_GPU_PORTS_DEC11.md`
   - `$HOME/Projects/expedition/scratch/FINDINGS_BRAID_ENGINE_DEC11.md`
   - `$HOME/Projects/expedition/scratch/FINDINGS_CORE_INIT_AND_FIXES_DEC11.md`
   - `$HOME/Projects/expedition/scratch/FINDINGS_ALPHAXIV_PULSE2_DEC11.md`
   - `$HOME/Projects/expedition/scratch/FINDINGS_KAIZEN_CYCLE31_DEC11.md`
   - `$HOME/Projects/expedition/cartography/MODULAR_STACK_ROADMAP.md`
5. Assemble `$HOME/Projects/expedition/scratch/MINDMAP_EXECUTIVE_DATA_DEC11.json` containing:
   - `meta` (timestamp, HALO deadline `2026-12-13T23:59:00-08:00`, top-line KPIs)
   - `halo`: `execution_tracks` (all 9 branches + HF Space v2 + `wc-showcase#5`), `rubric_assessment` (exact rubric criteria quoted/mapped from our files, our verified evidence per criterion, honest rating & remaining risk/caveats), `remaining_gates` (exact 2 PI gates before public push), `dec14_locked_ports` (competitive lock note)
   - `credits`: every provider, balance/spent/expiry/status, and ranked post-Dec-13 deployment plan
   - `moissanite_labs`: org count (`46` public repos) + flagship nodes (`hone`, `siliquant` + `pc-wsc`, `silikernels`, `holosphere`/`siliqwen`/`sililoop`/`silisense`, plus sibling `siliconcordat/weft`) with exact verified numbers & caveats
   - `foundation_0`: org count (`55+` public repos) + flagship nodes (`braid`, `core-init`, `verge`, `math0`, `continuum`, `point-charges` & `incentre-lattices`, `optifab`, `bayt-al-hikma`, `aletheia-corpus` private Pass `#132`) + AlphaXiv Pulse 2 (`P558–P562`) Lock×Key frontier
   - `braid_cross_links`: non-DAG cross-branch convergence links (e.g., `D4/E8 + P558 <-> Hone-0`; `Wishart H+aI <-> Hone H7-LM <-> HALO 30B GI-4 <-> P559`; `P11 + P561 <-> Hone H8`; `Verge M9 + P560/P562 <-> CoreInit & Foundation-0`; `HALO C11/GPU <-> Hone/Weft/SiliKernels/SiliQuant [Dec-14 Lock]`).

## Step 2 — Author the Interactive 4K Mindmap via Claude Sonnet 5.5 CLI
Invoke `[REDACTED_SECRET:unix_home_path]/.local/share/mise/command-wrappers/bin/claude` (leaving its default `"model": "sonnet"` untouched!) to read `$HOME/Projects/expedition/scratch/MINDMAP_EXECUTIVE_DATA_DEC11.json` and write `$HOME/Projects/expedition/scratch/executive_mindmap_dec11.html`.
Require Claude Sonnet 5.5 to deliver an **extraordinary, publication-grade interactive mindmap** tailored specifically for a **4K (`3840x2160`) dark desktop display**:
- **100% self-contained single HTML file** (zero external CDN scripts/fonts — crisp system monospace + geometric sans typography, inline SVG + JS, instant offline load).
- **True Radial / Organic Mindmap Layout (NOT a boring table or static list!):**
  - Central luminous core node (`EXPEDITION OVERVIEW · DEC 11, 2026` with live JS countdown timer to `Dec 13, 2026 23:59 PT`).
  - Four distinct color-coded primary radial quadrants with curved Bézier branches and collapsible child/grandchild nodes:
    1. **White Circle Hackathon (`HALO`)** — Emerald/Amber accent: Execution (9 tracks), **Rubric Merit Breakdown** (visual scorecard nodes directly mapped to the exact rubric criteria!), and pulsing **2 PI Action Gates**.
    2. **Compute Credits & Grant Burn** — Cyan/Teal accent: Proportional visual balance/burn meters, expiry countdown pills, and post-Dec-13 allocation plan.
    3. **`Moissanite-Labs` (`46` repos + `Weft`)** — Violet/Magenta accent: `Hone-0`, `SiliQuant/PC-WSC`, `SiliKernels`, `Weft`, `HoloSphere/SiliLoop/SiliSense`, Dec-14 competitive-lock badges.
    4. **`Foundation-0` (`55+` repos + Modular Stack)** — Gold/Amber-Blue accent: `Braid` (`v0.2`), `CoreInit`, `Verge`, `Math0/Continuum`, `Incentre/Point-Charges`, `OptiFab`, `Bayt al-Ḥikma`, `AlphaXiv P558–P562`.
  - **Toggleable Braided Cross-Links Overlay:** Animated/dashed curved cross-quadrant arcs showing our non-DAG Borromean & Lock×Key bridges across the mindmap (honoring `Foundation-0/braid`!).
- **Rich, Responsive Interaction:**
  - Smooth pan & zoom (drag canvas, scroll wheel zoom, keyboard shortcuts `0` Fit All, `1` HALO, `2` Rubric, `3` Credits, `4` Moissanite-Labs, `5` Foundation-0, `B` Toggle Braids, `/` Search).
  - Top sleek floating HUD bar with live HALO deadline countdown, quick-focus view buttons, search box, `Expand All / Collapse` toggle, and `Rubric Scorecard` quick-drawer toggle.
  - Clicking ANY node highlights its lineage + braided cross-links and opens a crisp **Right Slide-Over Inspector Panel** with full verified numbers, rubric evidence, honest caveats/falsifications, SHA-256 / repo references, and immediate next steps.
  - Zero overlapping node labels at default `Fit All` zoom on `3840x2160` (and clean zoom/pan scaling for any window size!).

## Step 3 — Validate Rendering & Put Up on Main Screen (`eDP-1`)
1. Run an automated JS syntax check (extract `<script>` blocks and parse with `node --check` if available or Chromium `--headless --dump-dom` + console error check) to guarantee **0 JS syntax/runtime errors** and non-empty SVG node rendering.
2. Open the mindmap on the **MAIN screen (`eDP-1`, `3840x2160`, active workspace `ws=3`)** in Chromium app mode:
   - Check current active workspace on `eDP-1` via `hyprctl monitors -j` (it was `ws=3`).
   - Launch Chromium onto `eDP-1`'s active workspace cleanly using `hyprctl dispatch exec "[monitor eDP-1; workspace <eDP1_ws> silent] chromium --app=file://[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/executive_mindmap_dec11.html --new-window --user-data-dir=/tmp/mindmap-chromium-profile"` (use `silent` or focus `eDP-1` cleanly so the window definitely lands on `eDP-1`, and if Hyprland places it elsewhere, explicitly move it with `hyprctl dispatch movetoworkspacesilent <eDP1_ws>,address:<addr>`!).
   - Verify via `hyprctl clients -j` that the Chromium window with title containing `Expedition` / `Mindmap` is **open, mapped, and located on monitor `0` (`eDP-1`)**!
   - Also optionally take a quick headless Chromium screenshot OR check layout bounds so we are 100% sure nothing is blank or clipped.

## Step 4 — Receipt & Report
1. Write a compact `<=25L` findings receipt at `$HOME/Projects/expedition/scratch/FINDINGS_MINDMAP_SONNET_UI_DEC11.md` containing:
   - Exact Claude CLI model string verified (`claude-sonnet-5-5*`), HTML file path + byte size + SHA-256, executive JSON path + SHA-256,
   - Confirmation that the Chromium window is live on `eDP-1` (`monitor=0`, exact `workspace`, `size`, `at` coords, `title`),
   - Summary of the exact HALO rubric findings & honest merit score included in the mindmap.
2. Final turn: `post_message` (`<=8L / <=1,500 B` `[done]` with file path, SHA-256, Claude model verified, `eDP-1` window verification, and rubric highlight) + `swarm_wait`.
