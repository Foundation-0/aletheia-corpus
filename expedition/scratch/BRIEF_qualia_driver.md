# Brief: `qualia-driver` — Official Low-Load / Headless Qualia Agent Driver & Pre-Noon-ET Public Burn Setup

## Mandate
The user signed into Qualia (desktop app currently running & logged in) and asks:
*"ideally you would run the qualia agent, with minimal load on atheleion. can circumvent the desktop app entirely if that's better and possible. desktop app is now setup and logged in and ready to go, open right now but you can close it if you want to access from another route."*
Weekly Pro agent usage resets **today at noon ET (`2026-12-03 17:00 UTC`)**, and Qualia Pro also includes `25` compute credits/mo (`90d` rollover).

## Load Profile First
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`.

## Strict Rules (ZERO EXCEPTIONS)
- **DOCUMENTED, SANCTIONED ROUTES ONLY:** NEVER probe undocumented local endpoints, NEVER inspect/extract private tokens/cookies from Electron/keyring/browser storage, NEVER bypass any auth/sandbox/access control! Use ONLY officially documented Qualia / Quadrillion CLI, SDK, REST API, or headless flags.
- **ZERO PRIVATE CODE / ZERO SECRETS:** Qualia Pro has NO ZDR. NEVER send any private repo code (`wc-opti`, `wc-spec`, `halo-private`, `expedition`, `[REDACTED_EXCLUDED:peer_doc]`, keys, or host paths) to Qualia! Strictly **100% PUBLIC** tasks only (e.g., public Pure-`Init` Lean 4.36.0 `T2–T4` proof lemmas or public `whitecircle/halo@competition` math/roofline algebra).
- **H4 Policy (`SOP-11`):** Pin strictly **non-Claude** model (OpenAI/Gemini — NOT Claude, NOT Auto!).
- **DO NOT kill or close the user's running Qualia app** unless we confirm a documented official headless alternative works cleanly; keep CPU/RAM footprint minimal (`CUDA_VISIBLE_DEVICES=""`).

## Exact Steps
1. **Read Prior Reports & Official Docs:**
   - Read `$HOME/Projects/expedition/scratch/QUALIA_SETUP_REPORT.md` and `$HOME/Projects/expedition/scratch/QUALIA_APP_FIX.md`.
   - Check official Quadrillion / Qualia CLI & API documentation (`--help` on installed binaries under `~/.local/opt/qualia/` + `search_web` for official `quadrillion.ai` / `qualia` CLI, headless server, or REST API docs).
   - Measure current Aletheion RAM/CPU load of the running Qualia desktop app (`ps -eo pid,pcpu,pmem,rss,comm` filtered to `qualia|quadrillion`, bounded `<=10L`, zero secrets) so we can tell the user its exact footprint!
2. **Determine Sanctioned Automation Route:**
   - **Case A (Official Headless CLI / Documented Agent API available & ready now):**
     - Verify Privacy (*"Help improve our AI models"* OFF) & non-Claude model selection.
     - Run a tiny **1-task PUBLIC smoke test** (e.g., 1 self-contained Pure-`Init` Lean 4.36.0 theorem, `0` private code, `0` GPU credits) via the official headless route, verify the proof locally with `lean`, check whether closing the Electron GUI leaves the official headless route running with minimal load, and prepare a clean batch runner for pre-noon-ET public `T2–T4` Lean proof generation!
   - **Case B (Official Cloud API exists, requires user-generated API key from `app.quadrillion.ai` Settings):**
     - Document the exact official endpoint + 2-click URL where the user can generate an official API key (if it supports the Pro weekly agent allowance vs separate API billing — verify this distinction carefully!).
   - **Case C (Pro Weekly Agent Allowance is Strictly GUI / Browser Web App Only):**
     - Confirm honestly that the Pro weekly agent allowance is driven via the desktop app or `https://app.quadrillion.ai` (which has zero Electron backend overhead on Aletheion if the user closes the desktop app!).
     - Prepare a ready-to-run **PUBLIC Pure-`Init` Lean 4.36.0 `T2–T4` Burn Pack** at `$HOME/Projects/expedition/scratch/QUALIA_PUBLIC_BURN_PACK.md` (`0` private code, `0` internal IDs, `0` host paths, explicit `non-Claude` model instruction, copy-paste ready prompts whose outputs we can verify locally with `lean` + `R1–R5`!).
3. **Audit & Handoff (`SOP-17`):**
   - Save full, secret-free findings to `$HOME/Projects/expedition/scratch/QUALIA_DRIVER_RECEIPT.md`.
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/scratch/QUALIA_DRIVER_RECEIPT.md" --safety-scan --include-host-hygiene` (and on `QUALIA_PUBLIC_BURN_PACK.md` if created) — MUST PASS `0` findings!
   - Post `<=8`-line / `<=1,500 B` `[done]` summary to `@coordinator` with route verdict (`CASE_A_HEADLESS_LIVE` / `CASE_B_NEEDS_API_KEY` / `CASE_C_WEB_OR_GUI_ONLY`), exact Aletheion RAM/CPU footprint of desktop app, pre-noon-ET plan, and receipt path + SHA-256, then call `swarm_wait` in the same final turn!
