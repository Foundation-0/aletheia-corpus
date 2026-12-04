# Worker Brief: `brev-probe-scout` (Install User-Local `brev` CLI + Live Read-Only NVIDIA Brev `$100` Probe)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first.
Zero local GPU usage. **HARD SPEND CAP: `$0.00`** (DO NOT launch/create/start any GPU instance!). STRICT SECRET HYGIENE: read `$HOME/Documents/aletheia/setup/chabi/brev.txt` strictly in-memory (`utf-8-sig`) in Python ONLY — NEVER echo, print, log, or put the API key on a shell command line (`subprocess.run([...])` with scrubbed output only; NEVER write key bytes or `~/.brev` credential contents to any report!).

## Task 1 — User-Local `brev` CLI Setup & Read-Only Login
1. Check if `brev` exists anywhere in `$HOME/.local/bin` or standard paths; if not, install the official NVIDIA Brev Linux CLI binary cleanly into `$HOME/.local/bin/brev` (zero `sudo`, user-local only — verify `brev --version` works cleanly!).
2. From Python (in-memory read of `$HOME/Documents/aletheia/setup/chabi/brev.txt`, stripping BOM/whitespace), run:
   `["brev", "login", "--api-key", key, "--org-id", "org-3MyopfBqwL8fPVGMJ6QyK2tQ6bf"]`
   Capture stdout/stderr and scrub any accidental token echo before inspecting. Confirm login succeeded and active org is `org-3MyopfBqwL8fPVGMJ6QyK2tQ6bf`!
3. Run strictly read-only discovery commands (`brev ls`, `brev org ls`, `brev search` or `brev instance-types` / whatever read-only GPU catalog commands `brev --help` exposes — **ZERO instance creation!**):
   - Enumerate available high-value GPU SKUs & hourly pricing: **`B200` / `GB200` / `H200` / `H100` / multi-GPU** + available providers/regions + Launchables / CUDA / Nsight Compute (`ncu`) suitability!
   - Also check `brev` credit/quota/org status if exposed via CLI.

## Task 2 — Map Unique, Non-Commodity Uses of NVIDIA Brev `$100` + Update `COMPUTE_CREDITS.md`
Follow the PI's strict principle: **ZERO commodity LLM inference on hackathon credits!**
Document the top rare, high-EV uses for NVIDIA Brev `$100` (e.g., dedicated `B200`/`H200` root SSH for real Blackwell `FP4`/`MXFP8` + `ncu` PTX/SASS counter verification of `holoemit` `compileToPTX_end_to_end_sound` + `wc-opti` R06 `D^* + gauge_free_bilinear + SIH-Col + BW_16^int + U_64` kernels, and persistent dedicated GPU host for live *Proof-Carrying Loom* `HALO` Dec-13 runs!).
Update `$HOME/Projects/expedition/cartography/COMPUTE_CREDITS.md` cleanly to add:
1. Live **NVIDIA Brev `$100`** entry (`brev.txt` pointer, org ID `org-3MyopfBqwL8fPVGMJ6QyK2tQ6bf` — note: verify org ID isn't flagged as a secret by `audit-check`; if flagged, redact/omit org ID and keep non-secret label only!), verified GPU catalog & hourly rates, `$0` spent.
2. Our newly locked **3-Tier Zero-Waste Pipeline** header:
   - **Tier 0 (`$0` Free Extraction):** `opencode/hy4-flash-free` (ZDR) & `hermes` `solar-mini4.5`
   - **Tier 1 (Paid Flat-Rate Subs — Deep Synthesis/Audits):** `gemini-4-neon-xhigh`, `hermes` `tencent/hy4` (`1M`), `qwen4-max`, `deepseek-v4-pro`, `grok-4.7`, `mistral-large-4-0`
   - **Tier 2 (Hackathon Credits — Rare Infra ONLY):** Baseten `$100` (Truss/Training/Sandboxes), Meta `$100` (`sam-3.1` + `Muse-Glimmer-30B` `ft-meta`, **exp Dec 9 15:00 PST**), NVIDIA Brev `$100` (dedicated `B200`/`H200` `ncu`/PTX/Blackwell), Nebius `$25` `B300`, Modal `H200`.

## Task 3 — Verify Hygiene & Deliver
1. Write full probe report to `$HOME/Projects/expedition/scratch/BREV_CAPABILITY_PROBE.md`.
2. Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/scratch/BREV_CAPABILITY_PROBE.md" --safety-scan --include-host-hygiene` AND on `$HOME/Projects/expedition/cartography/COMPUTE_CREDITS.md` (`0` findings, `0` secrets, `0` host paths!).

## Done Criteria & Handoff (`SOP-17`)
Post `<=8` lines (`<=1,500 B`) `[done]` to `@coordinator` with: `brev` CLI version + auth status, top available GPU SKUs & $/hr (`B200`/`H200`/`H100`, confirming `0` instances created / `$0.00` spent), best non-commodity Brev uses for HALO Dec 13, `COMPUTE_CREDITS.md` updated + `audit-check 0`, and `BREV_CAPABILITY_PROBE.md` SHA-256. End final turn with `post_message` + `swarm_wait`.
