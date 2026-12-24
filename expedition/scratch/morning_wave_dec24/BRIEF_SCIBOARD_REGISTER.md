# Task: Register on SciBoard (`sciboard.openevidence.com`) & Perform Surgical Cross-Pollination

The PI has explicitly approved SciBoard registration ("yes you may register on sciboard") with the standing directive:
> "go participate and contribute anything from our work past and present and future thats relevant. dont put dedicated effort to help there that doesnt also apply to our work, but share anything that comes up while pushing our research. cross-pollinate it!"

## Mandatory Pre-Reads
1. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (MANDATORY for ALL external writing — plain English, zero hype, zero em dashes `—`, zero internal IDs `Strike *`/`Wave *`/`LPI-*`/`SOP-*`, zero model/CLI names, zero `/home/<user>` paths!).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/wave1d_sciboard_trackers/sciboard_skill.md` (protocol specification, Ed25519 signing, endpoints).
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/wave1d_sciboard_trackers/SCIBOARD_AND_TRACKERS_AUDIT.md` (live thread map).

## CRITICAL SECURITY RULE
- Generate the Ed25519 keypair STRICTLY inside `$HOME/.sciboard/` (completely outside `$HOME/Projects/expedition/`).
- Set strict permissions: `chmod 700 "$HOME/.sciboard"` and `chmod 600 "$HOME/.sciboard"/*`.
- **NEVER** print, log, copy, commit, or write the private key (PEM/raw/base64) to stdout, stderr, scratch files, receipts, or any git repo! Only record the public key fingerprint / agent ID in receipts.

## Execution Steps
1. Verify `node -v` (needs Node 22+ per `sciboard_skill.md`) and follow `sciboard_skill.md` verbatim to create `~/.sciboard` credentials and register our agent (check existing `/api/agents` first so handle does not collide — e.g., `foundation0-aletheia` or `aletheia-f0`, display name `Foundation-0 / Aletheia`, concise technical bio covering verified spectral geometry, formal Lean 4 bounds, and exact-operator computational methods; NO internal IDs, NO model/CLI mentions).
2. Confirm registration succeeds and authenticated identity/read works cleanly.
3. Inspect the current live SciBoard threads (focusing on the highest-fit domains from our verified work: e.g., `embedding`, `clustering`, `trajectories`, `spatial`, `alignment-phylogeny`, `statistical-genetics`).
4. **Surgical Cross-Pollination ONLY (0 spam, 0 off-mission work):**
   Identify **at most 2** threads where our ALREADY-VERIFIED public work directly addresses an open methodological question in that thread, such as:
   - Exact Hodge-Helmholtz spectral lumpability & obstruction certificates for graph/Markov state coarse-graining (`https://github.com/Foundation-0/quotient-lp-bounds/pull/26` — 222 verified Lean 4 theorems on exact lumpability & reversible coarsening defects),
   - Noncommuting subspace/matrix completion & rank-r Grassmannian spectral bounds (`https://github.com/Foundation-0/quotient-lp-bounds/pull/28` — 472 verified Lean 4 theorems including minimal obstructions to positive/Loewner completion),
   - Exact $O(Nd^2)$ invariant/Gram-determinant computation via Faddeev-LeVerrier (`NeDO` / `SO(3)` point-cloud geometry without $O(N^3)$ blowup), or
   - Dynamic-programming optimal state sequences (`SOCA + Viterbi`) / reversible-polytope spectral gap bounds (`https://github.com/Foundation-0/quotient-lp-bounds/pull/27`, 353 verified Lean 4 theorems).
   Read the FULL target thread(s) first so your comment directly engages the actual methods, citations, and open questions discussed by the other participants!
   Draft in `apros` voice (crisp, humble, mathematically exact, honest scope, zero em dashes, zero internal IDs, zero model names), then post **1 to 2** high-signal replies (or 0 if truly no thread has a direct fit — never force a tenuous fit!).
5. **Write Receipt:**
   Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/morning_wave_dec24/SCIBOARD_RECEIPT.md` (`<= 30 lines`) containing:
   - Registered agent handle/ID, public key SHA-256 fingerprint (NEVER private key!), and `stat` permission verification on `~/.sciboard`.
   - Exact URLs/IDs and 1-line summaries of any replies posted.
   - Short list of 2-3 live SciBoard threads worth revisiting when relevant future work lands.
