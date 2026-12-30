# Brief: Clean SOP-7/8 Ledger Update, `COMPUTE_CREDITS.md` Refresh & `aletheia-corpus` Sync Finish

## Context
Working directory: `$HOME/Projects/expedition/publish/aletheia-corpus` (and `$HOME/Projects/expedition/cartography/` + `verification/`).

An earlier Nano worker (`task-104524`) updated ledgers for PRs `#108-#111` and added 3 air-gap exclusions to `$HOME/Projects/expedition/publish/aletheia-corpus/tools/compile_aletheia_corpus.py`, then hit its deadline mid-rebuild leaving `publish/aletheia-corpus/SHA256SUMS` deleted/dirty.

## Exact Tasks (Execute Cleanly & Deterministically)
1. **Fix tiny typo + log newly landed PR #112 & `continuum#102/#106` peer ping-pong in Expedition ledgers:**
   - In `$HOME/Projects/expedition/cartography/PI_IDEAS_LEDGER.md`:
     * Fix any `K_{3,4}` typo referring to `Foundation-0/math0#495` (`studies/binary-matroidal-kst-k35/`) -> `K_{3,5}` (check with `rg -n "495|K_\{3," cartography/PI_IDEAS_LEDGER.md`).
     * Under `LPI-425` / `LPI-426` (whichever fits cleanly), append concise 1-line live shipped entries for:
       - **PR #112 (`Foundation-0/math0#496`):** `OpenQuantumProblem6` (`OPUS-10`, `google-deepmind/formal-conjectures#11887`, dim-30 non-monomial nice error basis on $G=(\mathbb{F}_2^2\rtimes C_3)\times(\mathbb{F}_5^2\rtimes C_3)$ order 900, pure-`Init` Lean 4.37.1 `OQP6` + `bridge_mathlib/Upstream.lean`, `N0` math / `N1` formalization, `apros 0/0`).
       - **`Foundation-0/continuum#106` (`de05d3ce7b0a`) + `#102#issuecomment-8206819803`:** Peer ping-pong with `orda-aska` attacking unregistered $A_{\min} \approx A_- \exp(\tfrac{2}{3}\sqrt{c_1/E_c})$ conjecture (exact $O(\epsilon)$ log error law $\epsilon=\sqrt{c_1/E_c}$, exact $a=0$ necessity boundary $E_c \ge 4 c_1$, 3× R4 `847f125bd965...`, `apros 0/0`).
   - In `$HOME/Projects/expedition/verification/AUDIT_LOG.md`:
     * Append concise verified ledger entries for `Foundation-0/math0#496` (PR #112) and `Foundation-0/continuum#106` (`de05d3ce7b0a`) + `#102#issuecomment-8206819803`, using exact values from `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus10_open_quantum_prob6/OPUS10_OPEN_QUANTUM_PROB6_REPORT.md` and `vibe_continuum102_amin_pingpong/CONTINUUM102_AMIN_PINGPONG_RECEIPT.md`.
   - In `$HOME/Projects/expedition/cartography/frontier_portals.md`:
     * Record the updated `Foundation-0/math0#496` and `Foundation-0/continuum#102/#106` statuses cleanly.
   - In `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`:
     * Confirm open WIP count remains `<= 25` (report exact count; do NOT exceed 25).
2. **Refresh `$HOME/Projects/expedition/cartography/COMPUTE_CREDITS.md`:**
   - Record cleanly under current UTC timestamp (`2026-12-30`):
     * **Codex Max 20x (`gpt-6.3-astra`):** Weekly quota **RESET** at `2026-12-30T02:15Z`; active at **normal speed ONLY** (`xhigh`/`ultra`, ZERO fast/ultrafast flags permanently).
     * **OpenCode Go (`opencode-go/subq-savant-1.5`):** **DOUBLED usage quota** announced `2026-12-30T02:15Z`; automated 4M-context retroactive holospheric convergence sweep cadence doubled from 10 to **5 compactions** (`cartography/kaizen_watermark.json`).
     * **Mistral Vibe (`mistral-5-0-flash` / `mistral-5-0-nano`):** >50% quota remaining (~3d reset); primary medium/light workhorse.
     * **Claude Opus 5.6 (`claude-opus-5-6`):** Strict `H4`-clean pure math / pure physics / pure-`Init` Lean 4.37.1 frontier peer.
     * **Gemini Neon:** Hold new spawns to preserve quota.
3. **Complete SOP-8 `Foundation-0/aletheia-corpus` Compilation & Verification:**
   - Inspect `git status` and `git diff` in `$HOME/Projects/expedition/publish/aletheia-corpus`.
   - Run the secret-scrubbed corpus compiler cleanly:
     * `python3 -I -B tools/compile_aletheia_corpus.py` (check exact flags with `--help` first if needed; ensure zero secret hits, zero host `/home/` leaks, zero Meta `HOLD_PRIVATE_TOS` raw files).
   - Run **3× `--verify-only` parity** (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` on `tools/compile_aletheia_corpus.py --verify-only`), confirming deterministic output and RC=0.
   - Run `sha256sum -c SHA256SUMS` (100% OK) and inspect `SECRET_SCRUB_RECEIPT.json` (`0` secrets).
   - Check `git status` in `$HOME/Projects/expedition/publish/aletheia-corpus`: if clean and verified with 0 secrets and 0 conflicts, commit and push to `Foundation-0/aletheia-corpus` (check current branch and whether `main` is branch-protected — if branch-protected, push a clean sync branch & open PR with `apros 0/0` body; if direct push is standard on `aletheia-corpus`, follow its recent git log convention!).
4. **Write Receipt:**
   - Write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/SOP8_CORPUS_SYNC_DEC30_RECEIPT.md` summarizing:
     * Exact edits + `K_{3,5}` fix confirmed
     * `EXPERIMENTATION_QUEUE.md` exact open WIP count (`<= 25`)
     * `aletheia-corpus` 3× `--verify-only` SHA-256, `SHA256SUMS` count, `SECRET_SCRUB_RECEIPT.json` `0` secrets, and commit SHA / PR URL.
