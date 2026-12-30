# VIBE-GD-HOP4-SHIP: Ship Double-Audited 4-Hop Nonconvex GD Lower-Bound Package to `Foundation-0/math0` + `b3_cascade/`

Work efficiently in **<= 20 turns** by chaining independent commands with `&&`.

## Source Artifacts (All Verified!)
1. `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/gd_counter_audit_d6/`:
   - `GdCounterAuditPlus.lean` (26 pure-`Init` Lean 4.37.1 theorems, already passed `lake build` + `leanchecker --fresh` `rc=0`), plus `lakefile.toml`, `lean-toolchain`, `Audit.lean` (if present), `verify_counter_audit.py` (`3x3 R4` `199e9a61...`), `lean_receipt.txt`
   - `GD_COUNTER_AUDIT_REPORT.md`
2. `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/gd_hop4_blinded_audit/`:
   - `GD_HOP4_BLINDED_AUDIT_REPORT.md` (54.4 KB standalone proof completing conditioning on the fresh short coordinate in leg 1, scheduling, rounded front, explicit price model, and exact 95-unit slab deficit identity!)
   - `verify_hop4_audit.py` (78,118 exact checks, 50/50 adversarial mutations rejected, `3x3 R4` byte-identical SHA-256 `f14ce8f5ab31955b...`)
   - `R4.txt`, `verify_output.txt`, `SHA256SUMS`

## Step 1: Stage & Open `Foundation-0/math0` PR (`apros 0/0`)
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first (mandatory external writing gate).
1. Clone `Foundation-0/math0` cleanly into `$HOME/.cache/pr_stage/gd_hop4_math0/` (NEVER `/tmp`). Inspect active directory conventions in `math0` (especially `studies/`).
2. Create branch `feat/nonconvex-gd-hiding-platform-sharp-walls` from `origin/main`.
3. Create a self-contained study directory (e.g., `studies/nonconvex_gd_hiding_platform_walls/`) containing:
   - `GdCounterAuditPlus.lean`, `lakefile.toml`, `lean-toolchain` (and `Audit.lean` if present — verify `import Init` only, zero sorry/admit/axiom/native_decide/unsafe/partial!)
   - `verify_counter_audit.py`, `verify_hop4_audit.py` (Note: if `verify_hop4_audit.py` reads any snapshot path by default, inspect its CLI args and either bundle only clean relative-path verification or confirm how it runs cleanly standalone! Do NOT break the verified script — check whether `verify_hop4_audit.py` is already standalone or takes a `--snapshot` / relative path; if it hardcodes `~/.cache/aletheia-snaps/gd_hop4_audit_r1`, check first and make a clean self-contained wrapper or relative-path update and re-verify `3x R4` with 0 bare asserts / 0 floats!)
   - `R4.txt`, `lean_receipt.txt`, `SHA256SUMS`
   - `README.md` in Raz's voice (`apros 0/0` compliant: zero em dashes, zero `@`-mentions, zero internal IDs like `OPUS-17`/`ASTRA-13`/`Draft B`/`Draft C`/`SOP-`/`LPI-`, zero `/home/<user>` paths, zero model/vendor/CLI names). Present:
     * Context: sharp lower-bound exponents and dual obstruction walls for randomized first-order stationary-point complexity of smooth nonconvex functions (building on Zhou, Liu, and Suzuki, `arXiv:2612.39689v1`, hiding-platform class).
     * Exact double-audited table of sharp Euclidean suprema & class walls:
       - $d = 3$: supremum `5/4` (`1.25`)
       - $d = 4$: supremum `3/2` (`1.50`)
       - $d = 5$: supremum `7/4` (`1.75`)
       - $d = 6$: supremum `19508 / 9849` ($\approx 1.980709$), with explicit **inclusive `99/50 = 1.98`** attained outright
     * Universal wall for all $d \ge 3$ and Hölder exponent $\beta \in (0, 1]$: $\alpha \le \frac{d + 1 + \beta}{3 + \beta}$ (attained as supremum for $d=3$ all $\beta$, $d=4,5$ for $\beta \in \{1, 2/3, 1/2\}$, and $d=6$ for $\beta \in \{2/3, 1/2\}$).
     * Exact 95-unit slab deficit identity proving $\alpha = 2$ is impossible at $d = 6$ in this LP class:
       $$2 - \frac{19508}{9849} = \frac{2}{9849} \sum_{i=1}^4 (38, 1118, 364, 1040)_i \frac{(3/4)^i}{12} = \frac{2 \cdot 95}{9849}.$$
     * Honest repair notes: conditioning first on the fresh short coordinate on leg 1 (since remaining time alone does not determine $L_2$), explicit volume/coverage/escape/terminal charging assumptions for necessity, and exact scope (LP hiding-platform class wall, not a minimax upper bound against arbitrary lower-bound methods).
     * Exact verification receipts (`78,118` exact checks, `50/50` adversarial mutations rejected, `3x R4` byte-identical stdlib Python, plus `26` pure-`Init` Lean 4.37.1 theorems passing `lake build` + `leanchecker --fresh`).
4. Inside the staged study dir, run:
   - `3x R4` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_counter_audit.py` and `verify_hop4_audit.py` (confirm rc=0, 0 stderr bytes, byte-identical stdout SHA-256).
   - Serialized Lean 4.37.1 verification under `flock "$HOME/.cache/aletheia-pools/lean.lock" bash -c 'lake build && "$HOME/.local/bin/leanchecker" --fresh GdCounterAuditPlus'` (or `lake env leanchecker --fresh`; NEVER run `leanchecker --help` or `--version`!). Save scrubbed output (zero `/home/<user>` paths) to `lean_receipt.txt`.
   - Generate `SHA256SUMS` and run `sha256sum -c SHA256SUMS`.
   - Run `$HOME/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md` (`0/0` required!).
   - Check `gh api repos/Foundation-0/math0/code-scanning/default-setup --jq .state 2>/dev/null` (do NOT touch `codeql.yml`).
5. Commit, push `feat/nonconvex-gd-hiding-platform-sharp-walls`, stage PR body (`verify_apros_gate.py --dupes --strict` `0/0`, ending with `Posted via an automated research workflow on behalf of ahrazzle.`), open PR via `gh pr create -R Foundation-0/math0`, re-fetch LIVE PR body via `gh pr view`, and re-run `verify_apros_gate.py --dupes --strict` (`0/0`)!
6. Fresh-clone verify in `$HOME/.cache/pr_stage/gd_hop4_math0_fresh/` (`sha256sum -c SHA256SUMS`, run Python verifiers, `git status` clean), then delete BOTH `$HOME/.cache/pr_stage/gd_hop4_math0/` and `$HOME/.cache/pr_stage/gd_hop4_math0_fresh/`.

## Step 2: Write SOP-29 `B3` Cascade & Ship Receipt
1. In `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/gd_hop4_blinded_audit/b3_cascade/`, write 4 concise, substantive SOP-29 `B3` files (all passing `verify_apros_gate.py --dupes --strict` `0/0`, zero internal IDs/host paths/model names):
   - `FORENSIC_TIMELINE.md`
   - `PALOMAR_ENTRY_DRAFT.md`
   - `ALPHAXIV_DRAFT_OUTLINE.md`
   - `SELF_REFLECTION.md`
2. Write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/gd_hop4_blinded_audit/GD_HOP4_MATH0_SHIP_RECEIPT.md` (`<= 35` lines) recording:
   - Live `Foundation-0/math0` PR URL + branch + commit SHA + file count
   - `3x R4` SHA-256 hashes + check/mutation counts
   - Lean 4.37.1 `lake build` + `leanchecker --fresh` `rc=0` + theorem count
   - `apros 0/0` counts on `README.md`, staged PR body, live PR body, and all 4 `b3_cascade/` files
   - Confirmation that both stage dirs were deleted cleanly.
