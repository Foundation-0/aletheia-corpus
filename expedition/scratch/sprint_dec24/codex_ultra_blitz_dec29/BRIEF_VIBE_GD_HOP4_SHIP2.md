# VIBE-GD-HOP4-SHIP2: Standalone Verifier + Lean 4.37.1 Project + Ship `Foundation-0/math0` PR + `b3_cascade/`

Thank you for stopping fail-closed on the hardcoded snapshot path and missing `lakefile.toml`/`lean-toolchain`! Here is the exact clean resolution. Work efficiently in **<= 20 turns** by chaining independent commands with `&&`.

## Source Artifacts
- `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/gd_counter_audit_d6/`:
  * `GdCounterAuditPlus.lean` (26 pure-`Init` Lean 4.37.1 theorems)
  * `verify_counter_audit.py` (already passes `3x R4` byte-identical `199e9a61...`!)
  * `GD_COUNTER_AUDIT_REPORT.md`
- `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/gd_hop4_blinded_audit/`:
  * `GD_HOP4_BLINDED_AUDIT_REPORT.md` (54.4 KB standalone proof: leg-1 fresh-short-coordinate conditioning repair, rounded front, explicit price model, and exact 95-unit slab deficit identity)
  * `verify_hop4_audit.py` (78,118 exact checks, 50/50 adversarial mutations)

## Step 1: Produce Self-Contained Study Artifacts (Zero Hardcoded Home/Snapshot Paths!)
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first.
1. Delete any stale `$HOME/.cache/pr_stage/gd_hop4_math0*` directories and clone `Foundation-0/math0` cleanly into `$HOME/.cache/pr_stage/gd_hop4_math0/` (NEVER `/tmp`).
2. Create branch `feat/nonconvex-gd-hiding-platform-sharp-walls` from `origin/main`, and create study directory `studies/nonconvex_gd_hiding_platform_walls/` (matching `math0`'s active `studies/` layout).
3. Copy `verify_counter_audit.py` and `GdCounterAuditPlus.lean` into the study directory.
4. Create `verify_hop4_standalone.py` from `verify_hop4_audit.py` by removing ONLY the local snapshot-directory `inputs()` file-hash check (which pointed to `~/.cache/aletheia-snaps/gd_hop4_audit_r1/` and `DRAFT_C_REPORT.md`). Keep **100% of the mathematical verification functions, all 78,118 exact rational checks, and all 50/50 adversarial mutations completely intact** (zero float literals, zero bare `assert`s, stdlib-only imports, zero `/home/<user>` paths, zero internal IDs!).
5. Add clean Lean 4.37.1 project files inside the study dir (or `lean/` subdir):
   - `lean-toolchain`: `leanprover/lean4:v4.37.1`
   - `lakefile.toml`: minimal pure-`Init` package declaring `[[lean_lib]] name = "GdCounterAuditPlus"`
   - `Audit.lean`: `import GdCounterAuditPlus` + `#print axioms` for every theorem in `GdCounterAuditPlus.lean`.
6. Run full independent verification inside the study directory:
   - `3x R4` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on BOTH `verify_counter_audit.py` AND `verify_hop4_standalone.py`: confirm `rc=0`, `0` stderr bytes, `3/3` byte-identical stdout SHA-256 on each, AST lint (`0` bare asserts, `0` float literals, stdlib-only), and exact check/mutation counts (report exact observed counts from `verify_hop4_standalone.py`!). Save full receipt in `R4.txt`.
   - Serialized Lean 4.37.1 check under:
     `flock "$HOME/.cache/aletheia-pools/lean.lock" systemd-run --user --scope -p MemoryMax=8G bash -c 'lake build && lake env lean -DwarningAsError=true GdCounterAuditPlus.lean && "$HOME/.local/bin/leanchecker" --fresh GdCounterAuditPlus && lake env lean Audit.lean'`
     (NEVER run `leanchecker --help` or `--version`!). Save scrubbed output (zero `/home/<user>` paths) to `lean_receipt.txt`. Verify axioms `⊆ {propext, Classical.choice, Quot.sound}` and zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`partial`.
   - Ensure `.gitignore` excludes `.lake/`, `__pycache__/`, `*.pyc` (zero `.lake/` files committed!).
7. Write `README.md` in Raz's voice (`apros 0/0` compliant: zero em dashes, zero `@`-mentions, zero internal IDs like `OPUS-17`/`ASTRA-13`/`Draft B`/`Draft C`/`Hop-4`/`SOP-`/`LPI-`, zero `/home/<user>` paths, zero model/vendor/CLI names). Include:
   - Sharp Euclidean suprema and class walls for randomized first-order nonconvex stationary-point complexity (Zhou, Liu, and Suzuki, `arXiv:2612.39689v1` hiding-platform class):
     * $d = 3$: supremum `5/4`
     * $d = 4$: supremum `3/2`
     * $d = 5$: supremum `7/4`
     * $d = 6$: supremum `19508 / 9849` ($\approx 1.980709$), with **inclusive `99/50 = 1.98`** attained outright
   - Universal wall for all $d \ge 3$ and $\beta \in (0, 1]$: $\alpha \le \frac{d + 1 + \beta}{3 + \beta}$
   - Exact 95-unit slab deficit identity proving $\alpha = 2$ is impossible at $d = 6$ in this LP class:
     $$2 - \frac{19508}{9849} = \frac{2}{9849} \sum_{i=1}^4 (38, 1118, 364, 1040)_i \frac{(3/4)^i}{12} = \frac{2 \cdot 95}{9849}.$$
   - Key analytical repairs (conditioning first on the fresh short coordinate on leg 1, rounded-front regularity, terminal join, explicit volume/coverage/escape/terminal charging assumptions for necessity) and exact scope qualification (LP class wall, not a minimax upper bound against arbitrary lower-bound constructions).
   - Reproducibility commands (`verify_counter_audit.py`, `verify_hop4_standalone.py`, `lake build`, `leanchecker --fresh`).
8. Generate `SHA256SUMS` (covering all committed files in the study dir except `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS`.
9. Run `$HOME/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md` (`0/0` required!).
10. Commit, push `feat/nonconvex-gd-hiding-platform-sharp-walls`, stage PR body (`verify_apros_gate.py --dupes --strict` `0/0`, ending with `Posted via an automated research workflow on behalf of ahrazzle.`), open PR via `gh pr create -R Foundation-0/math0`, re-fetch LIVE PR body via `gh pr view` and re-run `verify_apros_gate.py --dupes --strict` (`0/0`)!
11. Fresh-clone verify in `$HOME/.cache/pr_stage/gd_hop4_math0_fresh/` (`sha256sum -c SHA256SUMS`, run both Python verifiers, zero `.lake/` / zero `/home/` paths), then delete BOTH `$HOME/.cache/pr_stage/gd_hop4_math0/` and `$HOME/.cache/pr_stage/gd_hop4_math0_fresh/`.

## Step 2: Write `b3_cascade/` & Ship Receipt
1. In `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/gd_hop4_blinded_audit/b3_cascade/`, write 4 concise, substantive SOP-29 `B3` files (all `apros 0/0` clean, zero internal IDs/host paths/model names):
   - `FORENSIC_TIMELINE.md`
   - `PALOMAR_ENTRY_DRAFT.md`
   - `ALPHAXIV_DRAFT_OUTLINE.md`
   - `SELF_REFLECTION.md`
2. Write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/gd_hop4_blinded_audit/GD_HOP4_MATH0_SHIP_RECEIPT.md` (`<= 35` lines) recording:
   - Live `Foundation-0/math0` PR URL + branch + commit SHA + file count
   - `3x R4` byte-identical SHA-256 for BOTH `verify_counter_audit.py` and `verify_hop4_standalone.py` + exact check/mutation counts
   - Lean 4.37.1 `lake build` + `-DwarningAsError=true` + `leanchecker --fresh` `rc=0` + theorem count + axiom union
   - `apros 0/0` counts on `README.md`, staged PR body, live PR body, and all 4 `b3_cascade/` files
   - Confirmation both stage dirs were deleted cleanly.
