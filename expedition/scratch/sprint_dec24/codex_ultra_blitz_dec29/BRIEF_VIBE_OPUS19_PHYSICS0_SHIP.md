# VIBE-OPUS19-PHYSICS0-SHIP: Verify Lean Kernel (`HalfFilledHubbardU8` + `Controls`) & Ship Infinite 2D Half-Filled Hubbard ($U=8, n=1$) Exact SOS Bounds to `Foundation-0/physics0` + `B3` Cascade

## Mandatory First Step
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE drafting any `README.md`, PR body, or `b3_cascade/` prose.

## Sources (Read-Only Originals — Copy Clean Files into PR Stage)
1. Primary formal & certificate directory:
   `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/hubbard_halffilled_u8_n1_sos/`
   - `cert_halffilled_u8.json.gz` (Witness A, `450 KB`, 130 fermion + 37 triplet orbits)
   - `cert_fF150.json.gz` (Witness B, `612 KB`, 150 fermion + 39 triplet orbits)
   - `verify_halffilled_hubbard.py`, `ed_sanity.py`
   - `lean/` (`HalfFilledHubbardU8.lean`, `Controls.lean`, `Hubbard.lean`, `Hubbard/`, `HalfFilledHubbardU8/`, `lakefile.toml`, `lean-toolchain`, prebuilt `.lake/build/`)
2. Independent zero-shared-code audit directory:
   `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/hubbard_u8_n1_blinded_audit/`
   - `independent_exact_verifier.py`, `independent_ed_check.py`, `static_lean_audit.py`, `run_r4.py`, `R4.json`, `BLINDED_HUBBARD_AUDIT_REPORT.md`

## Target Repository & Stage
- **Target repo:** `Foundation-0/physics0`
- **Branch:** `feat/hubbard-2d-halffilled-u8-exact-bounds`
- **Study folder:** `studies/hubbard-2d-halffilled-u8-exact-bounds/`
- **Stage clone:** `$HOME/.cache/pr_stage/hubbard_halffilled_u8_ship/` (NEVER `/tmp`; delete after verification!)

## Step 1 — Complete Lean 4.37.1 Kernel Verification (NO Full Rebuild Needed!)
**CRITICAL RULES:**
- Serialize under `flock "$HOME/.cache/aletheia-pools/lean.lock"`.
- **NEVER run `leanchecker --help` or `leanchecker --version`!**
- `HalfFilledHubbardU8.olean` is ALREADY compiled in `hubbard_halffilled_u8_n1_sos/lean/.lake/build/lib/lean/`. Do NOT wipe `.lake/build/`!
- Inside `hubbard_halffilled_u8_n1_sos/lean/`, run under `flock "$HOME/.cache/aletheia-pools/lean.lock"`:
  1. `lake env "$HOME/.local/bin/leanchecker" --fresh HalfFilledHubbardU8` → confirm `rc=0`! (Earlier failure was solely missing `lake env` / `LEAN_PATH`.)
  2. `lake build Controls && lake env "$HOME/.local/bin/leanchecker" --fresh Controls` → confirm `rc=0` (all 8 negative controls proved `false` in the kernel!).
  3. Verify axioms of `HalfFilledHubbardU8.energy_std`, `energy_ph`, `energy_std_decimal`, `energy_std_rounded`, `energy_beats_565` via a small scratch `#print axioms` check (`lake env lean`) confirming axioms `⊆ {propext, Classical.choice, Quot.sound}` and zero `sorry`/`native_decide`/`axiom`.
  4. Write `hubbard_halffilled_u8_n1_sos/lean_receipt.txt` recording exact commands, exit codes (`0`), timestamps, and axiom output.

## Step 2 — Independent & Primary `3× R4` Verification
1. Verify Witness A (`cert_halffilled_u8.json.gz`):
   - Primary verifier `verify_halffilled_hubbard.py` (`3× R4`: `-I -B`, `-I -O -B`, `-I -B -W error`, byte-identical stdout SHA-256, `80/80` mutations rejected).
   - Independent zero-shared-code verifier `independent_exact_verifier.py` (`3× R4` + `independent_ed_check.py`).
   - Exact rational result:
     $$e_{\text{std}} \ge -\frac{41933872420224234341557}{75557863725914323419136} = -0.554990180404505525\dots, \qquad e_{\text{PH}} \ge -\frac{193049599872052881179829}{75557863725914323419136} = -2.554990180404505525\dots$$
2. Verify Witness B (`cert_fF150.json.gz`):
   - Independent zero-shared-code verifier `independent_exact_verifier.py` (`3× R4`, `100%` mutation kills!).
   - Exact rational result:
     $$e_{\text{std}} \ge -\frac{669497305724815777794505}{1208925819614629174706176} = -0.553795191452054757\dots, \qquad e_{\text{PH}} \ge -\frac{3087348944954074127206857}{1208925819614629174706176} = -2.553795191452054757\dots$$
   - Note: In `verify_halffilled_hubbard.py`, check why it compared against `-0.554990` on `cert_fF150.json.gz` (hardcoded default target, not a field in the JSON — confirm clearly!).

## Step 3 — Stage Clean Package in `Foundation-0/physics0` (ZERO Model/Vendor/Internal IDs!)
1. Clone `Foundation-0/physics0` into `$HOME/.cache/pr_stage/hubbard_halffilled_u8_ship/physics0` and branch `feat/hubbard-2d-halffilled-u8-exact-bounds` from `origin/main`.
2. Copy into `studies/hubbard-2d-halffilled-u8-exact-bounds/`:
   - `cert_halffilled_u8.json.gz` (`450 KB`), `cert_fF150.json.gz` (`612 KB`)
   - `verify_halffilled_hubbard.py`, `ed_sanity.py`
   - `independent_audit/independent_exact_verifier.py`, `independent_audit/independent_ed_check.py`, `independent_audit/static_lean_audit.py`, `independent_audit/run_r4.py` (sanitize ANY `/home/<user>` or snapshot path inside `independent_audit/` to clean relative paths `..` so `python3 -I -B independent_audit/run_r4.py` passes cleanly on any fresh clone!)
   - `lean/` source files ONLY (`HalfFilledHubbardU8.lean`, `Controls.lean`, `Hubbard.lean`, `Hubbard/`, `HalfFilledHubbardU8/`, `lakefile.toml`, `lean-toolchain` — EXCLUDE `.lake/` build outputs, `.log` files, `search/mkver.py`, `*.bin`, `__pycache__`!).
   - Generate `SHA256SUMS` inside the study folder.
3. **CRITICAL ACCURACY & `apros 0/0` RULES FOR `README.md`, `b3_cascade/`, AND PR BODY:**
   - **Cite literature accurately:** Cite **Xizhi Han, *Quantum Many-body Bootstrap*, arXiv:2006.06002** (2020, single-author; Table 2 reports `-0.565` at $K=7$, $U=8$, $n=1$ and AFQMC `-0.5247(2)`). Do **NOT** write "Han et al., PRX 2020"!
   - **Exact scope honesty:** Explicitly state that Witness A (`-0.554990180404`, `130+37` orbits) is verified BOTH by the pure-`Init` Lean 4.37.1 kernel proof (`HalfFilledHubbardU8.lean` + `Controls.lean`, `lake build` + `lake env leanchecker --fresh` `rc=0`) AND by two independent zero-shared-code exact rational Python verifiers, while Witness B (`-0.553795191452`, `150+39` orbits, `+0.0112` above Han's `-0.565`) is verified by the independent zero-shared-code exact rational Python verifier (exact SOS + rigorous remainder allowance) and does not yet have a generated Lean proof.
   - **Exact operator ordering:** State the exact spin-triplet operator ordering from `Hubbard/` / `BLINDED_HUBBARD_AUDIT_REPORT.md` (do not oversimplify to a naive left product $E(D) c_i^\dagger \sigma^a c_j$).
   - **ZERO `/home/<user>` paths, ZERO internal IDs (`OPUS-*`, `ASTRA-*`, `EXP-Q*`, `SOP-*`, `LPI-*`, `CS-*`, `K-*`), ZERO model/vendor/CLI names, ZERO em dashes, ZERO `@`-mentions.**
   - Write SOP-29 `b3_cascade/` inside `hubbard_halffilled_u8_n1_sos/b3_cascade/` (4 files: `FORENSIC_TIMELINE.md`, `SOLVER_REFLECTION.md`, `PALOMAR_SPEC.md`, `ALPHAXIV_DRAFT.md`, all gated to strict `apros 0/0`, local only — do NOT bloat the PR with internal cascade notes unless appropriate; put `README.md` in the PR and gate `README.md` + all 4 `b3_cascade/` files to `verify_apros_gate.py --dupes --strict` `0 failure(s), 0 warning(s)`!).

## Step 4 — Fresh-Clone Replay, Push, Open PR, Re-Gate Live Body, Cleanup
1. On a fresh clone (`$HOME/.cache/pr_stage/hubbard_halffilled_u8_ship/fresh_verify`), verify `sha256sum -c SHA256SUMS`, `3× R4` on BOTH `verify_halffilled_hubbard.py` AND `independent_audit/run_r4.py`, `0` `/home/` leaks, `0` forbidden IDs.
2. Push `feat/hubbard-2d-halffilled-u8-exact-bounds`, draft PR body ending with `Posted via an automated research workflow on behalf of ahrazzle.`, confirm `apros 0/0` on staged PR body, open PR via `gh pr create -R Foundation-0/physics0`, re-fetch live PR body via `gh pr view --json body -q .body` and confirm strict `apros 0/0` on the live body!
3. Delete `$HOME/.cache/pr_stage/hubbard_halffilled_u8_ship/`.
4. Write a concise `<= 35`-line receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/hubbard_halffilled_u8_n1_sos/OPUS19_PHYSICS0_SHIP_RECEIPT.md` with live PR URL, commit SHA, `leanchecker --fresh` `rc=0` + axiom check results, both exact rational bounds, `3× R4` SHA-256s, mutation-kill counts, `b3_cascade/` `apros 0/0`, and live PR body `apros 0/0`.
