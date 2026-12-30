# Brief: Ship Audited & Hardened 3D Frustrated Quantum Magnets Suite to `Foundation-0/physics0`

## 0. Scope & Mandate
Ship the independently cross-audited 3D frustrated spin-1/2 quantum magnets exact-rational LTI cluster lower-bound suite (`24` certificates, `40` proofs, `455` blocks, `15,737` pivots, `7 N0 + 17 N1_provisional`, `0` soundness defects under blinded audit `PASS_WITH_FIXES`) to `Foundation-0/physics0` under `studies/frustrated-3d-quantum-magnets-lti/`, applying ALL audit hardening fixes (`B1`, `B2`, `N2`, `N4`) cleanly before resealing and opening an OPEN PR (do NOT merge).

CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`). Stage repo clone strictly under `$HOME/.cache/pr_stage/physics0_3d_magnets/` (NEVER `/tmp`), and DELETE both staging and fresh-clone verification directories completely when finished.

## 1. Source Artifacts & Hardening Patch to Apply
- Source study directory: `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra45_3d_quantum_magnets_lti/`
- Audit hardening patch: `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/magnets_3d_blinded_audit_r1/candidate_hardening.patch`
- Audit verdict reference: `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/magnets_3d_blinded_audit_r1/BLINDED_AUDIT_VERDICT.md`

### Exact Files to Stage into `studies/frustrated-3d-quantum-magnets-lti/`
1. Inspect `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra45_3d_quantum_magnets_lti/` and `candidate_hardening.patch` first.
2. Copy the clean study files into `studies/frustrated-3d-quantum-magnets-lti/` (match sibling conventions in `Foundation-0/physics0` PRs `#40`, `#41`, `#42`! Check `studies/` layout on `origin/main` or inspect `#42` via `gh pr view 42 --repo Foundation-0/physics0 --json files`):
   - `verify_3d_magnets.py`, `mutate_3d_magnets.py`, `replay_3d_magnets.py`, `report_3d_magnets.py`, `generate_3d_magnets.py`,
   - `certificates/*.json` (`24` JSON certs, `~144 KB`),
   - `PRIOR_ART_3D_MAGNETS.md`,
   - Clean public `README.md`, `REPORT.md` (sanitized from `ASTRA45_3D_MAGNETS_REPORT.md` with ALL `B2`/`N4` wording fixes applied and ALL internal codenames/IDs/host paths stripped!), and `REPRODUCE.md` (if helpful / matching `#42`),
   - Exclude all internal logs (`*.log`), internal briefs (`BRIEF_*.md`), `__pycache__`, `.npy`/`.npz`, weights (`WEIGHTS=0`).
3. **Apply `candidate_hardening.patch` fixes (`B1`, `B2`, `N2`, `N4`):**
   - Inspect `candidate_hardening.patch` completely and apply EVERY code fix cleanly to `verify_3d_magnets.py` (`B1`: map `UnicodeError`/`ValueError`/`RecursionError` inside `parse()` to `Invalid("malformed JSON")` while re-raising `Invalid`; `N2`: derive `ring_upper` divisor from ring count and verify it) and EVERY documentation/wording fix (`B2`: explain clearly that the informative baseline for breathing/J2 pyrochlore rows is the same-suite hourglass replay with gains `0.000105` to `0.077501`, and fix `"largest relative change"` -> absolute gain; `N4`: note that Pohle-Yamaji-Imada `-0.4921(4)` is from Appendix B / Fig. 12 extrapolation rather than an unconfirmed Eq. (S32)).
   - Also check `mutate_3d_magnets.py` (ensure `688/688` mutations still kill `100%`, and optionally verify the `B1` 5000-digit integer / deep-nesting inputs cleanly raise `Invalid("malformed JSON")`!).
   - Verify `verify_3d_magnets.py` stdout SHA-256 remains byte-identical (`1697adf5a9ae819eaa1702e5f1568625b489b46f3c11c762740226a1f2563350` or verify exact post-patch stdout if report filename changed — confirm exact `R4.json` + `replay_3d_magnets.py` PASS!).
4. **Re-run FULL 3x R4 Verification & Reseal `R4.json` + `SHA256SUMS`:**
   - Run `verify_3d_magnets.py`, `mutate_3d_magnets.py`, and `replay_3d_magnets.py` under `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C` with `/usr/bin/python3 -I -B`, `-I -O -B`, and `-I -B -W error` (all `rc=0`, `0` stderr bytes, byte-identical stdout!).
   - Reseal `R4.json` and `SHA256SUMS` over all shipped files in `studies/frustrated-3d-quantum-magnets-lti/`, and verify `sha256sum -c --quiet SHA256SUMS` passes `RC=0` and `replay_3d_magnets.py` passes `RC=0` across all 3 flag sets!

## 2. Mandatory `apros` Gate & Zero-Leak Hygiene (HARD GATE)
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before finalizing public prose (`README.md`, `REPORT.md`, `PRIOR_ART_3D_MAGNETS.md`, `REPRODUCE.md`, and the PR body).
1. Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict <file>` on EVERY public markdown file AND the staged PR body -> **0 fail / 0 warn**!
2. Zero-leak scan across ALL files in `studies/frustrated-3d-quantum-magnets-lti/` and PR body:
   - ZERO `/home/<user>` or `/Users/<user>` host paths,
   - ZERO internal IDs (`ASTRA-*`, `OPUS-*`, `LPI-*`, `SOP-*`, `CS-*`, `EXP-Q*`, `KG-*`, `Track S*`, `AUDIT-*`),
   - ZERO model/vendor/CLI/workflow names (`claude`, `opus`, `codex`, `astra` as standalone word — note: physicist surname `Astrakhantsev` is a legitimate academic author name and MUST be preserved!, `gemini`, `neon`, `mistral`, `vibe`, `openai`, `anthropic`, `deepmind`, `aletheia`),
   - ZERO em/en dashes (`—`, `–`) in newly written prose & PR body, ZERO `@`-mentions,
   - `WEIGHTS=0`, total staged payload `< 2 MiB`.
3. End PR body with exact line: `Posted via an automated research workflow on behalf of ahrazzle.`
4. Include the out-of-band `SHA256SUMS` digest in the PR body (per audit note `N1`!) and accurately state the conservative novelty split (**`7 N0`**, **`17 N1_provisional`**, **`0 N2`**) plus explicit disclosure that `P12` (`-0.562396`) is weaker than Kránitz-Penc's 16/18-site numerical cactus (`-0.560048`) and crown (`-0.549832`) bounds.

## 3. Git Push, Open PR, Fresh-Clone Verification & Live Re-Fetch
- Create branch `feat/frustrated-3d-quantum-magnets-lti` off `origin/main` in `$HOME/.cache/pr_stage/physics0_3d_magnets/`.
- Commit cleanly, run `git push -u origin feat/frustrated-3d-quantum-magnets-lti` as a standalone command, and run `gh pr create --repo Foundation-0/physics0 ...` as a standalone command (OPEN PR, do NOT merge).
- Clone fresh into `$HOME/.cache/pr_stage/physics0_3d_magnets_verify/` at exact pushed head SHA, re-run `sha256sum -c --quiet SHA256SUMS`, `3x R4` (`verify_3d_magnets.py`, `mutate_3d_magnets.py`, `replay_3d_magnets.py`), leak scan, and `verify_apros_gate.py --dupes --strict` on the live re-fetched PR body (`gh pr view <num> --repo Foundation-0/physics0 --json body --jq .body`).
- DELETE both `$HOME/.cache/pr_stage/physics0_3d_magnets/` and `$HOME/.cache/pr_stage/physics0_3d_magnets_verify/` completely after verification!

## 4. Deliverable
Write `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/PHYSICS0_3D_MAGNETS_SHIP_RECEIPT.md` with:
- Live PR URL, branch, head commit SHA, file count, staged & fresh-clone byte size (`< 2 MiB`, `WEIGHTS=0`),
- Out-of-band `SHA256SUMS` digest, `3x R4` stdout SHA-256s (staged & fresh clone), `688/688` mutations + `B1`/`B2`/`N2`/`N4` fix confirmations,
- `apros --dupes --strict 0/0` (staged & live) and `0`-leak scan results,
- Confirmation that both staging directories were deleted.
