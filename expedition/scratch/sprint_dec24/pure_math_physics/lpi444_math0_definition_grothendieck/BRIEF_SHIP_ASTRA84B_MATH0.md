# Ship Brief: Grothendieck Bridge & Exceptional Jordan Geometry Study -> `Foundation-0/math0`

**Mission:** Apply the two tiny wording/URL polish fixes (`P2-A`, `P2-B`) from the zero-P0/zero-P1 delta review, seal the clean public folder `studies/grothendieck-bridge-exceptional-jordan/` with zero internal identifiers or model/CLI references, verify full R4 replay and `apros` strict compliance, and ship a single branch-protected PR to **`Foundation-0/math0`**.

**Hard Rules:**
- **1 PR ONLY**, targeted to `Foundation-0/math0` (default branch `main`).
- **Certificate immutability:** `grothendieck_bridge_certificates.json` MUST remain **byte-identical** (`sha256 = e948cdc87ccf3553f9b14e8d87b7d9e7e5082b19752498ef4163ed5115d8d909`). Do NOT alter a single byte of `grothendieck_bridge_certificates.json`.
- **Clean-room & zero-leak hygiene (`SOP-11b`, `SOP-24`):**
  - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md` BEFORE drafting/revising PR prose or public docs (`README.md`, `STUDY_REPORT.md`, `MANUSCRIPT.md`, PR title/body).
  - ZERO internal IDs (`ASTRA-*`, `OPUS-*`, `LPI-*`, `SOP-*`, `EXP-*`, `AUDIT-*`, `P1-*`, `P2-*`, `CS-*`, `K-*`).
  - ZERO model/vendor/CLI/harness names, ZERO `/home/<user>` paths, ZERO account names (except the required final attribution line in the PR body), ZERO em/en dashes (`—`, `–`), ZERO `@`-mentions in prose.
  - End the GitHub PR body with the exact standalone final line: `Posted via an automated research workflow on behalf of ahrazzle.`
- **Zero bytecode:** Always run Python with `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B`. Verify `PYCACHE=0` everywhere.
- **Staging hygiene:** Stage ONLY in `$HOME/.cache/pr_stage/grothendieck_bridge_math0_ship/` and DELETE that directory cleanly at the end, printing `STAGING_ASTRA84B_DELETED_OK`.

## Step 1 — Apply the 2 Tiny Wording/URL Fixes (`P2-A`, `P2-B`) in Source Dir
Source directory:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/lpi444_math0_definition_grothendieck/astra84_grothendieck_paradigm`

Read lines 20–62 of `../AUDIT_ASTRA84B_DELTA_VERDICT.md` for the exact two P2 details:
1. **`P2-A` (Prose coverage wording):** In `STUDY_REPORT.md`, change `"compares numerical claims and selected logical clauses in both documents with live calculations"` -> `"compares selected numerical claims and selected logical clauses in both documents with live calculations"` (confirming this does not break any prose-binding regex in `verify_grothendieck_bridge.py`!).
2. **`P2-B` (Issue `#523` provenance & URL):** In both `MANUSCRIPT.md` and `STUDY_REPORT.md`:
   - State accurately that `Foundation-0/math0#531` formulates the inverse-Lefschetz question as a follow-up referencing issue `Foundation-0/math0#523` (do NOT claim `#523` itself asked the inverse-Lefschetz question!).
   - Replace any `/pull/523` link with `/issues/523`!
   - If `verify_grothendieck_bridge.py` binds the `#523`/`#531` prose line, update that exact phrase check cleanly without touching any mathematical code or weakening any check!
3. Run in the source dir:
   ```bash
   CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --write --jobs 2
   CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2
   sha256sum -c SHA256SUMS.txt
   ```
   Confirm `grothendieck_bridge_certificates.json` SHA-256 is STILL `e948cdc87ccf3553f9b14e8d87b7d9e7e5082b19752498ef4163ed5115d8d909`, `143/143` checks, `212/212` mutants killed, `8/8 SHA OK`, `PYCACHE=0`.

## Step 2 — Stage Public Folder in `Foundation-0/math0`
1. Clone `Foundation-0/math0` cleanly into `$HOME/.cache/pr_stage/grothendieck_bridge_math0_ship/repo` and create branch `feat/grothendieck-bridge-exceptional-jordan`.
2. Copy the 8 canonical manifest files (`MANUSCRIPT.md`, `STUDY_REPORT.md`, `R4_RECEIPT.json`, `SHA256SUMS.txt`, `grothendieck_bridge_certificates.json`, `independent_checks.py`, `mutate_grothendieck_bridge.py`, `run_r4.py`, `verify_grothendieck_bridge.py`) into `studies/grothendieck-bridge-exceptional-jordan/`.
3. Add a concise, technical `studies/grothendieck-bridge-exceptional-jordan/README.md` (in Raz's voice per `apros`, outside `SHA256SUMS.txt` unless `run_r4.py` allows extra files — CHECK `run_r4.py`'s file inventory check first! If `run_r4.py` checks `ROOT.iterdir()` against a strict whitelist, EITHER whitelist `README.md` cleanly and re-seal OR check whether `studies/erdos36-minimum-overlap-structure/` or `studies/hodge-motives-corpus-bridge/` in `main`/recent PRs keeps `README.md` cleanly! Verify `run_r4.py --check --jobs 2` exits `0` in `studies/grothendieck-bridge-exceptional-jordan/` AFTER adding `README.md`!).
4. Run `verify_apros_gate.py --dupes --strict` on `README.md`, `STUDY_REPORT.md`, `MANUSCRIPT.md`, and the PR body file -> **0/0 hard failures**.
   - **Important:** If editing `MANUSCRIPT.md` or `STUDY_REPORT.md` for `apros`, re-run `run_r4.py --write --jobs 2 && run_r4.py --check --jobs 2 && sha256sum -c SHA256SUMS.txt` AFTER all prose edits so every digest and prose-binding matches! Keep `grothendieck_bridge_certificates.json` **byte-identical** (`e948cdc87ccf...`).
5. Run strict leak scan across ALL files in `studies/grothendieck-bridge-exceptional-jordan/` (zero personal names, zero `/home/`, zero internal IDs, zero model/CLI names, zero em/en dashes).

## Step 3 — Push, Open PR, Live `apros` Gate, CI Check & Fresh Shallow Clone
1. Draft the PR body summarizing all 6 proved exact-arithmetic theorems (`Thms 1-6`: mixed-characteristic shtuka leg fusion & Frobenius extension quotient at `p=3` over `[REDACTED_SECRET:private_org_ref]`'s bare place/height modules, simultaneous Smith defects for divided powers tensor cyclotomic gluing, averaged 4-point Hodge-Riemann feasibility at `(7, 30, 75)` with margin-630 diagonal-subset obstruction, global determination of `Q_8^2` on all compact real Albert triples from the 84 inverse-Lefschetz readings with closed determinants `-512 h^3` and `-8192 h^3`, and exact classification of all `51` primitive coordinate-lattice rays / `196,608` facets spanning dimension `27` vs `723` rays over the Coxeter maximal order). Cross-link related `Foundation-0/math0` work (`#531`, `#527`, `#530`, `#523`, `#519`, `#521`, `#528`, `#501`, `#452`, `#456`, `#463`, `#294`, `#54`) and `[REDACTED_SECRET:private_org_ref]` PRs (`#13`, `#18`, `#20`) naturally.
2. Push branch `feat/grothendieck-bridge-exceptional-jordan` and open 1 PR on `Foundation-0/math0` via `gh pr create`.
3. Verify `verify_apros_gate.py --dupes --strict` on the **LIVE** PR body fetched via `gh pr view` (`0/0` PASS).
4. Wait for CI checks on the PR to finish and confirm ALL checks GREEN.
5. Perform a **fresh shallow clone** of the pushed branch in `$HOME/.cache/pr_stage/grothendieck_bridge_math0_ship/fresh_verify/`, run `sha256sum -c SHA256SUMS.txt` and `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2`, and confirm `PYCACHE=0` and byte-identical `grothendieck_bridge_certificates.json` (`e948cdc87ccf...`).

## Step 4 — Clean Up & Write Receipt
1. Delete `$HOME/.cache/pr_stage/grothendieck_bridge_math0_ship`, confirm `test ! -e`, and print `STAGING_ASTRA84B_DELETED_OK`.
2. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/lpi444_math0_definition_grothendieck/SHIP_ASTRA84B_MATH0_RECEIPT.md` with PR URL, number, branch, head SHA, CI check table, immutable certificate SHA-256, source & PR-tree manifest/receipt SHAs, fresh-clone R4 output (`143/143`, `212/212`, `PYCACHE=0`), staged & live `apros 0/0` results, leak scan result, and `STAGING_ASTRA84B_DELETED_OK`.
