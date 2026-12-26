# Assignment: Create Private Blueprint Quote Engine Repo & Open Dataset Request Issue for `@abu-aska`

## Profile & Mandatory Skills
- Read `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/engineer.md`.
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and `references/source-examples.md` if present) BEFORE drafting `README.md` and the GitHub Issue (`SOP-24` mandatory for all external/collaborator writing).

## Ironclad Privacy & Hygiene Rules (NON-NEGOTIABLE)
1. **PRIVATE REPO ONLY:** Verify `isPrivate == true` via `gh repo view --json isPrivate` BEFORE pushing any commit.
2. **ZERO CLIENT DATA IN GIT (`LPI-28`):** NEVER copy, commit, quote, or include ANY raw client PDFs, raw client Dropbox Excel spreadsheets, client company names, project addresses, job numbers, client filenames, or secrets into the git repo OR into the GitHub issue! Even though the repo is private, keep raw client files strictly in Dropbox / `[REDACTED_SECRET:unix_home_path]/private-data/blueprint-quotes/` (`chmod 700`).
3. **ZERO LEAKS:** Zero `/home/<user>` host paths, zero secrets/`chabi/*`/`.env`, zero `__pycache__`, `WEIGHTS=0` (include the deterministic zero-client-data synthetic trainer script instead of binary weight dumps, or keep pure source + schemas + tests), zero internal IDs (`LPI-*`, `SOP-*`, `Track S*`, `EXP-Q*`, `AUDIT-*`, `#7xxx`), zero AI model/vendor names.

## Execution Steps
1. **Inspect Codebase & Current Stage-3 Findings:**
   - Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_BLUEPRINT_QUOTE_ENGINE_DEC12.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_CAD_VECTOR_TAKEOFF_DEC12.md`.
   - Inspect `[REDACTED_SECRET:unix_home_path]/Projects/cad-vector-takeoff` and the **code/schema/test scripts ONLY** inside `[REDACTED_SECRET:unix_home_path]/private-data/blueprint-quotes/` (skip ALL client PDFs/Dropbox data/client spreadsheets/client logs!).
2. **Verify GitHub Org, Permissions & `@abu-aska` Access:**
   - Check `gh auth status` and `gh api users/abu-aska --jq '{login,name}'`.
   - Check if any blueprint repo already exists under `aska-physical`, `Moissanite-Labs`, or `orda-aska`.
   - Preferred owner: **`aska-physical`** (`LPI-36` practical engineering/construction org, matching the `aska` namespace), e.g., `aska-physical/[REDACTED_SECRET:private_org_ref]` (`--private`). Check whether `orda-aska` can create a private repo in `aska-physical` and whether `abu-aska` is already a member of `aska-physical`. If `aska-physical` repo creation is unavailable to `orda-aska`, fall back to `Moissanite-Labs/[REDACTED_SECRET:private_org_ref]` (`--private`) or `orda-aska/[REDACTED_SECRET:private_org_ref]` (`--private`).
   - Create the **PRIVATE** repo and immediately verify `isPrivate == true`.
   - Ensure BOTH `ahrazzle` (admin) and `abu-aska` (push/write so he can be assigned to issues and collaborate) have access (`gh api -X PUT repos/<owner>/<repo>/collaborators/abu-aska -f permission=push`, and same for `ahrazzle` with `admin` if not already an org admin). Note whether `abu-aska` is immediately active or has a pending collaborator invite.
3. **Stage Clean Engine Code, Schemas & Verified Synthetic Tests:**
   - Build a clean local working repo under `[REDACTED_SECRET:unix_home_path]/Projects/[REDACTED_SECRET:private_org_ref]`.
   - Include the clean, modular zero-client-data engine code (C11/Python vector geometry extraction, exact-$\mathbb{Q}$ dimension/chain closure verifier, planar graph takeoff, dual quote-arithmetic checker, synthetic CharCNN32 character recognizer trainer/inference code without any client data, rate-card JSON/CSV schema template, and unit/synthetic test suite).
   - Run the full unit/synthetic test suite (`PYTHONDONTWRITEBYTECODE=1`, 3-mode `-I -B`, `-I -O -B`, `-I -B -W error` where applicable) and verify 100% PASS.
   - Run `aletheia audit-check --safety-scan` and verify `PASS` (`0` secrets, `0` host paths, `0` `__pycache__`, `WEIGHTS=0`, `0` client filenames/strings).
   - Author a crisp, clear `README.md` (`apros` voice) explaining the architecture, exact-arithmetic guarantee (`0%` silent error abstention discipline), how to run tests, and where private rate cards / project folders mount locally (never committed to git).
   - Commit cleanly and push to `main` on the verified PRIVATE repo (`git -C ... push` standalone if unsandboxed).
4. **Open the Dataset Request Issue, Tag `@abu-aska` & Assign Him:**
   - Draft the issue in `apros` voice — clear, practical, civil-engineer-friendly (minimal ML jargon, structured as a concrete checklist `@abu-aska` can act on directly).
   - Clearly outline EVERY piece of data we need to move from our verified geometry/dimension extraction engine (`99.14%` exact dimension extraction, `100%` chain closure, `0%` silent errors on test sheets) to **100% accurate live construction quotes**:
     1. **3–5 completed real project packages (drawings + filled final quotes):** For each job, the exact PDF drawing set (native vector CAD PDFs, plus 1–2 scanned/raster sets if encountered in practice) paired with the **completed final quote / takeoff Excel workbook** with real quantities, unit rates, markups, and final totals (noting the existing shared Dropbox folder currently contains blank tender templates only, with no filled historical quotes yet).
     2. **Unit-rate & pricing schedule (rate card):** Item descriptions/codes, units (`m`, `m²`, `m³`, `ft`, `sq ft`, `ea`, `kg`, etc.), material/labour/equipment rates, standard waste factors, mobilization/overhead/profit/markup rules, tax & rounding rules.
     3. **Drawing-to-quote mapping & field rules:** How specific blueprint elements (symbols, layers, hatches, schedules, wall/slab/pipe/rebar/earthwork callouts, general notes) map to quote line items; standard allowances and deductions (openings, overlaps, fittings); and the **top 5–10 costly traps** where naive sheet measurements produce wrong quotes (e.g., NTS details, revision clouds/addenda, mixed imperial/metric units, exclusions buried in general notes, superseded sheets).
     4. **Hard abstention / human-review triggers (zero-error bar):** Confirm what conditions must force the engine to halt and flag a civil engineer rather than emit a number (missing/ambiguous scale, broken dimension chain, low-DPI scan, unpriced spec note, conflicting addendum), plus any required quote output format (columns/sheets matching your client deliverables).
     5. **Where to upload:** Confirm he should drop the raw project files/filled quotes into the shared Dropbox folder (NOT attached directly to public/git commits) and reply on the issue with the folder path / brief notes on each project.
   - Explicitly tag `@abu-aska` in the issue body and assign `abu-aska` via `gh issue create --assignee abu-aska` (or `gh issue edit --add-assignee abu-aska`). If GitHub rejects `--assignee abu-aska` solely because his private-repo collaborator invitation is pending acceptance, create the issue tagging `@abu-aska`, leave the invitation active, and record the exact invite URL/status so PI can ping him to accept (and note we can assign immediately once accepted).
5. **Write Receipt & Finish:**
   - Write a concise `<=25L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_BLUEPRINT_PRIVATE_REPO_DEC12.md` with: exact repo URL, `isPrivate: true` proof, commit SHA, test & `audit-check` results, issue URL, and exact collaborator/assignee status for `abu-aska` and `ahrazzle`.
   - Call `post_message` (`<=8L` / `<=1500B` `[done]` to `@coordinator` with receipt path + SHA-256 + URLs) AND `swarm_wait` in your final turn.
