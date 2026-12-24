# Receipt: Private Blueprint Quote Engine Repo & `@abu-aska` Dataset Issue (Dec 12, 2026)

- **Repository URL:** `https://github.com/aska-physical/[REDACTED_SECRET:private_org_ref]` (local working copy: `[REDACTED_SECRET:unix_home_path]/Projects/[REDACTED_SECRET:private_org_ref]`)
- **Privacy Proof (`gh repo view --json isPrivate,visibility`):** `isPrivate: true`, `visibility: "PRIVATE"` (verified BEFORE `git push` and BEFORE issue creation).
- **Commit SHA (`main`):** `ad937fdecc140b2c49d514e8d37f98c862ad6c21` (`42` clean source/schema/test files: C11+Lean 4 `cad_takeoff/` + `native/` + `formal/Check.lean`, modular `blueprint_engine/{parsers,vector_extract,glyph_decoder,verifier,rate_card,quote_engine,train_synth_char_cnn}.py`, synthetic JSON/CSV rate-card schemas, `Makefile`, `run.py`, `verify.py`, `apros` `README.md`).
- **Collaborator & Access Status (`gh api repos/aska-physical/[REDACTED_SECRET:private_org_ref]/collaborators`):**
  - `abu-aska` (`shah 'dib`): **active** org `admin` (`admin/maintain/push/triage/pull: true`; `0` pending invites).
  - `ahrazzle`: **active** org `admin` (`admin/maintain/push/triage/pull: true`).
  - `orda-aska`: **active** org `admin`.
- **Dataset Request Issue:** `https://github.com/aska-physical/[REDACTED_SECRET:private_org_ref]/issues/1`
  - **Title:** `Data & estimating rules needed to reach 100% accurate live quotes (@abu-aska)`
  - **State / Assignee:** `OPEN`, explicitly tagged `@abu-aska` in title+body and **assigned directly to `abu-aska`** (verified via `gh issue view`).
  - **Scope (`apros` voice, 0 client data):** 3–5 completed project sets (PDFs + filled final quotes, noting Dropbox currently holds blank templates only), unit-rate schedule + waste/markup/tax/rounding rules, drawing-to-quote mapping + top 5–10 estimating traps, hard abstention triggers + deliverable format, and strict Dropbox-only upload instructions.
- **Test & Safety Verification (`PYTHONDONTWRITEBYTECODE=1`):**
  - Native C11 + Lean 4 (`make -B`): clean build (`Takeoff.{chain,room,building,gate}_sound` axioms: `[propext, Classical.choice, Quot.sound]`).
  - 3-mode isolated stdlib+native (`-I -B`, `-I -O -B`, `-I -B -W error`): `43/43` PASS (`0` skips, `0` warnings).
  - 3-mode isolated full venv (`numpy`+`PIL`+`pymupdf`+`openpyxl`, `-I -B`, `-I -O -B`, `-I -B -W error`): `46/46` PASS (`0` skips, `0` warnings), bit-identical `worker_sha256=84951ff4215000ee5d0e1bd0613825dc63554d956a582fd16b511cf30520911d`.
  - Dual quote checkers AST audit: `0` float findings, alpha-skeleton distinct (`quote_checker_direct_q` vs `quote_checker_lcm_int`); adversarial `MUST_ABSTAIN` fault suite PASS.
  - `make clean` + `aletheia audit-check . --lean-audit --safety-scan`: **`PASS`** (`files_scanned=42`, `crlf=0`, `pycache=0`, `leak=0`, `bare_assert=0`, `lean_findings=0`, `safety_findings=0`, `ELF=0`, `WEIGHTS=0`, raw grep `0` client data / `0` host paths / `0` internal IDs / `0` AI vendor names).
