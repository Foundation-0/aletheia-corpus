# NANO SHIP: Ready PR #41 — Extremal Graph Theory, Ramsey, Turán, Schur & Erdős-Ko-Rado ([REDACTED_SECRET:private_org_ref])

NEVER call `self.wait`; run synchronous bash commands only.

Ship the verified, audited, sealed package at:
- Source (READ-ONLY — do NOT modify): `$HOME/Projects/expedition/scratch/sprint_dec24/opus56_v43_extremal_ramsey_turan_ekr/deliverable`
- Target repo: `[REDACTED_SECRET:private_org_ref]`
- Target folder: `studies/extremal-ramsey-turan-ekr/`
- Branch name: `studies/extremal-ramsey-turan-ekr`
- PR type: **Ready** (NOT draft, base `main`)
- Output receipt (REQUIRED): `$HOME/Projects/expedition/scratch/sprint_dec24/opus56_v43_extremal_ramsey_turan_ekr/NANO_SHIP_OPUS56_V43_RECEIPT.md`

## Mandatory Steps (Execute Cleanly in `/tmp/ship_v43_definition_pr`)
1. **Clean Clone & Copy:**
   - Remove any stale `/tmp/ship_v43_definition_pr`, `/tmp/pr_body_v43.md`, `/tmp/pr_live_v43.md`.
   - Clone `[REDACTED_SECRET:private_org_ref]` cleanly via `gh repo clone [REDACTED_SECRET:private_org_ref] /tmp/ship_v43_definition_pr -- --depth 1` and create branch `studies/extremal-ramsey-turan-ekr` from `main`.
   - Copy ALL files from `deliverable/` into `/tmp/ship_v43_definition_pr/studies/extremal-ramsey-turan-ekr/` (preserving hidden files like `.gitignore`, excluding any `.lake/`, `__pycache__/`, `.pyc`, `.log`).
2. **Pre-Commit Verification inside Staged Folder:**
   - Run `(cd /tmp/ship_v43_definition_pr/studies/extremal-ramsey-turan-ekr && sha256sum -c --status SHA256SUMS)` — must exit 0 (40/40 OK).
   - Confirm 41 total files staged (40 hashed + `SHA256SUMS`), ZERO `.lake/`, `__pycache__/`, `.pyc`, `.log`, ZERO `/home/` or `/Users/` paths, ZERO em dashes (`—`), ZERO internal IDs (`OPUS56`, `V43`, `Track S`, `EXP-Q`, `LPI-`, `SOP-`, `CS-`, `AUDIT-`), ZERO model/vendor/CLI names.
   - Run `python3 -I -B $HOME/Projects/expedition/scripts/verify_apros_gate.py /tmp/ship_v43_definition_pr/studies/extremal-ramsey-turan-ekr/README.md /tmp/ship_v43_definition_pr/studies/extremal-ramsey-turan-ekr/RESULTS.md --dupes --strict` — must pass `0` failures, `0` warnings.
3. **Commit & Push (Exact Author Identity, Zero Trailers):**
   - Set git user in the temp clone:
     `git config user.name "shahid arifuddin"`
     `git config user.email "shahid@askaconsult.com"`
   - Commit title: `Add exact Lean 4.37.1 Turan, C4-free, Ramsey, Schur and EKR study`
   - Zero `Co-Authored-By` trailers!
   - Push branch `studies/extremal-ramsey-turan-ekr` to `origin`.
4. **PR Body (Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST!):**
   - Write a crisp, factual, Raz-voice PR body to `/tmp/pr_body_v43.md` covering:
     - Folder `studies/extremal-ramsey-turan-ekr/`, standalone `Init`-only Lean `4.37.1` (`packages: []`, `lake build --wfail` 0 warnings, `leanchecker --fresh` exit 0),
     - **324 public theorems** (33 axiom-free, 0 forbidden axioms across 1,562 scanned constants),
     - Five pillars: Turan (`turan_bound`, exact gap `s(r-s)`, Mantel equality, saturation), `C_4`-free integer Cauchy-Schwarz (`4e^2 - 2ne <= n^2(n-1)`, Fano/Heawood/windmill equality, exact `ex(n; C_4)` for `n=4..8`), Ramsey & Schur (`R(3,3)=6`, `R(3,4)=9`, `R(3,5)=14`, `R(4,4)=18`, `S(1)=1`, `S(2)=4`, `S(3)=13`), Erdős-Ko-Rado via Katona's circle lemma (`n >= 2k`, star sharpness), and sound certificate checker (`12` kinds, `30` typed fault codes, `check_sound`),
     - Verification: `1,374/1,374` exact Lean==Python fault-code parity (174 stored + 1,200 seeded mutants hitting all 30 fault codes), 3-mode byte-identical stdlib-only zero-float zero-assert Python verifier, `10/10` Lean negative controls refused, `8/8` tampered packages refused, `40/40 SHA256SUMS`,
     - Honest corrections/scope notes (e.g., `C_5` and Petersen are `C_4`-free examples rather than extremal since `ex(5; C_4)=6` and `10` vertices allow at least `16` edges; differences `{+-1, +-5}` mod 13 are nonzero cubes rather than quadratic non-residues).
   - ZERO em dashes (`—`), ZERO internal IDs, ZERO model/vendor/CLI names, ZERO host paths!
   - Verify `/tmp/pr_body_v43.md` with `python3 -I -B $HOME/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr_body_v43.md --dupes --strict` — must be `0` errors, `0` warnings! If any issue, revise and re-run until `0/0`.
5. **Open Ready PR, Live Read-Back & CI Verification:**
   - Open Ready PR (NOT draft):
     `gh pr create --repo [REDACTED_SECRET:private_org_ref] --base main --head studies/extremal-ramsey-turan-ekr --title "Add exact Lean 4.37.1 Turan, C4-free, Ramsey, Schur and EKR study" --body-file /tmp/pr_body_v43.md`
   - Read back the LIVE PR body via `gh pr view <num> --repo [REDACTED_SECRET:private_org_ref] --json body --jq .body > /tmp/pr_live_v43.md` and run `verify_apros_gate.py /tmp/pr_live_v43.md --dupes --strict` (must be `0/0`!).
   - Wait for CI checks with `gh pr checks <num> --repo [REDACTED_SECRET:private_org_ref] --watch` (all checks must PASS, exit 0!).
6. **Cleanup & Receipt:**
   - Delete `/tmp/ship_v43_definition_pr`, `/tmp/pr_body_v43.md`, `/tmp/pr_live_v43.md`.
   - Write `$HOME/Projects/expedition/scratch/sprint_dec24/opus56_v43_extremal_ramsey_turan_ekr/NANO_SHIP_OPUS56_V43_RECEIPT.md` with PR URL, PR number, branch, commit SHA, author/zero trailers confirmation, file & SHA256SUMS counts, hygiene zeros, staged + live `apros` results, full CI check summary, and cleanup confirmation.
