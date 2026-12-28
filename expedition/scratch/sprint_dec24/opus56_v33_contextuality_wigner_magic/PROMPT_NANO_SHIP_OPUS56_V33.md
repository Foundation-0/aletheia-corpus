You are shipping a verified, blinded-audit-PASS pure-mathematics Lean 4.37.1 (`Init`-only) study to our public org repository `[REDACTED_SECRET:private_org_ref]` via a clean pull request.

STRICT RULES:
- CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`). NEVER touch the GPU!
- BEFORE drafting the PR title or body, read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` in full and follow Raz's voice strictly (British spelling where natural, zero em dashes, zero stock intros/LLM fluff, zero internal IDs like `OPUS56*`/`V33`/`SOP-*`/`LPI-*`/`Track S*`/`EXP-Q*`/`AUDIT-*`/`CS-*`/`#45xx`, zero `[REDACTED_SECRET:unix_home_path]` host paths, zero agent/model/vendor names, exact once-per-thread attribution footer matching Raz's style).
- Check `gh pr view 60 --repo [REDACTED_SECRET:private_org_ref] --json title,body,isDraft` to match the exact repo conventions, draft/ready state, and attribution footer style used on `[REDACTED_SECRET:private_org_ref]#60`.
- Author & committer MUST be `shahid arifuddin <shahid@askaconsult.com>` with ZERO `Co-Authored-By` trailers.
- NEVER modify any tracked/hashed file inside `deliverable/` — copy verbatim so all `27/27` `SHA256SUMS` match bit-for-bit! Confirm `.lake/` is absent (already removed per R1).
- NEVER push to `main` directly; push ONLY to a fresh feature branch off `origin/main` and open a PR matching `#60`.

SOURCE DELIVERABLE (read-only):
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v33_contextuality_wigner_magic/deliverable/`
- Reference report (for accurate numbers ONLY — do not leak any internal IDs): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v33_contextuality_wigner_magic/OPUS56_V33_REPORT.md`
- Blinded audit verdict (R1 `.lake/` already resolved at source): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v33_contextuality_wigner_magic/AUDIT_FLASH_OPUS56_V33_VERDICT.md`

TARGET REPO & PATH:
- Repo: `[REDACTED_SECRET:private_org_ref]`
- Branch: `studies/contextuality-wigner-magic-thresholds` (branched cleanly from latest `origin/main` in a fresh temporary workdir `mktemp -d`, cleaned up after push)
- Target directory inside repo: `studies/contextuality-wigner-magic-thresholds/`

STEPS:
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and inspect `[REDACTED_SECRET:private_org_ref]#60` (`gh pr view 60 --repo [REDACTED_SECRET:private_org_ref] --json title,body,isDraft`).
2. Clone `[REDACTED_SECRET:private_org_ref]` cleanly into a temp directory (`mktemp -d`), create branch `studies/contextuality-wigner-magic-thresholds` off `origin/main`, and copy `deliverable/.` into `studies/contextuality-wigner-magic-thresholds/`.
3. Verify inside the staged repo directory BEFORE committing:
   - Confirm `studies/contextuality-wigner-magic-thresholds/.lake` does NOT exist (0 `.lake/` artifacts anywhere).
   - Run `(cd studies/contextuality-wigner-magic-thresholds && sha256sum -c --status SHA256SUMS)` -> exit 0 (`27/27` files).
   - Check `git check-ignore` on all 27 hashed files (plus `SHA256SUMS` itself) so NO hashed file (e.g., `.txt` or `.log`) is silently dropped by `.gitignore`; use `git add -f` if needed, and confirm `git ls-files studies/contextuality-wigner-magic-thresholds/` contains ALL 27 hashed files + `SHA256SUMS` = 28 tracked files (or 29 if `.gitignore` is tracked and not in `SHA256SUMS` — verify exact count cleanly!).
   - Verify 0 `.lake/`, 0 `.pyc`, 0 `__pycache__`, 0 weights, 0 ELF binaries, 0 `/home/` paths, 0 internal IDs, 0 agent/vendor names.
   - Verify `verify_apros_gate.py --dupes --strict` on `README.md` and `FINDINGS.md` both exit 0 (`0 failure(s), 0 warning(s)`).
   - Run `python3 -I -B verify_independent.py` (or check `--help` / run all 3 modes `-I -B`, `-I -O -B`, `-I -B -W error` without dirtying tracked files or creating `__pycache__`) to confirm clean execution in the repo path.
4. Commit as `shahid arifuddin <shahid@askaconsult.com>` with zero `Co-Authored-By` trailers and a crisp neutral commit message.
5. Draft the PR body in a temp file covering all proved results honestly (309 public Lean 4.37.1 theorems, 18 axiom-free, 0 forbidden axioms, `leanchecker --fresh` PASS, Peres–Mermin `5/6` & GHZ `3/4` cohomological ceilings, exact ring identity `S^2 + T^2 = 8` for `T = A0(B0-B1) + A1(B0+B1)` and vector-level rigidity `‖Sψ‖^2 = 8‖ψ‖^2 ⇔ Tψ = 0` with `14/5` & Pell family `v^2 = 8 - 4/h^2`, qutrit Wigner negativity over `Q[ω]` with Strange `t >= 3/4` full stabiliser-mixture threshold vs Norrell `3/5` at shared norm `5/3`, `[[7,1,3]]` Steane vs `[[15,1,3]]` punctured Reed–Muller triorthogonal Eastin–Knill split + general `F_2` Fredholm duality & MacWilliams acceptance identity, Bravyi–Kitaev 15-to-1 palindromic reduction `v^3 + v^2 - 2v - 16 = 0` (`(0.141480292656, 0.141480292657)`) & 5-to-1 `7(1-2p)^2 = 3` (`(0.172673, 0.172674)`), irrationality of both fixed points and crossing rate `(0.118266, 0.118267)`, and honest scope disclosures: forward-only Hudson, Clifford-inequivalent state comparison, physical-circuit noise reduction assumed outside Lean). Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <pr_body.md> --dupes --strict` until `0 failure(s), 0 warning(s)`.
6. Push branch to `origin` and open PR on `[REDACTED_SECRET:private_org_ref]` (matching `#60`'s draft/ready state).
7. Live read-back check: fetch live PR body via `gh pr view <num> --repo [REDACTED_SECRET:private_org_ref] --json body --jq .body > /tmp/pr_def_live.md` and run `verify_apros_gate.py /tmp/pr_def_live.md --dupes --strict` (`0 failure(s), 0 warning(s)`).
8. Poll `gh pr checks <num> --repo [REDACTED_SECRET:private_org_ref]` until ALL CI and CodeQL checks finish (allow up to 6 minutes; if repo has 0 configured checks, verify explicitly via `gh pr checks` and `gh api repos/[REDACTED_SECRET:private_org_ref]/actions/workflows`).
9. Clean up temp directories and write a concise receipt (`<= 45` lines) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v33_contextuality_wigner_magic/NANO_SHIP_OPUS56_V33_RECEIPT.md`
   including exact PR number, URL, branch, commit SHA, R1 `.lake/` absence verification, `SHA256SUMS` status, `apros` live read-back status, exact CI + CodeQL check results, and final status (`SHIPPED_CI_GREEN` or `BLOCKED`).
