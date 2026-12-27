# Ship Two Verified Cross-Family Studies as Clean PRs: Universal Exact-Rational Certificates -> `[REDACTED_SECRET:private_org_ref]` & Kintali Counting Audit -> `Foundation-0/math0`

You are a fast, careful PR-shipping worker (`vibe / mistral-5-0-nano`). Keep CPU light (`<= 2` workers), zero GPU (`CUDA_VISIBLE_DEVICES=""`).

**MANDATORY EXTERNAL WRITING RULES (READ `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST!):**
- ZERO internal IDs (`V6`, `M2`, `R1`/`R2`/`R4`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `Track S*`, `EXP-*`, `Wave-*`, `Round-*`).
- ZERO `/home/` or local paths anywhere in committed files, code, or PR bodies.
- ZERO em-dashes (`—`, U+2014). Use commas, colons, parentheses, or ` - `.
- Gate EVERY committed `README.md`, `FINDINGS.md`, `R2_AUDIT_FINDINGS.md` (rename cleanly if needed so no internal prefix like `R2_` leaks? Actually check `verify_apros_gate.py` on all markdown files AND PR bodies!) with:
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` (`0/0` PASS) BEFORE `gh pr create` AND on live read-back (`gh pr view <num> --repo <owner/repo> --json body -q .body`) AFTER posting!
- Include `> Automated posting by agentic team with human oversight.` once at the bottom of each PR body.

---

## PR 1 — Universal Exact-Rational Certificate Compiler & Lean 4 Proof Suite -> `[REDACTED_SECRET:private_org_ref]`
- Source dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v6_universal_cert_metatheory/deliverable/`
- Steps:
  1. Clone `[REDACTED_SECRET:private_org_ref]` `main` into `/tmp/ship_v6_def`, inspect `.github/workflows/` and existing `studies/*` layout so our study matches repo CI conventions cleanly.
  2. Create branch `study/universal-rational-certificates` and copy deliverable files into `studies/universal-rational-certificates/` (EXCLUDE `lean/.lake` build cache and `__pycache__` — include `lean/UniversalCert.lean`, `lean/lakefile.toml`, `lean/lake-manifest.json`, `lean/lean-toolchain`, `lean/check.sh`, `lean/replay.txt`, all `.py`, `specs/`, `certs/`, `.md`, and regenerated `SHA256SUMS`!).
  3. Check ZERO `/home/` paths, ZERO bare `assert`s (`rg -n '^\s*assert\b'`), and ZERO internal IDs in committed files. (If `R2_AUDIT_FINDINGS.md` triggers an internal ID or filename issue, rename it to `AUDIT_FINDINGS.md` and update any link + `SHA256SUMS` cleanly!)
  4. Run `run_all.py` under ALL THREE flags (`-I -B`, `-I -O -B`, `-I -B -W error`) and verify `RC=0`! Regenerate `SHA256SUMS` covering every tracked file in the study directory (`sha256sum -c SHA256SUMS` `RC=0`).
  5. Gate `README.md`, `FINDINGS.md`, `AUDIT_FINDINGS.md`, and drafted PR body with `verify_apros_gate.py --dupes --strict` (`0/0` PASS).
  6. Commit, push `study/universal-rational-certificates`, open PR on `[REDACTED_SECRET:private_org_ref]`, verify live PR body via `verify_apros_gate.py --dupes --strict` (`0/0`), and check `gh pr checks`.

## PR 2 — Audit of Kintali's Counting Argument & Scaled Kannan Bound -> `Foundation-0/math0`
- Source dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_batch_dec27_b/m2_audit/deliverable/`
- Steps:
  1. Clone `Foundation-0/math0` `main` into `/tmp/ship_m2_math0`, inspect `.github/workflows/` and `studies/*` layout.
  2. Create branch `study/kintali-counting-and-scaled-kannan-audit` and copy all deliverable files (excluding `.lake` / `__pycache__`) into `studies/kintali-counting-and-scaled-kannan-audit/`.
  3. Check ZERO `/home/` paths, ZERO bare `assert`s, ZERO internal IDs in committed files, verify all Python scripts run cleanly under `-I -B`, `-I -O -B`, `-I -B -W error` (`RC=0`), and verify `sha256sum -c SHA256SUMS` (`RC=0`).
  4. Gate `README.md`, `FINDINGS.md`, and drafted PR body with `verify_apros_gate.py --dupes --strict` (`0/0` PASS).
  5. Commit, push, open PR on `Foundation-0/math0`, verify live PR body via `verify_apros_gate.py --dupes --strict` (`0/0`), and check `gh pr checks`.

## Receipt & Cleanup
Write a concise receipt (`<= 35` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/NANO_SHIP_V6_M2_RECEIPT.md` with PR URLs, commit SHAs, `apros 0/0` checks, and CI statuses. Remove `/tmp/ship_v6_def` and `/tmp/ship_m2_math0`.
