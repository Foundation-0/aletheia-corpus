# NANO SHIP RECEIPT: Physics Axiom-Deletion Study

## Pull request

- URL: https://github.com/[REDACTED_SECRET:private_org_ref]/pull/46
- PR number: 46
- Repo: [REDACTED_SECRET:private_org_ref]
- Base: main
- Head branch: study/physics-axiom-deletion
- Commit SHA: 0c757d430039eb211ddf47bd9619548bac1c567b
- Target path: studies/physics-axiom-deletion/ (14 files: 13 deliverable files plus regenerated SHA256SUMS)

## Pre-ship fix applied

- AXIOM_DELETION_PHYSICS_REPORT.md line 64 heading: "## 4. Novelty, stated plainly" changed to "## 4. Novelty classes" (the only audit blocker; zero mathematical or code changes).
- SHA256SUMS regenerated over the same 13-file set (excluding SHA256SUMS itself and all .lake caches).

## Checksums

- `sha256sum -c SHA256SUMS` inside studies/physics-axiom-deletion/: 13/13 OK, exit 0.

## Prose gate (apros, local)

Command: `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict`

- README.md: PASS, 0 failures, 0 warnings, exit 0.
- FINDINGS.md: PASS, 0 failures, 2 warnings (A8 paragraph-too-long, lines 3 and 7; non-blocking, pre-existing), exit 0.
- AXIOM_DELETION_PHYSICS_REPORT.md: PASS, 0 failures, 5 warnings (A8 paragraph-too-long, lines 36, 52, 56, 83, 94; non-blocking, pre-existing), exit 0.
- PR body draft /tmp/pr_body_phys_axdel.md: PASS, 0 failures, 1 warning (A8, bullet list block), exit 0.

## Hygiene scans (studies/physics-axiom-deletion/)

- Forbidden strings `/home/`, `shahid`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`: 0 hits.
- Em-dashes U+2014: 0 hits.
- Model/vendor/CLI names (claude, anthropic, openai, gpt, gemini, mistral, llama, ollama, cursor, copilot, vscode, codex, vibe): 0 hits.

## Python verification

- `python3 -I -B verify_axiom_deletion.py`: PASS, "17 models, 31 negative controls rejected as predicted", exit 0.
- `python3 -I -B run_all.py`: source scan clean (no bare assert, no float); all three modes (`-I -B`, `-I -O -B`, `-I -B -W error`) exit 0 with identical PASS; receipts byte-identical, sha256 d8b986ff2302dabe87730881d906db792c037ff4c8f2ea9e71e677d66046323a, matching stored receipt.json; exit 0.

## Live verification

- Live PR body fetched via `gh pr view 46 --json body` and written to /tmp/live_pr_body_phys_axdel.md: apros gate --dupes --strict PASS, 0 failures, 1 warning (A8), exit 0. Body matches the staged draft (GitHub appends one trailing newline).
- Footer present exactly once: "> Automated posting by agentic team with human oversight."

## CI

- Check "verify" (https://github.com/[REDACTED_SECRET:private_org_ref]/actions/runs/52101730228/job/161104048552): pass, 7s.

## Cleanup

- /tmp/ship_lpi378_physics deleted after push and verification.
- /tmp/pr_body_phys_axdel.md and /tmp/live_pr_body_phys_axdel.md deleted.
