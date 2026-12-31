# Upstream issue posting receipt

- Issue URL: https://github.com/evaccorp/spinorflow/issues/1
- Issue number: 1 (repo evaccorp/spinorflow, posted as ahrazzle)
- Title: CPU build/ISA catches, exact Mobius/Poincare bound counterexamples, SMEM liveness accounting, and loxo-rel cross-notes (commit 3cb46d2b)
- Duplicate check: `gh issue list --repo evaccorp/spinorflow --state all` returned zero issues before posting
- Draft file: UPSTREAM_ISSUE_DRAFT.md (this directory)
- Draft SHA-256: b6b4ebed410aaaaaef72f08ab0422f9541d977bfa208f301340dd455bdb4adfa
- Live body SHA-256: 892994a05ddb65d139ce0cc25cd033d2b30d82c555ac721f355aa7c43707bff7 (differs from draft only by one trailing newline added by the GitHub API; content otherwise byte-identical)
- apros gate, staged draft (`verify_apros_gate.py --dupes --strict`): 0 failures, 0 warnings, exit 0
- apros gate, live re-fetched body (`--dupes --strict` on /tmp/spinorflow_live_issue.md): 0 failures, 0 warnings, exit 0
- Leak grep on draft and on live body (ASTRA, LPI-, EXP-, SOP-, KG-, AUDIT-, LOCAL42, T1..T4, claude, opus, codex, mistral, vibe, qwen, gemini, aletheia, astra case-insensitive, [REDACTED_SECRET:unix_home_path], scratch/, /tmp/, em dash, en dash, @): zero hits on both
- Temp file /tmp/spinorflow_live_issue.md deleted after live verification
- Source anchor: audit_astra79/ASTRA79_SPINORFLOW_AUDIT_REPORT.md (all citations, numbers and line references verified against it before drafting)
- Untouched as instructed: cartography/, verification/AUDIT_LOG.md
