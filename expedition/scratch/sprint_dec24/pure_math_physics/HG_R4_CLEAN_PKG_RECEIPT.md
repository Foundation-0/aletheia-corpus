# HG R4 Clean Package Receipt

Status: SEALED. All 5 hardened R4 rules enforced. All 8 gates pass.

Rules: (1) --check strictly read-only, zero SHA/mtime changes, clean
REFUSE on null/{} tamper, passes in chmod -R a-w copy; (2) 57 mutation
probes across 6 categories, survivors=0, misattributed=0,
exception_only=0, crash_as_kill=0 (all dynamic, classifier controls
verified); (3) SHA256SUMS.txt covers all 9 files, --check rejects
extra/unlisted/missing; (4) scanner detects /home/, /Users/, LPI-,
ASTRA-, OPUS-, VIBE-, SOL-, SOP-, EXP-Q, CS-, AUDIT-, Track S, agent
names, @-mentions; jargon scrubbed; 6 refusal probes pass; (5) README.md
added, apros --dupes --strict 0 failures 0 warnings.

Gates: --write exit 0; --check x3 modes exit 0 identical stdout empty
stderr; read-only copy exit 0; sha256sum 9/9 OK; apros 0/0; pycache 0;
no push; this receipt.

Core: 471 independent checks (V1:29, V2:236, V3:173, ext:33), 272
verifier checks, 0 unresolved. All mathematics preserved verbatim.
