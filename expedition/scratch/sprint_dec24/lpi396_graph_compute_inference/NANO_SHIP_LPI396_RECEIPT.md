# NANO_SHIP_LPI396_RECEIPT

- PR: https://github.com/Moissanite-Labs/weft-loom/pull/66
- PR number: 66
- Title: Add graph-inference third-component study
- Branch: study/graph-inference-third-component (base: main)
- Commit SHA: 63e5efbbccaf9ef0cc6ef086cbc740ae95cfeac5
- Target path: studies/graph-inference-third-component/ (18 files, lean/ subdir preserved)

## Checksums

- Source deliverable pre-flight: 17/17 OK
- Staged copy in repo: 17/17 OK (verified before commit)
- Source deliverable post-ship re-confirm: 17/17 OK
- Zero .lake/, __pycache__/, .pyc or temp files staged

## Pros gate (verify_apros_gate.py --dupes --strict)

- Local staged docs (README.md, FINDINGS.md, GRAPH_INFERENCE_ARCHITECTURE_REPORT.md): 0 failures, 0 warnings
- Local PR body: 0 failures, 0 warnings
- Live PR body read-back: 0 failures, 0 warnings (byte-identical except GitHub trailing newline)
- Hygiene: zero internal IDs, zero /home/ paths or usernames, zero em dashes, final line is the automated-posting blockquote

## CI status (as of receipt)

- Pass: Analyze (actions), Analyze (c-cpp), Analyze (javascript-typescript), Analyze (python), audit-ledger-tooling, indexes, siliconcordat-cut-bundle
- Fail: CodeQL (GitHub Advanced Security), 1 high-severity alert: "DOM text reinterpreted as HTML" at studies/graph-inference-third-component/pareto.html:430 ($('chart').innerHTML=s with unescaped concatenation)

## Known issue (not fixed, by constraint)

- The CodeQL alert sits in pareto.html, part of the sealed, checksum-audited deliverable. Modifying it would break the mandatory 17/17 SHA256SUMS verification and violate the do-not-modify-source rule. Needs owner decision: accept the alert (offline single-user page with embedded local data, minimal exploitability) or authorise a revised deliverable with a new checksum set.

## Cleanup

- [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi396 removed
- deliverable/ untouched throughout
