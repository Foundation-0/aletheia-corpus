# BatteryCert-Q PR ship receipt

- PR: https://github.com/[REDACTED_SECRET:private_org_ref]/pull/28 (OPEN, MERGEABLE), branch `feat/battery-cert-q-bess-thermal-runaway`, commit `74600bf` on latest `main` (`f728fe8`).
- Payload: `deliverable/.` copied to `studies/battery-cert-q/` (13 files, 5 certificates + checker + generator + 2 test suites + 3 Markdown + SHA256SUMS).
- `sha256sum -c SHA256SUMS` inside the repo: 12/12 OK. Zero `__pycache__`, zero `/home/` paths, zero em dashes, zero internal IDs (R4, Track S*, EXP-*, SOP-*, CS-*, LPI-*, Wave-*, Round-*) in shipped files.
- Checker re-run in repo: exit 0 (ACCEPT) 5/5 + paired comparison; 3 interpreter modes (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identical, SHA-256 `ea2fbc5d30c65c066864230c2d4d103c5d84e03e21a436654de57ce2070363da` (matches sealed value).
- `arithmetic_tests.py` PASS (1,841 tube steps, 41,872 exp control pairs); `mutation_tests.py` PASS (231/231 killed pinned and unpinned, 462 runs, 0 false accepts, 0 crashes).
- `verify_apros_gate.py --dupes --strict`: 0 failures, 0 warnings on shipped README.md, FINDINGS.md, THEOREMS.md and on the PR body, both local file and live fetched body (byte-identical modulo trailing newline).
- PR body carries the lumped-cell / illustrative-parameters scope caveat and the `> Automated posting by agentic team with human oversight.` footer.
- CI: `hunt-verify` workflow check `verify` PASS (6 s, run 52055012365); no hunt report in this PR so front-matter validation is vacuous.
