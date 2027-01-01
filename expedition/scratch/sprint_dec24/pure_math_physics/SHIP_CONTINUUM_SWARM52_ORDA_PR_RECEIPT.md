# SHIP_CONTINUUM_SWARM52_ORDA_PR_RECEIPT

PR: https://github.com/Foundation-0/continuum/pull/110 (OPEN, 8 files)
Commit: 59e5105d45ca6f7322f544d086e8ca52076a8ef3
Branch: studies/equilibrium-bedrock-resolution-horizon-synthesis

Verifier stdout SHA-256 (byte-identical across all 3 modes):
  primary:     b35586c8c6850ea19841f594fddb23a3b21c6f13888562bc60e81a95dc315a57 (436 B)
  independent: 64bee5a1bc3803d4153df4d03f56d483e35dd0a6c7edfdfc4430f52e735a3578 (261 B)

Modes (python3 -I -B, -I -O -B, -I -B -W error): RC=0, stdout identical, stderr 0 B, PYCACHE=0.
sha256sum -c SHA256SUMS.txt: 7/7 OK (covers every file except itself).
apros gate --dupes --strict: 0 failures, 0 warnings (5 .md files + PR body, local and live).
Grep: 0 em/en dashes, 0 /home/ paths, 0 internal IDs or vendor names in .md + PR body.
Scrub: refs/ path citations replaced with neutral attributions (quotations preserved); NS388/GR390 sentence removed; audit/receipt narratives updated to the shipped standalone layout; paragraphs reflowed with blank lines only, whitespace-normalised content verified identical.
Verifiers need no ./refs/ at runtime (self-contained, no patching needed); quotation checks skip gracefully when absent.
Note: sealed .py verifiers retain inert refs/ anchor keys (dead code when refs/ is absent); scrub scope was .md per brief.
Clone /tmp/ship_continuum_swarm52, /tmp/pr_body_swarm52.md and all temp artifacts deleted.
