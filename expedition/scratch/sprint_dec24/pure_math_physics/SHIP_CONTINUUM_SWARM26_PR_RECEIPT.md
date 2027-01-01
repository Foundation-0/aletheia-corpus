# SHIP_CONTINUUM_SWARM26_PR_RECEIPT

PR: https://github.com/Foundation-0/continuum/pull/108
Commit: 3d7f233f8cf10a59d0cbf1a6fcd9bcfcc35297fe
Branch: studies/ns388-gr390-exact-operator-frontier

Verifier stdout SHA-256 (byte-identical across all 3 R4 modes):
  frontier:     3ebd2319c0354d5ecd2decf59e65d06cd3c2da440cd2f8e6d673065406e92e6d (224 B)
  independent:  2abcf185481ffbbf46bd0df4ef38ee5a6363b78d0c99b6f7763b1f05766fa751 (502 B)

R4 modes (python3 -I -B, -I -O -B, -I -B -W error): RC=0, stdout identical, stderr 0 B, PYCACHE=0.
sha256sum -c SHA256SUMS.txt: 10/10 OK.
apros gate --dupes --strict: 0 failures, 0 warnings (all 7 .md files + PR body, local and live).
Grep: 0 em/en dashes, 0 /home/ paths, 0 Swarm/LPI-/SOP-/claude/codex/astra/mistral/gemini.
Verifiers require no ./refs/ at runtime (self-contained, no patching needed).
