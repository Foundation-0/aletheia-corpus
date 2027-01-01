# SHIP_MATH0_SWARM44_WEIL_PR_RECEIPT

PR: https://github.com/Foundation-0/math0/pull/606
Branch: studies/finite-weil-li-polya-spectral-obstructions
Commit: b5feb35

Deliverables (8 files in studies/finite-weil-li-polya-spectral-obstructions/):
WEIL_LI_POLYA_SPECTRAL_OBSTRUCTIONS.md, RECURSIVE_WHY_PEEL_WEIL_LI_POLYA.md,
WEIL_LI_POLYA_ADVERSARIAL_AUDIT.md, WEIL_LI_POLYA_RECEIPT.md, README.md,
verify_weil_li_polya.py, verify_weil_li_polya_independent.py, SHA256SUMS.txt.

Verifiers: both pass under -I -B, -I -O -B, -I -B -W error. RC=0, stdout
byte-identical across modes, 0 B stderr, PYCACHE=0.
stdout SHA-256: a6998649... (2468 B), d41b5077... (2680 B).

sha256sum -c SHA256SUMS.txt: 7/7 OK.
apros gate --dupes --strict: all 5 .md files + PR body, 0 failures, 0 warnings.
Leak scan: 0 em/en dashes, 0 /home/ paths, 0 internal IDs, 0 model/vendor names.
Live PR body re-fetched and gate-verified: 0 failures, 0 warnings.

NO_FORCED_LINK preserved: finite theorems only, no claim about global RH.