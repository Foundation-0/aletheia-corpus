# Ship receipt: shtuka bedrock PR

- PR: https://github.com/Foundation-0/math0/pull/598
- Commit: 7cd2f0ca8050fe9ac9952535aba79de67ed03125
- Branch: studies/shtuka-bedrock-integral-spectral-realizability
- Primary stdout (standalone, 791 B): sha256 95a12b5226bc43141fbb84df86e6fffb1c5a368e19668439b6ade1c25a8b6b91
- Independent stdout (871 B): sha256 4bed1dd9684ec6583bcc123dca6f14c4962af90b5df6b8913bc068e65f41165c
- Primary checks: 158,629 standalone (158,643 with refs/, incl. 3,638 matched controls, 14 verbatim ranges)
- Independent checks: 6,624 action/interval pairs over rank-2 mod-4 module
- Both verifiers: RC=0, 0 B stderr, PYCACHE=0, byte-identical stdout across -I -B, -I -O -B, -I -B -W error
- SHA256SUMS.txt: 7 files, sha256sum -c passes 100%
- apros gate --dupes --strict: 0 failures on all staged .md + live PR body (A8 warnings only on source math docs)
- NO_FORCED_LINK beyond finite hypotheses
