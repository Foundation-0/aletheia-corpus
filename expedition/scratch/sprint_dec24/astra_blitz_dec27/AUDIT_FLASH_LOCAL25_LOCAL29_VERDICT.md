# AUDIT FLASH — LOCAL25 (64 covering-code bounds) & LOCAL29 (25+10 girth-5 Turán bounds)

Independent blinded adversarial audit. Sandbox: `$HOME/.cache/aletheia-snaps/audit_cov64_girth25/` (removed). Sources untouched.

## Package A — 64 covering-code bounds (53 mixed + 11 uniform)
| # | Check | Result |
|---|-------|--------|
| 1 | Archive+checksums: `sha256sum -c` 22/22 in sandbox AND after `deliverable.tar.gz` extract; archive==tree; 0 junk (`.lake/__pycache__/.pyc/.o/.html`) | PASS |
| 2 | Independent math: submission `replay.py` C++17 + 3 Python modes each matched 64 rows & rejected 15 corruptions; auditor's own verifier re-derived all 53 mixed (V,W,C,k,lower; lower>table & >van Lint–van Wee; independent vLvW max-over-h matches; k maximiser) + 11 uniform (lower=⌈num/den⌉>table, m=R+1) + all 272 tree-certificate nodes — 0 fails; 6 general inequalities (excess,lower,branch,push,three,finalBound) match PROOFS.md; zero overlap with 116 earlier uniform (q∈7..16, shared=0) | PASS |
| 3 | Lean v4.37.1, only `import Init`, 0 sorry/axiom; `lake build --wfail` RC=0; 70/70 theorems zero-axiom (6 general + 64 instances); `leanchecker --fresh -v Covering` RC=0 | PASS |
| 4 | Scope honest: "lower bounds only", "neither exact minima nor global priority"; vLvW-vs-table "30 of 53" confirmed = 30 | PASS |
| 5 | apros gate `--dupes --strict`: 0 fail / 0 warn; secret/ID scan (`/home/`,`/Users/`,LOCAL25,LPI-,SOP-,etc.): 0 hits | PASS |
| 6 | Teardown: sandbox removed; source `deliverable/` still 22/22, 0 junk leaked | PASS |
| 7 | Verdict receipt written | PASS |

**A: 7/7 PASS.** SHA256SUMS sha256: `3cd78f9b3daa1a4f5cb0d6f15c4d60c7fa9e754844ccfb374c1c6ef4da192b0a`

## Package B — 35 girth-5 graphs (25 direct n=186..210 + 10 at 211..220)
| # | Check | Result |
|---|-------|--------|
| 1 | Archive+checksums: `sha256sum -c` 61/61 in sandbox AND after `affine-girth-five.zip` extract; archive==tree; 0 junk | PASS |
| 2 | Independent math: submission `audit.py` 7 programs (walks C++ + layers.py + paths.py ×3 modes) verified 35 & rejected 280; auditor's own fresh verifier: all 35 graphs simple undirected, exact n/m (1089..1330 / 1341..1434), 0 triangles, 0 C4, total 44042 edges; separate BFS confirms girth exactly 5 for all 35 — 0 fails | PASS |
| 3 | Lean v4.37.1, only `import Init`, 0 sorry/axiom; `lake build --wfail` RC=0; 36/36 zero-axiom (certify + 35 bounds); `leanchecker --fresh -v Girth` RC=0 | PASS |
| 4 | Scope honest: "maximum possible edge counts remain open", "no claim about cages"; 211..220 separated as 10 non-direct rows ("do not count toward the 25 direct improvements") | PASS |
| 5 | apros gate `--dupes --strict`: 0 fail / 0 warn; secret/ID scan: 0 hits | PASS |
| 6 | Teardown: sandbox removed; source `deliverable/` still 61/61, 0 junk leaked | PASS |
| 7 | Verdict receipt written | PASS |

**B: 7/7 PASS.** SHA256SUMS sha256: `31164c90288a29154e8269d993b4c6b359831762fd2c7a0c2fdad33b5a27f2fe`

## Archive digests
- `deliverable.tar.gz`: `12ea782f73f1f8ba3c564721f1054ebe914e12f705250e784cb8032ec11e93a6`
- `affine-girth-five.zip`: `5273c579a0145db49dfd2f1a7d69343bf1bd0626f3836c46376429e0bf10d337`

## Defects found: NONE. Both packages 7/7 PASS — cleared for publication.
