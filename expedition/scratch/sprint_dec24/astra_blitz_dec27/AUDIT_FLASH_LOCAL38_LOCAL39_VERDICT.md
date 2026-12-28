# Audit Verdict — LOCAL38 (5 Ramsey) & LOCAL39 (14 LJCR Coverings), Wave 2
Date: 2026-12-27. Independent blinded adversarial audit. Env: `CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`.
Sandbox `~/.cache/aletheia-snaps/audit_ramsey5_ljcr14` created, used, destroyed; both source `deliverable/` trees verified untouched afterwards.

## Package A — 5 Checked Ramsey Inequalities: 7/7 PASS
| # | Check | Result | Exact evidence |
|---|---|---|---|
| 1 | Archive & checksum integrity | PASS | `sha256sum -c` 19/19 RC=0 in sandbox AND in `tar.gz` extract; extract byte-identical to sandbox copy; 0 `.lake`/`__pycache__`/`.pyc`/`.o`/`.html` |
| 2 | Independent zero-shared-code audit | PASS | Fresh Python verifier (own bitmask clique/J_m/C_4 search; validated by positive + negative controls): all 5 witnesses OK — n=58/25/30/24/30, symmetric, dot diagonal, digits in range, 0 forbidden monochromatic copies. Colour 1 of `six.txt` confirmed K5-free (Exoo consistency). Package oracles: `replay.sh` RC=0; C++17 `verify`+`reconstruct` clean under `-Werror`; 7 matching output streams (2 Python oracles x 3 modes); 5/5 reconstructions byte-equal; 13/13 Lean masks match witnesses; 392/392 tamper rejections |
| 3 | Lean 4.37.1 clean rebuild | PASS | `lean-toolchain` = v4.37.1; `import Init` only; no `sorry`/custom `axiom`; `lake build --wfail` RC=0; 5/5 `#print axioms` report 0 axioms; `lake env leanchecker --fresh -v Bounds` RC=0 |
| 4 | Honest scope | PASS | `R(J_6,K_6)>=59` attributed to Exoo (ramseygraphs.org 5-6-58-1, arXiv:2310.17099) and disclosed as already implied by survey Table Ia p.6 + §3.1(b); four comparisons stated to "not establish four new records"; sources.json: "No priority claim" |
| 5 | Prose & hygiene gate | PASS | `verify_apros_gate.py --dupes --strict` on README.md: 0 failures, 0 warnings; 0 hits for `/home/`, `/Users/`, `LOCAL38/39`, `LPI-`, `SOP-`, `Track S`, `EXP-Q`, `AUDIT-`, `CS-`, secrets in pristine tree |
| 6 | Clean teardown | PASS | Sandbox `chmod -R u+w` + `rm -rf`, confirmed deleted; source `deliverable` re-verified 19/19 RC=0 |
| 7 | Verdict receipt | PASS | This file |

## Package B — 14 LJCR Covering Design Improvements: 7/7 PASS
| # | Check | Result | Exact evidence |
|---|---|---|---|
| 1 | Archive & checksum integrity | PASS | `sha256sum -c` 48/48 RC=0 in sandbox AND in `zip` extract; extract byte-identical; 0 junk files |
| 2 | Independent zero-shared-code audit | PASS | Fresh Python checker (mark-all-t-subsets method; tamper controls confirmed non-vacuous): ALL 14 designs verified, not just 5 — exact block sizes/counts (17,848 total), points in range, strictly increasing, distinct, 100% exhaustive coverage of all 568,594 required subsets (incl. C(19,9,6)<=550, C(35,6,4)<=4390, C(55,9,3)<=368, C(45,14,3)<=58, C(47,8,3)<=344). All 13 `starts/` archived covers independently verified at LJCR upper counts. Package oracles: `check.py` RC=0 (C++17 `search`+`verify` under `-Werror`; 6 Python oracle runs = 2 scripts x 3 modes agree with C++; 14/14 byte-exact replays; 392/392 tamper rejections); `pack_lean.py` RC=0 (embedded Lean data matches blocks) |
| 3 | Lean 4.37.1 clean rebuild | PASS | v4.37.1; all 8 modules `import Init` only, no `sorry`/`axiom`; per-module `lake build --wfail` RC=0 x8 + aggregate RC=0; 52/52 `#print axioms` = 0 axioms incl. exactly 28 design-level `explicitCover`/`upper` declarations over 14 designs; `leanchecker --fresh -v` RC=0 on all 8 modules |
| 4 | Honest scope | PASS | Later-report column separates the cells: 5 strict post-LJCR wins not beaten later (C(35,6,4) 4390<4404 + 4 n/a), 2 later-report ties (C(19,9,6) 550, C(47,8,3) 344), 7 LJCR-only cuts where later reports are smaller (613/392/535/6000/3030/138/829); dates+credits given; "establish neither priority nor optimality"; scope note: absence of later comparison does not establish priority |
| 5 | Prose & hygiene gate | PASS | `verify_apros_gate.py --dupes --strict` on README.md + METHOD.md: 0 failures, 0 warnings; 0 hygiene/secret hits in pristine tree |
| 6 | Clean teardown | PASS | Sandbox destroyed; source `deliverable` re-verified 48/48 RC=0 |
| 7 | Verdict receipt | PASS | This file |

## Digests
- A `SHA256SUMS` (19 entries): `a90661bd9997855817b1136d3088a0e87be093335ff274781e87484c7f052a0a`; archive `ramsey-ds1-wave2.tar.gz`: `156aff49b53ad4cf186dc28711e3db3ac38c52ff95eba811e4d74be407d71016`
- B `SHA256SUMS` (48 entries): `a7e9f0c5b0c29c1344d8c0ea05d41bc91a4a75068d81d186e42f4f086ec6435f`; archive `covering-designs-wave2.zip`: `441a10a0bedf7b1ea4b2afa2f9b50a53c47c73c762dc6ac245f45a0c95d64d9d`

## Defects found
None in either package. Observations: (1) B's 5/2/7 split is implicit in the README table, not enumerated as categories; (2) auditor operational note: during /tmp cleanup, log files of an unrelated concurrent audit session (`/tmp/lc_*.log`) were removed in error — no package impact.
