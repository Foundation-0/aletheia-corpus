# Blinded Audit Verdict — Simplicial Topology / Sperner Package

**VERDICT: PASS**

Defect counts: **R1_critical: 0 · R2_major: 0 · R3_minor: 2**

All seven audit gates were executed. Every soundness-critical check passed.
Two minor robustness observations (R3) are recorded below; neither permits a
false acceptance, and both are already mitigated by the package's manifest
check and documented reproduce procedure, which were independently verified.

Auditor note on scope: the audit prompt's template numbers ("6/6 tampered
package rejections", "6 false Lean claims") did not match the package's actual
structure (44 stored refusals, 1200 mutants, 6 certificate kinds). The auditor
therefore constructed its own negative controls: **9 false Lean claims**
(6 false "accepted" verdicts, one per certificate kind, plus 3 false
mathematical claims) and **6 tampered packages**. Results are reported honestly
below, including the two cases that did not behave ideally.

---

## Gate 1 — Manifest, cleanliness, apros: PASS

- `sha256sum -c SHA256SUMS`: **46/46 OK** (46 entries, 47 files on disk;
  `SHA256SUMS` itself is not self-listed).
- Forbidden patterns in `SHA256SUMS` and in all file contents: 0 `.lake/`,
  0 `__pycache__/`, 0 `.pyc`, 0 `.log`, 0 `/home/` host paths, 0 internal IDs
  (`OPUS56_*`, `EXP-Q*`, `SOP-*`, `LPI-*`, `CS-*`, `Track S*`), 0 model/vendor
  names, 0 secrets. Also 0 such artifacts on disk in the source deliverable.
- `python3 -I -B .../verify_apros_gate.py README.md FINDINGS.md --dupes --strict`:
  `PASS README.md`, `PASS FINDINGS.md`, `summary: 0 failure(s), 0 warning(s)`,
  exit 0.

## Gate 2 — Lean 4.37.1 clean rebuild and independent kernel check: PASS

Sandbox: copied to `/tmp/audit_v40_sandbox` (since deleted); source deliverable
never written to (0 `.lake`/`__pycache__`/`.pyc` created there).

- `lean/lean-toolchain` = `leanprover/lean4:v4.37.1`; `lakefile.toml` /
  `lake-manifest.json`: zero external dependencies (`"packages": []`).
- Forbidden-construct scan of `SimplicialTopology.lean`,
  `SimplicialTopology/*.lean`, `PrintAxioms.lean`, `PrintVerdicts.lean` for
  `sorry`, `admit`, `axiom`, `native_decide`, `Lean.ofReduceBool`,
  `Lean.trustCompiler`, `unsafe`, `implemented_by`, `extern`: **0 matches**.
- `lake build --wfail`: exit 0, 65 jobs, no warnings (warnings-as-errors was
  on), ~34 s.
- `lake env leanchecker --fresh -v SimplicialTopology`: exit 0 (~89 s),
  independent kernel replay of the whole library.
- `lake env lean PrintAxioms.lean`: exit 0; output **624 lines, byte-identical
  to `data/lean_axioms_receipt.txt`** (SHA-256
  `794632accdf74b2030db10f798b58a377725b24a7f0bd701760d512eb7f5e0ed` both).
  Axiom usage across all 624 constants: only `propext` (445), `Classical.choice`
  (411), `Quot.sound` (384) — the three standard Lean axioms; **0 forbidden
  axioms** (no `sorryAx` or anything beyond the standard three).

## Gate 3 — 3-mode Python execution, parity, hygiene: PASS

- `python3 -I -B src/verify.py`, `python3 -I -O -B src/verify.py`,
  `python3 -I -B -W error src/verify.py` (all with `PYTHONDONTWRITEBYTECODE=1`):
  **all exit 0**, all print `RESULT PASS`, and all three outputs are
  **byte-identical**, SHA-256
  `c7c66e06ec2de530671b078ab5bcb5654d2f3848f07c2c7692faa41a0f7f70fb`
  (matches the claimed `c7c66e06...`; also byte-identical to the stored
  `data/verifier_receipt.txt`). No `__pycache__`/`.pyc` produced.
- Verdict parity: **138 stored certificates** (94 accepted + 44 refused,
  one per fault, all 45 verdict codes seen) + **1200 random mutants**
  (200 per kind) = **1338/1338** Lean==Python verdict and fault-code agreement;
  `lake env lean PrintVerdicts.lean` output byte-identical to
  `data/lean_verdicts.txt` (SHA-256
  `e3d5e5bdc8ec8e26c5b10984a07ce1a92f60380280e55cb6bef23c808a388715`) and
  equal to the Python verdict list. Certificate digest printed by verify.py:
  `9b901bbfbf4a8c80b4429e34f7ab1cfc30f07ea4766bfbb75386b094edc3b898`.
- AST hygiene scan of `src/verify.py` and `src/generate.py` (auditor's own
  scanner): **0 bare `assert`s, 0 float literals, 0 shadowed nested loop
  variables**; imports stdlib-only (`hashlib`, `itertools`, `json`, `pathlib`,
  `sys`; `generate.py` additionally imports its sibling `verify`).

## Gate 4 — Zero-shared-code mathematical spot-checks and non-vacuity: PASS

Auditor wrote an independent script (own boundary matrices, own integer Smith
normal form tracking `U`, `V`, `V⁻¹` with self-checks `U·A·V = S`, `V·V⁻¹ = I`
and divisibility chains, own GF(2) elimination, own Bareiss rank; triangulations
transcribed by hand from `Surfaces.lean`; no import of deliverable code).
Script deleted after use. Results:

- `∂₁ ∘ ∂₂ = 0` over **Z**: verified on all five triangulations
  (sphere4, sphere6, torus7, proj6, klein8). Also verified each is a genuine
  closed 2-pseudomanifold (every edge in exactly 2 triangles).
- Euler characteristic `χ = V − E + F`: S² → **2** (both triangulations),
  T² → **0**, RP² → **1**, K² → **0**. All match.
- Z vs F₂ separation (auditor SNF): T² `H₁ = Z²` torsion-free, `H₂ = Z`;
  K² `H₁ = Z ⊕ Z/2` (torsion `[2]`), `H₂ = 0`; RP² `H₁ = Z/2`, `H₂ = 0`.
  **T² and K² have identical F₂ Betti numbers (1,2,1) yet differ over Z** —
  reproduced exactly. F₂ Betti: S² `(1,0,1)`, T² `(1,2,1)`, RP² `(1,1,1)`,
  K² `(1,2,1)`; rational Betti match the package's table.
- `K₅`: V=5, E=10 > 3V−6=9 (constructed from first principles). `K₃,₃`:
  V=6, E=9 > 2V−4=8, verified triangle-free. Both violate the planar bounds.
- Non-vacuity of Lean statements (read directly, not via README): `bd1_bd2` /
  `bd2_bd3` quantified over `{R} [CommRing R]` and arbitrary nodup face lists;
  `Complex.euler_poincare` over `{K} [Field K]`; `stellar_chi`,
  `subdivideEdge_chi`, `flip_chi` on arbitrary complexes; `sperner_1d` (all
  `n`), `sperner_2d` (all Regions), `no_retraction`, `discrete_brouwer` /
  `approximate_brouwer` / `brouwer_simplicial` for all `N, D, L`;
  `ClosedSurface.betti_orientable` / `betti_nonorientable` / `betti_char_two`
  for all connected closed surfaces over every field, `torsion_exact` /
  `torsion_free` / `torsion_iff`, `orientable_iff` **with** connectedness
  hypothesis, and the disconnected counterexample `cycle_without_orientation`
  on `twoParts` (= S² ⊔ RP², verified in source); MacLane `TwoBasis`
  planarity with hereditary `Graph.Planar.subgraph`, `edges_le`,
  `edges_le_triangleFree`, `degree_le_five`, `six_colorable`, `four_colorable`,
  `K5_not_planar`, `K33_not_planar`, `kuratowski_critical`; `check_sound`,
  `verdict_sound`, and kernel theorem `parity` over all 1338 rows.

## Gate 5 — Negative controls: PASS with 2 R3 observations

**(a) False Lean claims — 9/9 refused.** Auditor wrote `FalseClaims.lean`
(sandbox only, since deleted) asserting 9 false propositions; `lake env lean`
exited 1 with exactly 9 kernel errors, each of the form "Tactic `decide`
proved that the proposition ... is false":

1–6. `verdict certX = 0` for one stored-refused certificate per kind
(`cert109` boundaryThreeWrong, `cert117` eulerWrong, `cert124` spernerCondition,
`cert127` notConnected, `cert131` walkWrong, `cert137` boundHolds) — the
checker genuinely refuses false claims in all six kinds.
7. `sphere4.chi = 3` (false; χ = 2). 8. `K5.edges.length ≤ 3·V − 6` (false;
10 > 9). 9. `triangleFreeB K5.edges = true` (false).

**(b) Tampered packages — 6 constructed, results: 4 clean rejections,
1 rejection via traceback, 1 not detected by verify.py alone.**

| # | Tamper | verify.py result | Manifest `sha256sum -c` |
|---|---|---|---|
| t1 | entry flipped in accepted cert rows (`certificates.json`) | exit 1; 2 FAIL lines flagged, then **uncaught `Refused` traceback** in a later section | FAILED (caught) |
| t2 | refused cert's stored code changed to 0 | exit 1, clean `RESULT FAIL (3)` | FAILED (caught) |
| t3 | one mutant's `lean` verdict changed (`mutation_parity.json`) | exit 1, clean `RESULT FAIL (1)` | FAILED (caught) |
| t4 | one number changed in `lean_verdicts.txt` | exit 1, clean `RESULT FAIL (1)` | FAILED (caught) |
| t5 | last line deleted from `lean_axioms_receipt.txt` | **exit 0, `RESULT PASS` — not detected** | FAILED (caught) |
| t6 | accepted cert's `verdict` string corrupted | exit 1, clean `RESULT FAIL (1)` | FAILED (caught) |

No tampered package was falsely accepted by the package's *combined*
verification story (manifest + verify.py + documented `PrintAxioms`/`PrintVerdicts`
diffs, all of which the auditor ran and confirmed detect every tamper). The two
R3 observations below record where verify.py alone is weaker than the template
claim "6/6 fail cleanly in Python".

## Defects (R3 minor only)

- **R3-1 (verify.py axiom section does not pin the theorem count).**
  `section_axioms` checks only `count > 0` and absence of foreign axioms;
  deleting a line from `data/lean_axioms_receipt.txt` (624 → 623) leaves
  verify.py at exit 0. Mitigations, all independently verified by the auditor:
  `sha256sum -c SHA256SUMS` fails on the tampered file, and the README-documented
  `lake env lean PrintAxioms.lean | diff - ../data/lean_axioms_receipt.txt`
  fails. Impact: defense-in-depth gap in one sub-check, not a soundness hole.
- **R3-2 (verify.py can crash uncleanly on structurally malformed data).**
  With a certificate whose vertex row contains a duplicate (t1), verify.py
  correctly flags the mismatches in early sections but later dies with an
  uncaught `Refused` exception (traceback, exit 1) instead of completing a
  clean `RESULT FAIL` report. Exit status is still nonzero and no false
  acceptance occurs; the manifest also catches the tamper. Impact: robustness
  of the reporter, not soundness.

## Gate 6 — SOP-27 why-peel document: WRITTEN

`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v40_simplicial_topology_sperner/SOP27_WHY_PEEL_OPUS56_V40.md`
contains: Stage A→B bare-operator extraction (nilpotent `∂²=0` over any ring;
alternating-rank trace invariance over any field; mod-2 parity involution
double-counting; Z-vs-F₂ universal-coefficient torsion obstruction; hereditary
MacLane 2-overlap constraint); future-back inversion (brittleness of naive
continuous-embedding assumptions for Brouwer, surfaces, planarity); 5-layer
recursive why-peel for the three required questions (T² vs K² mod-2 collapse
and Z-split via orientation-reversing-loop 2-torsion; S² ⊔ RP² breaking the
unconnected "nonzero 2-cycle iff orientable"; single-graph Euler failing to
 imply 6-coloring without MacLane heredity); an explicit T1–T4 false-bedrock
sieve (4/4 rejected with certified refutations); and a bare-operator transfer
matrix across pillars (PASS: `∂²=0`, alternating-rank invariance, mod-2 parity
counting, decidable-verdict meta-operator; scoped FAIL: torsion obstruction and
MacLane heredity, with the package's honest one-way bridge noted).

## Gate 7 — Teardown: DONE

`/tmp/audit_v40_sandbox`, `/tmp/audit_v40_tamper` (6 copies),
`/tmp/audit_v40_zsc.py`, `/tmp/audit_v40_ast.py` and all temporary output files
deleted (verified: no `/tmp/audit_v40*` remains). Source deliverable untouched:
0 `.lake`, 0 `__pycache__`, 0 `.pyc` inside it; `sha256sum -c SHA256SUMS` still
46/46 OK after all audit activity.

---

## Command and digest receipts

| Check | Command (run in `/tmp/audit_v40_sandbox` copy) | Result |
|---|---|---|
| Manifest | `sha256sum -c SHA256SUMS` | 46/46 OK |
| apros | `python3 -I -B <scripts>/verify_apros_gate.py README.md FINDINGS.md --dupes --strict` | 0 failures, 0 warnings, exit 0 |
| Build | `lake build --wfail` (Lean 4.37.1) | exit 0, 65 jobs, 0 warnings |
| Kernel replay | `lake env leanchecker --fresh -v SimplicialTopology` | exit 0 |
| Axioms | `lake env lean PrintAxioms.lean` | 624 lines, byte-identical to receipt; only propext/Classical.choice/Quot.sound |
| Verdicts | `lake env lean PrintVerdicts.lean` | byte-identical to `data/lean_verdicts.txt` |
| Python ×3 | `python3 -I -B` / `-I -O -B` / `-I -B -W error src/verify.py` | all exit 0, byte-identical output |
| False claims | `lake env lean FalseClaims.lean` (auditor file) | exit 1, 9/9 kernel refusals |
| Tamper ×6 | `python3 -I -B src/verify.py` on 6 tampered copies | see Gate 5 table |
| ZSC | auditor's own SNF/GF(2) script (deleted) | all checks PASS |

Key SHA-256 digests:

- verify.py output, all 3 modes (= `data/verifier_receipt.txt`):
  `c7c66e06ec2de530671b078ab5bcb5654d2f3848f07c2c7692faa41a0f7f70fb`
- Fresh `PrintAxioms.lean` output (= `data/lean_axioms_receipt.txt`):
  `794632accdf74b2030db10f798b58a377725b24a7f0bd701760d512eb7f5e0ed`
- Fresh `PrintVerdicts.lean` output (= `data/lean_verdicts.txt`):
  `e3d5e5bdc8ec8e26c5b10984a07ce1a92f60380280e55cb6bef23c808a388715`
- Certificate digest printed by verify.py:
  `9b901bbfbf4a8c80b4429e34f7ab1cfc30f07ea4766bfbb75386b094edc3b898`
- `src/verify.py`: `76b4f1182903260e20923793b961bc1fb29169766fd740b1b6b70e3c8fec4784`
- `src/generate.py`: `098c338cce63e65ef8f2040bd199cf3d383f4f70f832c8754e0b95160013603d`

## Bottom line

The package's central claims all survived independent adversarial verification:
a warning-free Lean 4.37.1 build that replays cleanly under `leanchecker
--fresh`; 624 public constants using only the three standard axioms; 1338/1338
kernel-checked Lean==Python verdict parity; byte-identical deterministic Python
output across normal, optimized, and warnings-as-errors modes; independently
recomputed homology (own Smith normal form) confirming every stored surface
table entry including the T²/K² mod-2 collapse and Z-separation; genuine
generality of the headline theorems (arbitrary rings, fields, regions, grids,
surfaces, graphs); 9/9 false claims refused by the kernel; and every tampered
package caught by at least the manifest check. The two R3 findings are
robustness gaps in the Python reporter's defense-in-depth, explicitly
mitigated by checks that were themselves verified. No critical or major defect
was found.
