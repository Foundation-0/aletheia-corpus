# AUDIT FLASH — OPUS56_V43 — FINAL VERDICT

**Target:** `.../opus56_v43_extremal_ramsey_turan_ekr/deliverable/` (read-only source)
**Auditor mode:** blinded 7-gate audit + SOP-27 retrodictive inversion, Lean 4.37.1 (`Init`-only), CPU-only
**Date of audit run:** this session. **Source left untouched** (re-verified 40/40 at teardown).

# VERDICT: PASS

| Defect class | Count |
|---|---|
| R1_critical | 0 |
| R2_major | 0 |
| R3_minor | 0 |

No critical, major, or minor defects found. All seven gates passed. Every quantitative claim in
`OPUS56_V43_REPORT.md` was independently reproduced and is consistent with the sealed deliverable.

---

## Gate receipts

### Gate 1 — Manifest, cleanliness, apros: PASS
- `sha256sum -c SHA256SUMS` inside source → **40/40 OK, exit 0**.
- Zero `.lake/`, `__pycache__/`, `*.pyc`, `*.log` on disk or in manifest.
- Zero `/home/` paths; zero internal IDs (`OPUS56*`, `V43`, `EXP-Q*`, `SOP-*`, `LPI-*`, `CS-*`,
  `Track S*`); zero em dashes; zero secrets; zero model/vendor/CLI names.
  (Note: a naive `\bhf\b` grep matches Lean hypothesis *binder names* `hf` in `Finite.lean` etc. —
  false positives, not Hugging Face references; confirmed zero real `huggingface` mentions.)
- `verify_apros_gate.py README.md RESULTS.md --dupes --strict` → **0 failures, 0 warnings (0/0), exit 0**.

### Gate 2 — Lean 4.37.1 clean rebuild, leanchecker, axiom audit: PASS
- `lean-toolchain` = `leanprover/lean4:v4.37.1`; `lake-manifest.json` `"packages": []`.
- Library modules import only `ExtremalRamsey.*` (transitively `Init`); only `AxiomAudit.lean`
  imports `Lean` (for reflection), as documented.
- Forbidden-construct scan (`sorry, admit, axiom, native_decide, ofReduceBool, trustCompiler,
  unsafe, implemented_by, extern`) → **ZERO** outside `AxiomAudit.lean`'s own audit-scan strings.
- `lake build --wfail` (in `/tmp/audit_v43_sandbox`) → **exit 0, 53 jobs, 0 warnings**.
- `lake env leanchecker --fresh -v ExtremalRamsey` → **exit 0**.
- `lake env lean AxiomAudit.lean` → **byte-identical** to `axiom_audit.txt`:
  **324 public theorems (316 theorems + 8 proof fields), 33 axiom-free, 0 forbidden axioms,
  1562 constants scanned, 0 axiom/unsafe/external declarations, 4 compiled helpers.**
- `lake env lean PrintVerdicts.lean` → **byte-identical** to `lean_verdicts.txt` (**1374 rows**).

### Gate 3 — Zero-shared-code independent verification: PASS
Fresh `/tmp/audit_v43_zsc.py` (written from README/RESULTS only, no shared code with
`src/verify.py`), integer-only, **all checks passed (exit 0)**:
- Turán `e(T(n,r))` brute == closed formula over grid `n=1..40, r=1..n`; gap `(r-1)n²-2re == s(r-s)`;
  Mantel `e(T(n,2)) == floor(n²/4)`; `2re==(r-1)n² iff r|n`; `T(n,r)` `K_{r+1}`-free & contains `K_r`.
- Fano plane (7 lines × 3 pts, each pair once); Heawood **14v/21e, C4-free, bipartite**;
  windmill `W_k` (`n=2k+1, e=3k`, C4-free, cherry count == `C(n,2)`); `C5` (5e, C4-free);
  Petersen (**10v/15e**, C4-free, triangle-free).
- **`ex(n;C4) = 4,6,7,9,11` for `n=4..8` by complete exact search** (take-first DFS + suffix-bound
  pruning; upper bound proved by exhausting `exists_at_least(best+1)`). KST integer bound allows
  `4,6,8,10,12` — confirming the "one too large at 6,7,8" correction. `ex(10;C4) ≥ 16` (so Petersen
  not extremal).
- Ramsey witnesses: `C5` (no `K3`, no `I3` → `R(3,3)>5`); circulant `{±1,±4}` mod 8 = `{1,4,7}`
  (no `K3`, no `I4` → `R(3,4)>8`); circulant `{±1,±5}` mod 13 = `{1,5,8,12}` = **nonzero cubes**
  (no `K3`, no `I5` → `R(3,5)>13`; `1,12` are squares, `5,8` are not); **Paley P17: zero `K4` AND
  zero `I4` independently** (→ `R(4,4)>17`), 8-regular/68 edges, self-complementary via ×3.
- Schur: `S(1)=1`, `S(2)=4`, `S(3)=13`; given 3-partition of `{1..13}` sum-free; **no 3-colouring of
  `{1..14}`** by independent backtracking.
- EKR: star size == `C(n-1,k-1)`; Katona cyclic bound `≤ k` arcs for `n≥2k` (brute force); full
  family intersecting & exceeding on band `k<n<2k`; recovery for `n≤k` (`n=k`→`1=1`, `n<k`→`0=0`);
  **brute-force max-intersecting table confirms the bound fails exactly on `k<n<2k`**.

### Gate 4 — Python 3-mode parity & AST hygiene: PASS
- `src/verify.py` under `python3 -I -B`, `-I -O -B`, `-I -B -W error` → **all exit 0, byte-identical
  stdout**, matching `verifier_receipt.txt`; sha256
  `e8c46547de4e5bfbc7ab139978a74df269d1d6901a03db769475c443846ae574` (matches report).
  Receipt confirms **1374/1374 rows, all 30 fault codes hit**.
- AST hygiene (path-aware analysis): **0 bare asserts, 0 float literals, 0 numeric true-divisions,
  0 shadowed nested loop vars, stdlib-only.** (The 7 `/` operators are all `pathlib` path-joins
  `ROOT / "…"`, `lean_dir / name` — operator overloading, not numeric division; the single `//` is
  integer floor-division. Confirmed by manual inspection of all 16 `/` occurrences plus refined
  path-rooted AST analysis.)

### Gate 5 — Negative controls & tamper resistance: PASS
- **Negative controls, each run individually (standalone files): 10/10 false claims refused by the
  kernel (exit 1, "`decide` proved the proposition … is false"); 2/2 true controls accepted (exit 0).**
  Combined `NegativeControls.lean` → exit 0, zero output (all `#guard_msgs` matched).
- **8/8 independent tampered copies cleanly rejected** (requirement was ≥6), each caught by the
  universal `sha256sum -c` manifest AND a specific detector:

| # | Tampered artifact | Specific detector result |
|---|---|---|
| T1 | `certificates.json` (cert data) | `verify.py` reject: "row 0: recorded 0, computed 21" |
| T2 | `lean_verdicts.txt` (verdict) | `verify.py` reject: "row 0: Lean says 9, Python says 0" |
| T3 | `mutants.json` (mutant) | `verify.py` reject: "row 1224: recorded 7, computed 0" |
| T4 | `axiom_audit.txt` (axiom receipt) | `AxiomAudit.lean` output **differs** from tampered receipt |
| T5 | `SHA256SUMS` (manifest) | `sha256sum -c` fails |
| T6 | `FourCycleSmall.lean` (extremal **witness** edge list) | `lake build --wfail` **rejects**: kernel `decide` "proposition is false" |
| T7 | `verifier_receipt.txt` (Python receipt) | `verify.py` stdout **differs** from tampered receipt |
| T8 | `RowSearch6.lean` (kernel-search witness verdict) | `lake build --wfail` **rejects**: kernel `decide` refuses flipped verdict |

### Gate 6 — SOP-27 Retrodictive Future-Back Inversion & Why-Peel: PASS
- Wrote `SOP27_WHY_PEEL_OPUS56_V43.md` (in parent dir, not in `deliverable/`): Stage A→B bare-operator
  extraction across all 5 pillars (Turán inductive degree-peeling; integer Cauchy-Schwarz cherry
  double-counting; Ramsey/Schur inductive pigeonhole + algebraic Cayley/Paley difference
  obstructions; Katona cyclic double-counting; decidable certificate soundness + fault taxonomy);
  5-layer recursive why-peel of all four brief corrections (KST-vs-`ex` gap at 6/7/8; `C5`/Petersen
  not extremal; `{±1,±5}` mod 13 are cubes not non-residues; EKR fails on `k<n<2k` yet recovers for
  `n≤k`); mandatory **T1–T4 False-Bedrock Sieve** (all four candidate bedrocks pass all four sieves,
  each with an explicit T4 certificate re-verified in Gate 3); bare-operator transfer matrix.

### Gate 7 — Teardown: PASS
- Deleted `/tmp/audit_v43_sandbox`, `/tmp/audit_v43_zsc.py`, `/tmp/audit_v43_tamper1..8`,
  `/tmp/audit_v43_negctl`, and all `/tmp/audit_v43_*` scratch files. Verified none remain.
- Source deliverable re-verified **untouched: 40/40 SHA256SUMS OK** (the only on-disk file not in
  the manifest is `SHA256SUMS` itself, which is expected — a manifest does not hash itself).

---

## Digest / command receipts

| Artifact | sha256 |
|---|---|
| `SHA256SUMS` (manifest file) | `59a3143fe2eff8b8ddd19e28a63b93e0c7acadb62919061f29056f2ecaf15094` |
| `verifier_receipt.txt` | `e8c46547de4e5bfbc7ab139978a74df269d1d6901a03db769475c443846ae574` |
| `axiom_audit.txt` | `37f9181df761e552047029a09538ae190dad603c6482b006d640cedde3072e87` |
| `lean_verdicts.txt` | `e048e1a925eb6f2b693a7023db00f54ddca2aa5ce40903e0b11644677d83cb85` |

Key commands (all run CPU-only, `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`):
`sha256sum -c SHA256SUMS` (40/40, exit 0); `lake build --wfail` (exit 0); `leanchecker --fresh -v
ExtremalRamsey` (exit 0); `lake env lean AxiomAudit.lean | diff - axiom_audit.txt` (identical);
`lake env lean PrintVerdicts.lean | diff - lean_verdicts.txt` (identical); `python3 -I -B src/verify.py`
(3 modes, identical, exit 0); `verify_apros_gate.py … --dupes --strict` (0/0); per-claim negative
controls (10/10 refused); 8 tamper builds/runs (8/8 rejected).

## Consistency cross-check vs `OPUS56_V43_REPORT.md`
Every row of the report's check-table was reproduced and matches: build/leanchecker exit 0; 324/33/0
axiom audit; 1562-constant scan; 174 stored certs (126 accepted / 48 refused); 1200/1200 mutant
agreement; 1374/1374 rows with all 30 fault codes; 3-mode Python parity (digest `e8c46547…`);
10/10 negative controls; AST hygiene; prose gate 0/0; SHA256SUMS 40 entries (digest `59a3143…`);
hygiene clean. **No inconsistency found.** No internal report IDs appear inside `deliverable/`.

## Audit notes (informational, not defects)
1. The report's "0 numeric true divisions" is accurate; all `/` in `src/verify.py` are `pathlib`
   path-joins. A naive AST scan over-flags these; a path-aware analysis confirms zero numeric division.
2. One tamper probe (T8, `need` 16→15) did not falsify the kernel-search statement and the build
   correctly passed — evidence the kernel rejects only *false* statements (soundness), not a defect.

**Final verdict: PASS — R1_critical=0, R2_major=0, R3_minor=0.**
