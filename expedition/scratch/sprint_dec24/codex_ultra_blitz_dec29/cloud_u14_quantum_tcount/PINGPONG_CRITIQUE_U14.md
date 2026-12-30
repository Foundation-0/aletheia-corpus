# PINGPONG_CRITIQUE_U14 — Adversarial review of CLOUD_U14_REPORT.md

Date: 2026-12-29. Reviewer: local independent re-verification (this session).
Scope: every claim in `CLOUD_U14_REPORT.md` that can be checked locally, plus a
prior-art audit of the Feynman T-count benchmarks.

## 1. Local independent re-verification (executed, not trusted)

All artifacts were extracted verbatim from the report into this workspace and
re-executed locally. Nothing was taken on faith.

### 1.1 Source integrity

| File | Local SHA-256 | Report manifest | Match |
|---|---|---|---|
| `verify_cloud_u14.py` | `c828bb2da5f815b09cb06ac5cef9ced9d01fe6b1c4288aeed696bd498c7d3e02` | `c828bb2d...` | YES |
| `cloud_u14.c` | `92b4097301e411296f8bac192268f0d275e2ea1731bd9649f95ba16e6aa7a23c` | `92b40973...` | YES |
| `qcla_adder_10.qasm` | `857178329bcfcc248637c66f55b70a2e9014302e01889a76402489295b21060e` | `85717832...` | YES |
| `qcla_com_7.qasm` | `2e9a2bfaed3cd8af28d25a7fe240dadfa14d682cfd937a9e2a030d45b2824f6b` | `2e9a2bfa...` | YES |
| `mod5_4.qasm` | `3db8a68e3ccff72f6fecb09539a4737d9af58aee13e9dc4fc304415a1e89166e` | `3db8a68e...` | YES |

The verifier source hash matches only with the single-physical-line `step`
spelling the report describes in section 7.4; the wrapped spelling in the
section 6 code block does not reproduce it. This is a documentation wrinkle,
not a verification failure, but it means the report's code block is not
byte-identical to the executed source.

### 1.2 Three-mode verification runs (this machine, Python 3.14.8)

Commands (all with `PYTHONDONTWRITEBYTECODE=1`):

```bash
python3 -I -B verify_cloud_u14.py         # RC=0
python3 -I -O -B verify_cloud_u14.py      # RC=0
python3 -I -B -W error verify_cloud_u14.py # RC=0
```

- All three runs: exit code 0, empty stderr.
- All three stdouts byte-identical (`cmp` clean).
- Stdout SHA-256 (all three): `a88c8e85faf098dd49788fcb5303cd1a913a6bdc7dfdcbd0e10d39d400359f05`,
  matching the report's Run 1/2/3 stdout hash exactly.
- Numeric columns reproduced exactly: `36 90 238 25 8522`, `24 67 203 27 4155`,
  `5 7 16 3 14`.
- `cycles 19 23 27 31 OK | rank23 histogram 15 360 648 OK` reproduced.
- `5/5 corruptions rejected | 32x32 OK | PASS` reproduced: all five mutation
  tests (wrong final adder target, deleted comparator Hadamard, forward vs
  inverse relative-phase block, flipped T-dagger sign, corrupted CNOT basis
  change) are rejected with `ValueError`.

Note: the report used Python 3.12.14; this machine runs 3.14.8. The verifier is
standard-library-only integer arithmetic, and the identical stdout hash across
versions is itself evidence of version-independent determinism. `-O` strips
`assert` statements; the verifier contains zero bare asserts (it uses an
explicit `check()` raising `ValueError`), so `-O` does not weaken it.

### 1.3 C99 engine

Compiled locally with `gcc -std=c99 -O3 -Wall -Wextra cloud_u14.c -lm`
(gcc 16.2.1; report used gcc 14.2.0 with `-march=native`). Zero warnings.
Telemetry output matches report section 5.2 verbatim, line for line, including
`10 25->23 steps=45 systems=11020 flats=41 accepted=3` and the final
23-column decomposition. The engine is deterministic (fixed seed 14).

### 1.4 What the verifier does and does not prove

Proven locally, per circuit:
- Exact functional equivalence of the replacement circuit to the embedded
  reference gate sequence of the original Feynman `.qc` file, symbolically over
  arbitrary input states (ANF composition, all residual phases mod 8 zero,
  zero ancilla garbage: the outgoing linear map equals the reference on every
  wire, including workspace wires with arbitrary initial states).
- Exact T/T-dagger counts: 90 (qcla_adder_10), 67 (qcla_com_7), 7 (mod5_4).
- Full 32x32 unitary matrix equality for mod5_4 (width 5 <= 12 threshold).
- For widths 36 and 24, full matrix simulation is skipped ("Width exceeds 12");
  equivalence there rests on the symbolic ANF/phase-polynomial composition,
  which is exact but is a different (algebraic) method than brute-force matrices.

Not proven anywhere in the report:
- Global minimality of the 90/67 T-counts (report says so itself).
- Absolute world-record priority (report says so itself).
- Minimality of the achieved T-depths 25/27/3.

### 1.5 Lean 4.37.1

The report contains NO Lean source. The claim ledger states
"Lean formalization | Not produced". There is nothing to extract, build, or
verify with `lake build` / `leanchecker`. Any pipeline step expecting a Lean
artifact for U14 is vacuous and should be recorded as N/A, not as a pass.
The rank-23 lower-bound proof (section 4.1) exists only as prose + the
machine-checked contraction histogram in the Python verifier; the MacWilliams
argument itself is not mechanized.

## 2. Prior-art audit (Feynman T-count benchmarks)

Public record located for `qcla_adder_10` (36 wires):

| Source | Model | T-count |
|---|---|---:|
| Original Feynman benchmark circuit (meamy/feynman, pinned cbf70f6) | original width | 131 (as cited via GTO comparison) |
| FastTODD expanded (Vandaele, arXiv:2407.08695) | +25 wires | 109 |
| LNS post-optimization of FastTODD (VivienVandaele/quantum-circuit-optimization issue #3; arXiv:2612.03497) | expanded | 107 |
| GTO (arXiv:2612.06602) | original width | 131 |
| AlphaTensor-Quantum (arXiv:2402.14396) | split-circuit | 135 |
| **CLOUD-U14 (this report)** | **original width, 0 extra wires** | **90** |

For `qcla_com_7` (24 wires): located public figures are 91 (original width,
GTO), 59 (expanded FastTODD and others). CLOUD-U14 claims 67 at original
width: an improvement over the 91 same-width comparison but NOT over the
59 expanded comparison (the report's own ledger says "Comparator improvement
over 59-T expanded comparison | No").

Assessment:
- The 90-T same-width result, if the priority question were settled, would be a
  genuine improvement over every located public figure for `qcla_adder_10`,
  including the 107-T expanded result, while using 25 fewer wires.
- The report is honest about the inequivalent ancilla/measurement models in the
  literature; cross-paper T-count comparisons are only meaningful within a
  stated model. The report states its model (original width, zero added wires,
  zero measurements, arbitrary workspace inputs preserved) explicitly.
- The algebraic carry rewrite (majority identity `a*b + s*r = a + (a+r)*s`)
  is the substantive contribution; it is circuit-specific reasoning, not a
  general compiler, and the report says so.
- The rank-23 tensor result (section 4.1) is presented with a complete
  lower-bound argument in prose; only the contraction histogram is
  machine-checked. Treat as a strong claim pending independent mechanization.

## 3. Upstream PR candidacy (documentation only; no third-party PR opened)

- `meamy/feynman` (https://github.com/meamy/feynman): actively maintained
  (PRs #30-#34 merged December 2026), but it is a Haskell circuit-analysis
  toolkit whose `benchmarks/qc` directory holds REFERENCE circuits, not
  optimized T-count records. A PR adding optimized circuits there would mix
  concerns with the repo's purpose; possible but not the cleanest fit.
- `VivienVandaele/quantum-circuit-optimization`: this is where post-FastTODD
  T-count records for the Feynman suite are actually tracked (issue #3
  documents the 109 -> 107 LNS improvement). This is the cleanest candidate
  venue for a future upstream submission of the 90-T / 67-T results, as an
  issue or PR following that repo's existing record-keeping format.
- Recommendation: before any upstream submission, (a) settle the
  same-width vs expanded comparison convention with the maintainer, (b)
  mechanize the rank-23 proof or submit it separately as a math result,
  (c) include the standalone verifier (it is self-contained, stdlib-only,
  and reproduces in seconds) so the record is independently checkable.

## 4. Verdict

- Local 3x verification: PASS, byte-identical, all hashes match the report
  manifest, all 5 mutations rejected.
- Law 4 (no claim without a self-contained verifiable circuit): SATISFIED for
  the 90-T, 67-T, and 7-T circuit claims; each ships with an embedded
  reference, a standalone verifier, and reproducible hashes.
- Lean formalization: ABSENT (N/A, not a failure of the report, which discloses it).
- Strongest residual risks: priority unsettled; width>12 equivalence is
  symbolic rather than matrix-brute-force; rank-23 lower bound not mechanized.
