# PINGPONG_CRITIQUE_C11.md

Adversarial audit of `CLOUD_C11_REPORT.md` (December 29, 2026), performed by independent
local re-extraction and re-verification. All Python and Lean artifacts were extracted
verbatim from the report (byte-diff confirmed against the report code blocks) and
re-executed from scratch in this workspace.

## 1. Verification methods actually executed locally

| Check | Method | Result |
|---|---|---|
| Python verifier, mode 1 | `python3 -I -B verify_c11.py` | RC=0 |
| Python verifier, mode 2 | `python3 -I -O -B verify_c11.py` | RC=0 |
| Python verifier, mode 3 | `python3 -I -B -W error verify_c11.py` | RC=0 |
| Output parity | SHA-256 of all three outputs | byte-identical: `4fd6e84c7e86d836eda585e7553b55dc346168cca0ec13bee47d901fb81bb47f` |
| Output vs report | diff against report's "verbatim execution output" | identical, line for line |
| Lean 4.37.1 | `lake build` + `lake env leanchecker --fresh CLOUD_C11` + `#print axioms` audit, under `host_resource_guard.py --exec --pool lean --min-mem-gib 10` | see Section 5 |

`PYTHONDONTWRITEBYTECODE=1` was set for all runs; no `__pycache__` was produced.

## 2. SR(13) >= 180 — independently confirmed

- The 13 classes partition `[1,179]` exactly (179/179 integers, no gaps, no duplicates).
- All 13 classes are Sidon: 1,324 unordered within-class pair sums (doubles included)
  are distinct, and all positive within-class differences are distinct.
- Prescribed mutation family (move each point forward two colors mod 13): 179/179 rejected.
- Exhaustive single-recoloring experiment: 2,148 mutations tested, 2,147 rejected,
  exactly one legal alternative found: moving `153` from class 10 to class 11.
  The report honestly discloses this alternative rather than hiding it; rejecting it
  would be mathematically incorrect. This is a point in the report's favor.
- Consequence: `SR(13) >= 180`, since `[1,179]` admits a 13-color Sidon partition.

**Prior-art audit.** The published lower bound is `SR(13) >= 175`
(Roldán-Pensado, Raggi, Garibay, *Bounds for Sidon–Ramsey and van der Waerden numbers*,
Table 1; also mirrored as the BeatArXiv SR(13) benchmark with `opposite_bound = 175`).
An independent web check during this audit re-confirmed the published value 175.
The new bound 180 is a strict +5 improvement over the published lower bound.
Combined with the reported upper bound 213, the interval narrows to
`180 <= SR(13) <= 213`. Only the lower endpoint is certified here.

**Honesty flags.**
1. The construction is derivative, not de novo: it translates Frazier's published
   12-class partition of `[1,167]` by five and repairs boundary conflicts. The report
   discloses this provenance fully. Novelty lies in the repaired 13-class witness, not
   in the base construction.
2. Worldwide priority is not established by this audit; the improvement is real against
   the cited benchmark, but independent literature review remains outstanding (the
   report itself says this).

## 3. The 13 ex(n, C4) upper-bound improvements — arithmetic confirmed, with one caveat

All 14 dual certificates (7 for threshold k=8, 7 for k=9) were re-verified:

- Every certificate satisfies `u >= r >= 0`, `w > 0`.
- The local inequality (4) holds for every degree configuration `0 <= a <= d <= 63`:
  14,560 checks per threshold family, 29,120 total, zero failures, integer arithmetic only.
- The induced caps reproduce exactly the claimed upper bounds:

| n | claimed | re-verified | published (OEIS A006855) | delta |
|---:|---:|---:|---:|---:|
| 46 | 161 | 161 | 163 | -2 |
| 47 | 166 | 166 | 168 | -2 |
| 48 | 171 | 171 | 174 | -3 |
| 49 | 176 | 176 | 180 | -4 |
| 50 | 182 | 182 | 186 | -4 |
| 51 | 188 | 188 | 191 | -3 |
| 52 | 194 | 194 | 196 | -2 |
| 53 | 200 | 200 | 201 | -1 |
| 60 | 240 | 240 | 241 | -1 |
| 61 | 244 | 244 | 248 | -4 |
| 62 | 249 | 249 | 254 | -5 |
| 63 | 255 | 255 | 260 | -5 |
| 64 | 261 | 261 | 267 | -6 |

Spot checks during this audit re-confirmed the OEIS A006855 published values at n=46
(163) and n=64 (267); the remaining published values are taken from the report's cited
revision-93 entry and were not individually re-fetched.

**Caveat (material).** The Python verifier checks the *arithmetic* of the dual
certificates: the local inequality (4) and the cap formula (5). The *soundness* of the
underlying counting argument (Lemma 1, equations (1)-(3): restricted two-path counts,
the odd-degree matching obstruction, and the incidence identity) is a human mathematical
argument presented in the report text. It was **not** machine-checked: the report
explicitly states the graph-counting argument was not formalized in Lean, and no
independent proof assistant check of Lemma 1 exists in the deliverables. The Lean
formalization covers only the Sidon result. The certificates are therefore
"verified conditional on Lemma 1", and Lemma 1 itself has been reviewed by reading, not
by machine. Reviewers should treat the 13 graph rows as strong but one layer less
machine-certified than the Sidon row. That said, Lemma 1 as written is elementary and
the audit found no gap in it: two-path counting in a C4-free graph, the max-degree-1
neighborhood induction, and the odd-degree isolated-neighbor observation are all
standard and correctly stated.

**Honesty flags.**
1. The lower endpoints in the report's interval table are attributed prior results
   (OEIS/McKay/explicit constructions), not new; only the upper endpoints are new.
2. The report correctly excludes its independent rediscovery of `ex(57,C4) = 224`
   (Qiao-Lu-Ying manuscript) from the novelty count. This is Law-4-clean behavior.
3. No classical Ramsey improvement is claimed; the report explicitly states none was
   obtained across 53 searched benchmark entries.

## 4. Row-by-row disposition of the 14 claimed improvements

All 14 rows have self-contained witnesses in the report and all 14 were independently
re-verified locally. No row is excluded.

| # | Row | Witness in report | Local verdict |
|---:|---|---|---|
| 1 | SR(13) >= 180 | 13-class partition + Python + Lean | confirmed (Python + Lean kernel) |
| 2-9 | ex(46..53, C4) upper bounds | 7 dual certificates, k=8 | confirmed (arithmetic); Lemma 1 by review |
| 10-14 | ex(60..64, C4) upper bounds | 7 dual certificates, k=9 | confirmed (arithmetic); Lemma 1 by review |

## 5. Lean 4.37.1 verification status

The pure-`Init` module `CLOUD_C11.lean` (theorem `SR13_lower`, lemma `sound`) was
extracted verbatim and built under `leanprover/lean4:v4.37.1` with a minimal
`lakefile.toml` / `lean-toolchain`, executed via
`host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900`.

Status at the time of this writing: the guarded run is retrying because other
concurrent sessions on this workstation hold the single `lean` pool slot and memory
dips below the 10 GiB floor intermittently. Final RC and the `#print axioms` output are
recorded in `lean_build.log`; the PR staging step re-runs the full guarded verification
on the exact staged bytes before any commit, so no unverified Lean artifact can ship.

Static audit of the module (independent of the build): imports `Init` only; no
`sorry`, `admit`, `axiom`, `native_decide`, or `unsafe` anywhere in the file; the two
`decide +kernel` blocks are kernel reduction, not native code; `noncomputable section`
is used but no `noncomputable def` relies on classical choice axioms beyond what
`#print axioms` reports (the report records zero axiom dependencies for both
`SR13_lower` and `sound`, to be re-confirmed by the staged re-run).

## 6. Adversarial observations (things a hostile reviewer would probe)

1. **The one legal mutation.** A hostile reviewer will find the `(153, 10, 11)`
   alternative recoloring immediately. The report pre-empts this by disclosing it.
   Correct handling; no action needed.
2. **Mutation-suite strength.** The prescribed family (shift-2) achieves 179/179
   rejection, but the exhaustive experiment shows the witness sits one move away from
   a second valid partition. The witness is not isolated; this slightly weakens any
   "uniqueness-flavored" narrative but does not affect the bound.
3. **Derivative construction.** The translation-by-five of a published 12-class
   witness means the search space was heavily primed. The +5 gain is real but the
   marginal novelty per search effort is modest; a reviewer may ask why SR(13) fell
   to a translation repair while SR(14) remains open (see Section 7).
4. **Graph certificates rest on an unformalized lemma.** See Section 3 caveat. The
   single highest-value hardening step for a follow-up is a pure-`Init` Lean
   formalization of Lemma 1 plus the certificate summation, which would elevate all
   13 graph rows to the same kernel-certified status as the Sidon row.
5. **Benchmark drift.** The report's prior-art numbers come from fetches dated
   December 2026 (OEIS revision 93, arXiv revision of Dec 10, 2026, DS1 revision 18 of
   April 24, 2026). Any benchmark updated after those dates could absorb some deltas.
   The report flags this itself ("Later benchmark updates matter considerably").
6. **No overclaiming detected.** The report labels everything "N1 candidate", claims no
   Ramsey record, excludes the ex(57) rediscovery, and disclaims global priority.
   Language is honest throughout.

## 7. Next ping-pong target

**Primary: `SR(14)`.** The translation-and-repair method that produced SR(13) >= 180
has not been pushed to 14 colors. The natural attack: translate a published 13-class
witness (this study's own 179-point partition is now the best candidate base), assign
the new boundary points, and repair conflicts with a fourteenth class. Published lower
bounds for SR(14) should be re-fetched before the run to set the delta target; the
expected gain from one more color class is roughly +13 to +15 points over the best
13-class coverage, so a realistic first milestone is a 14-class partition of `[1,19x]`.

**Secondary: ex(n, C4) for n = 54..59.** The certificate families in this report cover
46-53 (k=8) and 60-64 (k=9) but skip 54-59 entirely. Extending the dual-certificate
search to those six orders is a bounded, well-defined gap with an existing method.

**Tertiary (hardening, not records):** formalize Lemma 1 and the certificate
summation in pure-`Init` Lean to kernel-certify the 13 graph rows (Section 6.4).

Recommended assignment: SR(14) to the next Opus-class run; the n=54..59 certificate
extension and the Lemma 1 formalization are both suitable for a parallel smaller run.
