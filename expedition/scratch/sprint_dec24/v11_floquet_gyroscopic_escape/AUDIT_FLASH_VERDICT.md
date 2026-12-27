# Blinded Independent Verification Audit — v11 Floquet Gyroscopic Escape Deliverable

## VERDICT: PASS

All 7 mandatory checks passed. The sealed deliverable was copied to an isolated
snapshot, every build/replay/execution ran only inside that snapshot, the snapshot
was removed completely afterwards, and post-audit checksums confirm the source
deliverable is byte-for-byte untouched (24/24 OK before and after).

Audit environment for all commands:
`PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=4
OPENBLAS_NUM_THREADS=4 MKL_NUM_THREADS=4 NUMEXPR_NUM_THREADS=4`.

## Check table

| # | Check | Result | Exact counts / exit codes |
|---|-------|--------|---------------------------|
| 1 | Pre-audit checksums + isolated copy | PASS | `sha256sum -c SHA256SUMS`: 24/24 OK, exit 0; zero `.lake/`/`__pycache__`/`.pyc` in deliverable; snapshot copy re-verified 24/24 OK |
| 2 | Static hygiene scan | PASS | `ast.Assert` count: 0 in `floquet_cert_checker.py`, 0 in `verify_floquet_escape.py`; forbidden-leak scan over all 24 files: 0 hits for `/home/`, usernames, internal shorthand (V6/V8–V12, LPI-, SOP-, Track S, CS-, EXP-Q, AUDIT-, WHY_PEEL/WhyPeel), em-dash U+2014, or AI model/vendor/CLI names; only 3 hits total, all the expected Lean external-rechecker tool reference in `check.sh` (2) and `lean_replay.txt` (1) |
| 3 | 3-mode Python parity & oracle integrity | PASS | Mode 1 (`-I -B`): exit 0, stderr 0 bytes; Mode 2 (`-I -O -B`): exit 0, stderr 0 bytes; Mode 3 (`-I -B -W error`): exit 0, stderr 0 bytes; stdout byte-identical across all 3 modes (sha256 `726bdeab…c427be` each); regenerated `receipt.json` byte-identical to sealed `receipt.json` (deterministic, no timestamp field); checker inspected: genuine raising checks (`CertificateError` / `VerificationError`), no hardcoded pass strings; executed counts confirmed: 26 genuine accepted, 60 tampered rejected, 13 malformed refused, 21,992 exact checks, 48 single-fault kind/tag pairs covering every reportable pair |
| 4 | Lean 4 formal verification + independent axiom audit | PASS | All `.lean` files Init-only (sole external import `Init`; zero Mathlib; empty package manifest); zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`Float`; `check.sh` exit 0: `lake build --wfail` zero warnings, source scan clean, fresh-kernel replay of all 13 modules OK, compiled-constants audit: 1,570 theorems + 507 other constants, none an axiom, axioms used overall exactly {propext, Classical.choice, Quot.sound}; fresh `check.sh` output byte-identical to sealed `lean_replay.txt`; auditor's OWN independent `#print axioms` script (separate parser, no shared code): 230 declared == 230 checked == 230 unique names, 0 missing/extra, 0 violations, 0 `sorryAx`; distribution: 2 axiom-free, 2 propext-only, 226 on [propext, Classical.choice, Quot.sound] |
| 5 | Independent zero-shared-code spot-audit | PASS | Standalone script (imports nothing from pkg/, `fractions.Fraction` only), 27/27 checks PASS, exit 0: A and B each have exact eigenvalues {3/2, 1/2} (unstable) with declared eigenvectors/multipliers verified; AB and BA both Schur-stable (Jury criteria); P=[[3,1],[1,1]] positive definite and shrinks by exact ratio 9/16 per period under the period map BA (pull(BA,P) = (9/16)P exactly); commuting pair diag(2,1/4), diag(1/4,2) commute, each unstable, product diag(1/2,1/2) Schur-stable; commutator floor `(tr A)^2-4)(4-(tr AB)^2) <= -4 det[A,B]` held on 5/5 random unimodular rational pairs; catalysis ratio (3855/9826)/(30/289) = 257/68 exactly; saturation gain (1+3)/(1+1) = 2 at duty 2/3 (duty formula independently reproduced); turning damper 1 - 9/2 + 9/4 = -5/4 < 0; gyroscopic q = 9-1-1 = 7, q^2 = 49 > 4 = 4ab |
| 6 | External prose gate (`--dupes --strict`) | PASS | `README.md`, `FINDINGS.md`, `FLOQUET_GYROSCOPIC_ESCAPE_REPORT.md`: 3/3 PASS, summary 0 failure(s), 0 warning(s), exit 0 |
| 7 | Cleanup + post-audit checksums | PASS | Snapshot directory removed; `ls` confirms gone (exit 2, "No such file or directory"); post-audit `sha256sum -c SHA256SUMS` in sealed deliverable: 24/24 OK, exit 0; no file in deliverable modified (no file newer than `SHA256SUMS`) |

## Spot-audit summary

The independent spot-audit re-derived every headline quantitative claim from
first principles using exact rational arithmetic, sharing zero code with the
deliverable. Two initial "failures" were traced to wrong assumptions in the
audit script itself (an unimodularity assumption the deliverable never makes —
det(A)=det(B)=3/4 — and checking the 9/16 form-shrink under AB instead of the
period map BA); after correcting the audit script to the deliverable's stated
conventions, all 27 checks passed exactly. Notably, the 9/16 per-period shrink
is exact: `BA^T P BA = (9/16) P` holds as an identity of rational matrices, not
an inequality. The commutator floor held on all 5 random unimodular pairs,
including boundary cases where both sides are 0.

## Oracle integrity notes

- The Python checker computes obstruction tags from exact rational arithmetic
  and raises on malformed input; the driver raises `VerificationError` on any
  mismatch and counts every check (21,992), so `-O` (which strips `assert`)
  cannot change the outcome — confirmed empirically by byte-identical stdout
  across all 3 modes.
- The driver additionally verifies that `lean/FloquetEscape/Suite.lean` matches
  the certificate suite embedded in the Python file byte-for-byte, tying the
  Python and Lean suites to the same data.
- The Lean side proves `genuine_accepted`, `genuine_claims`,
  `tampered_rejected`, and `suite_size` by kernel computation (`decide +kernel`),
  and the fresh-kernel replay rechecked every declaration from an empty
  environment.
- The auditor's independent axiom audit (own parser, own generated Lean file)
  reproduced the exact count 230 and confirmed every theorem uses only the
  three standard axioms or fewer, with zero `sorryAx` and zero custom axioms.

## Pre-ship fixes

None.
