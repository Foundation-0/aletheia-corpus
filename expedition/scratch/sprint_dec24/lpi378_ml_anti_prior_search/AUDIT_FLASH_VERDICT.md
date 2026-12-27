# AUDIT FLASH VERDICT — Independent Cross-Family Adversarial Audit

**Target:** `deliverable/` (blind-primitive ML update-rule search, 1-bit local learning)
**Auditor stance:** zero trust of prior claims; every check executed directly.

# TOP-LINE VERDICT: PASS

No blockers, no major findings. One advisory note (prose-style warnings only, non-blocking).

## Check Table

| # | Check | Result | Evidence |
|---|-------|--------|----------|
| 1 | `sha256sum -c SHA256SUMS` | PASS | 21/21 files OK, exit 0 (re-verified after audit; tree restored to sealed state) |
| 2a | Bare `assert` scan (`verify_exact_q.py`, `check_lean.py`, `run_all.py`, `src/*.py`) | PASS | 0 matches; all checks use explicit `require`/`check` raising `ArithmeticError`/`ValueError` |
| 2b | 3-mode parity `python3 -I -B` / `-I -O -B` / `-I -B -W error` | PASS | All exit 0; byte-identical output (md5 `f84bacf2f8c02b5054a9c74a8ae6ed80`): "Exact checks passed for 91520 scalar transitions and 176 binary trajectories." |
| 3a | Lean source hygiene (`sorry`/`axiom`/`admit`/`native_decide`/`unsafe`/`implemented_by`) | PASS | 0 matches; exactly 25 `^theorem` declarations |
| 3b | `python3 -I -B check_lean.py` (lake build + `#print axioms` + `leanchecker --fresh`) | PASS | 25/25 theorems; axiom deps limited to `propext`, `Quot.sound` (standard); several theorems axiom-free; "Fresh kernel replay passed for 25 theorems." |
| 4a | Independent recomputation of 6 sign tests + Holm from `results.json` | PASS | Exact match on every W/T/L, raw p (as exact fractions), and Holm-adjusted p; see table below |
| 4b | FINDINGS.md headline numbers | PASS | `14,982/16,384 = 91.44%` reproduced exactly (91.4429%) |
| 4c | Leakage / fairness (`src/benchmark.py`) | PASS | Confirmation calibration seeds 401–408 strictly disjoint from held-out 2001–2064 (set intersection empty); exponent selection uses calibration panel only; `EDGES=133`, `STEPS=768` enforced for all methods with matched write-budget checks (`r[3] == STEPS*EDGES`, equal to reference) |
| 4d | Negative controls honesty | PASS | Random programs 49.74%, scrambled signs 52.61%, permuted writes 50.08% — all at chance, recomputed from raw per-seed hits |
| 4e | Law-4 honesty (negative results disclosed) | PASS | Ungated SGD 92.16% > Rank 3 91.44% is printed in the FINDINGS table with Holm p 0.52577 (fail); "requires master weights" stated verbatim; parity 64.79%, direct-1bit 51.95%, drops 70.20% failures disclosed with Adam comparison |
| 5a | `verify_apros_gate.py --dupes --strict` on 7 markdown files | PASS | 7/7 PASS, 0 failures; only A8 paragraph-length warnings (30 total, cosmetic) |
| 5b | Hygiene grep (`/home/`, `shahid`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, em-dash U+2014) | PASS | 0 hits in sealed files. Only hits were in `lean/.lake/build/*.trace` — build cache created by this audit's own `lake build` run; removed post-audit, checksums re-verified |

## Independent Statistical Recomputation (from raw `results.json` hits, exact rational arithmetic)

One-sided exact sign test: p = P(X ≥ W), X ~ Bin(W+L, 1/2). Holm over the 6 confirmation tests.

| Reference | Accuracy (recomputed) | W/T/L (recomputed) | Raw p | Holm p (recomputed) | FINDINGS.md claim | Match |
|---|---:|---:|---:|---:|---:|:--:|
| SGD | 14222/16384 = 86.80% | 47/0/17 | 0.000113441 | **0.000681** | 0.000681 | OK |
| Adam | 14529/16384 = 88.68% | 42/1/21 | 0.0055707 | **0.02228** | 0.02228 | OK |
| CHL | 14422/16384 = 88.02% | 46/0/18 | 0.000308689 | **0.00154** | 0.00154 | OK |
| FA | 14511/16384 = 88.57% | 41/1/22 | 0.0112875 | **0.03386** | 0.03386 | OK |
| Centered CHL | 14956/16384 = 91.28% | 32/1/31 | 0.5 | **0.52577** | 0.52577 | OK |
| Ungated SGD | 15100/16384 = 92.16% | 34/2/28 | 0.262887 | **0.52577** | 0.52577 | OK |
| **Rank 3 (target)** | **14982/16384 = 91.44%** | — | — | — | 14,982/16,384 = 91.44% | OK |

Stored `results.json` test records match the recomputation exactly (W/T/L, p as exact fractions, Holm as exact fractions, pass flags). Controls recomputed: random programs (8 draws) 49.74%, flip 52.61%, permute 50.08%, off 66.00%, gated 90.39%, tied 91.98% — all match FINDINGS.md to the printed precision.

## Pre-Ship Remediation List

None required. Advisory (non-blocking) items only:

1. **Cosmetic:** 30 A8 paragraph-too-long warnings across the 7 markdown files (limit 420 chars). Gate exits 0; fix only if the prose style guide is enforced beyond the gate.
2. **Audit-trail note:** running `check_lean.py` creates `lean/.lake/` build cache containing absolute `[REDACTED_SECRET:unix_home_path]/...` paths in `.trace` files. This is generated output, not sealed content (not in SHA256SUMS), and was removed after this audit. If the directory is re-sealed after any Lean replay, delete `lean/.lake/` first.

## Audit Conduct Notes

- All verification was executed fresh in this session; no prior claim was accepted without recomputation.
- The temporary recomputation script lived in `/tmp` and was deleted before exit, as instructed.
- The deliverable directory was restored to its exact sealed state (build cache removed; `sha256sum -c` re-run: 21/21 OK).
