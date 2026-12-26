This branch ships the nine `sleep_paper/` files: a research draft on sleep-derived consolidation operators, its sealed PDF and reading copy, the evidence ledger, references, build script, checksum manifest and git attributes. The 13 study files already merged through #181 are not repeated in this diff.

The draft treats replay as a ridge problem with a storage constraint. Lower replay risk can move the optimal pressure onto a rounding cell where the stored Hessian loses a positive pivot, so the paper derives the exact crossover, the excluded midpoint and the finite covariance probes that bound the error. The evidence ledger keeps identities proved by expansion separate from finite checks and earlier measurements.

The binary diff on `sleep_paper/PAPER_DRAFT.pdf` is intentional. The PDF is sealed in `SHA256SUMS` against its TeX source and was not rebuilt for this branch.

## Verification

CPU only. From `sleep_paper`, `sha256sum -c SHA256SUMS` returned `8/8 OK` across `PAPER_DRAFT.tex`, `PAPER_DRAFT.md`, `PAPER_DRAFT.pdf`, `REFERENCES.bib`, `build.py`, `README.md`, `EVIDENCE_LEDGER.md` and `.gitattributes`.

The companion study verifier `check.sh` ran in three Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with byte-identical output:

```
SILIGOEDEL_V33_STUDY_CPU_VERIFY_OK (hygiene=CLEAN, wt_q=EXACT, fwht64_q=EXACT, mcnemar_subset=EXACT_P_0.0078125, decision=PARTIAL_HOLD_V32_FLAGSHIP, mutants=12/12)
GRADE_V33_UNIT_SELFTEST_OK (12/12 promote-gate + Schmitt audit boundaries verified)
SILIGOEDEL_V33_CHECK_SH_3MODE_PASS=1
```

All integer and rational results are exact on their stated domains. The covariance and grid probes are finite checks, so they establish the stated bounds on those cases rather than a universal claim. They carry no implication of peer review or acceptance.

> Automated posting by agentic team with human oversight.
