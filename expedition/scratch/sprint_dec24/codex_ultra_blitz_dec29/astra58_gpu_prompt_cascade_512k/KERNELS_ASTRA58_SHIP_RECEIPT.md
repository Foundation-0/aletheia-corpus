# Ship receipt: prompt-cascade-epigate-512k-falsification to Moissanite-Labs/kernels

## Headline

| Item | Value |
| --- | --- |
| Live PR | https://github.com/Moissanite-Labs/kernels/pull/104 (OPEN, not merged) |
| Branch | feat/prompt-cascade-epigate-512k-falsification (off origin/main) |
| Head commit | d3d1b2683be312c9ff62415711562d1e6dbe520c |
| Target directory | studies/prompt_cascade_epigate_512k_falsification/ |
| File count | 176 (175 sealed in SHA256SUMS + SHA256SUMS itself) |
| du -sb staged | 14,959,000 bytes (14.3 MiB) |
| Weights shipped | 0 (WEIGHTS=0; CLEANUP.json matches LOCK.json .pt artifacts; 0 B teardown) |
| References | PR #101, PR #102, issue #103 (each once in the PR body) |

## Verification evidence

| Check | Staged | Fresh clone at head SHA d3d1b26 |
| --- | --- | --- |
| sha256sum -c --quiet SHA256SUMS | exit 0 (175 entries) | exit 0 (175 entries) |
| verify_study.py exit / stderr | 0 / 0 bytes | 0 / 0 bytes |
| mutate_study.py exit / stderr | 0 / 0 bytes | 0 / 0 bytes |
| Mutations killed / survivors / crashes | 4,284 / 0 / 0 | 4,284 / 0 / 0 |
| Gate recomputation vs GATES.csv / GATE_CRITERIA.csv | 24 verdicts + 126 criteria, cell-exact | same |
| Leak scan (codenames, vendor names, host paths) | 0 hits | 0 hits |
| apros gate --dupes --strict (README, REPORT, REPRODUCE) | 0 fail / 0 warn | 0 fail / 0 warn |
| apros gate on PR body (staged and live re-fetched) | 0 fail / 0 warn | 0 fail / 0 warn (live text) |

## R4 determinism (3 modes each: -I -B, -I -O -B, -I -B -W error; CUDA hidden, LC_ALL=C)

| Script | stdout SHA-256 (identical across all 3 modes, staging and fresh clone) |
| --- | --- |
| verify_study.py | d71601f111b969da2f322acfd28bfb7ab803c5abefb67149685834ca14722108 |
| mutate_study.py | c547d8a4862bc2a485de505bb294d1b9cdbec557cf5a73fef9db85aace114b7c |

All six runs per environment: exit 0, zero stderr bytes, byte-identical stdout.
Recorded in R4_PARITY.json and re-confirmed on the fresh clone at the pushed commit
(run_r4.py: 6/6 PASS in both environments).

## Seal chain (shipped byte-identical; verified in both environments)

| File | SHA-256 |
| --- | --- |
| PREREGISTRATION.json | e740415ae15c47add99115bab55ff4a096bf68919746bec6875baa90b8c2f498 |
| LOCK.json | dda0db36269c7fe0b376a4fbec6683e767d0cbba2b31e7fb359f7088d6001a74 |
| TEST_OPEN.json | dffb26215558995d474363f3912bd8d6066e09ecc1a9dd382e0f3a8b0b398bca |

Detached .sha256 seals match; LOCK.preregistration and TEST_OPEN.lock digest links
verified; chronology registered_ns (2026-12-30T20:24:12Z) < locked_ns < opened_ns verified.

## Deviation from the brief, and why (honest disclosure)

The brief asked to rename ASTRA58_GPU_REPORT.md to REPORT.md and re-run the original
verify_study58.py / mutate_study58.py in the staged directory, conditional on doing so
"cleanly without breaking verify_study58.py". That condition fails: the original
verifier's derive() path replays the sealed preregistration (register58.plan() rehashes
every pinned input at verify time), and three pinned files cannot ship byte-identical
under the zero-leak rule:

- worker58.py and guard.sh (pinned in PREREGISTRATION.json) carry internal
  resource-guard environment names and an internal virtualenv path;
- inputs/PROSE_SOURCES.csv (pinned) contains two archived source headings
  ("Astraeus hygrometricus", "Fastra II") that match the internal-codename scan pattern.

Scrubbing them breaks the registration replay; regenerating the sealed
PREREGISTRATION -> LOCK -> TEST_OPEN chain post-hoc would falsify the preregistration
contract. The ship therefore follows the established kernels pattern (PRs #100-#102):

- mutate_study.py is the original mutate_study58.py with one scrubbed print line; its
  exercise() campaign runs unmodified against the shipped clean modules and data and
  reproduces the original receipt exactly (4,284/4,284, checked against MUTATIONS.json).
- verify_study.py is a new stdlib entry point (the original cannot run leak-free). It
  checks the manifest, detached seals, digest links, chronology, cleanup receipt,
  mutation receipt and R4 receipt, then reloads the shipped evidence CSVs and recomputes
  all 126 gate criteria and 24 verdicts with the original gates58.summarize() logic,
  comparing them cell by cell against GATES.csv and GATE_CRITERIA.csv (exact match).
- Every omitted source file (31 records) is listed with bytes and SHA-256 in
  RAW_OMISSIONS_PROVENANCE.json (paths neutralized, digests exact), so the sealed
  preregistration input pins remain checkable. No numeric result, count, timestamp or
  digest was changed.

## Study results shipped (falsification framing)

- G0/G1b/G2b/G3/G4/G5 PASS, G1a/G2a FAIL on OOD-37, OOD-55 and fresh OOD-58.
- SPAN-PTR-v2 exact operand extraction: 99.88% / 99.76% / 100.0%.
- Clean 512K retrieval of 72: trained probe 70 / 11 / 0; locked prompt cascade 1 / 6 / 0.
- Failure mechanism: stage-1 prompts admitted ~71% of non-facts; ID-only LOCO
  Neyman-Pearson calibration (tau_F = -1.50, tau_T = +5.75) diverted 70.27%
  (1,872/2,664) of true current facts into retractions (A -> R).
- Design implication recorded for issue #103: bound both writes (A) and retractions (R)
  explicitly with minimum current-fact recall; motivates trained local scope/polarity
  transformers.

## Cleanup

| Item | Status |
| --- | --- |
| Staging clone deleted ($HOME/.cache/pr_stage/kernels_prompt_cascade_falsification) | yes |
| Fresh-clone verification copy deleted ($HOME/.cache/pr_stage/kernels_prompt_cascade_fresh) | yes |
| PR state | OPEN, not merged, main untouched |

Receipt written to the sprint scratch directory as
KERNELS_ASTRA58_SHIP_RECEIPT.md.
