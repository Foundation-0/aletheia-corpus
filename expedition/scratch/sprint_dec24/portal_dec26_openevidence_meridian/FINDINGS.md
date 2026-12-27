# OpenEvidence and EvidCert-Q audit

## Sharp Type-I error under arbitrary dependence
For E⁻¹(mean E) ≤ α, the two-look maximum is 2α at these levels. For three and four looks the exact maximum is d+(m−1)c, with c,d defined in [the proof](deliverable/evid_cert_q/THEORY.md). Intervals below round outward. Attainment uses the Wang and Wang complete mixability theorem.

| α | m = 2 | m = 3 | m = 4 |
|---|---|---|---|
| .05 | .1 | [.13468235613417, .13468235613418] | [.15370020219113, .15370020219114] |
| .01 | .02 | [.02703827501512, .02703827501513] | [.03101631617647, .03101631617648] |
| .001 | .002 | [.00271408979042, .00271408979043] | [.00312980811541, .00312980811542] |

Two grid looks reject 8/100 at .05 with correlation 27747/27775. The grid optimum is 9/100. Reflecting a uniform block of half-width h around α gives rate α+h and ρ=1−16h³. At fixed α the excess vanishes as ρ approaches one.

## Independent verification
All 4/4 certificates and 14/14 coupling files passed. All 75/75 mutants were rejected with the expected reasons, zero false accepts and zero crashes. Ten additional invalid geometry inputs were rejected. No verifier imports a proposer.

Recall@15 was 1 for d = 2, 8, 24 at 0, 10⁴, 10⁶ and 10¹² on representable inputs. L > R lost no members across 10,890 integer and 1,200 multidimensional cases. Exact L ≥ R failed 108 and 376 cases respectively.

The tetrahedron has distinct optimal planar Gram matrices. The original five-row atlas gives expected singleton share 14/75 against 1/5, bias −1/75.

[Three-mode receipt](deliverable/R4_RECEIPT.json) with identical bytes under `-I -B`, `-I -O -B` and `-I -B -W error` on CPython 3.12.16 and 3.14.8
- Certificate audit SHA-256 `ef29fae7991ba02b62ea52c40f1416acf2f049280c5fe71622d3b3c75cf74c9f`
- Inflation SHA-256 `4782ac3335aa54382867d478d03424a56c33da8bbc330e73e3484757fc91d75a`
- Geometry SHA-256 `426039613e28e0d42a5738cde3e32f4b802e63c999d6d9bc386efae47fe973a4`

## Upstream CPU pytest
| Draft | Base pass / skip | Patched pass / skip | Fresh patch selection |
|---|---|---|---|
| [meridian](deliverable/upstream_prs/meridian/PR_DRAFT.md) | 477 / 354 | 492 / 354 | 15 passed |
| [fulcrum](deliverable/upstream_prs/fulcrum/PR_DRAFT.md) | 230 / 4 | 234 / 4 | 18 passed |

All executed tests passed on both patched trees. No CUDA validation. Meridian enforces cell coverage when feasible. Fulcrum retains the default and offers an opt-in reciprocal bound. Both bundles apply cleanly and are ready for review. Neither was posted.

Fulcrum reported 1,136 pytest warnings both before and after.

The README and both drafts passed the strict duplicate and prose gate individually with 0 failures and 0 warnings.

[SHA256SUMS](deliverable/SHA256SUMS) verified 53/53 files, excluding itself. Zero bytecode caches.
