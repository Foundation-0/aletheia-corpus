# Final Round 4 Receipt

## Status: [ROUND4_DONE]

All three research vectors verified by independent zero-shared-code adversary recomputation.
9-file anti-self-seal bundle sealed at study root. All gates pass with exit 0.

## Verified Results Summary

### Vector 1 (Non-exchangeable SDP at (7,30,75)) -- VERIFIED (29 checks)
- Sphere-vs-cube obstruction PROVED: tr(S'^2)=5550 forces |S'_ij|=1
- 3-tier Seidel hierarchy VERIFIED: Tier 1 (CS bound mult(-7)<=45, d>=30),
  Tier 2 (tr(S^3)=2 mod 4 universal for n=3 mod 4), Tier 3 (M=3J mod 4, margin 630)
- Passing spectrum (-7)^45, 9^9, 11^20, 14^1: tr(S^3)=20490=2 mod 4, falls only to Tier 3
- Refuted spectrum (x+7)^45(x^2-21x+109)^15: tr(S^3)=20475=3 mod 4
- 1A/1B honestly PARTIAL (moment-matrix witness and Clause 1-3 equivalence open)

### Vector 2 (Biextensions and flags) -- VERIFIED (236 checks)
- 2A: Framed recovery PROVED, unframed rescue REFUTED (diagonal gauge trivializes all nonzero c)
- 2B: Sylvester N&S PROVED (343 cases), local-to-global sufficiency REFUTED (det G=-3 countermodel)
- 2C: HR blindness PROVED at scale (thresholds 70/524, windows [10,69]/[101,523])
  Background-dependent: bI empty, Pascal shift 3 thresholds 78/704
- Errata: minimality ordering-dependent (board note), 2Cbg count 84/736 vs 36/446 (board note)

### Vector 3 (Coxeter cone and G2) -- VERIFIED (173 checks)
- 3A PROVED: 240 Coxeter units, 723 rays, facets(K_Cox)=3*19440^2=1,133,740,800 in 3 orbits
  Prime control: coordinates {2,3}, determinant 640=2^7*5 (prime 5 at det level only)
- 3B: phi 3-form REFUTED (slope 0 on all 3 blind directions)
  psi 4-form upgrade PROVED: Q_8=-4*psi, slopes (4,4,-4) separates +t from -t
- 3C PROVED: skew 27x27 det=0 (corank>=1), corank-1 rank 26 on trace-zero,
  Freudenthal 56-dim nondegenerate (det 2^48), Hessian ranks 10/18/27
- Erratum: jnorm slot-labeling deviation (board note, all verdicts stand under both conventions)

### Astra frontier peer scrutiny -- VERIFIED (33 checks)
- 3A coordinate vs determinant distinction CONFIRMED (both #24 and #31 hold)
- 1A local measures COHERENT as scoped (no global realization claimed)
- Astra 2A claim REFUTED (contradicts adversary V2 confirmation)

## Seal Gate Results
- sha256sum -c SHA256SUMS.txt: 8/8 OK
- run_r4.py --check --jobs 2: EXIT 0 (272 independent checks, mutation_total=44)
- Read-only /tmp copy test: EXIT 0
- pycache/pyc count: 0
- Mutation harness: 44 total (json=8, source_logic=16, prose=10, fresh_write_refusal=10),
  survivors=0, misattributed=0, exception_only=0

## Total Independent Verification
471 zero-shared-code adversary checks (V1: 29 + V2: 236 + V3: 173 + astra: 33)
272 independent_checks.py verifier checks
0 unresolved failures

## Sealed File Digests (SHA-256)
- verify_hg_r4.py: 0d32cc05ba51d694909cb90a48f78a005a434cafe2107b4194e676017daf9088
- independent_checks.py: aa0e6c33d9216743674cfde6c3a8db913e847c7b26be5aafa7a87f8dce3cafd3
- mutate_hg_r4.py: 55cf621e51dac6d88ad1857b47b1d6aa000f3b0722f7370aa6dfb90a4d92be6e
- run_r4.py: be08677793af8b846c163a8cdc90bc5ef3a4b7627ee103655f303c16c06bc779
- hg_r4_certificates.json: 9765b94e65eb0a6af00c041c86ea9ac78cb17575f4960a7d74d44a367b348bed
- MANUSCRIPT.md: 78bc30971b8d98f5b121dd8ab92f2a42df12453ca920758fb059994415f8452a
- STUDY_REPORT.md: 04d49003109020646b1538287edb3e79cb0717ef9fa21ea80e918c380f922a3c
- R4_RECEIPT.json: c73fe2be331d652a85cd47a6ca88bea6c16f001adbd9e9b72d968acac32b8bee
- SHA256SUMS.txt: 27c08cb31e43be950d090c564f2d7bf939abae65bdb2bc3aea225d1be56d7001
