# Forensic Timeline: physics0#32 (-0.447865601) to physics0#34 (exact 16-site certificate, -0.445942291)

Internal audit trail (internal-OK ledger record). Every fact below is copied from the primary
artifacts on disk in the parent directory: `ASTRA07_KAGOME_BEAT_446_REPORT.md`,
`ASTRA07_HF_AND_PHYSICS0_SHIP_RECEIPT.md`, `R4.txt`, `MUTATIONS.txt`, `SHA256SUMS`. Nothing is
reconstructed from memory. CPU-only throughout (`CUDA_VISIBLE_DEVICES=""`), zero GPU, zero Lean
builds, no git push or HF upload performed in this cascade step.

## 0. Starting point

- Prior certified bound, Foundation-0/physics0#32: 14-site cluster, `e0 >= -0.447865601`,
  exact checker plus analytic entropy argument (OPUS-11 lineage). Its commit SHA is not recorded
  in the local artifacts; see the physics0 repository, pull request 32.
- External comparators recorded in the report: PR 382474 declared endpoint `-0.446080`
  (numerical error model); archived 16-site witness PR 359114 / commit `d976b0a2` `-0.445996`
  (raw numerical floor `-0.4459952`; the compact PR 359114 declares `-0.446095`);
  Depenbrock-McCulloch-Schollwoeck DMRG `-0.4386(5)`; Yan-Huse-White `-0.4332`.

## 1. Inherited 16-site geometry (jjoshua2 and collaborators)

- The 16-site cluster geometry and starting coefficients come from jjoshua2 and collaborators,
  specifically the archived research code in `lefttosolve2/open-math-agents` at commit
  `d976b0a231cf08ae7b95e62f0f55e8519d516ae0` (PR 359114). Attribution, license and proposal
  details live in `search/`.
- PR 382474 instead starts from the compact coefficients and uses a scaled rectangular Gram
  estimate with an IEEE arithmetic model and a Lieb tangent.

## 2. ASTRA-7 refinement and exact certificate (source session, 2026-12-29)

- The large overlap operators were held fixed in the search; 68 double-precision iterations
  refined the marginal log using momentum followed by unaccelerated updates.
- Acceptance test: direct partial-trace inequality, polar comparison with explicitly charged
  errors, and positive integer pivots on BOTH the cluster residuals and the marginal gaps.
  Supplied eigensystems are arbitrary integer data until verified; no rounding behaviour of
  numerical linear algebra enters the proof.
- Exact pre-floor value: `-2923371010466575/6555491752645368`. Floored claim on the 10^-9 grid:
  `-445942291/1000000000 = -0.445942291`.
- Constants: `beta = 819436469080671/35184372088832`,
  `gamma = -2923370742031119/281474976710656`, exponent allowance `2^-20 = 1/1048576`.
- Gains: beats the PR 382474 endpoint by 0.000137709 per site and the 14-site physics0#32
  result by 0.001923310 per site.
- Scope of the claim: the infinite 2D kagome lattice and every rhombic L x L periodic cell
  array with L >= 6 (3L^2 sites), nearest-neighbour spin-1/2 Heisenberg antiferromagnet at
  exchange one.

## 3. Independent exact verification (R4.txt, CPython 3.14.8)

- Structure: 16 spins, 24 bonds, weight 2, torus periods 2L with L >= 6; half-turn cut at
  position 15; mirror pairs (0, 2, 4, 6, 8, 10, 14); overlaps 14 and 13; 25 certified spectral
  blocks after SU(2) + parity reduction; maximum orthogonality-test numerator 6639 at scale
  2^48.
- 19,305 strictly positive integer Cholesky pivots: 12,870 cluster residual pivots plus 6,435
  trace-gap pivots. Smallest integer pivot roots: 99,515,349,452,012 (cluster) and
  1,631,675,249,816 (trace gap). Per-block counts and roots are in `R4.txt`.
- AST scan: zero asserts, zero float constants, zero float names. JSON rejects decimals,
  exponents, nonfinite constants, booleans and duplicate keys.
- Three full replays, all rc=0 with 0-byte stderr and byte-identical stdout SHA-256
  `892a0ff3704b34bfc0bc127c0005dbc20bf532a3b2f3677c21991674f317e96b`:
  `-I -B` 201.913 s; `-I -O -B` 208.961 s; `-I -B -W error` 196.110 s. Peak sampled tree RSS
  about 3.63 GiB; peak scratch 1,523,752,192 bytes.
- Verifier SHA-256 `119d7c0dfa013f309c3db3335dc3ddd087168d50a46f05bf37808107c55e9c00`;
  `certificate/meta.json` SHA-256
  `e9cbe02eeea7da6265a5e3237261b135cf5fb1ff1daa661402c755f157828150`; 40 binary data files
  plus metadata total 178,096,315 bytes.
- Final stdout lines: `Strictly positive integer Cholesky pivots 19305`,
  `CERTIFIED e0 >= -445942291/1000000000 = -0.445942291`, `PASS`.

## 4. Adversarial mutation suite (MUTATIONS.txt)

- 24 of 24 negative cases rejected with exit code 1 and empty stderr. Classes covered: claim
  numerator +1 unit (outward floor), beta sign, exponent shift, bond weight loss or
  redistribution, wrong bond endpoint, moved or duplicated site, wrong half turn, wrong
  marginal, wrong mirror, nonisometric overlap, dropped overlap, float literal, boolean,
  duplicate key, dropped parity sector, incorrect block size, corrupted X entry, truncated B
  file, and four rehash attacks (degenerate eigenvector, lowered cluster log, excessive
  exponential, positive exponent) that test the semantic checks separately from the digests.

## 5. Ship to HF dataset and physics0#34 (2026-12-30 UTC, ship receipt)

- HF dataset: `https://huggingface.co/datasets/ahrazzle/kagome-heisenberg-16site-exact-cert`,
  commit `81cc1f7c480a894d238827a1ddf86fd9a06822e9`, 61 files (40 `certificate/*.bin` +
  `certificate/meta.json` + `README.md` + `SHA256SUMS` + 18 aux files). `R4.txt` present.
- physics0 PR: `https://github.com/Foundation-0/physics0/pull/34` (OPEN), branch
  `feat/kagome-16site-exact-bound`, commit `c03ad439bdb2107243cebbc64fd8827d61bbd02f`.
  22 tracked files, 1.4 MB total (under the 3 MB limit), 0 `.bin` files tracked in git.
  `sha256sum -c SHA256SUMS` RC=0, all 21 entries OK. Forbidden-pattern grep on the PR study:
  0 matches.
- Byte identity: `certificate/meta.json` SHA-256 `e9cbe02e...` identical across hf-releases,
  astra07 and the pr_stage study; 3x R4 stdout `892a0ff3704b...` confirmed identical in both
  R4.txt records. Fresh-clone verification of `origin/feat/kagome-16site-exact-bound`:
  manifest RC=0, live HF `meta.json` download matches `CERTIFICATE_SHA256SUMS`.
- apros gate (`verify_apros_gate.py --dupes --strict`): HF dataset README 0/0, physics0 study
  README 0/0, staged PR body 0/0, live PR body (fetched via gh) 0/0.
- Staging caches under `$HOME/.cache/pr_stage/` deleted after verification; source artifacts
  read-only throughout.

## 6. Companion 12-site integer SOS handoff

- `lean_handoff_kagome.json` + `verify_handoff.py`: entropy-free bound
  `e0 >= -55734288/120000000 = -1161131/2500000 = -0.4644524`, improving the OPUS-11 formally
  checked number -0.4781 by 0.0136476 and the Door 80 star result -0.46647072 by 0.00201832.
- 56 blocks checked, maximum order 132, 2,510 columns, 1,586 complementary states. Three runs
  (`-I -B`, `-I -O -B`, `-I -B -W error`) all rc=0 with byte-identical stdout SHA-256
  `f3f57569fedce103e79b496937e0e8d369baaadafc93380b4b148ea872cfc58f`.
- Candidate for a future pure-Init Lean proof. No Lean tools were used and no kernel
  verification of this handoff is claimed.

## 7. Scope limits carried into every external claim

1. The mathematical claim is a LOWER bound. It does not determine the ground-state energy,
   prove the relaxation optimal, certify the cited numerical estimates, or establish all-time
   priority.
2. The bound does not select between gapless and gapped spin-liquid ground states.
3. The main certificate uses entropy (weak monotonicity / strong subadditivity) plus two matrix
   inequalities; only the separate 12-site star handoff is a local operator SOS.
4. Neither result was formalized in Lean in this work.
5. The -0.445 and -0.444 aspirations remain open. Numerical proposal diagnostics gave a direct
   trace estimate of -0.44594104746978924, about 1.24e-6 above the printed floor; that number
   measures export margin, not optimality.
