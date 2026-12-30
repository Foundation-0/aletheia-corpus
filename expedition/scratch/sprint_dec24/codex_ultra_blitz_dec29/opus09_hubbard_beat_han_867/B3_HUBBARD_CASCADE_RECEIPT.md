# B3 Hubbard Cascade Receipt (SOP-29, physics0#33)
Date: 2026-12-29. Bundle: `b3_cascade/` under the OPUS-09 source directory. CPU-only
(`CUDA_VISIBLE_DEVICES=""`), zero GPU, zero Lean builds, nothing pushed or published.
Protocol note: `BREAKTHROUGH_CASCADE_PROTOCOL.md` and `NEIGHBOR_EXCAVATION_PROTOCOL.md` were
NOT present at the referenced path; the mission brief was followed directly.
## Files and SHA-256 (`sha256sum -c SHA256SUMS` = 4/4 OK)
- `FORENSIC_TIMELINE.md`  `8e0d567b09d1e1102f671fbf35a50a9af186fbbf3bb3b6d6f8efa474502db987`
- `PALOMAR_SPEC_SHEET.md` `7edc6e8403984aaff7fdb703e0c0819474dde4970844ce162df4b199706fdbc0`
- `ALPHAXIV_DRAFT.md`     `2413d0c7a4b03d158057ad10702cd2bbf6931c054c774436b3644bc00d77c8ab`
- `NEIGHBOR_EXCAVATION_U1_U5.md` `d431fa04fcdabeb5d91d25b8da65bae0ef10e8bef0aad83968ee7bd088ba0084`
## apros gate (`verify_apros_gate.py --dupes --strict`, exact outputs)
- `PALOMAR_SPEC_SHEET.md`: `PASS`, `summary: 0 failure(s), 0 warning(s)`, rc=0
- `ALPHAXIV_DRAFT.md`: `PASS`, `summary: 0 failure(s), 0 warning(s)`, rc=0
- Forbidden grep (`/home/`, internal IDs, em/en dashes, `@`, vendor names) on both gated
  files: rc=1, zero matches.
## Contents
- Timeline: physics0#31 (-5521/6250 = -0.88336) to PR #33 commit
  `6b708ac5173b508921665cb25b9deaa5c5dec4d0`; bound `-4178090731359259806605745/2^82`;
  theorem names, file SHAs, timings (57.3s/166.0s/17.0s source; 62s/148s/18s clean clone),
  6/6 negative controls, 63/63 mutations, benign deflate false positive (`CS-` bytes at offset
  130619 in `cert_main80.json.gz`; decompressed JSON clean).
- Palomar sheet: claim, exact rational, kernel/axioms recipe, controls, honest scope limits.
- AlphaXiv draft: Raz-voice manuscript, zero internal IDs, em dashes, vendor names.
- Excavation: U-1 sweeps (U in {4,6,12}, t' != 0, n = 15/16, 3/4); U-2 geometry-free CAR SOS
  + rational LDL^T skeleton; U-3 crossover N* vs 8 GiB; U-4 transfers (Kagome #32, t-J,
  quantum chemistry); U-5 kill-gated proposals.
## Top 3 U-5 follow-ons
1. U = 4 at n = 7/8; kill if gain < 1/2^20 per site or peak > 8 GiB.
2. t' = -1/4 at U = 8, n = 7/8; kill if symmetry reduction hits the U-3 wall first or the
   bound is worse than t' = 0.
3. n = 3/4 at U = 8; kill if bound < small-cluster upper bound minus 2^-10 or the density
   Ward identities fail to close exactly.
