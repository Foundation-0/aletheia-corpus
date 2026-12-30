# Forensic timeline: exact half-filled 2D Hubbard bounds at U = 8, n = 1

Internal audit trail. Every figure below is copied from the primary artifacts
on disk: `PROGRESS.md`, `verify_halffilled_hubbard.py` stdout, `R4.json`,
`BLINDED_HUBBARD_AUDIT_REPORT.md`, `step1_lean_verify.log` and the ship
receipt. Nothing is reconstructed from memory. All timestamps are 2026-12-30.

## 1. Conventions and literature targets (00:44)

- `ed_sanity.py` fixed the conventions: h_std - h_PH = +U/4 = 2 per site
  at n = 1 (not U/2). Open 2x2 cluster: E0_std/4 = -0.330059.

- The periodic 2x2 torus (doubled bonds, -1.051374) lies below the support
  diameter, so it is not a valid upper bound under the theorem; the open
  plaquette is.

- Literature target confirmed from the source: Xizhi Han, "Quantum
  Many-body Bootstrap", arXiv:2006.06002 (2020, single author), Table 2
  reports -0.565 at K = 7 for U = 8, n = 1; AFQMC gives -0.5247(2)
  (LeBlanc et al., Phys. Rev. X 5, 041041).

## 2. Certificate search (00:46 to 01:09)

- 00:46: particle-hole reduction in the moment builder gave the b80 family
  -0.57009 in 4 s. Stationarity rows <[H,X]> = 0 added only +0.0011 and
  were dropped.

- 00:51: a neutral spin-triplet sector was added. Base f3 moved from
  -0.570395 to -0.564159 with triplet pair products on near-neighbour
  bonds.

- 00:59 to 01:08: larger one-fermion families (R^2 = 25, 36), dressed
  bonds and spin pairs at r^2 = 5, 8, 9. Pool r2 reached -0.553769 in
  floating point, too large for the kernel proof, and was used for pruning.

- 01:09: pruned kernel-sized families. The 130 fermion + 37 triplet orbit
  family (from pool r2) reached -0.554980 in floating point.

## 3. Witness A: exact certificate (01:11)

- Exact certificate `cert_halffilled_u8.json.gz` (130 fermion + 37 triplet
  orbits): e_std >= -41933872420224234341557/75557863725914323419136
  = -0.554990180404505525... and e_PH >=
  -193049599872052881179829/75557863725914323419136 =
  -2.554990180404505525....

- Primary verifier `verify_halffilled_hubbard.py`: PASS in 17 s, 80 of 80
  mutations rejected, window side 9, 14742 operator classes.

## 4. Lean formalization (01:15)

- The Lean core (three sectors, density 1, PH shift) compiled; the
  generator reproduced the exact bound to the last digit (17260 classes,
  178431 terms, 43 segments). Only `Init` is imported.

## 5. Witness B: tighter certificate (01:22)

- `cert_fF150.json.gz` (150 fermion + 39 triplet orbits): e_std >=
  -669497305724815777794505/1208925819614629174706176 =
  -0.553795191452054757... and e_PH >=
  -3087348944954074127206857/1208925819614629174706176 =
  -2.553795191452054757....

- This is +0.001194988952450 per site above witness A and +0.011204808548
  above the K = 7 value of Han.

- The primary verifier rejects this file against its hardcoded claim
  constant (witness A's target, a module-level constant, not a JSON field):
  "proves -0.553795191452054, above the claim by 0.001194988952450". The
  reconstruction itself is correct; only the comparison target is stale.

## 6. Independent blinded audit

- A zero-shared-code audit verified both certificates with an independent
  exact rational verifier, an independent ED check and a static replay of
  all 102 Lean source files. 102 of 102 adversarial mutations rejected
  (51 per certificate), all three execution modes byte-identical.

- Ordering falsifier: the valid triplet is the sandwiched operator
  T_ab = c+_{i a} E(D) c_{j b} with the first pair marked (i,j). A literal
  left product E(D) c+_i sigma^a c_j changes the density coefficient by
  381958409896024294872000 (A) and 259893581466683696890224 (B) and breaks
  the recorded density cancellation.

- Neither JSON payload contains an embedded claim field; both contain
  exactly model, U, density, scale, mu, orbits, triplets, sectors, ward.

## 7. Kernel verification and ship

- Lean 4.37.1, under the pool lock: `lake env leanchecker --fresh
  HalfFilledHubbardU8` exit 0; `Controls.lean` compiled and
  `lake env leanchecker --fresh Controls` exit 0 (all eight negative
  controls proved `false` in the kernel).

- Axioms of `energy_std`, `energy_ph`, `energy_std_decimal`,
  `energy_std_rounded` and `energy_beats_565` are exactly {propext,
  Classical.choice, Quot.sound}; zero sorry, native_decide or axiom in the
  sources.

- 3x R4 on the staged package: primary verifier stdout sha256
  be6f8bc6bf1da879328bb3db6999e69578a9a8305a1a25abdcf20a81aa2e0881
  (byte-identical across `-I -B`, `-I -O -B`, `-I -B -W error`);
  independent runner byte-identical for verifier, ED, static replay and
  mutations.

- Staged to Foundation-0/physics0, branch
  `feat/hubbard-2d-halffilled-u8-exact-bounds`, study folder
  `studies/hubbard-2d-halffilled-u8-exact-bounds/`.
