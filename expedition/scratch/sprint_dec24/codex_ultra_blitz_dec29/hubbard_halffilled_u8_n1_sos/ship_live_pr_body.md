## What this PR adds

Exact rational lower bounds on the energy per site of the half-filled 2D Hubbard model (infinite square lattice, t = 1, U = 8, n = 1), with machine-checkable certificates, in `studies/hubbard-2d-halffilled-u8-exact-bounds/`.

- Witness A (`cert_halffilled_u8.json.gz`, 130 fermion + 37 triplet orbits):
  e_std >= -41933872420224234341557/75557863725914323419136 = -0.554990180404505525...

- Witness A, particle-hole form: e_PH >= -193049599872052881179829/75557863725914323419136 = -2.554990180404505525...

- Witness B (`cert_fF150.json.gz`, 150 + 39 orbits):
  e_std >= -669497305724815777794505/1208925819614629174706176 = -0.553795191452054757...

- Witness B, particle-hole form: e_PH >= -3087348944954074127206857/1208925819614629174706176 = -2.553795191452054757...

For comparison, Xizhi Han, "Quantum Many-body Bootstrap", arXiv:2006.06002 (2020), Table 2, reports -0.565 at K = 7 for U = 8, n = 1, and AFQMC gives -0.5247(2) (LeBlanc et al., Phys. Rev. X 5, 041041).

Witness A sits 0.010009819595 above the K = 7 value; witness B sits 0.011204808548 above it.

## Verification status

- Witness A is verified three ways: a proof inside the Lean 4.37.1 kernel (`lean/HalfFilledHubbardU8.lean` plus the eight negative controls in `lean/Controls.lean`, `lake env leanchecker --fresh` exit 0 for both, axioms limited to propext, Classical.choice and Quot.sound).

- Also for witness A: the primary exact rational verifier, and an independent zero-shared-code verifier.

- Witness B is verified by the independent zero-shared-code exact rational verifier only (exact SOS plus a rigorous remainder allowance). It does not yet have a generated Lean proof.

- Both verifiers were run three times under `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error` with byte-identical stdout.

- The primary verifier rejects 80 of 80 mutations of witness A; the independent verifier rejects 102 of 102 mutations across both certificates (51 each).

## Reproducing

From `studies/hubbard-2d-halffilled-u8-exact-bounds/`:

```
sha256sum -c SHA256SUMS
python3 -I -B verify_halffilled_hubbard.py
python3 -I -B independent_audit/run_r4.py
```

The Lean sources build with Lean 4.37.1 (`lake build`) and import only `Init`. See the study `README.md` for the certificate structure, the exact spin-triplet operator ordering (sandwiched dressing T_ab = c+_{i a} E(D) c_{j b}, not a left product), and the full verification recipe.

Posted via an automated research workflow on behalf of ahrazzle.

