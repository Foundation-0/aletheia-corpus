Adds `studies/zarankiewicz-13x15-farkas-duals/`, a sparsity study of the 6,019 integer dual certificates behind z(13,15;3,4) = 114 (Howe, Huffman, Kohlmeyer, Kruer, Hexagon 2611.00319v1; archive [JENW1N/zarankiewicz-13x15-certificates](https://github.com/JENW1N/zarankiewicz-13x15-certificates/tree/10385847932cd2b61e25cb4e7d039633d108455b/computational-proof-v1), CC BY 4.0). The value and the infeasibility proof are theirs and unchanged; the upstream `dual_certificates.json` is included byte-for-byte so the check runs offline.

The question here is how many dual coordinates each degree pair really needs, and whether the minimum can be proved. Every upstream certificate is read in free-variable Farkas form (yᵀA ≥ 0, yᵀb < 0) and re-checked from scratch, with no case where that and the direct upstream inequalities disagree. Support 1 is possible exactly when a degree class has no admissible type (3,785 pairs; 27 upstream certificates there were longer than needed). For {MIN} populated pairs the study gives a minimum-support certificate plus a proof of minimality: nonnegative rational type vectors that satisfy all but a dropped set of equalities, whose dropped sets have hitting-set number equal to the support. Any certificate has to touch every dropped set, so the bound holds for every real certificate, not only for what the search found.

Across the corpus {COMP} certificates are strictly shorter, saving {SAVED} nonzeros (support {SOLD} → {SNEW}, total L1 {L1OLD} → {L1NEW}). The other {KEPT} populated pairs keep the upstream certificate and nothing is claimed about their minimum yet.

Check:

```sh
cd studies/zarankiewicz-13x15-farkas-duals
python3 -I -B verify_zarankiewicz_farkas.py
python3 -I -O -B verify_zarankiewicz_farkas.py
python3 -I -B -W error verify_zarankiewicz_farkas.py
sha256sum -c SHA256SUMS
```

Standard library, integers only. The verifier regenerates all profiles and types, checks coverage, both certificate readings, every minimum-support certificate and witness, and 12 mutations that must be rejected. The three runs print byte-identical output. Path-scoped CI runs the same three modes.
