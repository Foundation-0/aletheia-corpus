# Direct k=4-native signed-memory torus tower (Erdős #142)

Author: Alexander Stephen Donahue (ORCID [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)), Independent Researcher, Spokane, WA, USA.
Status: **preprint, not peer reviewed. AI-assisted. Erdős Problem #142 remains open.**

## What this is
A *genuinely k=4-native* two-dimensional base block `B = X4 x (1/6,1/2)`, `X4 = (0,1/3) U (5/9,7/9)`, with potential
`F2(x,y) = f4(x) + 20 (y-27/80)^2 < 1`, whose level set `F2 = 89/320` contains the nontrivial odd-denominator 3-AP
`(1/9,2/9), (2/3,1/3), (2/9,4/9)` while every nontrivial 4-AP is separated. It is lifted through the signed-memory
sigma-asymmetric reflection-doubling tower of
[erdos-142-behrend-4c-signed-asymmetric](https://github.com/0thernes/erdos-142-behrend-4c-signed-asymmetric).

## What this is NOT (read before citing)
* It does **not** improve the best known `C_4`. Every 3-AP-free set is 4-AP-free, so `C_4 <= C_3 < 2.505332346` was already
  inherited from the k=3 record. The growth rate here equals the k=3 rate `lambda = 145129603/250000000`.
* It improves only on the previous *direct* k=4 construction (Strijker, `C_4 < 2.50725`, unformalized): `-0.001918`.
* The tower-lift theorem (lexicographic compactness 3-AP -> 4-AP, volume identity `vol = 5/9 * vol_k3`) is a **paper proof**,
  not formalized in Lean and not numerically verified. See `LIMITATIONS.md`.

## Machine-checked (Lean 4.35.0, zero Mathlib, axioms `[propext, Quot.sound]` only)
2D base block (5-pattern 4-AP classification, `IsLatticeBlock4 2`, Property D2, 3-AP level-set witness), all 5 negative-wrap
exclusions, positive-wrap height gaps (>1/2, >1/2, >3/2), signed-memory algebra, shifted-domain bound `w > -1/8`, and the
10-term atanh conversion to `C_4 < 2.505332346`. Run `python lean/run_multi_kernel_audit.py` (needs the Lean 4.35.0 toolchain).

## Python (pure stdlib, exact `Fraction`, zero floats)
`python -I -B verify.py witness_k4_n49152.json --controls` (8 negative controls) and the blind
`python -I -B verify_independent.py witness_k4_n49152.json --controls` (6 negative controls).
Note: `witness_k4_n49152.json` is the *k=3* tower volume witness (same file as in the 4c repo; SHA-256 recorded in `VERIFICATION_RECEIPT.txt`).

## Paper
`paper/main.tex`; frozen PDF in `dist/`.
