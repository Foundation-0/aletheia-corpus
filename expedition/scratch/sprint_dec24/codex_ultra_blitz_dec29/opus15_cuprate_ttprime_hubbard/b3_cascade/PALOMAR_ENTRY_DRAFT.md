# Registry entry draft: exact lower bounds for the doped t-t'-U Hubbard model

Structured entry for a results registry. Every fraction and count below is
copied verbatim from the verified source report and ship receipt.

## Identification

- Title: Exact rational lower bounds for the doped t-t'-U Hubbard model at
  U = 8, n = 7/8 on the infinite two-dimensional square lattice

- Reproducibility pointer:
  https://github.com/Foundation-0/physics0/pull/36

- Branch: feat/cuprate-ttprime-hubbard-u8-n78-exact-bounds

- Commit: 9d9532f53247a34c5554927ffca79d05dc0df129

## Scope and oracle tags

- Model: H = -t sum_<ij>,s (c^dag_is c_js + h.c.) - t' sum_<<ij>>,s
  (c^dag_is c_js + h.c.) + U sum_i n_iup n_idn, with t = 1 and U = 8

- Lattice: infinite two-dimensional square lattice (thermodynamic limit)

- Density: n = 7/8 (hole doping 1/8)

- Oracle tag: exact. The proof uses rational arithmetic only, with no floating
  point anywhere in the certificate or the kernel check.

- Oracle tag: thermodynamic limit. The bounds hold for every
  translation-invariant state on the infinite lattice, by translation
  averaging of a finite operator identity.

- Method tag: CAR operator-basis sum-of-squares with exact rational LDL
  rounding, certified in a proof assistant kernel.

## Theorems: exact rational lower bounds on the energy per site e

Every translation-invariant state of density 7/8 has e >= B with:

| t' | exact bound B | decimal (rounded down) | kernel module |
|---|---|---|---|
| -1/5 | -10269171417025832604750499 / 12089258196146291747061760 | -0.849445950315 | TpM15 |
| -1/4 | -8238762450893512026926083 / 9671406556917033397649408 | -0.851868071352 | TpM14 |
| 0 | -4138173705709097433413873 / 4835703278458516698824704 | -0.855754265185 | Tp0New |
| +1/5 | -269073466601664868292271 / 302231454903657293676544 | -0.890289419702 | TpP15 |

Each fraction is proved twice from the same certificate: by the proof
assistant kernel and by an independent Python verifier that uses integers and
fractions only.

## Corollaries (derived by hand, not formalised in the kernel)

- Interval in t'. Because e(t') is concave in t' (an infimum of functions
  linear in t'), the chord between two certified values is a lower bound in
  between: e(t') >= -0.855754265185 for all t' in [-1/4, 0].

- Electron doping n = 9/8. The particle-hole map gives
  e(t', 9/8) = e(-t', 7/8) + 1 at U = 8, hence e(-1/5, 9/8) >= 0.109710580298
  and e(+1/5, 9/8) >= 0.150554049685.

- Finite-cluster asymmetry on the open 2x2 cluster with 3 electrons:
  E0(+1/5) < -2.447309654447 < -2.225462227993 < E0(-1/5).

## Verification summary

- Proof assistant: Lean 4.37.1. Sources import only Init, with no sorry, no
  added axiom and no native_decide.

- All 4 root modules pass lake build and replay with leanchecker --fresh,
  every run exiting 0.

- Controls: 24 of 24 corrupted statements evaluate to false, and 24 of 24
  sign-flipped statements are rejected when claimed true.

- The headline theorems depend on a subset of
  {Classical.choice, propext, Quot.sound}.

- Independent verifier: standard library only. Three interpreter modes exit 0
  with byte-identical output; 353 of 353 mutations are rejected; 8 of 8
  corrupted certificate files are rejected.

## Limits

The bounds are rigorous but not tight. At t' = -1/5 the bound lies about 0.104
per site (roughly 14 percent) below the best numerical estimate.

That estimate is a Pfaffian backflow energy of -0.74569(1) on a 32x32 torus
quoted in arXiv:2611.16430 Table 1, which is variational on a finite torus and
not rigorous for the infinite lattice.

A short literature search found no earlier rigorous lower bound with non-zero
t'; the search was not exhaustive, so no priority is claimed. Nothing here
addresses stripes or d-wave order.
