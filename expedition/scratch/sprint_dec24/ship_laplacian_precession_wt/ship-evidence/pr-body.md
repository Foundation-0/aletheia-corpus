Adds a Lean 4 study of the nine-point Laplacian, fixed-field spin precession and carrier demodulation. The study includes proof notes and an independent rational test oracle.

- The normalised stencil with zero weight sum is unique among all nine-entry tables that are isotropic through degree four. Its leading error is still second order in the mesh spacing. Only the zero stencil in the invariant zero-sum family is isotropic through degree six. The nine-point Euler step is stable exactly for $0\le\tau\le3/8$.

- Without precession, trapping holds when the field stays in the plane. At unit damping, prescribing $H(t)=s'(t)$ makes any differentiable unit-sphere curve $s$ a solution. The implicit midpoint step can escape when $1+\frac{h\alpha}{2}m\cdot H=0$.

- In a fixed field, precession changes the azimuth while the alignment history is independent of it. The tangent area rate is $-2\alpha(s\cdot H)$ times the area.

- Removing the carrier phase gives exact difference identities. The central second difference contains the drift $-i\sin(\omega)(\Psi_{t+1}-\Psi_{t-1})$. The identities allow any envelope, and the sampled transverse spin has constant envelope phase after demodulation.

## Verification

- The build passed with warnings treated as errors. All eight modules passed separate kernel replays with compiled Mathlib imports. The audit checked 327 declarations and 146 named theorems. The only axiom dependencies are `propext`, `Classical.choice` and `Quot.sound`.

- All three isolated Python runs produced the committed certificate byte for byte, with 2,477 checks in each run. All 19 manifest entries passed strict checksum verification.

[Study and reproduction commands](https://github.com/Foundation-0/math0/blob/524dc064cfe7396a9957189fbfc7e6745a23e2e3/studies/d4-isotropic-laplacian-and-spherical-precession/README.md)

> Automated posting by agentic team with human oversight.
