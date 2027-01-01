# Round-2 receipt (toan-skeptic-weaver) — 2027-01-01

Probes: `skeptic/probe_round2.py`, `skeptic/probe_round2b.py`, and a rerun of `t0_raw/bayt_feature_probe.py`.
Map locked: `DISCOVERY_MAP_LPI499_TOAN_HOC.md`. Every row `HOLD_NO_PR`.

## Test A
- `det G7 = 256/729 = 0.351165980796` on the stated trine Gram (diag 1, within-block 1/3, cross 1/9, border 1/3).
- Bargmann: `(2+ω)^3 = 3√3 i`.
- Axis triples: `λ_min(S_C) = 0`, chart shift `(0-1)/6 = -1/6`. Argmax stays `(2-√5)/6`.
- No linear form in `t0_raw/tuy_le_dc_probe.py`. Real window unchanged. No second Swarm AM injection.

## Test B
- Somos-4, `n ≤ 160`, odd primes `≤ 73` with at least two hits: 11/11 pure gaps divide `#E_ns` on `y^2+y = x^3-x` (`Δ=37`). Equalities: gaps `7,9,17,51,57,53,63,75` at `p = 3,7,11,41,47,53,71,73`, each equal to `#E_ns`.
- `p=37`: no hit, node `(5,18)`, `#E_ns=38`. `p=53` on that model: smooth, `#E_ns=53`, gap `53`.
- Node `(41,32)` stays on `Δ=-53`, `#E_ns=54`, tangent disc `12`, Legendre `-1`. Gap `53` does not divide `54`.
- Odd two-hit primes whose gap divides the `Δ=-53` count: `p=3` and `p=61` only (2/11).
- Hitchin base `y^2=x^3+Ax+B`: at `p=53`, `2756` smooth (orders `40..68`, `156` of order `52`), `26` split order `52`, `26` nonsplit order `54`, `1` cusp order `53`, `0` mismatches. At `p=11`: `110 / 5 / 5 / 1`.
- `c_+=0`, `|β|,|γ|≤6`, nonzero: 12 integral length-12 sequences, `det H_4=0` on all 12. SNF shape not recomputed.
- Icosahedral axes: `2-φ` is an eigenvalue of the triple-`(0,1,2)` Gram; unit floor `(2-φ)/(2+φ)=0.105572809000`; `0/20` zero Gram determinants.
- Newton: hull `[(0,0),(3,1),(4,4)]`, Strassmann `N=0`. `x^2+5`: slope `-1/2`, Strassmann `N=2`.

## Layer-1 and the fixture
- Arc relatives at `v=0.05,0.10,0.20,0.50,1`: `-0.19407, -0.17261, -0.14374, -0.09146, -0.04507`.
- Cyclic `√360=18.973666`. Diagonal `5.5` gives `18.734994`. Trapezoid `109/2`.
- Q0.16 combined bits at `k=4,7,8,12`: `9.9888, 15.4150, 16.4150, 16.9972`. Bytes `32, 256, 512, 8192`. Range-fitted half-step at `k=12` is `17.9944` bits. `k=10` is `2048` B.
- al-Kāshī `L=1/625`: 5 steps give `13.98` digits from a unit seed and `15.68` inside radius `1/50`; 6 steps give `16.78` and `18.47`. Pointwise factor `1.2183459618085397e-3`.
- Tone strip: 6 syllables → `{ma}`.
- Fixture `d=8`: `vi=11111100`, `ar=10111110`, `en=11111110`, `tr=00100100`, `ja=01000000`, `sw=01101100`, `sa=10101100`.
  Hamming from `vi`: `ar 2/8`, `en 1/8`, `tr 4/8`, `ja 5/8`, `sw 2/8`, `sa 2/8`.
