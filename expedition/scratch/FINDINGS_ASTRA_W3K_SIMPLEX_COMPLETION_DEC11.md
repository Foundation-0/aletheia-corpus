# Wave 3K · Simplex completion and Dirichlet elimination · 11 December 2026

**Verified locally** in `astra-w3k-simplex-completion` on `main` at `3a7242d86eae34ecf7258a3e287b084d3dc5a7e7`.
Initialized the absent directory as a local repo. Clean tree, no remotes, pushes, PRs, GPU or paid APIs.

## Exact results

- Recovered the face Gram from nine bars. The doubled Gram determinant vanishes iff (dD − M)² = 4 HᵤHᵥ for d ≠ 0.
- Given heights, the two roots μ ± 2h₁h₂ have signed gap 4h₁h₂. Zero product gives one singular distance.
- FCC #117 gives {0,2} and |det J| = 256/9. The lattice excludes the coincident zero branch.
- Support #23 gives {17,41} and |det J| = 169344000000. Four labelled regular placements are explicit.
- The squared pinned Jacobian is 4096 HᵤHᵥ. The squared edge-split multiplier is 64(λ₂λ₃ det B)² in compatible charts.
- Both non-null Lorentz face types transfer. A null plane fixes the nine bars but allows D = 6i − 5 for every integer i.
- Dirichlet elimination proves ab(a+b)V = L², unique optimum, nonnegativity and V = 0 iff L = 0 for a,b > 0.
- Balanced probe Δ₁₃ = 4(a+b)L tests shell concavity. Its moment is null. CAD gives L = −CΔ and exact collinearity.
- FCC README:27 needs bulk equality. Equal budget and arm ratio 2 allow 9K/(Eρ) = 1056/1073 but C₆₆/(Eρ) = 176/3219 > 1/24.

## Law 4 scope

- Root algebra is domain-parametric. Geometry uses integer scales and a supplied scaled inverse for a general face.
- R(5+4k+5j+r) ≥ 4·64ᵏ·144ʲ·2ʳ follows by finite injections, conditional on compatible simultaneous extensions and capacity.
- Geometric existence of the 64/144 blocks and compatibility across arbitrary chains remain external.

## Verification

- Lean 4.36.0, only Init and local modules. Standalone Apache-licensed arithmetic adapted from core-init.
- Locked serial clean build RC 0, peak 626,280 KiB. Locked fresh SimplexCompletion replay RC 0, peak 608,860 KiB.
- Compiled environment audit RC 0, peak 585,328 KiB. 965 declarations, 388/388 theorems [], 0/223 unused Prop binders.
- Independent Fraction/int checks cover 260 placements, 172 split charts, 194 triples and 125 count cases. R5 killed 96/96.
- Three isolated Python modes matched byte for byte. Stdout SHA-256 `21b536dd58a6acbffcdf2dd07ec633491733a122efd944d66c0ea1068cd00806`.
- `sha256sum -c SHA256SUMS` passed for 19 files. Manifest SHA-256 `5128a14576521589f88a192fc076bb35d38668a62f82514015c4679cf31c7b52`.
