# aska-physical/impedence-analyzers #2 · 2026-12-11 · Two-layer square Kelvin calibration
Local only · feat/astra-w2c-kelvin · d5308d0d6f8692211b5e09714f3f62cf53a05386 · base b93a99232cd22ed00de6ab7670705db55e8cd245
SOP-9 · Inventory plus live review of 34 non-OptiFab issues. Selected the missing continuum correction beyond the insulated slab and discrete mesh. 0 open PRs. All 3 other heads merge-tree clean in both directions with identical result.
q=(ρ_b−ρ_t)/(ρ_b+ρ_t), u_n=2nh/a, d_n=1/√(1+u_n²)−1/√(2+u_n²), D=d_0+2Σ_(n≥1) qⁿ d_n, R=ρ_t D/(πa), K_t=πa/D.
F_j=d_j+qF_(j+1). For U≥s d_(N+1), 0≤s F_(N+1)≤U if q<0, ≤⌈U/(1−q)⌉ otherwise. Signed outward rounding, no inversion at L≤0.
a=25 mm, h=1.5 mm, illustrative top/base 300/100 Ω m, N=160. 2^128 D ∈ [33462400737688082362712340587930603006,33462400737688082362712340587930603013].
K_t ∈ [0.798678935535,0.798678935536] m. Homogeneous inference returns [0.335744,0.335745] of ρ_t. K_t ∈ [797,800] mm for all uniform h ∈ [1.4,1.6] mm via 128 intervals.
At ρ_b=100±2⁻¹⁸⁰ Ω m and the rational K cut in test_resistivity_perturbation, both unresolved at 128 bits. 240 bits and 300 pairs give INSIDE (+) and OUTSIDE (−).
```lean
theorem kelvin_enclosure {w : Weight} {k u cap n d y z : Nat} {f : Nat → Band}
    (hb : 0 < w.b) (budget : w.b*u + w.p*cap ≤ w.b*cap)
    (valid : (replay w f cap n).ok = true) (direct : InBand k d (f 0))
    (images : Model w k u f 1 n y) (link : Link (twice w) d y z) :
    InBand k z (replay w f cap n).band
theorem down_replay : replay down gap u 160 = ⟨negative,true⟩ := by decide +kernel
theorem up_replay : replay up gap (2*u) 160 = ⟨positive,true⟩ := by decide +kernel
```
Pure Init 4.36.0 · lake build + lake env lean -j1 Audit.lean + lake env leanchecker --fresh -v Patch (imports Kelvin) RC 0. CUDA_VISIBLE_DEVICES="" and flock -w 900 /tmp/astra_lean_pool.lock.
23/23 authored [] with 55/55 Prop binders used. Including 4 generated helpers 27/27 [] and 57/57 used, 0 unused. Kernel checks 324 reciprocal floors and calibration_mm.
CPython 3.12.16 · -I -B, -I -B -O, -I -B -W error · each 29+3 tests and 8/8 controls passed. Zero bare asserts across 12 tracked Python files.
Independent stdlib oracle per run · 640 exact endpoint pairs, 256 tighter direct-sum enclosures, 128 scaling checks. GCC C11 UBSan 332/332 pairs and 24/24 invalid cases.
Executable source mutations per run · Python 22/22 and C11 8/8 killed (100%). One-tick inward certificate tamper rejected.
Law 4 · Established image law (USGS PP 499 eq. 157). New signed thickness calibration and replay. Lean covers finite rational witnesses. Real limits, π, Python and C are outside the proof. MODEL / CHECKER only · known contrast, DC point contacts, uniform isotropic layers. No AC/clinical inference, spatial defects, measurements, hardware approval or sign-off.
## SHA-256
- `905f298209f4690b0ae6ee748ab7e2a500f571b7b29a387d01b0b8fd79b2d88c` ASKA_PHYSICAL_INVENTORY_DEC11.md
- `1c24f67a1d2e4c45efe4c36295846f9ff15a3b01b7195aa61b3cea4fb2fd1cdb` kelvin.py
- `58a213f67befad88ef91ec704d5032962c23ac642a20536e22b50e2b39c6bce3` verify.py
- `a4e8d85834f8396f5e412bf40a29075d70871838ee0ee2c9254abe84e5d129d2` results/certificate.json
- `1e20d91ab20188103c136b655eb65dd6f3dab8bc3095909cba014de98431acde` studies/kelvin/lean/Kelvin.lean
- `1e338a7e1fa88aee05180a93c9de2d50d2e5fe5b16a4e6064934935da711fe1f` studies/kelvin/lean/Patch.lean
- `614f0662b87d7fe110ba2848d6a5e7a9ac076fd31097bdae4383d54ca96f0273` studies/kelvin/lean/Audit.lean
- `7d62c683f7b8772588ebd774d50ad1cb864f603be3e3d1121820a49c88a4bade` studies/kelvin/kelvin.c
- `33ce83dcafd4bb9eda2c921e6bfd0dbd8fdc13947a063c26de4e438ea8a17cb3` tests/kelvin_oracle.py
- `a67fa7ddf835a2946415f255b16cc91be042df3f63b73ec669d12dc3dda01ab9` tests/kelvin_mutations.py
- `be4ad32a19d9f1b306affc07d7f70457c7c5fd9dfced6a72ff364fee3a9a9437` git diff --binary --full-index --no-ext-diff HEAD^ HEAD
