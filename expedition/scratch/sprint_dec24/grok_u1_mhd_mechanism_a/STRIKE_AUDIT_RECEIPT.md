# STRIKE_AUDIT_RECEIPT

Auditor: strike-auditor-r4. Round after board seq 12. Mirror read-only:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_thread_lpi491/repos/navier-stokes/`.
Mirror was not edited. Lean was not elaborated.

R4 modes, every script: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`.
AST bare `assert` count is 0 on all three. No mock, MagicMock, fake, or sentinel names.
Stdout is byte-identical across the three modes. Stderr is empty. Exit 0.

## exterior_census_mech_a.py — PASS, TIGHTENED on the gate and the tree

- sha256 `8372def00f58d22b4a3a891a381f9f8502292b5d094dea134fbe2ddb62690e30`
- stdout sha256 `ba79268aa0ca13cb9b02c5ff82a2ab6b9dff246993e77ca46b9a54965b3555db`
- imports: `__future__`, `json`, `fractions`, `pathlib`

`H_norm` is the printed normalization `Omega1=1, theta=1, s_lo=1, grad_lambda=0, W=0, nu=0, F=|y|/2`.
It is not a mesh measurement. `mesh_Omega1`, `mesh_theta`, `mesh_s_lo`, `mesh_Wr`, `mesh_nu`, and `mesh_a_frame` print `UNMEASURED`.

Mirror pins used by the floor:

- `tail.py:198` `Omega_N = cls["N"] * Omega1`
- `tail.py:202` `c1 = s_lo * eps_lo * Omega_N`
- `tail.py:203` `c2 = (eps_up * frame[side] + s_up ** 2 * grad_eps / L0) ** 2 / (4 * theta1)`
- `class_certificates.py:85` `N = 2 * v`
- `class_certificates.py:86` `N >= 2 * (L + 1)`

Under that normalization the quadratic in `lambda` has optimum `lambda_* = 2 * theta * s_lo * Omega / F^2` and gain `G = theta * s_lo^2 * Omega^2 / F^2`. With `Omega = 2*k`, `k = l0+1`, and `F = |y|/2`, `G >= 3/50` is `800*k^2 >= 3*|y|^2`. Recomputed independently; the stdout table matches:

| band | l0 inner / outer | outer surplus | status |
|---|---|---|---|
| 165..330 | 10/20 | 29/6050 | below_Lstar |
| 330..660 | 20/40 | 19/10890 | below_Lstar |
| 660..1320 | 40/80 | 3/12100 | transport_exceeds_Lstar |
| 1320..2640 | 80/161 | 3/12100 | transport_exceeds_Lstar |
| 2640..5280 | 161/323 | 3/12100 | transport_exceeds_Lstar |
| 5280..10560 | 323/646 | 433/6969600 | transport_exceeds_Lstar |
| 10560..21120 | 646/1293 | 433/6969600 | transport_exceeds_Lstar |
| 21120..40960 | 1293/2508 | 145/4194304 | transport_exceeds_Lstar |

Outer ratio `40960/21120 = 64/33`. Quarter-square corner `(40960,40960)`: `3*r^2/800 = 12582912`, `3547^2 = 12581209` is short, minimal `k = 3548`, so `l0 = k-1 = 3547`. Stdout `quarter_corner_l0=3547`.

Per-leaf far-corner floors: min 10, max 3547. Levels `10,11,12,13,14,15,17,20,21,27,43,55,78`, so `J=13`. Exterior leaves 304: 286 deactivate (`l0<78`), 18 stay at top 78 (`transport_exceeds_Lstar`), 0 meet 78. Full-resolution cells `540 = 257+265+18`. Three exterior leaves have far radius past the side `|y|=40960`.

Memory, recomputed by the run: mode slots `20360074 → 13478650`, reduction `6881424`. Ports `250937912050 → 164227522714`, reduction `86710389336`. At 16 bytes the dense-port reduction is `1387366229376`. Path peak `26982529 → 13828787`, reduction `13153742`. Sequential peak stays `341551`. Activity sum `6027230`. Energy drop `10322136/25 = 6881424*(3/50)`. `D_78=24649`. `final.py:245` is the `largest_force_mode <= first_tail_level` comparison. With `first_tail_level=10`, `D_78 \ D_10 = 24649-441 = 24208` (`forcing_gate_naive_J_reject`). The zone-qualified gate on the piece that meets `|y|<=165` accepts `24649`. Locked charge rejects `J=13`.

Circle: the only `|y|=165` hits at levels 13–15 are axial. `132*(40960/2^15)=165`. Four level-15 leaves are straddles and stay out of the exterior count:

- `(15,0,131)` nw `(0,165)`
- `(15,0,132)` sw `(0,165)`
- `(15,131,0)` se `(165,0)`
- `(15,132,0)` sw `(165,0)`

`#26` line pins match the mirror, including PrintAxioms count 27, Solution.lean `217,221,241,246,251,295,298,301` and `338,344,350`, CellLayerChallenge `7048,7069,7075`, CellLayerTheorems `12,18,24`, ExtendedCertificateChallenge `257,261,269`, ExtendedCoerciveChallenge `210,229,367`, FractionalCertificateChallenge `339` `end SteadyCert` and `341` `end Breakdown`. `CertificateChallenge.lean:219` is `theorem certificate_orbit`, `:220` is `sorry`, `:221` is blank, `:222` is `end Breakdown`. Spec and stub insert immediately before line 222.

- `ISSUE26_COMPARATOR_WIRING_SPEC.md` sha256 `8492789edd54abba0223ff8396552848824bd0b14128b488c79a747458b9586b`
- stub `issue26_local_patch/stubs/CertificateChallenge.lean` sha256 `c870397110928e7a07ddbc9d808db2426842eb5d9cd347792edb8c666a3bb846`
- `local_patch_covered=27`, `local_patch_applied_to_mirror=no`
- mirror `comparator-cell-layer.json` still has `challenge_module=CellLayerTheorems`
- `LIMITS.md` holds radius 165, gap 0.0758, and 2,548 cells
- `StRealize.lean:15` is `dilExponent (α) := 1 - 3 / (4 * α)`

TIGHTENED. `tail.py:206` is `A_flat = A_flat + c1 - c2 - c3 - inner - c4`. The printed floor is the `c1-c2` gain under `H_norm`. Positive `c3`, `inner`, or `c4`, a faster frame, or a smaller `Omega1` raises the admissible `l0`. Mesh scalars stay `UNMEASURED`, so this is not the certified tail gate. The 826-leaf tree is still the separating quadtree of `[0,40960]^2`. `certified_exterior_split`, `published_port_file_split`, and `published_front_parent_map` stay `UNMEASURED`.

## mech_a_multizone_prototype.py — PASS, TIGHTENED on payment and the mesh

- sha256 `752162b6b86b66cd6b26fe075b9068506802259b9797e0e2b85c3bf0b47ba1f9`
- stdout sha256 `c04d76875fd4fec389d285ee13318db0e24691a584d2c093931edf8591cfa837`
- `sys.path` insert of the script directory is present, so `python3 -I` resolves `exterior_census_mech_a`
- interior energy error 0, interior forcing error 0, exterior forcing error 0
- same `H_norm` bands, `J=13`, corner `l0=3547`, reductions, and `l0_exterior=per_leaf`
- Young formula `force_sq*lam/omega`. Exterior `force_sq=0`, so `young_exterior=0`. At `r=165`, `lambda_*=16/2475`, `omega=22`, unit-force witness `8/27225` (recomputed: `Omega=22`, `F=165/2`)
- `young_interior=UNMEASURED`. Exterior coercive margin `3/50`
- locked charge rejects `J=13`. Interior projection matches the locked `J=1` table

TIGHTENED. Exterior payment 0 is the zero-forcing identity. Interior `|b|^2` is unmeasured. The same `c1-c2` gap and the unmeasured 2,548-cell split apply.

## mhd_glide_dynamo_probe.py — PASS

- sha256 `4906c558e0193151be451aadc5912196b70186ae4d29fddb256e0bfe768a5ddb`
- stdout sha256 `e4c2d9c2677ff2f90141752baeca09c08ad3602e44d59b48b129bacba94613e9`
- version 2, exit 0, ends `DONE mhd_glide_dynamo_probe`
- imports: `fractions`, `sys`
- the previous file `66995a33a3f0fae6a70cb4927088d84a55eefc1483545b6b732d50996d5ce9ac` is not the file on disk

Claims checked by direct recomputation. None of these broke:

- `R* = diag(1,-1,-1)`, `det=+1`, `R*^2=I`. On `(3,-2,5)` the polar image is `(3,2,-5)` and equals the axial image. Mirror `diag(1,1,-1)` has `det=-1`; polar `(3,-2,-5)` and axial `(-3,2,5)` differ. `theta = y_3` agrees with `R*`; `theta = 1` does not. Coupled `p_theta=3/2`.
- `dilExp(d,α)=1-d/(4α)`. `(3,1)=1/4`, `(4,1)=0`, `(3,3/4)=0`, `(2,5/8)=1/5`, `(3,5/8)=-1/5`. Identity `2*dilExp(3,α)+(5-4α)/(2α)=1/α` holds at `α ∈ {1, 5/8, 3/4, 5/4, 7/5}`.
- SQG `(β,α)=(3/2,5/8)`: `μ=4/5`, `p_u=1/5`, `p_θ=-1/5`, `r_u=1/4`, `r_θ=-1/4`. Dilation real part on `L2(|y|^{2w})` in 2D is `λ=1+(4/5)w`. Negative iff `w<-5/4`. The same threshold is `|y|^{1/4}` in that `L2`. At `w=-3/2`, `λ=-1/5`, finite, so the dilation semigroup contains a circle of radius `e^{-s/5}`. Essential stability is not compactness. Boussinesq unweighted line: `λ=-3/4`, `p_eff=3/4`. Magnetic line: `λ=1/4+w/2`, negative iff `w<-1/2`.
- Sheet `3×3` at `η=0`, `m=19`, `ℓ=1` has `det(zI-G)=(z+1/2)((z+1/2)^2+723/4)`, checked by an independent 3×3 determinant at six sample points. Symmetric part is diagonal with maximum `-1/2-η(m^2+ℓ^2)`. One block has nullity 1 at eigenvalue `-1/2`. The probe's `6×6` has rank 5 (geometric multiplicity 1) because the other polarization cross-block is nonzero; algebraic multiplicity 2. That is a logarithm. Sweep `156` mismatches `0`. At `η=0` the abscissa is `-1/2`, so the sheet prints `Pm_c=inf`, `step_count=none`. The symmetric `2×2` with off-diagonal 1 prints `Pm_c=4` on its own line.
- `terms_for(-725/2)=363`. Contraction `362.5 < 364` holds. Stdout: `contracted=yes`, `two_power_upper=521`.
- Jet `U=(0,y1,2 y1)` fails polar equivariance on the fixed `y_1`-axis: `R*U=(0,-1,-2)`. Sheet line prints `equivariant=no`, `period=UNCERTIFIED`. No `Pm_lo` symbol. No step-dependent survival bracket.

Scope that the probe already labels: the sheet is a band-1 Fourier model. It omits `y·∇`. The character `-1` is `exp(i π)` on mode 19. It is not a propagator over a certified period `S/2`. Zero-flow at `m=19`, `ℓ=1`, `η=1/3` is diagonal damp. Uniform strain has vanishing Laplacian on linears, so resistivity is absent there; growth `max(a-1/2,-2a-1/2)`.

## MHD_BOUSSINESQ_SQG_DSS_THEORY.md — TIGHTENED

- sha256 `62d36d0b0046199e7aad28c2aeb3a24fafab5791bcdd6546e03cd7efab8e4f26`
- the file is present and records the probe hash and the stdout hash above
- sections on `det(R*)=+1`, coupled odd `θ` with `p_θ=3/2`, the dilation threshold `w<-5/4`, the sheet bound, the Jordan logarithm, and `exp(-725/2)` in 363 terms agree with the probe
- the words `Hardy`, `<y>`, and `commutator` do not occur

The dilation identity on the singular weight stands. The quadratic form of `-Δ` on that weight does not.

Counterexample, dimension 2, every `w ≠ 0`. Let `t = log|y|` and let `ψ` rise linearly from 0 to 1 on `[0,1]`, stay 1 on a plateau of length `L`, and fall linearly to 0 on an interval of length 1. Set `g = ψ(log|y|)`. Then

```
∫ |∇g|^2 dx = 2π ∫ (ψ')^2 dt = 4π
∫ g^2/|y|^2 dx = 2π ∫ ψ^2 dt = 2π (L + 2/3)
```

For `L=10` and `w=1` the form is `4π - 64π/3 = -52π/3 < 0`. For a general `w ≠ 0`, choose `L > 2/w^2`. The form on `g` is negative. Replacing `g` by a large multiple sends it to `-∞`. With `g = |y|^w f` and `f` supported on the same annulus,

```
∫ (-Δ f) |y|^{2w} f = ∫ |∇g|^2 - w^2 ∫ |y|^{-2} g^2
```

is unbounded below. The 2D Hardy constant is 0. This does not touch the 3D magnetic line: the 3D Hardy constant is `((3-2)/2)^2 = 1/4`.

The repair asked for on `(3/2, 5/8)` is the smooth weight `<y>^{2w} = (1+|y|^2)^w`, whose `-w^2 <y>^{-2}` tail can be absorbed when the essential line is negative, plus the open nonlocal commutator `[<y>^w, (-Δ)^{5/8}]`. Neither is in the theory file or the probe.

## Verdicts

| artifact | R4 | verdict |
|---|---|---|
| exterior_census_mech_a.py | exit 0, three modes identical | PASS, TIGHTENED (`c3+inner+c4` and the 2,548-cell split) |
| mech_a_multizone_prototype.py | exit 0, three modes identical | PASS, TIGHTENED (exterior Young payment is the zero force; interior unmeasured) |
| ISSUE26 spec and CertificateChallenge line 222 | mirror match, patch local | PASS |
| mhd_glide_dynamo_probe.py | exit 0, three modes identical | PASS |
| MHD_BOUSSINESQ_SQG_DSS_THEORY.md | dilation identities hold | TIGHTENED (singular 2D weight unbounded below; smooth weight absent) |
