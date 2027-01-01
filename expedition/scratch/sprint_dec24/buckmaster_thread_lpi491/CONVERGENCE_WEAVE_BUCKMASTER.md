# Convergence weave — Buckmaster DSS, exact operators only (`LPI-491`)

Phase-1 discovery. No Lean scaffolding, no pull request. A transfer is recorded only when the same identity is named on both sides, or when an obstruction is proved. Co-authorship is not a functor.

Checked against the tree: `FractionalChallenge.lean`, `Solution.lean`, `Breakdown/Frac` (no `sorry` in that directory), `nsorbit/weights/functions.py`, `nsorbit/weights/tail.py`, `nsorbit/arith/residue_product.py`, `nsorbit/elimination/numeric.py`, `factor.py`, `block.py`, `stored_forms.py`, `CUDA.md`, `LIMITS.md` §0, `FunctionCheck/Kernel.lean`, the live graph `epistemic_rag.sqlite` (2,043 nodes, 30,084 edges, built `2027-01-01T06:55:00Z`), and the corpus files named below. `caelis_interpose.py` is not at the path in the brief. The exact script is `verify_convergence_weave_lpi491.py`. Three modes (`-B`, `-O -B`, `-B -W error`) match, stdout SHA-256 `6c07c3a261fc3cd0a5e913b3d251fc8e2c475dea58511d3c615fb555e9de11ae`. Round 2, below, replaces the ranking in §8.

## 1. Stage B, the operators with the labels removed

**Dilation generator.** For dissipation `(−Δ)^α`, the balance `∂_t ∼ Λ^{2α}` fixes the length `ℓ(t) = (T−t)^q` with `q = 1/(2α)`. A profile in the kernel of the dilation generator has time weight `p = 1 − q` and spatial degree `−r`, `r = p/q = 2α − 1`.

**Counted negative defect.** A symmetric bilinear form is reduced by completing the square. The tail is definite or skew. What remains is a finite inertia count.

**Discrete monodromy.** One profile, one period `S`, one orthogonal frame `R`, with `λ = e^{−S}`. Steady rotation is the special case in which a single angular velocity is a symmetry. It is not the case used at `α = 1`.

**Split residue product.** A complex product over a modulus that has a root of `−1` is two real products. An inert modulus stays at three (Karatsuba) or four.

## 2. The identity that is actually shared

The square completion

```text
‖z‖²/u + h‖z+t‖² = h‖t‖²/(1+hu) + ‖(1+hu)z + hu t‖² / (u(1+hu))
```

is `square_completion_lower` in `math0/master-key-spectral-defect-witt-threshold`. The same algebra, written as a Schur complement, is `Block.complete_square` in `vibe_swarm_ultra_headliner_ns_motives_bridge/MotivicCoercivityRealizationBridge.lean` (the form equals `B(x+Np, x+Np) + schur(p)`). The certificate’s stage-13 pivot step is the same remainder: `symbolic_precongruence_quadratic_remainder` in `DilationDefectCoercivityUnification.lean` isolates `−(g − f P₀)²/(A₀+f)`.

On the Navier–Stokes side the finite count is the Sylvester number `n_− = b` of that Schur complement (portal-miner: (B.20)–(B.22) and stage 13). On the De Gregorio side the finite count is an unstable dimension, not a Sylvester number of the certificate matrix:

| object | tail | finite count | what it is not |
|---|---|---|---|
| NS `SignedTree` | weighted form positive off the free columns | `n_− = b` | a blow-up rate |
| `DeGregorioSpectralIndex` | skew weight `w(s)=(s−1)²(s+1)`, barrier on `F_k` | `H^{3/2}` index `n−1`; `H^2` index `n−1−2⌊n θ_*⌋` with `θ_*` in `(222056183900900592, 222056183900900593)/10^{18}` | a DSS profile |
| α-SQG `Π₂` (ASTRA §5) | Carleman / Pontryagin tail | one conjugate pair at `x=1/2`, every `α ∈ [0,2)` | a blow-up theorem; false off-centre (Euler `x=1/5` has two positive real roots) |

`spectral_defect` in the Witt key (`F(λ) ≥ B_k` when at least `k` eigenvalues vanish) counts zeros of a padded spectrum. It is not `n_− = b`. The shared lemma stops at square completion.

Bochner–Forman `F ≥ 0 ⇒ β₁ = 0` is the zero-defect case of “a positive quadratic form has trivial kernel”. It does not see ports, glide-rotations, or `n_−`. Whiteley cofactor rigidity is a kernel dimension of a rigidity matrix. Same shape of sentence, no map.

## 3. Adelic / shtuka functor: already obstructed in-corpus

`DilationDefectCoercivityUnification.lean` proves four separations, and they match the source tree:

- **O1.** Discrete cyclic scaling misses the continuous place ray. `obstruction_O1_discrete_subgroup_vacuity`.
- **O2.** Quadratic advection has a cross term. Trapping needs `4 κ₂ B_lin ≤ M²`. `obstruction_O2_quadratic_non_cocycle_and_escape`.
- **O3.** The factor `e^{−s/4}` (there `4^{−k²}`) kills a conservative lift off a finite-rank subspace. `obstruction_O3_viscous_vs_finite_rank_riesz`.
- **O4.** At `α ≥ 5/4` the `L²` mass exponent is not positive. `obstruction_O4_lions_hyperdissipative_wall`.

No functor is claimed.

## 4. Three walls, not two

`RotatingFractionalProfileExists` (`FractionalChallenge.lean:63–72`) requires

```text
‖D^j U(y)‖ ≤ C (1+‖y‖)^{−(2α − 1 + j)}.
```

That is `r = 2α − 1`, read off the statement, not off a script. The residual on lines 57–61 is `p U + q (y·∇)U` with `p = 1 − 1/(2α)` and `q = 1/(2α)`, plus a rigid rotation, viscosity, advection, and a pressure gradient. The two implications in the challenge file, lines 76 and 80, are `sorry`. `Solution.lean:26–32` is a different declaration: it calls `fracBreakdownOnSpace`, and `Breakdown/Frac` contains no `sorry`. The profile is still the hypothesis `RotatingFractionalProfileExists`. Nothing in that chain exhibits the profile. Steady rotation is available as a hypothesis only for `1 < α < 5/4`. At `α = 1` the paper glues opposite swirls. The monodromy obstruction extracted from Appendix C.3 is `Ad_{R_*}(Ω ∂_φ) = −Ω ∂_φ`: a single steady frame would need an invariant `Ω`, and the odd swirl is anti-invariant. The residual symmetry is the half-period glide.

The 3D exponents already proved in `scaling_exponent_conservation_law` and `supercritical_blowup_window_iff` are

```text
dilExp(α) = 1 − 3/(4α),    l2MassExp(α) = (5 − 4α)/(2α),
2 dilExp + l2MassExp = 1/α.
```

`dilExp(1) = 1/4` is the paper’s `‖∇u‖_{L²} ∼ (T−t)^{−1/4}`. `dilExp(501/500) = 42/167`, `l2MassExp(501/500) = 248/501`. Positivity characterises `3/4 < α < 5/4`. The fractional torus window adds `nonlocalTailExp = 2α − 2 > 0`, which cuts the interval to `1 < α < 5/4` (`fractional_torus_window_iff`).

So the necessary conditions are three different inequalities:

| wall | inequality | meaning |
|---|---|---|
| Decay | `α > 1/2` | `r = 2α−1 > 0`, the profile in the Lean bound decays |
| 3D `Ḣ¹` blow-up | `α > 3/4` | `dilExp > 0`, the norm in Theorem 1.1 actually blows |
| `L²` supercritical | `α < (d+2)/4` | in 3D, `α < 5/4` |
| Steady-rotation hypothesis | `1 < α < 5/4` | challenge copies at `:76` and `:80` are `sorry`; the solution tree states the implication from an existence hypothesis |

Neon’s two-wall table keeps decay and the Lions ceiling, and drops `α > 3/4`. A decaying profile with `1/2 < α ≤ 3/4` does not give the `Ḣ¹` blow-up this paper proves. `α = 5/8` is in that gap.

### Active scalar, the β-independence that does survive

Take `ψ = −(−Δ)^{−(1−β/2)} θ`. Then `β = 0` is 2D Euler and `β = 1` is SQG. The same `q = 1/(2α)` plus `u ∼ Λ^{β−1} θ` gives `p_θ = 1 − β q` and `p_u = 1 − q`, so the velocity degree is again `r_u = 2α − 1`, independent of `β`. The script assertion is this identity, under that constitutive law. It is not Theorem 1.1, and it is not a tail derived from an SQG energy estimate. Portal-miner’s quarantine is the right one: until the tail is derived from the scalar equation, `r_u` is the degree of the dilation kernel, not a theorem about every weak solution.

Consequences, all exact:

| target | exponents | compact-decay ansatz |
|---|---|---|
| 2D SQG, `α = 1/4`, `β = 1` | `r_u = −1/2`, `p_θ = −1`, gradient exponent `1` | blocked: velocity grows |
| 2D SQG, `α = 1/2`, `β = 1` | `r_u = 0`, `p_θ = 0` | blocked: no decay |
| 2D modified, `α = 5/8`, `β = 3/2` | `r_u = 1/4`, `p_θ = −1/5`, `p_u = 1/5`, gradient `3/5`, scalar `L²` exponent `2` | decay holds; 3D `dilExp` does not apply; no profile exists here |
| 3D NS / viscous MHD / Boussinesq, `α = 1` | `r_u = 1`, `dilExp = 1/4`, `l2 = 1/2` | same window as the theorem; the extra field is not free |
| 3D Euler, `cc_unforced_euler.pdf` | no viscous `q` | not this ansatz; Craik–Criminale |

No DSS prototype is constructed for De Gregorio, α-SQG, or 3D Euler. The De Gregorio file counts unstable eigenvalues of `−sin(nx)`. The α-SQG file counts a Hopf pair of Kolmogorov flow, including at `α ≤ 1/2`, where this decay ansatz is unavailable. Those indices can reject a bad profile. They do not build one.

## 5. Posts 4–5: what exact residue arithmetic does and does not clear

`CUDA.md` lines 209–213 name the trusted cuBLAS lines: `bounds_second_model` 6, `cell_models` 10 of which one only proposes, `holds` 9. The bound-checked lines are 6+9+9 = 24. Five other stages already use the program’s own kernel. Replacing those 24 lines on a **new** run removes cuBLAS from the trust base of that run. It does not re-certify the stored 12,179,959,356,690-number replay. The three blind spots (intermediates not kept, card-side zero products, diagonal sign at `holds/enclosures.py:741` for `S ≲ J·2^{−1075}`) belong to that replay.

`theoremE`: `|1 + M − e^x 2^{−k}| ≤ 2^{−96}` for `|x.h| ≤ 746`. `theoremSC`: sine and cosine miss by at most `2^{−68}|·|`, and also by at most `2^{−100}|·| + 2^{−130}`, for `|x| ≤ 2^{20}`. `Kernel.lean:336` and `:347` send `o_sin` and `o_cos` to `open_` once `|x| > 2^{20}` (`1048576`). Inside that interval the Lean bound can replace the CUDA call. Outside it, the call still needs a range reduction. The theorems do not bound `pow`, `log1p`, or `erfc`.

Bit budgets at the large front `n = 152,642` (`⌈log₂ n⌉ = 18`). An `O(1)` dot of that length, resolved down to an absolute `10^{−21}`, needs `18 + ⌈log₂(10^{21})⌉ = 88` bits. Separately, `u / 10^{−21} = 2^{−53}/10^{−21}` floors at `111,022`, so one binary64 addition cannot see the shift.

| carrier | bits | clears 88 | clears a 131-bit residue dot |
|---|---:|---|---|
| `rns62` | 62 | no | no |
| `rns84` | 84 | no | no |
| Ozaki, 17 bits × 6 slices | 102 | yes, if every entry is `O(1)` and each slice is error-free | no |
| `choose_moduli` on factors already aligned, `B ≥ 131` | ≥ 140 with the guard | yes, after alignment | yes, after alignment |

`kernels#124` single-channel `rns62` / `rns84` does not solve the wall. A modulus near `2^{131}` or `2^{180}` is exact for integers that already share one scale. It is silent on unaligned binary64. Normal exponents run from `−1022` to `1023`; a product of two such numbers has exponent span `2·(1023−(−1022)) = 4090`. The endpoints `2^{−1074}` and `2^{1023}` give product span `2·(1023−(−1074)) = 4194`, and `2046−(−2148) = 4194`. The figure 4090 is the normal-only span. It is not the subnormal endpoint span.

The operator that already clears the shift is in the elimination, not in a new modulus. `numeric.py:28` sets `BITS = 90`. `numeric.py:70` plans products at `moduli_plan(2·BITS)`, so 180 bits. `stored_forms.py:42` sets `GRID_BITS = 92`. Fronts default to `delta = 1e-21` (`numeric.py:103`, `factor.py:650`). Blocks default to `delta = 1e-19` (`block.py:182`). `factor.py:773` sets `shift = pending + delta`, and `:796` subtracts it. Acceptance requires `sur < delta` (`factor.py:1148`). A surplus fault below `10^3 δ` multiplies the shift by `SHIFT_STEP = 100` (`numeric.py:30`, `:347–348`). Binary64 drops `1+10^{−21}` and already drops `1+10^{−19}`: `u/10^{−19}` floors at `1110`, and `u/10^{−21}` floors at `111,022`. Ninety-bit aligned entries sit above the 88-bit absolute budget; the 180-bit product plan is the square of that width. Ozaki’s 21 triangular `dgemm`s clear 88 bits under the `O(1)` hypothesis and are a possible CPU host for the same aligned factorisation. They are not a substitute for the alignment. `K_BLOCK_MAX = 131056`. The int32 tile ceiling is `⌊(2^{31}−1)/128²⌋ = 131071`. The 20×–50× CPU figure is not a measurement. Stages 9–12 are unjoined or coarse. There is still no Julia source in the repo.

Gaussian split at 180 bits, same `need` as the program: the minimizer is 20 split moduli and 6 inert moduli, **58 channels**. The real-only plan that meets the same `need` has 25 moduli. Four real products on that plan cost 100 channels; three cost 75. So `100/58 = 50/29` and `75/58` are comparisons with that 25-modulus plan, not with `4·26 = 104`. Same-plan expansion of the chosen 26 moduli would be 104 and 78. Either sentence is fine if the baseline is named. The 58 is exact.

`H(ℤ)/(p) ≅ M₂(𝔽_p)` for odd `p` is the classical splitting (Hilbert symbol `(−1,−1)_p = 1`). The script found an `x²+y² ≡ −1` witness for all 53 odd primes `p ≤ 251`. A quaternion multiply is 16 real multiplies; one `2N×2N` multiply is `8N³` against `16N³`. The factor 2 is real. The certificate never forms that product. It is a kernel proposal sitting next to `cayley_su2_unitary`, not a line of the NS proof.

## 6. `J = 1` is a lock, not a compression theorem

`weights/functions.py:73` rejects every weight table with more than one level. `weights/tail.py:110` then demands that every forcing mode lie in `levels[0]`. `tail.py:284` already checks `top_block = levels[zone−1]`. The zone column does nothing while the lock holds. Prop. B.1 (B.20) is the full pairing. The diamond cutoff that kills the skew pairing on `b_i` is the choice on p. 57.

`D_78` has `157² = 24,649` modes. A strip `|ℓ| ≤ 12` inside it has `25·157 = 3,925`. The column ratio is `157/25`. If ports were dense in mode pairs and the strip deleted the rest, the pair ratio would be `24,649/625`. Nobody measured that deletion. The two largest double-double fronts occupy `186,397,862,448 + 100,835,462,112 = 287,233,324,560` bytes. That is peak storage for those two triangles, not a shrinkage of the `1,362,896,250,880`-byte tar, and not a proof that `n_−` is preserved.

## 7. Live graph

The sqlite graph confirms the neon node and edge counts. It does not confirm a score of `0.8067`: the interpose script is absent, and the published score is not recomputed here. The taxonomy node `op:antagonistic_opposing_pair` is a one-tag stub (counter-rotating / opposing-pair vocabulary). Overlap of one tag against that stub scores `3/5 + 1/24 = 77/120`. Five identical operator tags score `3/5 + 5/24 = 97/120 ≈ 0.8083`. A number in that neighbourhood is a tag overlap. The geometric fact, opposite swirl across `y₃ = 0` forcing the half-period glide `(R_{π/19}, S̄/2)`, is in the paper and does not need the tag.

Non-obvious nodes the query did return:

- `DilationDefectCoercivityUnification.lean` already has the conservation law, the `(3/4, 5/4)` window, the four obstructions, and the stage-13 witness `c − b² = 7·2^{−56}` (binary64 rounds that pivot to zero).
- `MotivicCoercivityRealizationBridge.complete_square` is the Schur lemma above. Its name is not a motive-to-NS theorem.
- LPI-467 carries the obstruction tag `float64_mantissa_cliff`. That is the post-4 wall, as a tag.
- `woodbury_rank_update` is the nearest operator tag (219 nodes) to a finite-rank correction. Tag, not a map.

## 8. Unlock horizon

Ranking after the commutator retraction. Names match the peel so the map has one U-1.

**U-1. Support-disjoint weights, not a commutator.** Equation (B.14) already multiplies by `λ_p(y)` and `μ_p(y)` inside the integral. If `supp λ_p` misses `supp b_i`, the integrand against `b_i` is zero. That is multiplication by a cutoff, and it does not need `M_skew b_i = 0`. The diamond exclusion is the case that made the pairing vanish for every `y` by killing frequencies. `tail.py:155–157` already stores `eps_support` and `mu_support` per piece and per side. `functions.py:73` and `tail.py:110` still refuse a forcing mode above the lowest level. `LIMITS.md` §0 holds the force/generator radius as 165, with the nearest cell corner 0.0758 away. The PDF does not print `r_* = 165`. No count of the 2,548 cells outside that ball is in the tree, so no tar factor is stated. Inside an overlap, Cauchy–Schwarz spends the same budget as `Q ≥ c‖x‖² − ‖P_b x‖²`, here `c = 3/50` in (B.21). The penalty is unmeasured. If it exceeds `3/50`, the complement stops being coercive. Streaming the leaves to the 287,233,324,560-byte front stack changes no inequality; it is scratch hygiene, separate from U-1.

**U-2. Re-host the factorisation that already clears `δ`.** The live operator is the δ-shifted 90-bit residue LDL: entries at 90 bits, products at 180 bits, grid at `2^{−92}`, front shift `10^{−21}`, block shift `10^{−19}`. A new run can also send the 24 bound lines through that aligned CRT, and send `exp` / `sin` / `cos` through `theoremE` / `theoremSC` inside their domains. `rns62`, `rns84`, and an unaligned 131-bit modulus do not. `pow`, `log1p`, `erfc`, arguments with `|x| > 2^{20}`, the Julia join gaps, and the archived replay stay outside.

**U-3. DSS trials only inside the open window.** Decay `α > 1/2`, and `L²` supercriticality `α < (d+2)/4`. For 3D velocity the enstrophy rate `dilExp(α) = 1 − 3/(4α)` is positive only for `α > 3/4`; at the theorem’s value `α = 1` it equals `1/4`. The steady-rotation hypothesis in the challenge file asks for `1 < α < 5/4`, and those two copies are `sorry`. Targets that survive the decay wall: 3D viscous MHD and Boussinesq at `α = 1`, 4D NS at `α = 1`, and 2D modified SQG at `(β, α) = (3/2, 5/8)` (`r_u = 1/4`, `p_θ = −1/5`). No profile is in the tree. Supercritical SQG, De Gregorio-as-DSS, and Craik–Criminale Euler stay out.

**U-4. The shared engine, used as a rejection test.** `Q ≥ c‖x‖² − ‖P_b x‖²` is the NS count `n_− = b`, the De Gregorio unstable dimension, and the `Π₂` Hopf count, in the dictionary of §2. Run the tail barrier on a candidate linearization before storing a port. A passing index is not a blow-up. Square completion does not become an adelic functor.

**U-5. The formal seam, not a new operator.** Eight of the 27 printed axioms have no comparator; `CellLayerChallenge.lean` is not the comparator target; `small_third` is the quadratic Lean hypothesis and is silent on `ε ≤ 1`. Quaternion `M₂(𝔽_p)` at `2×` stays a ring fact on 53/53 odd primes `p ≤ 251` and leaves this list.

## 9. Rows for the discovery map

| id | verdict | where it goes |
|---|---|---|
| Adelic/shtuka functor | killed, O1–O4 | `HOLD_NO_PR` |
| Collar commutator | killed; it assumed `M_skew b_i = 0` | `HOLD_NO_PR` |
| `rns62` / `rns84` / unaligned 131-bit CRT | killed; 62 and 84 miss 88, and 4090/4194-bit exponent spans miss any 180-bit modulus | `HOLD_NO_PR` |
| δ-shifted 90-bit residue LDL, re-hosted | survives; it is the program’s factorisation | `RE_ENTER_PORTAL` |
| 24 bound lines + `theoremE`/`theoremSC` inside their domains | survives as a method for a new run | `RE_ENTER_PORTAL` |
| Support split of `(λ_p, μ_p)` off the held radius 165 | typed as support disjointness; both locks remain; no tar factor | `HOLD_NO_PR` |
| Young penalty inside the overlap | same shape as `Q`, margin against `3/50` unmeasured | `HOLD_NO_PR` |
| DSS prototype for supercritical SQG, De Gregorio, or `cc` Euler | killed for this ansatz | `HOLD_NO_PR` |
| Modified SQG `(3/2, 5/8)`, 3D viscous MHD/Boussinesq, 4D NS | scaling necessary condition only | `RE_ENTER_PORTAL` |
| `J=1` or `157/25` compresses the tar | zone path is the constant `zone ≡ 1`; no bytes move | `HOLD_NO_PR` |
| Square completion + counted inertia | lemma shared across the three counts in §2 | `HOLD_NO_PR` |
| Quaternion `2×` GEMM | ring arithmetic survives | `RE_ENTER_PORTAL` (kernels, not NS) |
| Caelis `0.8067` as a glide theorem | not recomputed; one-tag score is `77/120` | drop |

`ESCALATE_TO_PROVER` is empty. The challenge-file sorrys and the solution-tree implication are different declarations. Neither one is a new theorem to formalise from this note.
