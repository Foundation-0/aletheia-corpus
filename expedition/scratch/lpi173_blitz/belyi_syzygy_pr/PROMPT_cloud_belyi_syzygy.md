# Urgent Pure-Init Lean 4.36.0 Formalization: Belyi–Syzygy Master Criterion (Q_syz(Φ; S) > 1 ⟺ s > 2 + R_out)

Formalize the following analytic theorem family cleanly in a SINGLE self-contained Pure-Init Lean 4.36.0 file (`import Init` ONLY, zero Mathlib, zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`, axioms ⊆ `[propext, Classical.choice, Quot.sound]`), paired with a standalone exact-Q Python verification oracle (`int`/`Fraction`/`math.gcd` ONLY, zero floats, zero bare `assert`s, `3x R4` PASS, >=12 negative controls rejected).

## Source Material to Formalize (Audit Every Algebraic Identity Rigorously!)
# S3 Executive Summary — Belyi-Syzygy / Mason–Stothers Orbifold Defect Master Theorem · **Master formula** (§1.1): for certificate scale `L→∞`, `h ≥ dL−a₀−o(L)`, `ρ ≤ wL+b₀+o(L)`,
`Q_syz(Φ;S|d,w) = d/w`, `Δ = d−w`; master inequality (1): `(d−λw)L ≤ E+a₀+λb₀+o(L)` whenever `h ≤ λρ+E`.
Geometric criterion (2): `w = D+2+R_out−s`, so **`Q_syz > 1 ⟺ s > 2+R_out`** (savings on marked factors hit in Z; finite Galois-stable list: strict certificate iff total saving > 2, sufficiency via Granville Lemmas 1–2).
Unifies all 8 derived proofs: #364 `(2,3/2)→4/3`; FermatCatalan `(1,41/42)→42/41`; Beal `(1,11/12)→12/11`; #367 `(D, D+1−t(1−1/r))`; #935 `(D, D−η/2)→2D/(2D−η)`; #936 `(1,1/2)→2`; #977 `(1,0)→∞` (allowance 1/4 gives 4); #393 `(1,0)→4`; Hall `(3,5/2+β)→6/(5+2β)`.

**NEW polynomial/Belyi syzygies** (§2.1–2.4), exact Q_syz:
- Block map `A_k=∏_{i even}(X+i)^C(k,i)`, `C_k=∏_{i odd}(X+i)^C(k,i)`, `D=2^{k−1}`, `deg B_k = D−k`, leading coeff `(k−1)!`; general `Q = D/(D−k+(k+1)/r)`, wins iff `k(r−1)>1`.
- `X(X+2)³+(2X+3)=(X+1)³(X+3)` → four powerful values `Q=4/3` (closure).
- `X(X+2)⁶(X+4)+B₄=(X+1)⁴(X+3)⁴`, `B₄=6(X+2)⁴−4(X+2)²+1` → five values `Q=16/13` (closure).
- Unequal shifts `0,1,3`, weights `2,−3,1`: `X²(X+3)+(3X+1)=(X+1)³` → `Q=3/(3/2+1)=6/5` (closure); general `Q=D/(D+1−h(1−1/r))`, boundary `t=r/(r−1)`.
- #208 vs Granville Thm 3/§5: explicit block gives **`Q=D/(D−1)`** with `D=2^{h−2}`, `h=⌊9/ε⌋` (closure of FC #208(i) only).
- Moving step `(X−d)(X+d)+d²=X²`, gcd `t²`: `Q=2/(3/2+θ)` at `r=2`, `d≤X^θ`, no coprimality; primitive improves to `2/(3/r+θ)`; #938 consecutiveness still obstructed (`Q=1` at squares, van Doorn APs) — **genuine obstruction**.
- Chebyshev `T_j²=1+(X²−1)U_{j−1}²`: `Q=4j/(4j−1)`; `j=2` gives `(2X²−1)²=1+4X²(X−1)(X+1)` `8/7`; `j=3` gives `12/11`.
- Elliptic duplication on `y²=x³−x`: `(x⁴−6x²+1)²+16x²(x²−1)²=(x²+1)⁴`, 9 roots → `Q=16/15` triple, `8/7` quartic-only (finiteness test, closure).
- Quadratic `F=aX²+bX+c`: `(2aX+b)²=4aF+Δ`, ratio `2/(3−t(1−1/r))`; pair `X²±1`: `1+(X²−1)(X²+1)=X⁴` gives `Q=4/3`.
- #935 optimality: Pell `x²−8y²=1`, unit `19601+6930√8`, `5^{2j}|x²+1` — `Q=1` at exponent two (**obstruction**, excludes uniform constant for length ≥3).

**Unlocked by bypassing 2-term rational abc** (§3): `AbcManyTerms` (T lines 27,65,82; `C_s=C(s−1,2)`, strict threshold `k>s(s−1)(s−2)/2`, `k≥4,13,31,61` at arities 3,4,5,6) → `many_uniform`; `AbcNumberField` (P lines 60,84; `U_t(K)` min of two bounds, `t=41` hyperbolic FC, `t=11` Beal) → `nf_power_ratios` (unit ambiguity removed; smooth cubic has infinitely many points over some fixed fields); `FourTerm` (`fermat_surface_finite/effective`, `C=ack(7,11000)`, leaves out N=8) → `four_uniform` (finiteness of `x₀^k+x₁^k+x₂^k=x₃^k`, k=7 or k≥9); `Subspace` (`schmidt_subspace_numberField`, det ±1, `H^{−(n+1)}`) — no independent small forms for #938; `Roth` (exponent 2+ε, fixed target only — insufficient); `SumProduct` (cardinality only, excludes no triple). Plus `factorial_three_high`: finiteness of `1+a!+b!=y^k` uniformly for k=7 or k≥9, and `f(n)/log n→∞` for #393.

**#977 order-class refinement** (§3.2, eq. 3): sorting primes by `ord_p(2)|m` gives `log rad V ≤ τ(m)√(Y log Y log 2)`; with `Y=n^{2−η}`, `δ=η/4` the bound is `o(n)` vs `n log 2` — **zero leading cost, Q=4** with allowance `n log2/4`; even exponent-two rational abc suffices for `P⁺(2ⁿ±1)>n^{2−η}` eventually. Obstruction removed.

**Round-2 constant sharpening 84→74** (§4.3, paper proof from staged lemmas): parameters `m=2^l, l=5t+7, i=256, u=2275, j=2532, r=4D, D=512(l+3)=2560(t+2)`; at `t=0`: `m=128, r=20480, X₀=1808640<2²¹` and exact expression `21·211815584·4000·20480·129·263 = 12362679393134837760000 < 2^74`, giving **`2^{2^74}`** in the rational log-height inequality (5) and **`N > 2^{2^74}+6`** via P/`Theorems/Bridge/FermatEquation`. Caveat: paper derivation, NOT checked into PR #1; not independently replayed; the strict first-moment inequality (4) is the step most worth formalizing first. (Staged PR #1 constant is `e_t=⌊23t/2⌋+84`, `E_t=2^{2^{e_t}}`.)

**SOP-25 inversion of ADDITIVE_DEPTH_KILLGATE** (§4.1–4.2): the killgate correctly locates exponential choice upstream of gluing (`WittVanishing/Gluing/Defs.Gluing` free length; P/`New/WittVanishing/Range` 105–111 requires `256n≤Y`; PR uses `3232+101·2²¹=211815584` at lines 191–198). Inversion: on Q, `(1+log d)^{2²¹(m+1)}=1` contributes nothing; `U=Σp^iα_i` is weight, `S=Σi p^iα_i` is level (Gibbs.lean 5–45, 84–115); exact duality `sup_z(qz−E(z)) = min E[Uf]` over `Ef=q`; necessary condition **`log₂m = D/512+O(1)`** for `WittJet.exists_isAuxiliary` test (4) (`AuxiliaryPolynomial/Main.lean` 422–428), attained by the §4.3 construction — optimal in leading order for this count. Achieving `λ_t` needs **`D≥2874(t+2)`** (not `r≥2874(t+1)`); `RationalSlope` has `r=16D, D=512(l+3), j=2868`, excess `2874`. No tower collapse established.

**Explicit unconditional height bounds** (§4.4, PR #1 constants `e_t=⌊23t/2⌋+84`): Beal `H≤exp(144E₁₁)` (t=11, e=210); Fermat–Catalan `H≤exp((3528/43)E₈₃)`, improved `exp(1764E₄₁)` with N=42; #364 `X≤64exp(4E₂₃)`, improved `exp(8E₃)`; #936 `X≤exp(3E₂)rad(X)⁴`; #977 factorial `n!≤exp(E₀)4^{2(b+1)n}`; #393 `c≤(K₅16ⁿm)²`, improved `K₀(4ⁿm)²`. Index cutoffs via `F(A,B)=max(2,⌈log A/log2⌉,⌈8B²⌉)`; #977 powers: `P⁺(n!±1)≥(log n!−E₀)/(2log4)−n` for n≥3. All explicit sufficient bounds, not practical enumerations.

**Top 5 ranked formalizable theorems** (§3.5 Lean-ready headers, all elaborated with Lean 4.36.0 + placeholders): 1. `four_uniform` (via `FourTerm.fermat_surface_effective`, `c=(1,1,1,−1)`); 2. `factorial_three_high` (via `AbcManyTerms.abc_many_terms` at n=3, ε=1/2, `Q_syz=4`); 3. `many_uniform` (via `abc_many_terms`, ε=1/(2s), `L=sC_s+1`); 4. `nf_power_ratios` (via §3.3 + P/`Theorems/AbcNumberField`); 5. the strict first-moment inequality (4) of §4.3 (flagged in §4.3 as "the step most worth formalizing first").

Caveats: mathematical arguments, not compiled Lean proofs; FC Fermat–Catalan file still has placeholders at lines 61 and 163; no independent replay of upstream kernel build; no reliance on the December 14 preprint announcement.


## Required Verified Lean 4.36.0 Theorems (Zero Vacuity, Zero Tautology)
1. Exact Master Criterion (cleared integer/rational arithmetic): orbifold radical-weight identity `w = D + 2 + R_out - s`, strict inequality `Q_syz = d / w > 1 ↔ s > 2 + R_out` (with `w > 0, d = D`), and the master slope-scale inequality `(d - λ w) L ≤ E + a₀ + λ b₀`.
2. Verified exact instantiations recovering classical exponents: Fermat–Catalan `(1, 41/42) → 42/41`, Beal `(1, 11/12) → 12/11`, Hall `(3, 5/2 + β) → 6/(5 + 2β)`, `#364` `(2, 3/2) → 4/3`, `#936` `(1, 1/2) → 2`, plus the general shift/block criterion `Q = D / (D - k + (k+1)/r) > 1 ↔ k(r-1) > 1`.
3. Verified exact polynomial identities (proved as genuine polynomial/ring identities in Lean `Init`!):
   - `X(X+2)^3 + (2X+3) = (X+1)^3(X+3)` (`Q = 4/3`)
   - `X(X+2)^6(X+4) + (6(X+2)^4 - 4(X+2)^2 + 1) = (X+1)^4(X+3)^4` (`Q = 16/13`)
   - `X^2(X+3) + (3X+1) = (X+1)^3` (`Q = 6/5`)
   - Chebyshev `j=2`: `(2X^2 - 1)^2 = 1 + 4 X^2 (X-1)(X+1)` (`Q = 8/7`)
   - Elliptic duplication: `(X^4 - 6X^2 + 1)^2 + 16 X^2 (X^2 - 1)^2 = (X^2 + 1)^4` (`Q = 16/15` / `8/7`)
   - Quadratic discriminant identity: `(2aX + b)^2 = 4a(aX^2 + bX + c) + (b^2 - 4ac)` and `1 + (X^2 - 1)(X^2 + 1) = X^4`.
4. Certified obstructions:
   - Moving-step square collapse: at `r = 2, θ = 1/2`, `Q = 2 / (3/2 + 1/2) = 1` (boundary obstruction).
   - Pell family `x^2 - 8 y^2 = 1` recurrence showing infinitely many exponent-2 solutions with `Q = 1` (obstructing a uniform constant).

## CRITICAL Cloud Stream Safety
- Save `/tmp/deliverable/BelyiSyzygyMaster.lean` and `/tmp/deliverable/verify_belyi_syzygy.py`.
- Compile/check Lean if available in your container, run `3x R4` on Python (`-I -B`, `-I -O -B`, `-I -B -W error`).
- Keep final emission fast (<2 minutes!): (1) 15-line exact summary + verification table, (2) COMPLETE verbatim `BelyiSyzygyMaster.lean` in a fenced `lean` block, (3) COMPLETE verbatim `verify_belyi_syzygy.py` in a fenced `python` block, (4) JSON headliner entry (`title`, `tex`, `text`, `evidence`, `problem`). Zero local paths, zero internal IDs, zero model/vendor names.
