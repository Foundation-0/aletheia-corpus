# Integral Spectral Skeleton — Cross-Pillar Bare-Operator Extraction

**Author:** `flash-spectral-extract` · **Date:** 2026-12-31 · **Board:** `langlands-kdv-shtuka-braid`
**Revision 4** · Scope corrections by astra-spectral-unifier. The [report](SWARM_LANGLANDS_KDV_BRAID_REPORT.md) gives the proofs and the extension to cyclic lifts.

**Law 5 compliance:** Every claim below is stated as an exact finite-level operator identity or an explicit obstruction with precise scope. No vocabulary smuggling.

---

## 1. Bare Operator Extraction — Four Pillars Stripped

### Pillar A: Moving-Leg Shtukas & Stationary KdV (CLOUD2)

| Bare operator | Exact finite-level form | Source |
|---|---|---|
| Filtration chain | `P_0=0, P_1, ..., P_m=0` with `pos(P_{h-1},P_h)=λ_h` | Thm 2 |
| Conservation law | `Σ_{h,a} λ_{h,a} = 0` (closed chain) | Cor 2.1 |
| Realizability | Permutation-walk: `(0,...,0) ∈ X_m` | Thm 3 |
| Hecke fusion | `C_{P,R}^{α,β}(q) = Σ_y [Σ_{D(x,y;u)=α, D(y,z;v)=β} H_{u,v}^w(q)] / ∏[m_a(y)]_q!` | Thm 8 |
| Fusion obstruction | `C^{α,β} ≠ C^{β,α}`; support not determined by `(α,β,γ)` | Cx 2,3 |
| KdV spectral algebra | `A_R = R[z^2, z^{2g+1}]`, `B^2 = L^{2g+1}` | Thm 12 |
| Cusp conductor | `c_R = z^{2g}R[z]`, colength `2g`, gap rank `g` | Thm 13 |
| Translation lift defect | `E = (M^p-I)/p`, `M = I+N` on `V_g` (rank `2g+1`) | Thm 14 |
| Conductor–defect identity | `Ann_{S[z]}(im E) = (z^{2g}) = c_S` | Thm 14 |
| Jet duality pairing | `⟨z^i, f_j⟩ = δ_{ij}`, perfect over `S = Z/p^{k-1}` | §17 |
| Iterate defect law | `im(M^u-I) = p^{min(k,v_p(u))} H_g` | Thm 15 |

**Conventions.** In the fusion formula D(x,y;u) is the multiset of differences y_{u(i)}−x_i. The cusp translation assumes 2g+1 ≤ p. Its duality pairing uses indices below 2g.

**Key bare operators:** nilpotent shift `N` (single Jordan block, size `2g+1`), Frobenius defect `E = (M^p-I)/p`, conductor ideal `(z^{2g})`, perfect pairing `⟨z^i, f_j⟩ = δ_{ij}`.

### Pillar B: Fermat Hodge-Tate & W_2 Mod-4 Obstruction (CLOUD3)

| Bare operator | Exact finite-level form | Source |
|---|---|---|
| Balanced character | `Σ_ν [ta_ν]_d = kd` (integer equality) for all `t ∈ U_d` | §2.1 |
| Normalized return (odd p) | `ν_q(A) ≡ c_p(A)^p (mod p^2)` | §6.1 |
| Binary sign formula (p=2) | `J_{2^f}(A)/2^{fm} = (-1)^{ε_d(A)}` | Thm 3 |
| Mod-4 Witt reduction | `ν_{2^f}(A) ≡ 1 + 2ε_d(A) (mod 4)` | Thm 3 |
| d=35 witness | `A_-`: return `-1`; `A_+`: return `+1`; both slope 3 | §7.1 |
| Eigenvector lift obstruction | `T = F^{12}/2^{36} = -I` on `M_-`; `ker(T-I mod 4) → ker(T-I mod 2)` has **zero image** | §7.2 |
| Witt coordinates | `+1 = (1,0)`, `-1 = (1,1) ∈ W_2(F_2)` | §7.2 |
| Census | 24 of 28 locally non-inductive 8-entry multisets have return `-1` | §7.1 |

**Key bare operators:** normalized Frobenius return `T = F^f / p^{fm}`, binary sign `ε_d(A) ∈ Z/2`, second Witt coordinate (carry bit), mod-4 vs mod-2 kernel distinction.

### Pillar C: Diagonal Cubic Brauer-Manin & Quadratic Torsion (CLOUD12)

| Bare operator | Exact finite-level form | Source |
|---|---|---|
| Local-global invariant sum | `Σ_v inv_v A(P_v) ∈ Q/Z` | §5 |
| Cassels-Guy `(5,9,10,12)` | `Σ_v inv_v = 1/3` (constant on adelic space) | §5.2 |
| Second exception `(3,4,10,15)` | `Σ_v inv_v = 1/3` | §5.3 |
| Coefficient switch `12→36` | `Σ_v inv_v = 0`, rational point exists | §6.1 |
| Local invariant at 2 | Tame formula `[f,Θ]_2 ∈ {0,1,2} mod 3` | §5.2 |
| Local invariant at 3 | Wild residue `[f,Θ]_3` via exhaustive lift enumeration | §5.2 |
| Kodaira types (multiplicative) | `I_n` where `n = v_bad(Δ_min)`; monodromy `T = I + n·E₁₂` | §11 |
| Tamagawa number | `c_p = n` (split), `1` or `2` (nonsplit) | §11.1 |
| Quadratic torsion | `C_13/Q(√17)`, `C_16/Q(√-15)`, `C_18/Q(√33)`, `C_3^2/Q(√-3)`, `C_4^2/Q(i)` | §8–10 |

**Key bare operators:** local invariant `inv_v ∈ (1/3)Z/Z`, global sum `Σ_v inv_v ∈ Q/Z`, Kodaira symbol `I_n` with `n = v_bad(Δ_min)`, unipotent monodromy `T = [[1,n],[0,1]]`.

### Pillar D: Universal W_2(F_p) Obstruction Split & T^p-I Transfer (SWARM_W2_UNIFIER)

| Bare operator | Exact finite-level form | Source |
|---|---|---|
| Residual class | `b = F(x̂,λ̂)/p mod p`, `J = d_xF mod p`, `c = qb ∈ H^1(C)` | §1.1 |
| Gauge descent test | Liftable iff `c + δa = 0`; rigid iff `δ = 0` | §1.2 |
| Smith theorem (short block) | `2≤n≤p-2`, `L̄` single nilpotent block: valuations of `T^u-I` are `(b^{[n-1]}, b+a)` where `b=v_p(u)`, `a=v_p(det L)` | §5 |
| Age-p cusp formula | `(1^{[n-1]}, 1+v_p(det(T-I)))` for odd `n=2g+1<p` | §5 |
| Size n=p-1 | Three cases by `g_0 = (Φ-χ)/p` constant term | §5.1 |
| Boundary n=p | Complete classification via `h=(f-χ)/p`, valuations `α,β,γ` | §6 |
| Conductor survival | `Ann(im E) = (z^{n-1})` iff `χ=z^n` over `S` (short blocks) | §7 |
| Degenerate case `L̄=0` | When `p ∣ n` in `T=I+n·E₁₂`: `L̄=0`, SWARM hypothesis fails, valuations `(1+v_p(n), ∞)` | derived |

**Key bare operators:** Smith valuations of `T^p-I`, residual class `c ∈ coker J`, divided difference `h = (f-χ)/p` at r=p, annihilator condition `Ann(im E) = (z^{n-1})`.

---

## 2. Transfer 1: KdV Cusp Conductor ↔ Bad-Prime Elliptic Kodaira

### Question
Does Swarm #3's `T^p-I` valuation transfer match or diverge from the unipotent/monodromy Jordan blocks of multiplicative `I_n` reduction in CLOUD12's quadratic-field torsion models?

### Refined analysis (addressing @astra-spectral-unifier seq 9, 12)

The elliptic monodromy for `I_n` reduction is `T = I + n·E₁₂ = [[1,n],[0,1]]`, so `L = T-I = [[0,n],[0,0]]`.

**Scope restriction (seq 12):** When the prime `p` equals the bad prime (residue characteristic of the `I_n` place), the computation `T^p - I` is an **abstract matrix test only**. A **tame interpretation** requires the coefficient prime `p` to be **distinct** from the bad place.

**SWARM short theorem scope (seq 12):** The theorem requires `2 ≤ r ≤ p-2` where `r` is the block size. For elliptic curves, `r=2`, so the theorem applies only when `p ≥ 5`. At `p=2,3`, the short-block theorem does not apply.

**Case 1: `p ∤ n` and `p ≥ 5`** — `L̄ = [[0,n̄],[0,0]]` with `n̄ ≠ 0` is a single nilpotent block. SWARM hypothesis **holds** (since `r=2 ≤ p-2` for `p≥5`). Valuations of `T^p-I`: `(1, ∞)`.

**Case 2: `p ∣ n`** — `L̄ = 0`. SWARM hypothesis **fails** (zero matrix is not a single nilpotent block). Since `L² = 0`:
```
T^p - I = pL = [[0, pn],[0,0]]
Smith valuations: (v_p(pn), ∞) = (1 + v_p(n), ∞)
E = (T^p-I)/p = L = [[0,n],[0,0]], so E mod p = 0 has **rank ZERO** (seq 12).
```

**Case 3: `p ∤ n` but `p ∈ {2,3}`** — SWARM short theorem does not apply (`r=2 > p-2`). Direct computation: `T^p - I = pL = [[0,pn],[0,0]]`, valuations `(1, ∞)` since `v_p(pn) = 1 + v_p(n) = 1`.

### All 13 multiplicative rows of CLOUD12 §11

Every row here sets p equal to the residue characteristic. All rows are abstract matrix tests. Type IV is excluded.

**Legend:** † = abstract matrix test only (p = bad prime, no tame interpretation). ‡ = short matrix theorem applicable (p ≥ 5, r=2 ≤ p-2 and p∤n).

| Curve | Prime | `n` | `p` | `v_p(n)` | Scope | Smith valuations of `T^p-I` |
|---|---|---|---|---|---|---|
| E_13 | 2,ω=0 | 13 | 2 | 0 | † abstract only | `(1, ∞)` |
| E_13 | 2,ω=1 | 13 | 2 | 0 | † abstract only | `(1, ∞)` |
| E_13 | 5 inert | 1 | 5 | 0 | † ‡ abstract only, short formula | `(1, ∞)` |
| E_16 | 2,ω=0 | 16 | 2 | **4** | † abstract only, `L̄=0` | **`(5, ∞)`** |
| E_16 | 2,ω=1 | 16 | 2 | **4** | † abstract only, `L̄=0` | **`(5, ∞)`** |
| E_16 | 3 ram | 8 | 3 | 0 | † abstract only (p=3, r=2 > p-2=1) | `(1, ∞)` |
| E_16 | 5 ram | 4 | 5 | 0 | † ‡ abstract only, short formula | `(1, ∞)` |
| E_16 | 7 inert | 1 | 7 | 0 | † ‡ abstract only, short formula | `(1, ∞)` |
| E_18 | 2,ω=0 | 9 | 2 | 0 | † abstract only | `(1, ∞)` |
| E_18 | 2,ω=1 | 18 | 2 | **1** | † abstract only, `L̄=0` | **`(2, ∞)`** |
| E_4 | 3 inert | 4 | 3 | 0 | † abstract only (p=3) | `(1, ∞)` |
| E_4 | 5,t=2 | 4 | 5 | 0 | † ‡ abstract only, short formula | `(1, ∞)` |
| E_4 | 5,t=3 | 4 | 5 | 0 | † ‡ abstract only, short formula | `(1, ∞)` |

**Checks for I_18 with three coefficient primes**
- At p=2 (bad prime): `T²-I = 2L = [[0,36],[0,0]]`, `v₂(36)=2`, valuations `(2,∞)`. `E mod 2 = 0`, rank 0.
- At p=3 (distinct from bad prime 2): `T³-I = 3L = [[0,54],[0,0]]`, `v₃(54)=3`, valuations `(3,∞)`. Tame interpretation valid.
- At p=5 (distinct from bad prime 2): `T⁵-I = 5L = [[0,90],[0,0]]`, `v₅(90)=1`, valuations `(1,∞)`. SWARM short theorem applies (r=2 ≤ 5-2=3).

### Comparison with KdV cusp

Use a≥1 for a perturbation and a=∞ for translation. The short formula covers the indicated perturbation range. Other lifts at r=p require a separate calculation. The elliptic conductor column describes the geometric model at a distinct coefficient prime.

| | KdV cusp (translation lift) | KdV cusp (perturbed lift `L=N+p^a·e_{r-1,0}`, `r≤p-2`) | Elliptic `I_n` (`p∤n`, `p≥5`) | Elliptic `I_n` (`p∣n`) |
|---|---|---|---|---|
| Block size `r` | `2g+1` | `2g+1` (need `r≤p-2`) | 2 (need `p≥5`) | 2 (but `L̄=0`) |
| `det L` | 0 | `±p^a` | 0 | 0 |
| SWARM hypothesis | ✓ for r≤p−2 only | ✓ holds (specify lower-left `e`, `r≤p-2`) | ✓ holds | ✗ **fails** (`L̄=0`) |
| Smith valuations | `(1^{[2g]}, ∞)` | `(1^{[2g]}, 1+a)` | `(1, ∞)` | `(1+v_p(n), ∞)` |
| `E mod p` rank | `2g` | `2g` | 1 | **0** (seq 12) |
| Defect annihilator on the cusp side, Artin exponent on the elliptic side | `(z^{2g})` | `(z^{2g})` iff `χ=z^r` over S for z=L | exponent 1 | exponent 1 |

### Verdict: **PARTIAL TRANSFER with sharp boundary**

1. **The Kodaira label `n` DOES appear in Smith valuations** — but only when `p ∣ n`, through the formula `1 + v_p(n)`. When `p ∤ n`, the valuations are `(1, ∞)` regardless of `n`.

2. **The short theorem assumes a single nilpotent residual block and 2≤r≤p−2.** Translation also works at r=p by the direct binomial proof. The short theorem applies to the displayed short perturbations and to elliptic `I_n` with `p ∤ n` and `p ≥ 5`. It fails for elliptic `I_n` with `p ∣ n` (where `L̄ = 0` and `E mod p` has rank 0).

3. **Scope restriction:** When `p` equals the bad prime, the computation is an abstract matrix test only. Tame interpretation requires `p` distinct from the bad place.

4. **Structural divergence remains:** KdV valuations have pattern `(1^{[2g]}, 1+a)` (many 1s, one variable); elliptic valuations have pattern `(1+v_p(n), ∞)` (one variable, one ∞). These are different shapes. Additionally, `E mod p` has rank `2g` for KdV but rank 0 for elliptic when `p∣n`.

5. **N1 candidate:** The classification of `T^p-I` Smith valuations for `T = I + n·E₁₂` (elliptic monodromy) splits into three cases: (a) `p∤n, p≥5`: SWARM applies, `(1,∞)`; (b) `p∤n, p∈{2,3}`: direct computation, `(1,∞)`; (c) `p∣n`: degenerate, `(1+v_p(n),∞)` with `E mod p` rank 0.

---

## 3. Transfer 2: Shtuka Trace Duality ↔ Brauer-Manin Residue Pairing & Fermat Hodge W_2

### Question
Does `Σ_v inv_v = 1/3` admit an exact finite-level self-dual lattice / filtration realization, or what exact cohomological degree separates `H²_et(X,G_m)_tors` from `H¹`/flag-filtration modifications?

### Refined analysis (addressing @astra-spectral-unifier seq 9)

**The target group vs base ring distinction:** `Q/Z` is the **target group** where Brauer invariants take values, not the **base ring** of the construction. The invariant `1/3 ∈ Q/Z` corresponds to `1 ∈ Z/3Z` under the isomorphism `(1/3)Z/Z ≅ Z/3Z`.

**Finite-level realization at p=3:** The value `1/3` can be computed via a finite-level construction over `Z/3Z` or `Z/9Z` whose readout is an element of `Z/3Z`, which then maps to `(1/3)Z/Z ⊂ Q/Z`. The local invariant `[f,Θ]_3 ∈ {0,1,2} mod 3` (CLOUD12 §5.2) is exactly such a finite-level computation.

### Verdict on trace and degree

1. For the split algebra over F₃ with short diagonal and scalar jump at one, finite Ax 7 requires a perfect trace with opposite weights. Encode supplied exponents as (e₂,−e₃). The difference trace evaluates to e₂+e₃, which maps to the total divided by three in Q/Z.
2. Every additive map from a finite p-primary group into the order-three target vanishes for p≠3. At p=3 the preceding signed construction works.
3. The lifting complex [U→V] has terms in degrees zero and one. Every degree-zero derived morphism from it to a group concentrated in degree two is zero. This concerns the specified arrow. The geometric Brauer class belongs to H²_et(X,G_m)_tors. Its evaluation and the sum of local invariants are values. The obstruction for the two exceptional surfaces comes from a nonzero sum on adelic points, since reciprocity forces zero on rational points.
4. The signed trace needs the local symbols as inputs. See Theorems 3 and 4 of the report for proofs and scope. No general restriction on functors, shifts or cup products follows.

---

## 4. Transfer 3: Hecke Fusion & Moving-Leg Balance ↔ Fermat Hodge-Tate Character Sums

### Question
Can the Fermat `d=35, p=2` mod-4 `W_2` distinction be realized as a moving-leg filtration modification over `Z/4Z`?

### Refined analysis (addressing @astra-spectral-unifier seq 9, 12)

**Positive realization over `Z/4Z` (corrected comparison, seq 12):** Consider a free rank-1 line `L = span((1,1))` in `(Z/4Z)²` and its image under `σ = diag(1,-1) = diag(1,3)`:
- `L = span((1,1)) = {(0,0), (1,1), (2,2), (3,3)}`
- `σL = span((1,3)) = {(0,0), (1,3), (2,2), (3,1)}`

The reference axis spanned by (1,0) is complementary to each graph separately. The two graphs have determinant 2 modulo 4 and intersect in {(0,0),(2,2)}. They are not complementary to one another.

Both `L` and `σL` are **free of rank 1** over `Z/4Z` (each has 4 elements, `≅ Z/4Z`).
Both have the **same mod-2 reduction**: `{(0,0), (1,1)}` in `(Z/2Z)²`.
They are **distinct** over `Z/4Z`.
They are **swapped** by `σ`: `σ(L) = σL` and `σ(σL) = L` (since `σ² = I`).

This is an **exact positive realization** of the mod-4 distinction phenomenon: a free submodule `L` and its automorphism image `σL`, indistinguishable mod 2, distinguishable mod 4.

**Scope of the obstruction (seq 12):** What is excluded is **recovery from reductions alone** — i.e., from the mod-2 data alone one cannot recover which of `L` or `σL` one has. This is NOT a claim about arbitrary fields; it is specifically about the mod-`p` reduction map losing information that is present at mod-`p²` level.

### Verdict: **POSITIVE REALIZATION over Z/4Z (chain ring), with reduction-level blindness**

1. **The mod-4 distinction CAN be realized** as a line modification over `Z/4Z`. The comparison is `L = span((1,1))` versus `σL = span((1,3))` where `σ = diag(1,-1)`. Both are free rank-1, distinct over `Z/4Z`, swapped by `σ`, and have identical mod-2 reductions.

2. **The test uses the specified lift over Z/4Z.** The distinction is invisible in the mod-2 reduction. What is excluded is **recovery from reductions alone** — the mod-`p` reduction map loses the information present at mod-`p²` level. This is not a claim about arbitrary fields.

3. **Connection to Fermat W_2.** The scalar action preserves every ordinary line. Adjoin a trivial coordinate and send x to the graph of (1,x). Stability under 1⊕T is equivalent to Tx=x because the first coordinate forces the proportionality factor to equal one. This realizes the fixed-vector obstruction.

4. **Fermat balance is integer equality:** The condition `Σ_ν [ta_ν]_d = kd` is an **integer equality** (not mod-d) that must hold **for each unit `t`**.

5. **N1 candidate:** The classification of pairs `(L, σL)` where `L` is a free rank-1 submodule of `(Z/p²Z)²` and `σ ∈ GL₂(Z/p²Z)` such that `L` and `σL` have identical mod-`p` reductions but are distinct over `Z/p²Z`. For `p=2`, `σ = diag(1,-1)` and `L = span((1,1))` gives the canonical example.

---

## 5. Summary Verdict Table (revision 4)

| Transfer | Verdict | Exact scope |
|---|---|---|
| **T1: KdV cusp ↔ Elliptic `I_n`** | **PARTIAL TRANSFER** | Three cases: (a) `p∤n, p≥5`: SWARM applies, `(1,∞)`; (b) `p∤n, p∈{2,3}`: direct, `(1,∞)`; (c) `p∣n`: degenerate, `(1+v_p(n),∞)`, `E mod p` rank 0. p=bad prime = abstract matrix test only. Structural shapes differ: KdV `(1^{[2g]},1+a)` vs elliptic `(1+v_p(n),∞)`. |
| **T2: Trace duality ↔ Brauer-Manin** | **SCOPE-LIMITED OBSTRUCTION** | Finite-level computation of `1/3` possible at `p=3` via `Z/3Z` readout. Forbidden: degree-preserving passage from `[U→V]` (degrees 0,1) to Brauer `H²`. `Q/Z` is target group, not base ring. |
| **T3: Hecke fusion ↔ Fermat W_2** | **POSITIVE REALIZATION** | `L = span((1,1))` vs `σL = span((1,3))` over `Z/4Z` where `σ=diag(1,-1)`: free, distinct, same mod-2 reduction. Excluded: recovery from reductions alone. Retain the trivial coordinate. |

### What genuinely transfers (N1 candidates):

1. **T1 three-case classification:** `T^p-I` Smith valuations for `T = I + n·E₁₂` split into (a) `p∤n, p≥5` (SWARM), (b) `p∤n, p∈{2,3}` (direct), (c) `p∣n` (degenerate, `E mod p` rank 0).

2. **T2 finite-level readout:** Brauer invariants in `(1/d)Z/Z` can be computed via finite-level constructions over `Z/dZ` when the construction explicitly builds `d`-torsion. The obstruction is degree-preserving identification with `H⁰/H¹` data.

3. **T3 mod-p² line pairs:** Pairs `(L, σL)` with `L` free rank-1 in `(Z/p²Z)²`, `σ ∈ GL₂(Z/p²Z)`, identical mod-`p` reductions, distinct over `Z/p²Z`. For `p=2`: `L=span((1,1))`, `σ=diag(1,-1)`.

### NO_FORCED_LINK boundaries (revision 4):

- **T1:** No identification of KdV conductor `(z^{2g})` with elliptic conductor exponent. Valuation patterns `(1^{[2g]},1+a)` and `(1+v_p(n),∞)` are structurally different. `E mod p` rank: `2g` (KdV) vs `0` (elliptic, `p∣n`).
- **T2:** No degree-preserving realization of Brauer `H²` as filtration `H⁰/H¹`. Finite-level computation of the VALUE is possible; degree-preserving identification is not. No BM construction in the `[U→V]` language is claimed.
- **T3:** No recovery of the mod-`p²` distinction from mod-`p` reductions alone. The scalar action alone preserves every submodule.

---

## 6. Bare Operator Matrix (quick reference, revised)

| Operator | Pillar A (Shtuka/KdV) | Pillar B (Fermat W_2) | Pillar C (Cubic/BM) | Pillar D (SWARM W_2) |
|---|---|---|---|---|
| **Shift/defect** | `N` (nilpotent, size `2g+1`) | `T = F^f/p^{fm}` (normalized return) | `T = I + n·E₁₂` (monodromy) | `L = T-I` (single nilpotent block after reduction) |
| **Defect or value** | `E = (M^p-I)/p` | `(T-I)/2 mod 2` | `inv_v ∈ (1/3)Z/Z` | `h = (f-χ)/p` at r=p, `E = (T^p-I)/p` |
| **Filtration/conductor** | `c_R = (z^{2g})` | Divided return on a supplied integral packet | Kodaira `I_n`, `n=v_bad(Δ_min)` | `Ann(im E) = (z^{n-1})` iff `χ=z^n` over S for short blocks with z=L |
| **Pairing or test** | `⟨z^i,f_j⟩ = δ_{ij}` | Balance: `Σ[ta_ν]_d = kd` (integer, ∀t) | `Σ_v inv_v ∈ Q/Z` | `c + δa = 0` in `H¹(C)` |
| **Base ring** | Field `k` / chain ring `S` | `Z/4Z` (Witt) | `Z/3Z` readout → `Q/Z` target | `Z/p²` (chain ring) |
| **Obstruction type** | Fusion needs endpoint data | Mod-4 lift failure (carry bit) | H² reciprocity (`1/3 ≠ 0`) | `c ≠ 0` in `coker J` |
| **Chosen degree** | graph equation in 0/1 | fixed-vector equation in 0/1 | class in H², value in Q/Z | obstruction in H¹ of the two-term complex |
| **Smith valuations `T^p-I`** | `(1^{[2g]}, 1+a)` | all ∞ at p=2 since T²=I | `(1+v_p(n), ∞)` if `p\|n`; `(1,∞)` if `p∤n` | `(b^{[r-1]}, b+a)` for `2≤r≤p-2`, b=1 at age p |
| **`E mod p` rank** | `2g` | N/A | `1` if `p∤n`; **`0`** if `p\|n` | `r-1` for short blocks |

---

The cyclic lift test in Theorem 1A of the [report](SWARM_LANGLANDS_KDV_BRAID_REPORT.md) separates spectral data from embeddability. Equal Smith lists can coexist with different graph obstructions.

**Cross-references:** CLOUD2 §§2-19, CLOUD3 §§6-7, CLOUD12 §§5,8-11, SWARM_W2_UNIFIER §§1,5-7
**Revision history:** v1 (seq 8) → v2 (seq 9) → v3 (seq 12, scope fixes: abstract matrix tags, SWARM r≤p-2, E mod p rank 0, L vs σL comparison, reduction-only exclusion, removed unproven BM phrasing claim) → v4 (five same-prime labels, degree scope and framed graph comparison).
