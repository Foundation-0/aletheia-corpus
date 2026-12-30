# Door 24 — The archimedean boundary after Expectation 8.1: the twistor line SB(ℍ), rank-2 heights on 389a1, and DS6 leg fusion

**Scope.** Pure mathematics only (`--scope pure-lean`). There is no ML/RL/LLM/quant/inference content (H4).
**Date.** 2026-12-29.
**Hygiene.** CPU only (`CUDA_VISIBLE_DEVICES=""`). The oracle uses stdlib Python only: `int`, `fractions.Fraction`, pairs of Fractions for Gaussian rationals, and `math.gcd`/`math.isqrt`. It has **zero floats and zero bare `assert`s**. Logarithms are rigorous rational enclosures (atanh series with explicit tails). **No Lean was compiled, `lake` was not invoked, and no `.lean` file was written** (zero Lean/GPU overlap, per K-06).

## Sources read (bounded slices)

| Source | Slice | Used for |
|---|---|---|
| `door15_biextension_derived_shtuka/DOOR15_…_REPORT.md` | §0, §2–3, §6 | DS1–DS5, Model II, Prop. 2.5 (the corner lives on a torsor of splittings), the 8.1 mismatch, DS6 left OPEN |
| `door15_…/verify_door15_…py` | helpers, Model II, 37a1 code | Ported verbatim: exact linear algebra, `ln` enclosures, Tate series skeleton, DS1–DS5 predicates, models P1–P3 and M1–M5 |
| `door6_scholze_bridge/DOOR6_…_REPORT.md` | §3 (Kramers parity), §5 (fusion) | J² = −1 on odd grade; the strict-order obstruction; "the intermediate lattice is extra information" |
| `scholze_jugendtraum/Jugendtraum_fulltext.txt` | lines 2322–2360, 2489–2684 | §8 (Exp. 8.1), §9 (Exp. 9.1, Def. 9.2, Thm. 9.5, Isoc_ℝ, Exp. 9.6). SHA-256 `f04cf338…cb6407f` |

Literature cited **from memory, not re-fetched** (every claim resting on it is tagged **T3**): Simpson's mixed twistor structures; Hain's biextension heights; Deligne's splitting; Tate's series and Silverman (1988); Néron local heights; Tate's algorithm; Faltings–Hriljac; Kempf–Ness. The LMFDB values for 389a1 (Reg 0.152460177943, ĥ = 0.32700077365 and 0.68666708331) are also from memory and are **used only as a cross-check**. Nothing is derived from them.

## Artifacts

| File | What it is |
|---|---|
| `verify_door24_twistor_rank2_ds6.py` | Exact oracle: **110 checks, 0 FAIL**, about 13 s per run |
| `verify.sh` | AST lint (no `assert`, no float/complex literals, no `float`/`complex`/`random`/`eval`/`exec`, imports ⊆ {sys, fractions, math}), then three runs (`-I -B`, `-I -O -B`, `-I -B -W error`) compared with `cmp` |
| `verify_stdout.txt`, `verify_receipt.txt` | Full stdout and the R4 receipt |
| `SHA256SUMS` | Hashes of the five files above and of this report. The harness session log `opus_door24_twistor_rank2_ds6.log` is still being written, so it is excluded |

Oracle sections: A (twistor line, Q1) 30 · B (389a1, Q2) 31 · C (Gram biextension, Q2) 9 · D (DS6, Q3) 22 · F (independence matrix) 2 · E (verbatim citations) 16 = **110**.

## Truth classes (as in Doors 5, 10A, 15)

- **T4**: proved here, or a standard fact with an elementary proof given here. Finite instances are checked exactly.
- **T3**: true by a cited theorem, or under a named hypothesis.
- **T2**: an analogy, a heuristic, or a reading of the source.
- **T1**: false, or a label only.

---

## 0. Verdict: `DOOR24_PARTIAL_SPLIT_VERDICT`

The archimedean gap splits cleanly into two parts:
- **Supplied by the real fibre:** the twistor line SB(ℍ) supplies the canonical archimedean **splitting** (the DS4 splitting) and a **canonical class** κ in the line H¹(FF_ℝ, O(−1)) = ℝ, which is the Cartier dual ℝ[−1] of Exp. 9.1.
- **Not supplied (a second exact obstruction):** it does **not** supply the **number** λ_∞. κ is canonical only up to ℝ_{>0}. Fixing the scale needs one more datum: a metric on O(1), equivalently the Tate normalisation ℤ(1) ⊂ ℝ(1).
- **Positivity** of the 389a1 regulator is an independent global input (DS7).
- **DS6**, correctly formulated, is independent of DS1–DS5, satisfiable with them, and bypasses Door 6's strict order. It runs into two refined obstructions: a duality-swap constraint, and a Koszul/divided-power obstruction.

| # | Question | Answer | Class |
|---|---|---|---|
| 1a | Does SB(ℍ) supply the DS4 splitting? | **Yes.** For the real biextension (gr = O(−1), O(−½), O), the filtered unipotent stabiliser is ⊕H⁰(FF_ℝ, Hom(gr_j, gr_i)) = 0. Adjacent extension groups vanish, so the splitting is unique and Door 15's torsor of real splittings collapses to a point. The corner class κ ∈ H¹(FF_ℝ, O(−1)) ≅ ℝ is a gauge invariant | **T4** (bundle level); T3 (= Deligne splitting / Hain) |
| 1b | Do twistor semistability and HN slope pin down λ_∞? | **No.** The bundle is O(−½)^{⊕2} (semistable) iff κ ≠ 0, and O(−½)⊕O(−1)⊕O iff κ = 0. HN sees one bit. Aut(gr₋₂) = ℝ^× rescales κ. SO(3) acts trivially on the corner line. The trace normalisation varies by Nrd(ℍ^×) = ℝ_{>0}. **Only the sign of κ and the vanishing of κ are canonical** | **T4** |
| 1c | What fixes the scale? | A Hermitian (Arakelov) norm on O(1), equivalently a volume on Λ²_ℂℍ, equivalently the ℤ(1)-lattice in ℝ(1). With it, κ is the archimedean Néron pairing | T4 (what moves it); T3 (identification) |
| 2a | 389a1 from scratch | Six rigorous λ_∞ enclosures, finite places, the pairing and Reg ∈ [0.152459719041, 0.152460780055] (§2) | **T4** given T3 (Tate series, λ_p formula) |
| 2b | Does the Gram matrix factor through a multi-point biextension? | **Yes.** It is the corner block of the self-dual (1,1,2,1,1) object. DS3 forces Z − Zᵀ = CᵀωC and leaves Sym² free. ⟨P₁,P₂⟩ does not exist in any single 3-step subquotient | **T4** (model) |
| 2c | Do DS1–DS5 force Reg > 0? | **No.** Lorentzian, degenerate and indefinite corners satisfy DS1–DS5. Positivity (DS7) is independent and global: λ_∞ alone is not even quadratic (2P₂) | **T4** (model); T3 (Néron–Tate positivity) |
| 3a | Is DS6 independent of DS1–DS5? | **Yes.** The deletion countermodel satisfies DS1–DS5 and violates DS6. Positive models C₊ (self-fusion) and C₊G (389a1 Gram, P₁ ≠ P₂) satisfy DS1–DS6 | **T4** |
| 3b | Does DS6 bypass Door 6's strict order, or hit a refined obstruction? | **Both.** Coincident legs fuse, and the extra datum is the corner torsor ℤ_ℓ (framed iso ⇔ equal corner), which is Door 6's "intermediate lattice". Refined obstructions: (i) naive cross-fusion of distinct legs is incompatible with DS3, so fusion must be multi-leg, and duality swaps the legs with a Koszul term ω(c_P, c_Q); (ii) free corners are Sym² only for ε = −1 (odd weight, J² = −1). For ε = +1 the self-fused corner is forced to −βc²/2 and fails integrality at ℓ = 2; (iii) there is no associator obstruction in the formal cd-2 model | **T4** (model) |

**Corrections to the brief** (each one is checked):
- (a) Section 9's **stated** objects cannot hold κ. Thm 9.5 and "the Harder–Narasimhan filtration splits" (l. 2543) concern HN filtrations. Isoc_ℝ is **semisimple** ("vector bundles on FF_R together with a splitting of their Harder–Narasimhan filtration", l. 2571–2572), and Exp. 9.6 is a functor **from** Isoc_ℚ. The corner lives in VB(FF_ℝ) with a weight filtration **opposite** to HN. These are Simpson's mixed twistor structures, which Remark 9.3 cites (l. 2521) but does not develop.
- (b) "4-step / multi-point biextension": the 4-block object (1,2,1,1) is not self-dual. The correct self-dual object has block type **(1,1,2,1,1)**.
- (c) The DS6 phrasing in the brief ("given c₁, c₂ with c₂ ∪ c₁ = 0 there exists a fused DerivedShtukaOf object") is **false** in rank ≥ 2 under DS3 (D3/D5). The legs themselves fail DS3; they are half-objects. In Door 15's Model II (free generators) Ext² = 0, so the cup-product hypothesis is vacuous there. It only bites in a cd-2 model (D1).

---

## 1. Question 1: does the real fibre house DS4?

### 1.1 Verbatim anchors (checked line by line in section E)

- **Exp. 8.1** removes the boundary. l. 2336–2338: "…supported on some open subspace U ⊂ (Spec Z)Weil , removing the archimedean boundary and the tautological leg." l. 2339–2341: "Expectation 8.1. There is some line bundle L on U such that for all E ∈ Dqc (U ), there is a canonical isomorphism RHom(RΓc (E), Gm ) ∼= RΓ(E ∨ ⊗ L)[1]."
- **Exp. 9.1** (l. 2499–2503): "The global sections RΓ(FFR , O) = R. Moreover, there is some line bundle L on FFR such that … RHom(RΓ(FFR , E), Gm ) ∼= RΓ(FFR , E ∨ ⊗ L). Applied to E = O this means that RΓ(FFR , L) must be the Cartier dual of R. But by [Sch25b], this Cartier dual is, **locally in T , isomorphic to R[−1]**."
- **Def. 9.2** (l. 2516–2517): "The real Fargues–Fontaine curve FFR is the twistor-P1 , which is the nonsplit real form of P1 , i.e. the Severi–Brauer variety of the Hamilton quaternions H."
- **p. 61** (l. 2537–2540): "…our given L is then O(−1). Note that RΓ(FFR , O(−1)) ⊗R C = RΓ(P1C , OP1 (−2)) = C[−1]".
- **HN** (l. 2543): "the Harder–Narasimhan filtration splits". **Isoc_ℝ** (l. 2571–2578): the "cheap way" quoted above; α² |V_n = (−1)^n.
- **Exp. 9.6** (l. 2604–2605): "There is a tensor functor IsocQ → VB((Spec Z)Weil ×Spec Z Spec Q)."

### 1.2 Exact model of FF_ℝ = SB(ℍ) (oracle A1–A4)

- **Descent (T4).** j(z,w) = (−w̄, z̄) gives j² = −1 (Door 6's J). The lift (σF)(v) = conj F(jv) acts on Laurent monomials by X^aY^b ↦ (−1)^a X^bY^a, so σ² = (−1)^m on O(m). This gives a real structure on O(2k) and a quaternionic one on O(2k+1): Door 6's Kramers parity, and Scholze's α² |V_n = (−1)^n.
- **Cohomology (T4).** Exact Čech computation over ℚ(i), with real fixed spaces computed as kernels:

| λ | −2 | −3/2 | −1 | −1/2 | 0 | 1/2 | 1 |
|---|---|---|---|---|---|---|---|
| dim_ℝ H⁰(FF_ℝ, O(λ)) | 0 | 0 | 0 | 0 | 1 | 4 (= ℍ) | 3 (= so(3)) |
| dim_ℝ H¹(FF_ℝ, O(λ)) | 3 | 4 | **1** | **0** | 0 | 0 | 0 |

  - This confirms RΓ(O) = ℝ (Exp. 9.1) and RΓ(O(−1)) = ℝ[−1] (l. 2540).
  - The Serre/Cartier shadow dim Hⁱ(O(λ)) = dim H^{1−i}(O(−λ−1)) holds for all λ ∈ [−3, 3].
  - The dimensions do not depend on the Čech sign convention.
- **Hodge ↔ twistor (T4 linear algebra).** Ext¹_{MHS_ℝ}(ℝ(0), H_{−1}) = H_ℂ/(F⁰ + H_ℝ) = 0 for three periods τ, matching H¹(O(−½)) = 0. Ext¹_{MHS_ℝ}(ℝ(0), ℝ(1)) = ℂ/2πiℝ ≅ ℝ, matching H¹(O(−1)) = ℝ. **Over ℝ the point classes c_P vanish. The only real modulus of the biextension is the corner, and it lives in exactly the line that Exp. 9.1 calls the Cartier dual of ℝ.**
- **SO(3) (T4).** sl₂ acts on H¹(P¹, O(m)) as the irreducible module of dimension −m−1 (brackets, Casimir and weights for m = −2…−7). On the corner line H¹(O(−2)) it acts **trivially**. Equivariance under Aut(FF_ℝ) therefore neither constrains κ nor fixes its scale.

### 1.3 Theorem 1 (the DS4 splitting is realised; T4 at bundle level; oracle A5)

**Setup.** Pull the real biextension back to P¹_ℂ, with gr = O(−2), O(−1)², O, and write it as a transition matrix s₀ = G s₁ with diagonal λ^{m_i}. Filtered gauges are A₀(λ) ∈ GL(ℂ[λ]) and A₁(μ) ∈ GL(ℂ[μ]), both block-unipotent.

**Normal form (`normal_form`).** Reduce each strictly upper entry. Monomials with e ≥ m_j are removed on the left, and those with e ≤ m_i on the right.
- Adjacent entries: nothing survives, because H¹(O(−1)) = 0.
- Corner: only κ·λ⁻¹ survives, because H¹(O(−2)) = ℂ.
- No gauge preserves the normal form. The kernel of (p,q) ↦ pλ^{m_j} − λ^{m_i}q(1/λ) is H⁰(O(m_i − m_j)) = 0.

**Checks.**
- In 12 random filtered transition matrices under random polynomial gauges, the normal form is **identical**, and κ ≠ 0 in at least 10 of them.
- The mechanism is "W opposite to slope", not "adjacent H¹ = 0". For gr = O(−4), O(−2), O (adjacent H¹ ≠ 0) the normal form is still unique (6 trials).
- **Contrast with Door 15 Prop. 2.5 (T4).** Over ℝ-vector spaces, constant gauges move the corner, z ↦ z + aq − pb. On SB(ℍ) a constant gauge pE₁₂ only re-creates p·λ⁻¹ in the adjacent slot, which renormalises away. κ is unchanged.

**Reading (T3, Simpson/Hain).** This unique splitting is the twistor form of the Deligne splitting. κ is the real biextension invariant, which Hain identifies with the archimedean local height pairing. **So SB(ℍ) realises DS4's s_∞ canonically, which Door 15's Model II could only postulate.**

### 1.4 Theorem 2 (the second obstruction: κ is canonical only up to ℝ_{>0}; T4; oracle A6–A7)

1. **HN sees one bit.** For the 2-step E_κ (O(−2) by O), h⁰(E(t)) for t = 0, 1, 2 is (1,2,4) when κ = 0 and (0,2,4) for every κ ∈ {1, 2, −3, 5/7}. For the full 3-step object, the h⁰ profile is (0,4) (O(−½)², semistable) iff κ ≠ 0, and (1,4) otherwise (8 random cases plus the split case). **Semistability ⇔ κ ≠ 0. It carries no further information.**
2. **Aut(gr₋₂) = ℝ^× rescales κ.** diag(c,1) maps G_κ to G_{cκ} for c = 2, −1, 5/7. Without a rigidified gr₋₂, only {κ = 0} and {κ ≠ 0} survive.
3. **The trace scale is a reduced norm.** Ω¹_{P(V)} = O(−2) ⊗ Λ²V^∨ canonically: the Euler form transforms by det, computed coefficientwise. Aut(ℂ², j) = ℍ^× acts on the real line Λ²_ℂℂ² by det q = Nrd(q) = |a|² + |b|² > 0 (3 quaternions). So the residue trace H¹(FF_ℝ, O(−1)) → ℝ is defined only up to ℝ_{>0}. **The sign of κ is canonical. The magnitude is not.**
4. **This is Scholze's own caveat (T2 reading).** The Cartier dual of ℝ is "locally in T, isomorphic to R[−1]" (l. 2503). The line exists canonically, but its trivialisation does not.

**Answer to the sharp test.**
- Pure twistor semistability / HN slope 0 does **not** pin down λ_∞ (T4).
- The missing datum is exactly an archimedean metric on L = O(−1), equivalently on O(1), equivalently the Tate normalisation ℝ(1) = 2πi·ℝ with its lattice ℤ(1). With it, κ becomes the Néron/Hain value (T3).
- Combined with Door 15's 37a1/43a1 theorem, the archimedean datum factors as **(canonical twistor class) × (metric scale)**. Only the first factor lives on Scholze's FF_ℝ.

---

## 2. Question 2: rank 2, 389a1 (y² + y = x³ + x² − 2x)

### 2.1 Finite data (oracle B1–B4; T4 unless marked)

- (b₂,b₄,b₆,b₈) = (4,−4,1,−3), c₄ = 112, Δ = 389 (prime). The model is minimal, and multiplicative reduction of type I₁ gives c₃₈₉ = 1 (T3: Tate's algorithm).
- #E(𝔽_p) = 5, 6, 9, 13, 16, 17 for p = 2…13. The gcd over odd good p is 1, so E(ℚ)_tors = 0 (T3: reduction injectivity).
- Group law: P₁+P₂ = (1,0), P₁−P₂ = (4,−9), 2P₁ = (3,5), 2P₂ = (10/9, −35/27).
- On all 48 points nP₁ + mP₂ with |n|, |m| ≤ 3 we have x = A/D², and **none reduces to the node (299,194) mod 389**. So λ_p = v_p(D) log p at every p (T3: Néron's formula at nonsingular reduction).
- The D-table is printed in `verify_stdout.txt`. For example, D(3,±3) = 5 and 841, and D(n,m) = D(−n,−m).
- **Finite parts are 0 for P₁, P₂, P₁±P₂ and 2P₁, and log 3 for 2P₂.**

### 2.2 Archimedean enclosures (oracle B5; T4 given T3 = validity of Tate's series when x′ > 0 on E(ℝ))

- **Model.** x′ = x + 3, with b′ = (−32, 38, −47, 15). ψ′ has three real roots bracketed to 2⁻⁴⁷, and x′ ≥ 0.9597 > 0 on E(ℝ).
- **Range of z.** On 4,012 interval pieces, z ∈ [0.0175, 48.48]. The tail is taken one-sided, in [4^{−N}·log z_min/6, 4^{−N}·log z_max/6].
- **gcd shortcut.** Res(φ, ψ₂²) = Δ² = 151321, computed as an exact 7×7 Sylvester determinant. Because (A, B) stays coprime, the doubling gcd equals gcd(Res, φ, ψ). This replaces a quadratic-time big-integer gcd and makes N = 11 feasible.

| point | D | λ_∞ (N terms) | ĥ = 2(λ_∞ + log D) (BSD normalisation) |
|---|---|---|---|
| P₁ = (0,0) | 1 | [0.163500241039, 0.163500555907] (11) | [0.327000482079, 0.327001111813] |
| P₂ = (−1,1) | 1 | [0.343333439018, 0.343333753885] (11) | [0.686666878036, 0.686667507769] |
| P₁+P₂ = (1,0) | 1 | [0.238355758458, 0.238356073325] (11) | [0.476711516916, 0.476712146649] |
| P₁−P₂ = (4,−9) | 1 | [0.775311410129, 0.775312669595] (10) | [1.550622820259, 1.550625339189] |
| 2P₁ = (3,5) | 1 | [0.654000964159, 0.654002223625] (10) | [1.308001928319, 1.308004447249] |
| 2P₂ = (10/9, −35/27) | 3 | [0.274721467405, 0.274722726870] (10) | [2.746667512146, 2.746670031076] |

The decimals are outward-rounded displays of exact rational endpoints.

### 2.3 Pairing and regulator (oracle B6–B7)

- **Consistency (T4).** ĥ(2P₁) overlaps 4ĥ(P₁). ĥ(2P₂) overlaps 4ĥ(P₂). The parallelogram law holds. The two pairing formulas, ½(ĥ(P+Q) − ĥ(P) − ĥ(Q)) and ¼(ĥ(P+Q) − ĥ(P−Q)), overlap, and their intersection is used.
- **Results.**
  ```
  ⟨P₁,P₂⟩ ∈ [−0.268478455569, −0.268477668402]     (rigorously negative)
  Gram    = [[ĥ(P₁), ⟨P₁,P₂⟩], [⟨P₁,P₂⟩, ĥ(P₂)]]
  Reg     = det Gram ∈ [0.152459719041, 0.152460780055]     (width < 1.1·10⁻⁶)
  ```
- Strict Cauchy–Schwarz holds, so Reg > 0. This proves P₁ and P₂ are independent (T4 given T3: ĥ is a positive definite quadratic form). That they generate E(ℚ) is T3 (Cremona).
- The cross-check against the memory values passes (T3, not load-bearing).
- **The finite place matters (T4).** 2λ_∞(2P₂) is **disjoint** from 4ĥ(P₂). Only adding 2 log 3 restores quadraticity. On P₁, P₂ and P₁±P₂ the whole Gram matrix is archimedean, yet **λ_∞ by itself is not a quadratic form**. Positivity and quadraticity are properties of the sum over all places.

### 2.4 Structure: the Gram biextension in Model II (oracle C1–C3, F2; T4 at model level)

- **Klingen–Gram law.** Take the self-dual unipotent with r legs, middle form β, and ε = sign of ψ. Solving uᵀψu = ψ exactly gives εZ + Zᵀ = −CᵀβC.
  - For ε = −1 (alternating, odd weight, J² = −1): A = Cᵀω and Z − Zᵀ = CᵀωC. The free part is **Sym²**, of dimension 1, 3, 6 for r = 1, 2, 3.
  - For ε = +1 the free part is **Λ²**, of dimension 0, 1, 3.
- **Gram object.** Basis (f₁, f₂, v₁, v₂, q₂, q₁), blocks (1,1,2,1,1). Generators: torus, SL₂, and two Klingen–Gram leg unipotents. The archimedean corner K sits in s_∞. The equivariant pairing is unique and alternating.
- **DS1–DS5 hold for K = 389a1 Gram, Lorentzian diag(1,−1), degenerate [[1,1],[1,1]], indefinite [[1,2],[2,1]], and 0.**
- **DS7 (positivity: K is SPD)** holds only for 389a1. **So DS1–DS5 do not force Reg > 0, and positivity is an independent archimedean+global axiom.**
- **Door 9 link.** LogDet is defined (det > 0) only on the SPD cone. Lorentzian and indefinite corners have det < 0, the degenerate one det = 0.
- **Factorisation.** The diagonal subquotient (f₁; V; q₁) is E_{P₁,P₁} and satisfies DS1–DS5. The off-diagonal one (f₁; V; q₂) has no non-degenerate equivariant pairing (every form kills f₁). **⟨P₁,P₂⟩ exists only inside the multi-point object.**
- **Arithmetic positivity (T3).** Néron–Tate positivity, i.e. the Hodge index theorem on E×E (Faltings–Hriljac), is a global theorem. It does not follow from any local axiom.

---

## 3. Question 3: DS6, derived leg fusion

### 3.1 The axiom

**DS6 (symmetric derived fusion).**
- Data: a quotient leg L ∈ Ext¹(Q, M) and a sub leg d ∈ Ext¹(M, K), with the same rigidified middle (M, L_M, h_M, J_M).
- Legs are **half-objects**: they satisfy DS1, DS2, DS4 and DS5, but not DS3.
- Hypotheses: (L, d) are a dual pair (DS3^pair: a perfect equivariant pairing L × d → ℤ_ℓ(1)), and the Yoneda product d·L ∈ Ext²(Q, K) vanishes.
- Conclusion: there is a 3-step datum F satisfying DS1–DS5 with F/W₋₂F = L and W₋₁F = d, with framing compatible (gr lattices and leg lattices fixed exactly).
- The fillings form a torsor under Ext¹(Q, K) modulo the Massey indeterminacy.
- For r points, the legs are multi-leg (gr₀ of rank r) and F is the Gram object.

`ds6_sym` and `ds6_naive` decide this on finite models (legs, objects).

### 3.2 Results (oracle D1–D6)

| # | Statement | Class |
|---|---|---|
| D1 | In the cd-2 model Γ = ℤ², [σ,τ] = (a₁b₂ − a₂b₁)E₁₃ for **every** corner (625 class pairs × 2 corners). A fused object exists iff the cup product in H²(ℤ², ℚ) = ℚ vanishes, so the hypothesis is sharp. The filling torsor is H¹ = ℚ² modulo z ↦ z + pb − qa, with corner moduli of dimension 2 − rank(a, b). Associator: vanishing pairwise cups force parallel classes, and every 4-step fusion exists, because the torus is formal. General Massey obstructions are T3 | T4 |
| D2 | Self-fusion F_PP(z) (Klingen, = Door 15 P3) satisfies DS1–DS5 for z ∈ {0, 1, 5, 7}. z = 1/5 fails only DS2, so the integral fillings are a ℤ_ℓ-torsor. Restricting to the diagonal recovers both legs for every z. **Framed iso F_PP(z) ≅ F_PP(z′) ⇔ z = z′**: at coincidence the corner is genuine extra data, which is Door 6's intermediate lattice. Door 6's guard forbids the labelled diagonal (a₀ = a₁); the derived diagonal object exists. **So DS6 bypasses the strict-order obstruction** | T4 (model) |
| D3 | Cross-fusion F_PQ (P = (1,2) ≠ Q = (2,1)): DS1, DS4 and DS5 hold, and DS2 holds iff z is integral, but **DS3 fails for every z ∈ ℚ**. On the 3-dim space of torus/SL₂-equivariant forms, the γ-constraint is affine in z, and its 15 z-free entries alone are injective. L_P and the dual leg of Q admit no perfect pairing | T4 |
| D4 | **Commutativity constraint**: F_PQ(z)^∨(1) = F_QP(z + ω(c_P, c_Q)) exactly (3 cases). Duality swaps the legs. The symmetric part of the corner is duality-invariant (the height), and the antisymmetric part is the forced Weil term, i.e. the Koszul sign of the two degree-1 classes compensated by the alternating middle | T4 |
| D5 | C₊ = {L_P, L_P^∨; F_PP}: DS1–DS6 hold. C₊G = {multi-leg L_{P₁P₂}, dual; Gram(389a1)}: DS1–DS6 hold, with P₁ ≠ P₂. C₊2 = {L_P, L_Q, duals; F_PP, F_QQ}: DS6_sym holds, **naive DS6 fails**, and by D3 it cannot be repaired. C₋1 = {L_P, L_P^∨; no object}: DS1–DS5 hold and **DS6 fails** | T4 |
| D6 | **Koszul / divided-power obstruction.** For ε = +1 (even weight, symmetric ψ, J² = +1) the self-dual self-fusion corner is forced, z = −βc²/2, and is non-2-integral iff βc² is odd (6 cases). At ℓ = 5 the ε = +1 object satisfies DS1–DS5 (twist 2), and z = 0 breaks DS3. At ℓ = 2 it fails DS2 for every framed lattice. For ε = −1 at ℓ = 2 the corner is free, and z = 0, 1 satisfy DS1–DS5. **The J² = −1 sign of Door 6 is precisely what turns the self-fused corner into a free modulus, the height** | T4 (model) |

### 3.3 Independence matrix (oracle F1–F2; T4 at model level)

| model | DS1 | DS2 | DS3 | DS4 | DS5 | DS6 | DS7 |
|---|---|---|---|---|---|---|---|
| P1, P2, P3 (Door 15 positives) | T | T | T | T | T | T (vacuous) | — |
| C₊ {L_P, L_P^∨; F_PP} | T | T | T | T | T | T | — |
| C₊G Gram(389a1) | T | T | T | T | T | T | **T** |
| M1 reducible graded piece | **F** | T | T | T | T | T | — |
| M2 non-integral class | T | **F** | T | T | T | T | — |
| M3a / M3b imperfect / twist-(1) Heisenberg | T | T | **F** | T | T | T | — |
| M4a / M4b J-incompatible / Lorentzian metric | T | T | T | **F** | T | T | — |
| M5 scale-free readout | T | T | T | T | **F** | T | — |
| C₋1 deletion | T | T | T | T | T | **F** | — |
| Gram(Lorentzian / degenerate / indefinite / 0) | T | T | T | T | T | T | **F** |

Each countermodel fails exactly one axiom, so DS1–DS6 are mutually independent, and DS7 is independent of DS1–DS6. Singleton models contain no dual leg pair, so DS6 holds vacuously on them. Door 15's countermodels are reused verbatim.

---

## 4. Truth-class ledger

| # | Claim | Class |
|---|---|---|
| 1 | H*(FF_ℝ, O(λ)) table; σ² = (−1)^m; Cartier shadow with L = O(−1) | T4 |
| 2 | Real-MHS Ext¹ equals twistor H¹ (weight steps 1 and 2) | T4 (linear algebra) |
| 3 | Unique filtered normal form; κ ∈ H¹(FF_ℝ, O(−1)) is invariant (DS4 splitting realised) | T4 (bundle level) |
| 4 | That splitting is the Deligne splitting, and κ is the Hain/Néron archimedean pairing | T3 |
| 5 | HN type ⇔ [κ ≠ 0]; ℝ^× rescaling; trivial SO(3) action; Nrd(ℍ^×) = ℝ_{>0} on the trace | T4 |
| 6 | "Locally in T isomorphic to ℝ[−1]" is the same scale ambiguity | T2 |
| 7 | Section 9's Isoc_ℝ / Exp. 9.6 cannot see κ (semisimple, HN-split) | T4 (from the verbatim definitions) |
| 8 | 389a1 enclosures of λ_∞, ĥ, ⟨P₁,P₂⟩ and Reg | T4 given T3 (Tate series; λ_p formula; c₃₈₉ = 1) |
| 9 | P₁, P₂ independent | T4 given T3 (Néron–Tate positivity) |
| 10 | P₁, P₂ generate E(ℚ); LMFDB values | T3 (memory; cross-check only) |
| 11 | λ_∞ alone is not quadratic (2P₂) | T4 given T3 |
| 12 | Klingen–Gram law; Sym² vs Λ² free corners | T4 |
| 13 | DS1–DS5 do not force Reg > 0; DS7 independent | T4 (model) |
| 14 | Cup-product obstruction and Massey torsor in the cd-2 model; no associator obstruction there | T4 |
| 15 | DS6_sym independent, satisfiable, and bypasses strict order; naive DS6 refuted by DS3 | T4 (model) |
| 16 | Duality swap F_PQ^∨(1) = F_QP(z + ω) | T4 |
| 17 | Divided-power obstruction for ε = +1 at ℓ = 2 | T4 (model) |
| 18 | The models stand for actual Galois images / actual mixed motives | T3/T2 (Door 15 §6 inherited) |

## 5. Limits

- **The twistor computations are on P¹_ℂ with descent data.** Mixed twistor structures in Simpson's sense are not constructed abstractly, and the comparison with real MHS is checked only in the Ext dimensions and the normal form. No construction of (Spec ℤ)^Weil, FF_ℝ ⊂ (Spec ℤ)^Weil, RΓ_c or the boundary gluing is attempted.
- **The second obstruction is a statement about canonicity.** It says which group acts on κ (ℝ_{>0}, or ℝ^× without a rigidified gr₋₂). It does not prove that no future structure on (Spec ℤ)^Weil can supply the metric. Scholze's global L (l. 2678–2681) is exactly where such a datum could enter (T2).
- **The 389a1 enclosures rest on three T3 inputs:** Tate's series is valid when x′ > 0 on E(ℝ); λ_p = ½ max(0, log|x|_p) at nonsingular reduction; c₃₈₉ = 1. All arithmetic is exact. The widths are 3.2·10⁻⁷ (N = 11) and 1.3·10⁻⁶ (N = 10).
- **Model II remains a model.** In particular, in the free model Ext² = 0, so the cup hypothesis of DS6 is tested only in the separate cd-2 ℤ² model. Integral Ext² torsion was not modelled.
- **DS6 and DS7 are judged on finite collections.** "Independent" means independent at model level.
- **No Lean blueprint was written,** and nothing was compiled.

## 6. R4 3/3 receipt

```
$ ./verify.sh
7bbc7f5de6fc8ccaa593644ae7ff115d9d69f5b2430cd00f699ea5ae2a0cb02f  verify_door24_twistor_rank2_ds6.py
Python 3.14.8
AST lint passed: zero bare asserts, zero float/complex literals, no float()/complex()/random/eval/exec, imports = sys, fractions, math
VERDICT: DOOR24_PARTIAL_SPLIT_VERDICT
SUMMARY: 110 PASS, 0 FAIL
RESULT: ALL CHECKS PASS
R4 3/3 byte-identical stdout (-I -B, -I -O -B, -I -B -W error), SHA-256 754d4ff3446d8fc8382272ccbc38eddd4c710763b6452e9a97beca2518cfdf66
```

# VERDICT: DOOR24_PARTIAL_SPLIT_VERDICT
