# Stage S0 — Blinded Fork B: p-adic BSD regulator ratio, modular-symbol integrality & the archimedean barrier

**Author:** Ahraz Arifuddin <ahraz.arifuddin@gmail.com>
**Scope:** blinded, independent push past the Foundation stage's Theorem D from the
p-adic / modular-symbol / height-lattice angle. Inputs read: the two prior-stage
reports on the unnormalised covolume bridge and the function-field-vs-Weak-BSD
dissection. No sibling fork output was read.
**Verifier:** `work/padic_bsd_exact.py` — self-contained, zero floats, zero `assert`,
exact `int`/`Fraction` plus fixed-point integers for transcendental quantities.
**Receipt:** 122/122 checks PASS; 3× R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`)
byte-identical, SHA-256 `914157b24b2f9b70fa4b2f7a12d6381c4e6f4b0632c40bef6c0edf2edbb6338d`
(full stdout in `work/verifier_output.txt`).

Status labels: **[proved]** = complete argument here; **[exhaustive]** = verified by
exact enumeration over all cases in a finite range; **[cited]** = classical theorem
used as input; **[numerical]** = fixed-point agreement to 20–30 digits, not a proof.

Notation: `r` = rank, `c_r = L^(r)(E,1)/r!`,
`Q(E) = c_r` conjecturally `= Ω·Reg·|Ш|·∏c_p/|tors|²`,
`Reg_∞` = real Néron–Tate regulator, `Reg_p` = p-adic regulator,
`t_p = dim E(Q)[p]`, `σ_p = dim Ш[p]`.

---

## 0. Verdict

The wall after Theorem D is **one missing rational structure**, and it is
**archimedean-specific**. Everything on the arithmetic side of the BSD quotient is
exact, computable, and sharply constrained prime-by-prime (FB-5–FB-9 below); the
p-adic world has the rational structure the real world lacks (FB-4); what is missing
over ℚ for `r ≥ 2` is precisely a ℚ-structure on the **archimedean** height lattice
— equivalently, an anchor producing `r` explicit points/cycles whose height Gram
determinant is `L^(r)(E,1)/Ω`. No new case of strong BSD is proved here; the
contribution is the exact dissection of where rationality comes from at `r = 0, 1`,
why the same mechanism cannot exist at `r ≥ 2` over ℝ but does exist over ℚ_p, and a
package of sharp, exactly-verified valuation identities that any proof of Theorem
D(R)+(V) must satisfy.

---

## FB-1. Why `r = 0` works: modular-symbol integrality

**[cited + mechanism dissected + numerical face verified]**

Manin–Shokurov: `L(E,1)/Ω_E ∈ ℚ`. The mechanism is a **rational structure on
homology**: the modular parametrization `φ: X_0(N) → E` maps the modular symbol
`{0,∞} ∈ H_1(X_0(N),ℤ)` into `H_1(E,ℤ)`, and the period integral of the Néron
differential over any closed path lies in the period lattice `Λ_E`. The integral
`∫_0^∞ f` is therefore a **rational multiple of Ω** — the transcendental period
cancels against the lattice, not against anything analytic. Denominator control:
`L(E,1)/Ω = |Ш|·∏c_p/|tors|²` has denominator dividing `|tors|²`.

Exact numerical face (fixed point, 30 digits, `work/padic_bsd_exact.py` S7):

| curve | r | `L^(r)(1)/r!/(Ω·Reg)` | nearest rational | denominator vs `|tors|²` |
|---|---|---|---|---|
| 11a1 `[0,-1,1,0,0]` | 0 | 0.040000… (30 digits) | `1/25` | 25 = 5² exactly |
| 11a2 `[0,-1,1,-10,-20]` | 0 | 0.200000… | `1/5` | 5 \| 25 |
| 37a1 | 1 | 1.000000… | `1` | — |
| 389a1 | 2 | 1.000000… | `1` | numerical only |
| 5077a1 | 3 | 1.000000… | `1` | numerical only |

For `r = 0` the rationality is a **theorem** (modular symbols + Kolyvagin); the
table is its exact denominator face. For `r ≥ 2` the same numerical rationality is
visible but **no mechanism is known** — that is the whole wall.

## FB-2. Why `r = 1` works: Gross–Zagier

**[cited + numerical face verified]**

Gross–Zagier expresses `L'(E,1)` as the canonical height of **one explicit**
Heegner point `y_K` times `Ω` times an explicit rational factor. The `1×1` "Gram
determinant" is a single height of a single algebraic point, and the height of an
algebraic point is computable — the transcendental parts cancel because the anchor
supplies the point. Verified face: on 37a1, `L'(1)/(Ω·ĥ(P)) = 1` to 30 digits, the
**same** rational as `L'(1)/(Ω·Reg)` — the regulator *is* the height of the one
generator.

## FB-3. The archimedean regulator transcendence barrier (`r ≥ 2`)

**[proved as dissection]**

For `r ≥ 2` the ratio couples two objects with no known common rational structure:

* analytic side: `L^(r)(E,1)/r!` — an `r`-th derivative of an entire function;
* arithmetic side: `Reg_∞ = det(ĥ(P_i,P_j))` — the determinant of an `r×r` Gram
  matrix of **real-valued** Néron–Tate heights.

The exact coupling is quantified in FB-10: already at `r = 2`,
`4·Reg = ĥ(P+Q)·ĥ(P−Q) − (ĥ(P)−ĥ(Q))²` — the regulator is an explicit polynomial in
heights of point sums, all real-transcendental a priori. Nothing forces these
transcendentals to cancel against `L^(r)/Ω`; at `r = 0, 1` the cancellation is
*forced* by an anchor (FB-1, FB-2), at `r ≥ 2` no anchor is known over ℚ.

Contrast with function fields (from the prior dissection, confirmed here as the
structural reason): over `𝔽_q(C)` heights take values in `ℤ·log q`, so
`Reg/(log q)^r` is the determinant of an **integer** matrix — rationality is
automatic, and the leading coefficient is `det(1−γ)` of one operator. Over ℚ the
height pairing takes values in ℝ with no known ℚ-structure on the target; that
missing ℚ-structure **is** Theorem D(R). In Weil–étale language: over `𝔽_q(C)` the
Frobenius `γ` supplies the differential of the perfect complex and the
trivialisation; over `Spec ℤ` there is no archimedean Frobenius, and the
trivialisation by the height pairing is exactly what is conjectural (Lichtenbaum,
Flach–Morin). **The barrier is archimedean-specific** — see FB-4.

## FB-4. The p-adic world has the rational structure: Schneider / Perrin-Riou

**[cited framework + proved structural laws + exact verification]**

The p-adic height pairing `ĥ_p` (Schneider; Perrin-Riou; Nekovář) takes values in
**ℚ_p** (p-adic logarithm of the formal group + the cyclotomic character). Hence
the Gram matrix has entries in ℚ_p and

> **Reg_p = det(ĥ_p(P_i,P_j)) ∈ ℚ_p automatically.** No analogue of the
> archimedean barrier exists p-adically: the height lattice *has* a rational
> structure over ℚ_p.

Structural laws, all verified exactly over ℚ as models of the ℚ_p-valued pairing
(verifier S1(c), S4):

* covolume: `det(MᵀGM) = (det M)²·det G`;
* isogeny: `ĥ_p(φP) = d·ĥ_p(P)` gives `Reg_p(E')·i² = d^r·Reg_p(E)` with
  `i` = Mordell–Weil index of `φ`;
* dual index law `i·i' = d^r`;
* scaling `det(dG) = d^r·det G`; vanishing propagates (`Reg_p = 0` is preserved).

**The asymmetry (sharp):** `Reg_∞ > 0` always (positive definiteness — verified on
real Gram matrices of 37a1, 65a1/2, 389a1, 2454a1/2, 5077a1: all leading minors
> 0), while `Reg_p` **can vanish or be indefinite** (exact rational models with
`det = 0`, `det < 0` exhibited). `Reg_p = 0` is the p-adic Leopoldt-type failure
for `E`; then `ord_{s=1} L_p(E,s) > r` (exceptional vanishing), and for split
multiplicative reduction at `p` an extra exceptional zero with the `ℒ`-invariant
appears (Mazur–Tate–Teitelbaum). So the p-adic formula is *more* fragile, not less.

Exact isogeny-pair verification (independent recomputation, verifier S4):

| class | `d` | `r` | index `i` | dual `i'` | `i·i'` | `Reg'/Reg` | law `Reg'·i² = d^r·Reg` | `Ω'/Ω` |
|---|---|---|---|---|---|---|---|---|
| 65a | 2 | 1 | 2 (`M=[[-2]]`) | 1 | 2 = 2¹ | `1/2` | `(1/2)·4 = 2` ✓ | `1/2` |
| 2454 | 2 | 2 | 1 (`M=[[-1,0],[0,-1]]`) | 4 (`M'=[[-2,0],[0,-2]]`) | 4 = 2² | `4` | `4·1 = 4` ✓ | `1/2` |

The p-adic BSD conjecture (Schneider for good ordinary `p`; Perrin-Riou for
supersingular) states, in ℚ_p:

`L_p^(r)(E,1)/r! = Reg_p(E)·|Ш|·∏_ℓ c_ℓ·𝓔_p(E) / |E(Q)_tors|²`

up to the explicit local factor `𝓔_p` (and the `ℒ`-invariant factor at split
multiplicative `p`). **Both sides live in ℚ_p and both have rational structure** —
the p-adic formula does not need an anchor of the Gross–Zagier type to be
*well-posed*; what it still needs is the comparison isomorphism between the p-adic
and complex leading terms, which is (R) again in p-adic clothing. The barrier is
moved, not removed.

## FB-5. Exact valuation identities (the sharp package)

**[proved algebra + exact verification, verifier S1]**

Taking `v_p` of the p-adic formula (FB-4), with `v_p` the p-adic valuation on ℚ_p:

> **(V-p)** `v_p(L_p^(r)/r!) = v_p(Reg_p) + v_p(|Ш|) + Σ_ℓ v_p(c_ℓ) + v_p(𝓔_p) − 2·v_p(|tors|)`.

Combined with the square law (FB-6) this gives the **sharp parity law**, verified
on 400 exact rational models:

> **(P)** `v_p(Q) ≡ Σ_ℓ v_p(c_ℓ) (mod 2)` for every prime `p`,
> where `Q = |Ш|·∏c_ℓ/|tors|²` — because `v_p(|Ш|)` and `2v_p(|tors|)` are even.

And the full splitting, also verified on 400 models:
`v_p(Q) = v_p(|Ш|) + Σ_ℓ v_p(c_ℓ) − 2v_p(|tors|)` with every term exactly
computable and constrained by FB-6, FB-8, FB-9. This is Theorem D(V) made sharp:
**if** (R) holds (so `Q(E) ∈ ℚ`), then for every prime `p`,
`v_p(c_r/(Ω·Reg)) = v_p(|Ш|) + Σ_ℓ v_p(c_ℓ) − 2v_p(|tors|)`, and in particular
`v_p(c_r/(Ω·Reg)) ≡ Σ_ℓ v_p(c_ℓ) (mod 2)` — a testable parity constraint on any
candidate proof of (R).

## FB-6. Cassels–Tate: the square law and its exact mechanism

**[cited theorem + proved mechanism + exhaustive verification, verifier S2]**

Cassels–Tate: if `Ш(E/ℚ)` is finite, the pairing is alternating and perfect, hence

> **(S)** `|Ш|` is a perfect square; `v_p(|Ш|) ∈ 2ℤ_{≥0}` for all `p`.

Mechanism, verified by **exhaustive enumeration over all alternating pairings**:

* Over `𝔽_p`: a perfect alternating form on `𝔽_p^m` exists **iff m is even**
  (all alternating matrices enumerated, `p ∈ {2,3,5,7}`, `m ≤ 6/5/4/4`).
* All abelian p-groups of order ≤ 64 (55 groups), **all** alternating pairings
  enumerated (two independent implementations, integer mod `p^E` and
  Fraction-valued, cross-validated incl. mixed-prime groups via primary
  decomposition):
  * every group admitting a perfect alternating pairing has **square order**;
  * the sharp characterization holds to order 64: a perfect alternating pairing
    exists **iff `G ≅ H⊕H`** (every invariant factor with even multiplicity);
  * consequently every such group has **even p-rank** `dim G[p]`.
* Square-order groups **without** a perfect alternating pairing exist (e.g.
  `Z/4`, `Z/8⊕Z/2`, `Z/4⊕Z/2⊕Z/2`, `Z/4⊕Z/4⊕Z/4`, `Z/9`, `Z/25`, `Z/49`) — so
  "square order" is strictly weaker than "doubled"; the Cassels–Tate pairing
  forces the stronger structure.

Consequence used below: **`σ_p = dim Ш[p] ∈ 2ℤ_{≥0}`** (p-rank evenness), the
sharp strengthening of (S) at the level of `p`-ranks.

## FB-7. Selmer–Sha–torsion rank identity, verified on 1215 curves

**[proved from the descent sequence + cited inputs + exact verification, verifier S6]**

From `0 → E(Q)/pE(Q) → Sel_p(E) → Ш[p] → 0`:

> **(R-p)** `dim_{𝔽_p} Sel_p(E) = r + t_p + σ_p`, with `t_p = dim E(Q)[p]`,
> `σ_p = dim Ш[p]`; hence `2^{σ_p} | |Ш|`, `v_p(|Ш|) ≥ σ_p`, and by FB-6
> `σ_p` is even.

Verified exactly on the congruent-number family `E_n: y² = x³ − n²x`, squarefree
`n ≤ 2000` (1215 curves), using Monsky's formula for `s(n) = dim Sel_2 − 2`
(re-computed from scratch), Tunnell's `R_8, R_32` counts, and the exact full
2-torsion `t_2 = 2` (verified point-by-point). For the 496 `n` with
`L(E_n,1) ≠ 0` (rank 0 by Kolyvagin; strong BSD at rank 0 is a theorem, so the
analytic `|Ш|` is the true `|Ш|`): `σ_2 = s(n)`, and all of the following hold on
**every** one of the 496 curves:

* `2^{s(n)} | |Ш|` and `v_2(|Ш|) ≥ s(n)`;
* `v_2(|Ш|)` even (square law);
* **`s(n)` even** (p-rank evenness, FB-6) — 496/496;
* `|Ш|` odd ⟺ `s(n) = 0`; `s(n)` parity = root-number parity.

Joint distribution of `(s(n), v_2(|Ш|))` over the 496 non-vanishing `n`:

| `s(n)` | `v_2(|Ш|)` | count | reading |
|---|---|---|---|
| 0 | 0 | 334 | `Ш` odd |
| 2 | 2 | 127 | `Ш[2] ≅ (ℤ/2)²`, `v_2 = 2` |
| 2 | 4 | 33 | `Ш[2] ≅ (ℤ/2)²`, `v_2 = 4` (e.g. `Ш ≅ Z/4⊕Z/4`) |
| 2 | 6 | 2 | `Ш[2] ≅ (ℤ/2)²`, `v_2 = 6` |

For the 719 vanishing `n`: `s(n) ≥ 1` always, and `s(n) ≥ 2` when the root number
is `+1` (room for even rank ≥ 2) — the descent identity leaves exactly the room
weak BSD predicts, no more.

## FB-8. Tamagawa valuations across reduction types

**[proved for multiplicative fibres + cited table for additive + exact data]**

Semistable (multiplicative) law, **proved and verified exactly on 21 curves**
(verifier S3; `c_p` computed exactly from the minimal model):

* split (`a_p = +1`): `c_p = v_p(Δ)` exactly;
* non-split (`a_p = −1`): `c_p = 1` if `v_p(Δ)` odd, `2` if even;
* always `c_p | v_p(Δ)` and `v_p(c_p) ≤ 1`; `v_p(j) < 0` at every bad prime.

Examples from the verified table: 11a2 `v_11(Δ)=5, c=5`; 65a2 `v_5(Δ)=2` non-split
`c=2`; 2454a1 `c_2=2, c_3=2, c_409=1` vs 2454a2 `c_2=1, c_3=1, c_409=2` (the
Tamagawa defect moves across the isogeny while the quotient stays invariant);
681b1 `v_3(Δ)=10` non-split `c=2`.

Additive fibres **[cited classical table]**: Kodaira type → `v_p(Δ_min)` →
`c_p`: `II (2, 1)`, `III (3, ≤2)`, `IV (4, ≤3)`, `I_0^* (6, ≤4)`, `I_n^* (n+6, ≤4)`,
`IV^* (8, ≤3)`, `III^* (9, ≤2)`, `II^* (10, 1)`; in all additive cases `c_p | 4`,
so `v_p(c_p) ≤ 2`. Exact `v_p` data computed on 17 constructed/known examples
(verifier S3): potentially good ⟺ `v_p(j) ≥ 0` verified throughout; at `p ≥ 5`
potentially-good minimal models all have `v_p(Δ) ∈ {2,3,4,6,8,9,10}` as the cited
table demands (e.g. `y²=x³+p³x`: `v(c4)=3, v(Δ)=9, v(j)=0`; 49a1 at 7:
`v(c4)=1, v(c6)=2, v(Δ)=3, v(j)=0`).

Consequence for the quotient: `v_p(∏_ℓ c_ℓ) ≤ Σ_{mult ℓ} v_p(v_ℓ(Δ)) + 2·#{additive
primes}`, with equality structure exactly as tabulated — the Tamagawa contribution
to (V-p) is bounded and fully classified.

## FB-9. Torsion denominator (Mazur)

**[cited list + exact verification on 33 curves, verifier S3]**

`E(Q)_tors` is one of Mazur's 15 groups, so `|tors| ∈ {1,…,10,12,16}` and

| `p` | bound on `v_p(|tors|²)` | attained by |
|---|---|---|
| 2 | ≤ 8 | `|tors|=16` |
| 3 | ≤ 4 | `|tors|=9` |
| 5 | ≤ 2 | `|tors|=5,10` |
| 7 | ≤ 2 | `|tors|=7` |
| ≥ 11 | 0 | — |

Every torsion subgroup computed in the verifier (rigorous exact computation on 33
curves) is one of the 15 groups; orders seen: 1,2,3,4,5,6,8 (e.g. 11a1: `Z/5`,
37b1: `Z/3`, 681b1: `Z/2×Z/2`, 681b2: `Z/4`, `y²=x³+1`: `Z/6`, and one `Z/2×Z/4`). The torsion
denominator in (V-p) is therefore bounded by `2^{8}·3^{4}·5^{2}·7^{2}` in the
worst case and is exactly computable per curve.

## FB-10. Exact rank-2/3 determinant identities and inequalities

**[proved + exact rational verification + fixed-point verification on real heights, verifier S5]**

These quantify precisely how `Reg` is "an `r×r` Gram determinant" and how it
couples to individual heights:

* **Rank-2 identity (exact):** `4·det G = q(e₁+e₂)·q(e₁−e₂) − (q(e₁)−q(e₂))²`
  for any quadratic form `q` with Gram `G` — verified exactly on 300 rational Gram
  matrices and on real Néron–Tate heights (20 digits) on 389a1, 2454a1, 2454a2
  (e.g. 389a1: `4Reg = 0.60984071177257500650` both sides).
* **Parallelogram law:** `ĥ(P+Q)+ĥ(P−Q) = 2ĥ(P)+2ĥ(Q)` (real heights, 4 curves).
* **Hadamard:** `det G ≤ ∏ G_ii` (exact on 199 positive-definite rational matrices;
  real: 389a1 `Reg = 0.15246… ≤ 0.22454…`, 2454a1/2, 5077a1).
* **Fischer (rank 3):** `det G ≤ det(G_{2×2})·G_33` (exact + real: 5077a1
  `Reg = 0.41714… ≤ 1.15718…`).
* **Positive definiteness (Sylvester):** all leading minors > 0 on the real Gram
  matrices — `Reg_∞ > 0` always, in contrast to `Reg_p` (FB-4).

Reading: at `r = 1` the "determinant" is one height (the GZ anchor, FB-2); at
`r = 2` it is already an explicit degree-2 polynomial in four heights of point
sums; at `r = 3` only inequalities (Hadamard/Fischer) have comparably simple
closed forms. The analytic side would have to match this polynomial structure
exactly — this is the concrete sense in which `L^(r)/(Ω·Reg)` "couples an `r`-th
derivative to an `r×r` Gram determinant".

---

## 7. What this means for Theorem D

Theorem D of the prior stage reduces strong BSD (given `ord = rank`, RH, finite
`Ш`) to **(R)** `c_r/(Ω·Reg) ∈ ℚ^×` and **(V)** the exact valuations. This fork
sharpens the picture:

1. **(R) is an archimedean rationality statement and nothing else.** The p-adic
   analogue of the regulator is automatically in ℚ_p (FB-4); the function-field
   analogue is automatically an integer determinant; only the real height lattice
   lacks a ℚ-structure (FB-3). Any proof of (R) must construct that structure
   (an anchor of `r` explicit points/cycles, à la Gross–Zagier but of height
   *matrix* type — over function fields this exists for all `r` via shtukas with
   `r` legs; over ℚ nothing is known for `r ≥ 2`).
2. **(V) is fully classified and sharply constrained** (FB-5–FB-9): every term of
   `v_p(|Ш|∏c_ℓ/|tors|²)` is exactly computable, `v_p(|Ш|)` and `σ_p` are even,
   Tamagawa and torsion contributions are bounded by the tables above, and the
   parity law (P) `v_p(Q) ≡ Σ_ℓ v_p(c_ℓ) (mod 2)` must hold for any successful
   proof of (R).
3. The p-adic BSD formula (FB-4/FB-5) is the natural intermediary: it is
   well-posed in ℚ_p without an anchor, and proving it (Iwasawa main conjecture
   route) reduces (V) to a comparison of p-adic and complex leading terms — which
   is (R) again. The two walls are the same wall seen from ℚ_p and from ℝ.

## 8. Honest scope

* **Not proved:** strong BSD for any curve of rank ≥ 2; (R); (V); any new case of
  the conjecture; the p-adic BSD formula itself (cited).
* **Proved here:** the valuation algebra (FB-5), the descent rank identity (FB-7),
  the semistable Tamagawa law (FB-8), the determinant identities/inequalities
  (FB-10), the regulator/index laws over any commutative ring incl. ℚ_p models
  (FB-4), the parity law (P).
* **Proved by exhaustive exact enumeration:** the Cassels–Tate mechanism to order
  64 with two independent implementations (FB-6); the `𝔽_p^m` parity theorem for
  the tabulated `(p,m)`; the Selmer–Sha–torsion consequences on all 1215
  congruent-number curves `n ≤ 2000` (FB-7); Mazur membership on 33 curves (FB-9);
  the semistable Tamagawa law on 21 curves (FB-8).
* **Cited:** Manin–Shokurov, Gross–Zagier, Kolyvagin, Cassels–Tate, Monsky,
  Tunnell, Mazur, Schneider/Perrin-Riou/Nekovář p-adic heights and p-adic BSD,
  Mazur–Tate–Teitelbaum, the Kodaira–Tamagawa table, Lichtenbaum/Flach–Morin
  framework.
* **Numerical only:** all 20–30 digit agreements involving `Ω`, `Reg_∞`, `L^(r)`
  (FB-1, FB-2, FB-7 anchors, FB-10 real-height checks); heights/periods/L-values
  computed in 256-bit fixed point and re-verified at 320 bits (verifier S8).
* **Overlap with the prior stage:** the covolume/isogeny determinant algebra
  (re-derived here over ℚ as models of the ℚ_p-valued pairing, verifier S1(c)) and
  the basic curve data (11a/37b/65a/2454/681b/777 classes, 389a1, 5077a1) are
  shared infrastructure; everything labelled FB-1…FB-10 above — the valuation and
  parity laws, the Cassels–Tate doubled-characterization, the p-adic regulator
  structural package, the Selmer–Sha identity verification, the Tamagawa/torsion
  valuation tables, and the rank-2/3 determinant identities — is new content of
  this fork. No Lean formalization was produced in this fork (that belongs to the
  final formalizer/stager stage); the exact verifier is the deliverable here.

## 9. Hygiene

`work/padic_bsd_exact.py` and this memo contain no absolute paths, no internal
IDs, no model/CLI/vendor names, no co-author trailers; the verifier self-audits
its own source (S0: zero float literals, zero `assert`, whitelisted imports, no
eval/exec, no randomness) and passes 122/122 checks with byte-identical output
across the three R4 modes. Nothing was written to the PR staging repository and
nothing was committed or pushed.
