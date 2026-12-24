# Effective Roth through a lower bound for binary forms

Why does the proof need three integer coordinates to study one rational approximation? The third coordinate records the **value** of a binary form. A hypothetical small value makes the three coordinates satisfy size restrictions. Those restrictions force a polynomial to vanish at a point where a separate construction gives it nonzero value.

The [Roth entry point](../EntryPoints/project-11/EffectiveRoth.lean#L12-L25) compares the threshold and theorem type by `rfl`. The argument below follows the original Alpöge–Anonymous–Claude project 11 sources. This is a reading of the proof text, without a fresh Lean build.

## What the threshold measures

Write $d=\deg f\ge 2$, $L=\sum_i |f_i|$, $T=n+1$ and $\ell(a)=\lfloor\log_2 a\rfloor$ for positive integers $a$. Assume $f\in\mathbb Z[X]$ is irreducible over $\mathbb Q$ and $f(\alpha)=0$ with $\alpha$ real. For integers $x,y$ with $y>0$, `Statements.EffectiveRoth 12–25` gives

$$
\log y\ \ge\ 2^{2^{64}T^6(\ell(dT)+2)^5}(1+\log L)
\quad\Longrightarrow\quad
|\alpha-x/y|>y^{-2-1/T}.
$$

The unmarked logarithms are natural. The large multiplier applies to **logarithmic** denominator size. The hypothesis allows equality and the conclusion is strict. For $n=0$ and $d=2$ the multiplier is already $2^{243\cdot 2^{64}}$. No coprimality assumption appears here.

`Statements.EffectiveRothProved 4–13` points to `P.M45653 6–15`. Its last application substitutes the actual degree of $f$ into `w978737` in `P.M00090 98–142`. In that proof $t$ denotes the public $n$.

## Where the lower bound comes from

Homogenize $f$ to $F(X,Y)=\sum_i f_i X^iY^{d-i}$ (`P.M40701 10–11`). Write $M=\max(|x|,|y|)$ and $L(F)$ for the sum of absolute coefficients. The intermediate result concerns *all* homogeneous binary forms of degree $d$ squarefree over $\mathbb Q$ (`P.M21204 14–21` and `P.M10391 75–77`). For coprime $x,y$ with $F(x,y)\ne0$, and $\log M$ sufficiently large relative to $1+\log L(F)$, it gives

$$
(d-\kappa-\beta)\log M < \log|F(x,y)|.
$$

The proof first treats positive inputs within a factor $d+2$ of each other, with $F(1,0)\ne0$. In this version the size is the **minimum** of the inputs (`P.M10391 79–87`).

1. **Encode the value.** Put $z=(x,y,F(x,y))$, so $X_2-F(X_0,X_1)$ vanishes at $z$ (`P.M05058 23–28`). Under the negation of the desired bound, set $H=\min(x,y)$ and $J=4(d+2)\log H$. `P.M07083 11–30, 51–52` and `P.M07083 131–144` use coordinate log sizes divided by $J$ as weights. The two pairs of polynomials used in the argument evaluate to $(y,1)$ and $(x,y)$ (`P.M10391 36–42`). Coprimality is needed within each pair.
2. **Select a prime.** The auxiliary construction supplies a nonzero integer $D$ depending on the form. `P.M07083 168–182` applies the selection rule with excluded integer $xyD$. The rule in `P.M56484 90–101` gives a prime $p>k$ avoiding that integer. Every polynomial in the specified `null` space evaluates to zero at the Witt-coordinate point obtained from $z$. The quantifier over polynomials comes **after** the choice of $p$.
3. **Contradict vanishing.** The other input, `w428036` in `P.M10391 48–62`, supplies a polynomial in that very space with nonzero evaluation for any such prime once its weight inequalities hold. `P.M07083 232–247` verifies the remaining coordinate bounds and applies the universal vanishing result to this witness. `P.M02176 37–46` assembles the parameter, positive-input and change-of-variables lemmas. The construction of the nonvanishing witness is a substantial input here.

See the line-anchored passage translation below for the definitions, the quantifier order, and the weight bounds.

### Why the minimum becomes a maximum

Sign changes and a possible interchange of coordinates give a form $G$ and $0\le u\le v=M$ with $G(u,v)=F(x,y)$ (`P.M11173 34–60`). Choose $1\le j\le d+1$ with $G(-j,1)\ne0$. For the new form and point,

$$
G'(A,B)=G(B-jA,A),\qquad (A,B)=(v,u+jv),
$$

we have $G'(1,0)\ne0$, $G'(A,B)=F(x,y)$ and $v\le u+jv\le(d+2)v$. The minimum of these two positive inputs is exactly the original maximum. The determinant is $-1$, and $L(G')\le(d+2)^d L(F)$. `P.M11173 85–149` absorbs this cost by replacing a threshold coefficient $C$ with $(C+1)(d+2)^2$.

### The reduction to balanced inputs, step by step (`P.M11173`)

The paragraph above states the change of variables; this subsection opens the module that carries it out. Archive project-11 `P.M11173` has 151 lines: four private helpers and three theorems. Its [reading edition](../Edition/P/ExplicitBounds/R/ReductionToNormalizedCoprimeInputs.lean#L16-L156) wraps one archive line (36), so its line numbers are six above the archive numbers cited here through line 36 and seven above from line 37 on. Notation is as above: $M=\max(|x|,|y|)$ is `binaryPointSupNorm x y` (`w696871`, [`P.M21204:14`](../Edition/P/Roth/B/BinomialTailThueSiegelVariants.lean#L21)), $L(F)$ is `binaryPolyCoeffL1Norm F` (`w859874`, [`P.M97282:13`](../Edition/P/Roth/W/WeightedHomogeneousValueBounds.lean#L19)) and $F(x,y)$ is `evalBinaryPoly F x y` (`w206100`, [`P.M97282:11`](../Edition/P/Roth/W/WeightedHomogeneousValueBounds.lean#L17)). A *squarefree form of degree $d$* is `SquarefreeHomogeneousForm d F` (`w000119`, [`P.M21204:16–17`](../Edition/P/Roth/B/BinomialTailThueSiegelVariants.lean#L23-L24)): homogeneous of degree $d$, with squarefree image in $\mathbb Q[X,Y]$.

**What is proved.** `balanced_to_general_growth` (`w952621`, [`P.M11173:85–149`](../Edition/P/ExplicitBounds/R/ReductionToNormalizedCoprimeInputs.lean#L92-L156)) proves the proposition `RestrictedRangeImpliesFullBound` (`w231272`, [`P.M10391:89–92`](../Edition/P/Roth/R/RothParameterStatements.lean#L95-L98)). Its hypothesis is the balanced bound `RestrictedRangeFormValueBound d κ C G` (`w459539`, [`P.M10391:79–82`](../Edition/P/Roth/R/RothParameterStatements.lean#L85-L88)) for every squarefree form $G$ of degree $d$ with $G(1,0)\ne0$: for coprime positive integers $A,B$ with $A\le(d+2)B$, $B\le(d+2)A$ and $G(A,B)\ne0$,

$$
C\,(1+\log L(G))\le\log\min(A,B)\quad\Longrightarrow\quad(d-\kappa)\log\min(A,B)<\log|G(A,B)|.
$$

Its conclusion is `CoprimeFormValueLogBound d κ 0 (fullRangeConstant C d) F` (`w123670`, [`P.M21204:19–21`](../Edition/P/Roth/B/BinomialTailThueSiegelVariants.lean#L26-L28)) for every squarefree form $F$ of degree $d$, with no condition at $(1,0)$: for coprime integers $x,y$ of any sign with $F(x,y)\ne0$,

$$
(C+1)(d+2)^2\,(1+\log L(F))\le\log M\quad\Longrightarrow\quad(d-\kappa)\log M<\log|F(x,y)|.
$$

Here `fullRangeConstant C d` (`w836684`, [`P.M10391:20`](../Edition/P/Roth/R/RothParameterStatements.lean#L26)) is the natural number $(C+1)(d+2)^2$, and the slot $\beta$ of the general statement is $0$. In this proposition $C$ is a natural number and $\kappa$ is real. The proposition also carries the hypothesis $3\le d$; line 86 binds it to `_` and the proof never uses it.

**Four helpers.** [`P.M11173:10–32`](../Edition/P/ExplicitBounds/R/ReductionToNormalizedCoprimeInputs.lean#L16-L38) holds them. `ne_zero_of_squarefree_form` (`w737927`): a squarefree form is not zero, because the zero polynomial is not squarefree. `padded_tensor_nonneg` (`w199718`): $0\le L(\Phi)$. `one_le_coeffNorm` (`w503708`): $1\le L(\Phi)$ for $\Phi\ne0$, since a nonzero integer coefficient has absolute value at least $1$ and one term is at most the whole sum. `exists_sign_mul_abs` (`w929465`): every integer $x$ has a sign $s$ with $|s|=1$ and $s|x|=x$. The code `w199718` also names a private lemma with the same statement in `P.M69746`, read there as `coeffNorm_nonneg`; the index records this module's reading name in its `locals` column.

**Normalizing the point.** `exists_normalized_form` (`w819138`, [`P.M11173:34–60`](../Edition/P/ExplicitBounds/R/ReductionToNormalizedCoprimeInputs.lean#L40-L67)) takes a squarefree form $F$ of degree $d$ and coprime $x,y$. It returns a squarefree form $G$ of the same degree and integers $u,v$ with $L(G)\le L(F)$, $0\le u\le v$, $v=\max(|x|,|y|)$, $u$ and $v$ coprime, and $G(u,v)=F(x,y)$. Lines 38–42 choose signs $s,r$ with $s|x|=x$ and $r|y|=y$ and record $sr=\pm1$ (`hSrUnit`). The tool is `linearSubst2 a b c e F` (`w505077`, [`P.M69746:9–10`](../Edition/P/ExplicitBounds/U/UnimodularSubstitutionOfBinaryForms.lean#L15-L16)), the form $F(aX+bY,\,cX+eY)$; `eval_linearSubst` (`w316350`, [`P.M69746:31–32`](../Edition/P/ExplicitBounds/U/UnimodularSubstitutionOfBinaryForms.lean#L37-L38)) evaluates it at an integer point. Line 44 splits on which absolute value is smaller:

- if $|x|\le|y|$ ([`P.M11173:45–52`](../Edition/P/ExplicitBounds/R/ReductionToNormalizedCoprimeInputs.lean#L52-L59)), then $G(X,Y)=F(sX,rY)$, written `linearSubst2 s 0 0 r F`, and $(u,v)=(|x|,|y|)$;
- if $|y|\le|x|$ ([`P.M11173:53–60`](../Edition/P/ExplicitBounds/R/ReductionToNormalizedCoprimeInputs.lean#L60-L67)), then $G(X,Y)=F(sY,rX)$, written `linearSubst2 0 s r 0 F`, and $(u,v)=(|y|,|x|)$.

Both cases discharge the conditions in the same way. `linearSubst_preserves_of_unimodular` (`w419824`, [`P.M69746:63–65`](../Edition/P/ExplicitBounds/U/UnimodularSubstitutionOfBinaryForms.lean#L69-L72)) keeps a form squarefree and homogeneous when $ae-bc=\pm1$; the determinant is $sr$ in the first case and $-sr$ in the second (lines 47–49 and 55–57). `coeffNorm_linearSubst_le` (`w292945`, [`P.M69746:204–205`](../Edition/P/ExplicitBounds/U/UnimodularSubstitutionOfBinaryForms.lean#L214-L215)) bounds the coefficient sum of the substituted form by $\max(|a|+|b|,\,|c|+|e|)^d\,L(F)$, and with $|s|=|r|=1$ that factor is $1$ (lines 50 and 58). Line 43 opens the coprimality certificate $\lambda x+\mu y=1$ (the Lean names are `a` and `b`); the pair $(\lambda s,\mu r)$ then certifies that $|x|$ and $|y|$ are coprime, because $\lambda s|x|+\mu r|y|=\lambda x+\mu y$ (lines 46 and 54, with the pair swapped in the second case). The value is unchanged because $s|x|=x$ and $r|y|=y$ (lines 51–52 and 59–60).

**The shear.** [`P.M11173:89–94`](../Edition/P/ExplicitBounds/R/ReductionToNormalizedCoprimeInputs.lean#L96-L101) applies the normalization to $(x,y)$ and then `exists_small_nonvanishing_negative_point` (`w043097`, [`P.M38082:62–63`](../Edition/P/Roth/B/BinaryFormDehomogenization.lean#L68-L69)), which gives a natural number $j$ with $1\le j\le d+1$ and $G(-j,1)\ne0$. Its proof ([`P.M38082:64–81`](../Edition/P/Roth/B/BinaryFormDehomogenization.lean#L70-L87)) passes to the one-variable polynomial `binaryFormDehomogenize G` (`w612610`, [`P.M38082:9–10`](../Edition/P/Roth/B/BinaryFormDehomogenization.lean#L15-L16)), which takes the value $G(t,1)$ at $t$, is nonzero and has degree at most $d$, so it cannot vanish at all of the $d+1$ distinct points $-1,\dots,-(d+1)$. The new form is `linearSubst2 (-j) 1 1 0 G`, which is $G'(A,B)=G(B-jA,\,A)$. Its determinant is $(-j)\cdot0-1\cdot1=-1$ (line 91, `Or.inr (by ring)`), and $G'(1,0)=G(-j,1)\ne0$ (`hShearedAtOneZeroNe`, lines 92–94).

**The new point is balanced.** In [`P.M11173:95–112`](../Edition/P/ExplicitBounds/R/ReductionToNormalizedCoprimeInputs.lean#L102-L119), $|x|\le v$ and $|y|\le v$ give $v>0$ (`hvPos`): if $v\le0$ then $x=y=0$, which `not_isCoprime_zero_zero` excludes. With $0\le u\le v$ and $1\le j\le d+1$,

$$
v\le u+jv\le(d+2)v
$$

(`hw` and `hw'`). If $\lambda u+\mu v=1$ then $(\mu-\lambda j)\,v+\lambda\,(u+jv)=1$, so $v$ and $u+jv$ are coprime (`hCoprime`). [`P.M11173:113–115`](../Edition/P/ExplicitBounds/R/ReductionToNormalizedCoprimeInputs.lean#L120-L122) checks the value: $G'(v,u+jv)=G((u+jv)-jv,\,v)=G(u,v)=F(x,y)$ (`hShearedValueEq`). So the point $(A,B)=(v,u+jv)$ meets every side condition of the balanced bound, and $\min(A,B)=v=M$ (`hShearedMinEqV`, [`P.M11173:136–137`](../Edition/P/ExplicitBounds/R/ReductionToNormalizedCoprimeInputs.lean#L143-L144), and `hHeightEq`, [`P.M11173:129–130`](../Edition/P/ExplicitBounds/R/ReductionToNormalizedCoprimeInputs.lean#L136-L137)).

**What the shear costs.** In [`P.M11173:119–128`](../Edition/P/ExplicitBounds/R/ReductionToNormalizedCoprimeInputs.lean#L126-L135) (`hShearedNormLe`), $\max(|-j|+|1|,\,|1|+|0|)=j+1\le d+2$ (`hmax`), so `coeffNorm_linearSubst_le` gives $L(G')\le(d+2)^dL(G)\le(d+2)^dL(F)$. `log_bound_transfer` (`w278640`, [`P.M11173:62–83`](../Edition/P/ExplicitBounds/R/ReductionToNormalizedCoprimeInputs.lean#L69-L90)) turns this into a statement about thresholds. For real $L\ge1$ and $L'>0$ with $L'\le(d+2)^dL$,

$$
(C+1)(d+2)^2(1+\log L)\le H\quad\Longrightarrow\quad C\,(1+\log L')\le H.
$$

Its steps are $\log L'\le d\log(d+2)+\log L$ (`hLogLe`, lines 66–68) and $\log(d+2)\le d+1$, from $\log t\le t-1$ (`hlg`, lines 69–71). Hence $1+\log L'\le1+d(d+1)+\log L\le(d+2)^2(1+\log L)$ (`hX`, line 77), using $1+d(d+1)\le(d+2)^2$ and $\log L\ge0$. The closing `calc` (lines 80–83) multiplies by $C$ and then enlarges $C$ to $C+1$, which is allowed because the other factor is nonnegative (`hSqNonneg`, line 78). The helpers enter here: $L=L(F)\ge1$ and $L'=L(G')>0$ are `hFNormGe` and `hTensorPos` ([`P.M11173:116–118`](../Edition/P/ExplicitBounds/R/ReductionToNormalizedCoprimeInputs.lean#L123-L125)), both from `one_le_coeffNorm`.

**Putting it together.** [`P.M11173:131–135`](../Edition/P/ExplicitBounds/R/ReductionToNormalizedCoprimeInputs.lean#L138-L142) rewrites the hypothesis on $(x,y)$ as $(C+1)(d+2)^2(1+\log L(F))\le\log v$: `hCastEq` unfolds `fullRangeConstant`, and `hHeightEq` replaces $M$ by $v$. [`P.M11173:138–141`](../Edition/P/ExplicitBounds/R/ReductionToNormalizedCoprimeInputs.lean#L145-L148) (`hC`) applies `log_bound_transfer` with $H=\log v$ and obtains $C\,(1+\log L(G'))\le\log\min(v,u+jv)$. [`P.M11173:142–146`](../Edition/P/ExplicitBounds/R/ReductionToNormalizedCoprimeInputs.lean#L149-L153) applies the balanced hypothesis `hPos` to $G'$ at $(v,u+jv)$ and supplies, in order, $v>0$, $u+jv>0$, coprimality, $v\le(d+2)(u+jv)$, $u+jv\le(d+2)v$, $G'(v,u+jv)\ne0$ and `hC`. The result is $(d-\kappa)\log\min(v,u+jv)<\log|G'(v,u+jv)|$. [`P.M11173:147–149`](../Edition/P/ExplicitBounds/R/ReductionToNormalizedCoprimeInputs.lean#L154-L156) rewrites the minimum as $v$ and the value as $F(x,y)$, removes the $-0$ of the slot $\beta$ from the goal (`sub_zero`), and rewrites $M$ as $v$ there; the goal is then this inequality.

**Where it is used.** The theorem is the argument `hS` of `binary_growth_of_prime_selection` (`w160844`, [`P.M02176:37–46`](../Edition/P/ExplicitBounds/B/BinaryGrowthAndRothBoundAssembly.lean#L43-L55)). There the family statement `CoprimeFormValueLogBoundFamily` (`w110591`, [`P.M10391:75–77`](../Edition/P/Roth/R/RothParameterStatements.lean#L81-L83)) has $\beta=1/(t+1)$. Line 45 of that module applies the theorem with exponent $\kappa+\beta$, and `binary_growth_shift_kappa` (`w684443`, [`P.M02176:20–26`](../Edition/P/ExplicitBounds/B/BinaryGrowthAndRothBoundAssembly.lean#L26-L32)) reads the resulting bound, whose slot is $0$, as the bound for $(\kappa,\beta)$. The bodies of `linearSubst_preserves_of_unimodular` and `coeffNorm_linearSubst_le` in `P.M69746` are cited here by statement only.

## Line-anchored passage translation: the nonvanishing witness package

<!-- passage-translation:start -->
The passage below is translated directly from the archive source. Every citation
`P.Mxxxxx:a–b` refers to lines `a–b` of the original obfuscated module in
project-11, recoverable byte-for-byte (SHA-256 checked against the source
inventory) with `python3 scripts/edition.py --restore project-11 P.Mxxxxx`.
No Lean build is claimed here. The verification is source-level. Renamed counterparts
live in the reading edition and are cited as `Edition/...lean:a–b`.

Step 3 above says that `w428036` supplies a polynomial in the null space with
nonzero evaluation once the weight inequalities hold. The citation
`P.M10391 48–62` spans definitions, not a proof. `w307991` is the nonvanishing
property itself, and `w428036` is a hypothesis package stating that the property
holds for all forms, points, primes and weights in range, after one excluded
integer `D` has been fixed. This passage unpacks those definitions and the
quantifier order. The proof that the package holds for suitable parameters is a
separate input, packaged with the parameter conditions in `w690265`
(`P.M10391:68–71`) and unpacked below. The later section
[Tracing the witness construction](#tracing-the-witness-construction-from-resultant-to-w428036)
follows the witness proof for the polynomial index bound with
`ThueSiegelAdmissibleChernoff`. The definition here uses the
exponential index bound.

### Identifier dictionary

| Symbol | Source anchor | Lean excerpt or abbreviated form | Mathematical meaning |
| --- | --- | --- | --- |
| `w428036` | `P.M10391:55–62` | `def w428036 (n d k K h e t₀ : ℕ) (κ : ℝ) : Prop := ∀ F, w000119 d F → w206100 F 1 0 ≠ 0 → ∃ D : ℤ, D ≠ 0 ∧ v023688 D ≤ k * (1 + Real.log (w859874 F)) ∧ ∀ x y, ... → ∀ p, ... → ∀ lam s τ, ... → w307991 p n k K h F x y τ (lam * ((1 + s) * (K + e) − κ * ((t₀ : ℝ) − 1))) (lam * (4 * h * (1 + s)))` | for each form, one excluded integer D, then the nonvanishing property for all points, primes and weights in range: reading name `RothNonvanishingHypothesis` |
| `w307991` | `P.M10391:48–53` | `∃ P ∈ null p (w080701.w702044 p) n k (fun j => aeval (w317477 p (fun _ : Fin 3 => n) (w080701.w702044 p)) (w192940 F j)) τ (w209927 γ₀ γ₁) (fun j f => w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (w793855 j f)) ^ w540466 K (3 * h) j f) 2, ev (w080701.w702044 p) (fun _ : Fin 3 => n) (w664217 p (w080701.w702044 p) (w041377 F x y)) P ≠ 0` | some polynomial in the null space, at weights τ and thresholds γ, has nonzero evaluation at the Witt graph point: reading name `RothAuxiliaryNonvanishingAtGraphPoint` |
| `w793855` | `P.M10391:36–38` | `def w793855 : ℕ → Fin 2 → MvPolynomial (Fin 3) ℤ \| 0 => ![X 1, 1] \| _ + 1 => ![X 0, X 1]` | the two coordinate pairs: (Y, 1) at index 0, and (X, Y) afterwards |
| `w540466` | `P.M10391:40–42` | `def w540466 (K g : ℕ) : ℕ → Fin 2 → ℕ \| 0 => ![K, 0] \| _ + 1 => ![g, g]` | their exponents: (K, 0) at index 0, and (g, g) afterwards, called with g = 3h |
| `w209927` | `P.M10391:44–46` | `def w209927 (γ₀ γ₁ : ℝ) : ℕ → ℝ \| 0 => γ₀ \| _ + 1 => γ₁` | the vanishing threshold selector: γ₀ at index 0, γ₁ at every successor index |
| `w000119` | `P.M21204:16–17` | `def w000119 (d : ℕ) (F : MvPolynomial (Fin 2) ℤ) : Prop := F.IsHomogeneous d ∧ Squarefree (MvPolynomial.map (Int.castRingHom ℚ) F)` | F is a squarefree homogeneous binary form of degree d over ℚ |
| `w206100` | `Edition/P/Roth/W/WeightedHomogeneousValueBounds.lean:17` | `def evalBinaryPoly (Φ : MvPolynomial (Fin 2) ℤ) (x y : ℤ) : ℤ := eval ![x, y] Φ` | evaluation of the binary form at (x, y) |
| `w192940` | `P.M05058:23–24` | `def w192940 (Φ : MvPolynomial (Fin 2) ℤ) : Unit → MvPolynomial (Fin 3) ℤ := fun _ => X 2 − rename (Fin.castSucc : Fin 2 → Fin 3) Φ` | the graph relation X₂ − F(X, Y): the third coordinate records the value |
| `w041377` | `P.M05058:28` | `def w041377 (Φ : MvPolynomial (Fin 2) ℤ) (x y : ℤ) : Fin 3 → ℤ := ![x, y, w206100 Φ x y]` | the graph point (x, y, F(x, y)) |
| `w859874` | `Edition/P/Roth/W/WeightedHomogeneousValueBounds.lean:19` | `def binaryPolyCoeffL1Norm (Φ : MvPolynomial (Fin 2) ℤ) : ℝ := ∑ m ∈ Φ.support, \|(Φ.coeff m : ℝ)\|` | the coefficient size L(F) of the form |
| `v023688` | `Edition/P/Roth/R/RothParameterStatements.lean:63` | `integerLogHeight D ≤ k * (1 + Real.log (binaryPolyCoeffL1Norm F))` | logarithmic size bound on the excluded integer D |
| `w053542` | `P.M10391:64–66` | `1 ≤ t₀ ∧ 1 ≤ h ∧ 4 ≤ K + e ∧ 0 < n ∧ n ≤ k ∧ 3 * h ≤ k ∧ K + e ≤ k ∧ 4 * (d + 2) ≤ k ∧ 0 ≤ κ ∧ κ * ((t₀ : ℝ) − 1) ≤ K + e + 1 ∧ (e : ℝ) + 1 + 4 * ((d : ℝ) + 2) / k ≤ κ * ((t₀ : ℝ) − 1)` | the parameter conditions under which the package is proved to exist |
| `w690265` | `P.M10391:68–71` | `def w690265 (adm : ℕ → ℕ → ℝ → Prop) : Prop := ∀ n d t, 2 ≤ n → 3 ≤ d → ∀ κ, adm n d κ → 1 / (t + 1) ≤ d − κ → ∃ K h e t₀, w053542 n d (w581183 n d t) K h e t₀ (κ + 1 / (t + 1)) ∧ w428036 n d (w581183 n d t) K h e t₀ (κ + 1 / (t + 1))` | for admissible parameters, some K, h, e, t₀ satisfy both the parameter conditions and the nonvanishing package at the increased κ: reading name `RothParametersExist` |

### The nonvanishing property (`P.M10391:48–53`)

Read `w307991` from the inside out. The relations fed to the null space are the
graph relation `w192940 F` (`P.M05058:23–24`), transported by `aeval` along the
Witt variables `w317477` at depth `n` over the ring `w080701.w702044 p`. The
weights are `τ : Fin 3 → ℝ`, one for each of the three coordinates of the graph
point. The thresholds are selected by `w209927 γ₀ γ₁`: the exceptional threshold
γ₀ governs index `0`, and γ₁ governs every successor index
(`P.M10391:44–46`).

The final `2` in [the witness condition](../Edition/P/Roth/R/RothParameterStatements.lean#L42-L59)
counts the steps in [the recursion defining `null`](../Edition/P/Arithmetic/A/ArithmeticConstraintAndVanishingData.lean#L91-L96)
(`P.M56484:82–86`). Starting with the zero subspace, the proof uses
`j = 0` with threshold γ₀ and then `j = 1` with threshold γ₁.
Each step adds a subspace defined by weight bounds and an intersection
`⨅ f` over the two entries of a pair. This tests the entries separately.
The first pair is `(X 1, 1)` with exponents `(K, 0)`. The second is
`(X 0, X 1)` with exponents `(3h, 3h)`.
In each case `wittFrobeniusSubstitution` (`w199037`) applies Witt Frobenius to
each entry before raising it to its specified power.

The conclusion asks for a polynomial `P` in this null space with
nonzero evaluation at the Witt-coordinate point over the graph point
`w041377 F x y = (x, y, F(x, y))` (`P.M05058:28`), via `w664217`.

Two features matter for step 3 above. First, the pairs evaluate to `(y, 1)` and
`(x, y)` at the graph point, which is the claim made in step 1 of the guide
from `P.M10391:36–42`. The condition `p ∤ x * y * D` makes both `x` and `y` units locally at `p`.
Coprimality alone would permit `p` to divide one of them. Second, the index `0` threshold γ₀ is allowed to differ from γ₁. That
separation is the whole reason the selector `w209927` exists.

### The hypothesis package (`P.M10391:55–62`)

`w428036` fixes the order in which everything is chosen:

1. **The form.** `F` is any homogeneous binary form of degree `d` that is squarefree over `ℚ`
   (`w000119`, `P.M21204:16–17`) with `F(1, 0) ≠ 0`.
2. **The excluded integer.** Next comes `D ≠ 0` with logarithmic size at most
   `k * (1 + log L(F))`. Everything after this point may depend on `D`, and the
   prime is required not to divide `x * y * D`. In step 2 of the guide, `D` is
   the integer supplied by the auxiliary construction, and the selection rule
   `P.M56484 90–101` chooses `p > k` avoiding `x * y * D`.
3. **The point.** Any positive coprime `x, y` with `F(x, y) ≠ 0`.
4. **The prime.** Any prime `p > k` with `p ∤ x * y * D`. The quantifier over
   polynomials in `w307991` comes after the choice of `p`, as step 2 stresses.
5. **The weights.** For `lam ≥ 0` and `s ≥ 0`, the
   [three weight intervals](../Edition/P/Roth/R/RothParameterStatements.lean#L61-L68)
   are `0 ≤ τ 0 ≤ (1 + s) * lam`, `0 ≤ τ 1 ≤ (1 + s) * lam` and
   `0 ≤ τ 2 ≤ (d * (1 + s) − κ) * lam`. The third coordinate records the
   value `F(x, y)`. A hypothetical small value of the form lets the proof
   lower this weight ceiling by `κ * lam` from `d * (1 + s) * lam`.

The thresholds fed into `w307991` are
`γ₀ = lam * ((1 + s) * (K + e) − κ * (t₀ − 1))` at index `0` and
`γ₁ = lam * (4 * h * (1 + s))` at successor indices. So the exceptional pair
`(y, 1)` is controlled at the scale set by `K + e`, discounted by
`κ * (t₀ − 1)`, while the pair `(x, y)` is controlled at the scale set by `4h`.
The parameter conditions `w053542` (`P.M10391:64–66`) keep these scales in the
range where the later proof operates. In particular `3h ≤ k`, `K + e ≤ k`, and
`κ * (t₀ − 1)` lies between `(e : ℝ) + 1 + 4(d + 2)/k` and `K + e + 1`.

### The parameter existence statement (`P.M10391:68–71`)

The archive defines `w690265` as the following proposition, named
[`RothParametersExist`](../Edition/P/Roth/R/RothParameterStatements.lean#L74-L77) in the reading edition.
The admissibility predicate `adm` is a parameter of the definition.
For all natural numbers `n, d, t` satisfying `2 ≤ n` and `3 ≤ d`, a real `κ` with `adm n d κ`, and
`1 / (t + 1) ≤ d − κ`, it asks for natural numbers `K, h, e, t₀` such
that the parameter conditions `w053542` and the nonvanishing package
`w428036` both hold. Two choices are fixed before `K, h, e, t₀` are
chosen. The index bound is `k = w581183 n d t`, read as
[`rothIndexBound`](../Edition/P/Roth/R/RothParameterStatements.lean#L14-L22),
and `κ` is increased to `κ + 1 / (t + 1)` in both conclusions.
One specialization sets `adm` to `ThueSiegelAdmissible`, the
Thue–Siegel admissibility predicate
([`ThueSiegelRothParametersExist`](../Edition/P/Roth/R/RothParameterStatements.lean#L79)).

### The use site (`P.M07083:233–247`)

Each weight is the logarithmic height of a coordinate divided by the
positive scale `J`. This gives [all three lower bounds](../Edition/P/ExplicitBounds/P/PrimeSelectionToBalancedGrowth.lean#L151-L156)
in item 5 (`P.M07083:144–148`). The [final application](../Edition/P/ExplicitBounds/P/PrimeSelectionToBalancedGrowth.lean#L243-L258)
proves the upper bounds at `P.M07083:233–244` and passes each one
alongside its lower bound at lines 245–246. This gives
`⟨P, hP, hAuxEvaluationNe⟩`, a polynomial in the null space together with
a proof that its value at the graph point is nonzero. Earlier,
[`hAllNullEvaluationsZero`](../Edition/P/ExplicitBounds/P/PrimeSelectionToBalancedGrowth.lean#L185-L188)
established that every polynomial in the same space evaluates to zero there.
The last line applies the two facts to the **same** `P` and membership proof `hP`.

```lean
exact hAuxEvaluationNe (hAllNullEvaluationsZero P hP)
```

In the original file, `w307406` supplies vanishing at `P.M07083:177`.
The nonvanishing proof is `w407867` and the contradiction is at line 247.

### Upstream results used here

This translation verifies every cited line above directly from the recovered
source, but the following inputs are used as black boxes at the cited call
sites. Their own proofs were not inspected here:

- The proof that `w428036` holds for suitable parameters, in the
  literal exponential-index form `w690265` (`P.M10391:68–71`).
  The statement itself is unpacked above. The later tracing section
  traces the proof with `polynomialRothIndexBound` and
  `ThueSiegelAdmissibleChernoff`. Both forms ask for `∃ K h e t₀, w053542 ∧ w428036`
  at `κ + 1 / (t + 1)`, but the bound in the present
  statement is `k = w581183 n d t`.
- The Witt substitution machinery is traced here. The Witt variables
  `w317477` give, for each coordinate `l`, the Witt vector whose `j`-th
  coefficient is the coordinate variable `X (l, j)` when `j < dep l`, and
  `0` past the depth
  ([`wittVariables`](../Edition/P/CoordinateModels/W/WittPolynomialCoreDefinitions.lean#L72-L74),
  `P.M36453`). At depth `n` in all three coordinates, the graph relation is
  therefore read in the Witt coefficients below depth `n` in each
  coordinate. Coefficients at or past the depth vanish by
  definition.
- The Frobenius substitution `w199037` is the algebra map sending each
  variable `X l` to the zeroth Witt coefficient of that coordinate, raised
  to `p ^ (dep l - 1)`
  ([`wittFrobeniusSubstitution`](../Edition/P/CoordinateModels/F/FrobeniusDescentForWittPolynomials.lean#L24-L26),
  `P.M58801`). When `1 ≤ dep l` for every `l`, the [image of `X l`](../Edition/P/CoordinateModels/F/FrobeniusDescentForWittPolynomials.lean#L47-L48) is `X (l, 0)` raised to that
  power. Under that same hypothesis, a homogeneous polynomial of degree `δ` lands in
  `exactWeight p dep K 1 δ`
  ([`homogeneous_lift_exactWeight`](../Edition/P/CoordinateModels/F/FrobeniusDescentForWittPolynomials.lean#L71-L76)).
  That weight fact is why the pair entries can be tested at the stated
  thresholds.
- The integer point `w664217` sends each integer coordinate `y l` to its
  image in the Witt vectors over the coefficient ring
  ([`integerWittPoint`](../Edition/P/CoordinateModels/W/WittPolynomialCoreDefinitions.lean#L92-L93),
  `P.M36453`). Evaluation then reads the Witt coefficients of
  `(x, y, F(x, y))`. The ring `w080701.w702044 p` itself stays at its type
  here. Its construction is not traced in this passage.
- The universal vanishing component `w307406` at `P.M07083:177`, used at line
  247. Step 2 above already traces its prime selection. Its proof is not read
  here beyond the call site.
<!-- passage-translation:end -->

## Tracing the witness construction: from resultant to `w428036`

The passage above unpacks the *statement* `w428036` and leaves its proof un-traced. This section follows that proof in project-11.
The chain has four stages: a resultant produces an excluded integer `D`; squarefree reduction modulo `p ∤ D` lifts to separated
Witt linear factors; separated factors give ideal bounds for their product; and a counted auxiliary polynomial, shifted by Witt
derivatives, becomes the polynomial in the `null` space whose value at `(x, y, F(x, y))` is nonzero. Every citation below gives
the original project-11 range `P.Mxxxxx:a–b` and a reading-edition link.

### 1. Good reduction via Sylvester resultants (`P.M30137`, `P.M85093`)

For `d ≥ 1` write the homogeneous binary form `F` as `P = finSuccEquiv ℤ 1 F`,
a polynomial in `X` with coefficients in `ℤ[Y]`. Its coefficient of `X^k` is
weighted homogeneous of degree `d − k` for the weight `1` on the remaining variable
([`fin_succ_coeff_weighted_homogeneous`](../Edition/P/ExplicitBounds/B/BinaryFormResultantHomogeneity.lean#L32-L41),
`P.M30137:26–35`), and its coefficient of `X^d` is the constant `F(1, 0)`
([`P.M30137:47–61`](../Edition/P/ExplicitBounds/B/BinaryFormResultantHomogeneity.lean#L53-L67)
and [`eval_one_zero_eq_top_coeff`](../Edition/P/ExplicitBounds/B/BinaryFormResultantHomogeneity.lean#L69-L70), `P.M30137:63–64`).
Differentiation drops the weighted degree by one
([`derivative_coeff_weighted_homogeneous`](../Edition/P/ExplicitBounds/B/BinaryFormResultantHomogeneity.lean#L113-L125),
`P.M30137:107–119`).

Sylvester entries inherit these weights
([`sylvester_entry_weighted_homogeneous`](../Edition/P/ExplicitBounds/B/BinaryFormResultantHomogeneity.lean#L127-L149),
`P.M30137:121–143`), and a determinant of weighted-homogeneous entries is weighted homogeneous of the summed column weight minus
the row indices
([`det_weighted_homogeneous_of_entries`](../Edition/P/ExplicitBounds/B/BinaryFormResultantHomogeneity.lean#L151-L172),
`P.M30137:145–166`). Two other lemmas give nonvanishing. Over a domain of
characteristic zero, a squarefree polynomial and its derivative have no common
prime factor of positive degree (`squarefree_derivative_no_common_prime`,
[`P.M30137:214–232`](../Edition/P/ExplicitBounds/B/BinaryFormResultantHomogeneity.lean#L220-L238)). Over a unique
factorization domain, if `f ≠ 0` has no positive-degree prime factor in common
with `g`, then `resultant f g ≠ 0`
([`resultant_ne_zero_of_no_common_prime`](../Edition/P/ExplicitBounds/B/BinaryFormResultantHomogeneity.lean#L240-L297),
`P.M30137:234–291`). The latter proof passes to the fraction ring (`P.M30137:241–249` in the same range) and clears denominators
by integer normalization (`P.M30137:269–283`).

The determinant step is a permutation expansion. Each entry in column `j`
has weight `c j` minus its row index
([`det_weighted_homogeneous_of_entries`](../Edition/P/ExplicitBounds/B/BinaryFormResultantHomogeneity.lean#L151-L172),
`P.M30137:145–166`). A permutation term picks one entry from each column.
Its weight is the sum of the column weights minus the sum of the row
indices. The permutation only reorders the row indices, so that second sum
never changes. Every term has the same weight. Signs do not affect weight,
and a sum of equal-weight terms keeps that weight.

The squarefree step writes `f = h·q` and differentiates the product
([`squarefree_derivative_no_common_prime`](../Edition/P/ExplicitBounds/B/BinaryFormResultantHomogeneity.lean#L220-L238),
`P.M30137:214–232`). The term `h·q′` is already divisible by `h`. So `h`
dividing `f′` forces `h` to divide `h′·q`. Primality leaves two cases. If
`h` divides `h′`, degrees clash. In characteristic zero the derivative of
a positive-degree polynomial has degree exactly one less
([`nat_degree_derivative_eq_sub_one`](../Edition/P/ExplicitBounds/B/BinaryFormResultantHomogeneity.lean#L174-L185),
`P.M30137:168–179`), and `h′` is nonzero. If `h` divides `q`, then `h²`
divides `f`, against squarefreeness.

The resultant step argues by contradiction over the fraction ring
([`resultant_ne_zero_of_no_common_prime`](../Edition/P/ExplicitBounds/B/BinaryFormResultantHomogeneity.lean#L240-L297),
`P.M30137:234–291`). A vanishing resultant gives a common divisor `d` of
the images of `f` and `g` there. The divisor is not a unit, so it has
positive degree. Writing `f = d·a′` and `g = d·b′` gives `g·a′ = f·b′`,
with `a′` of smaller degree than `f`. Integer normalization clears the
denominators in `a′` and `b′` without changing degrees. The identity then
holds over the original ring, with the multiplier of `g` still of smaller
degree than `f`.

That last inequality is ruled out prime factor by prime factor
([`degree_le_of_no_common_prime`](../Edition/P/ExplicitBounds/B/BinaryFormResultantHomogeneity.lean#L186-L218),
`P.M30137:180–212`). Induction on the prime factorization of `f` handles a
unit at once. For `f = a·q` with `q` prime, `q` divides one side of
`g·A = f·C′`. If `q` divides `g` and has positive degree, the exclusion
hypothesis fires. A degree-zero `q` cancels and the induction hypothesis
applies. If `q` divides `A`, both sides cancel `q` and the degree bound
gains `q.natDegree` on each side. So `f` has degree at most the multiplier degree,
against the strict inequality above.

Library facts below these proofs stay cited by statement: weighted
homogeneity of products and sums, the vanishing resultant criterion over a
field, and integer normalization.

Apply this to `P` and its derivative over `ℚ[Y]`. Squarefreeness over `ℚ` transfers through `finSuccEquiv`; the degree is exactly `d`
because the top coefficient is `F(1, 0) ≠ 0`, and the derivative then has degree `d − 1`
([`resultant_derivative_ne_zero_of_squarefree`](../Edition/P/ExplicitBounds/G/GoodReductionViaResultants.lean#L31-L44),
`P.M85093:25–38`, and [`P.M85093:45–61`](../Edition/P/ExplicitBounds/G/GoodReductionViaResultants.lean#L51-L67)). Thus the
resultant of `P` and its derivative with respect to `X` is nonzero in `ℤ[Y]`.

Weighted homogeneity in `Y` forces that resultant to be a single monomial.
Its value at `Y = 1` is its unique nonzero coefficient, indexed by `m₀`
([`resultant_eval_one_eq_single_coeff`](../Edition/P/ExplicitBounds/G/GoodReductionViaResultants.lean#L131-L139),
`P.M85093:125–133`). The excluded integer is

$$
D = F(1,0)\cdot(\text{resultant }P\,P')_{m_0}.
$$

Its size is controlled by the Sylvester determinant bound $|\operatorname{resultant} f\,g| \le (m+n)!\,B^{m+n}$ when all
coefficients have absolute value at most `B` ([`abs_resultant_le`](../Edition/P/ExplicitBounds/G/GoodReductionViaResultants.lean#L158-L166),
`P.M85093:152–160`), by a factorial estimate $\log(AC) \le (2d)^3(1+\log L)$
for $N\le2d$, $1\le A\le L$ and $1\le C\le N!(dL)^N$
([`log_mul_le_of_factorial_bound`](../Edition/P/ExplicitBounds/G/GoodReductionViaResultants.lean#L168-L201), `P.M85093:162–195`),
and by assembling the coefficient bounds for `P` and `P'`: `integerLogHeight D ≤ (2d)^3 * (1 + log L(F))`
([`log_height_discriminant_le`](../Edition/P/ExplicitBounds/G/GoodReductionViaResultants.lean#L203-L249), `P.M85093:197–243`). So
`log |D|` is bounded above by a linear function of `1 + log L(F)`, with the explicit constant `(2d)^3`.

Now let `p ∤ D`. Then `p ∤ F(1, 0)` and the resultant coefficient is also nonzero modulo `p`. The Bézout identity `A·Q + B·Q' =
C(resultant Q Q')` (`P.M85093:88–90` in
[`squarefree_map_of_resultant_ne_zero`](../Edition/P/ExplicitBounds/G/GoodReductionViaResultants.lean#L76-L96), `P.M85093:70–90`)
applies to the reduction `Q` of `P`. If `H² ∣ Q`, then `H` divides both `Q` and `Q′`,
so `H` divides the nonzero resultant, which is constant in `X`. Thus `H` has degree
zero in `X` and divides the unit leading coefficient `ψ(F(1, 0))`. Hence `H` is a
unit and `F mod p` is squarefree
([`P.M85093:91–120`](../Edition/P/ExplicitBounds/G/GoodReductionViaResultants.lean#L97-L126)). Packaged:
([`squarefree_mod_p_of_not_dvd`](../Edition/P/ExplicitBounds/G/GoodReductionViaResultants.lean#L251-L262), `P.M85093:245–256`) and
finally ([`good_reduction_holds`](../Edition/P/ExplicitBounds/G/GoodReductionViaResultants.lean#L267-L287), `P.M85093:261–281`),
proving `goodReductionStatement` ([`P.M75506:38–42`](../Edition/P/ExplicitBounds/R/RothMethodComponentStatements.lean#L46-L51)):
for a homogeneous `F` of degree `d ≥ 1`, squarefree over `ℚ` with `F(1, 0) ≠ 0`,
there is a nonzero `D` with `integerLogHeight D ≤ (2d)^3 * (1 + log L(F))` such that
every prime `p ∤ D` satisfies `p ∤ F(1, 0)` and `F mod p` squarefree.

### 2. Witt-adic Hensel lifting and linear factorization (`P.M95651`, `P.M29167`, `P.M42982`, `P.M36574`)

Fix such a prime `p` and set $k=\overline{\mathbb F}_p$. This field is perfect
and algebraically closed. In `W(k)`, divisibility by `p^n` is vanishing of the first `n` Witt coefficients
([`p_pow_dvd_iff_coeff_zero3`](../Edition/P/ExplicitBounds/W/WittAdicCompletenessAndRootLifting.lean#L37-L54), `P.M95651:32–49`).
Hence `W(k)` is complete for the `(p)`-adic topology: the precision clause builds a Witt vector coefficientwise from a coherent
sequence `f(i+1)` ([`witt_is_adic_complete`](../Edition/P/ExplicitBounds/W/WittAdicCompletenessAndRootLifting.lean#L88-L98),
`P.M95651:83–93`). A Henselian ring then lifts simple roots: if `f` has unit leading coefficient and `a ∈ k` is a root of `f mod
p` with nonzero derivative, there is `ρ` with `f(ρ) = 0` and `ρ₀ = a`
([`exists_witt_root_of_simple_root2`](../Edition/P/ExplicitBounds/W/WittAdicCompletenessAndRootLifting.lean#L100-L115),
`P.M95651:95–110`; the scaled-monic Hensel application is at
[`P.M95651:112–134`](../Edition/P/ExplicitBounds/W/WittAdicCompletenessAndRootLifting.lean#L117-L139) in the same theorem).

Dehomogenize by `F(X, 1)` ([`dehomogenizeBinary`](../Edition/P/ExplicitBounds/B/BinaryFormDehomogenizationPart2.lean#L15-L16),
`P.M29167:9–10`). Homogeneous forms recover from their dehomogenization by homogenizing, coefficients are the corresponding binary
coefficients ([`dehomogenize_binary_coeff`](../Edition/P/ExplicitBounds/B/BinaryFormDehomogenizationPart2.lean#L38-L46),
`P.M29167:32–40`), and squarefreeness is preserved, by homogenizing a squared factor of the dehomogenization
([`squarefree_dehomogenize_binary`](../Edition/P/ExplicitBounds/B/BinaryFormDehomogenizationPart2.lean#L90-L115),
`P.M29167:84–109`).

The factorization theorem is
([`exists_separated_witt_linear_factors`](../Edition/P/ExplicitBounds/S/SquarefreeBinaryWittFactorization.lean#L16-L22),
`P.M42982:11–17`): the `W`-lift of `F` is a product of `d` linear forms `C(α_i)·X₀ + C(β_i)·X₁`, every `(α_i)₀ ≠ 0`, and for `i ≠
j` the determinant `(α_i·β_j − α_j·β_i)₀ ≠ 0`. The proof reduces `F(X, 1)` modulo `p`: it is squarefree of degree `d` with nonzero
top coefficient, hence separable with `d` distinct roots `r_i`, each with nonzero derivative
([`P.M42982:33–46`](../Edition/P/ExplicitBounds/S/SquarefreeBinaryWittFactorization.lean#L39-L53) and
[`P.M42982:48–68`](../Edition/P/ExplicitBounds/S/SquarefreeBinaryWittFactorization.lean#L55-L75)). It then lifts the polynomial to
`W`, whose leading coefficient `F(1, 0)` is a unit, lifts each `r_i` by §2's Hensel lemma, and counts roots: the `d` distinct
lifts exhaust the root multiset, giving `liftPoly = C(coeff_d) · ∏ (X − C(ρ_i))`
([`P.M42982:69–92`](../Edition/P/ExplicitBounds/S/SquarefreeBinaryWittFactorization.lean#L76-L99) and
[`P.M42982:93–111`](../Edition/P/ExplicitBounds/S/SquarefreeBinaryWittFactorization.lean#L100-L118)). Normalizing one factor's `α`
to carry `coeff_d` and the rest to `1` keeps every `(α_i)₀ ≠ 0`
([`P.M42982:112–125`](../Edition/P/ExplicitBounds/S/SquarefreeBinaryWittFactorization.lean#L119-L132)). Homogenizing the
one-variable factorization gives the binary product; the determinant is `α_i·α_j·(ρ_i − ρ_j)`, whose zeroth coefficient is nonzero
because the `r_i` are distinct
([`P.M42982:126–148`](../Edition/P/ExplicitBounds/S/SquarefreeBinaryWittFactorization.lean#L133-L155)).

At finite depth `n` this becomes the statement consumed later
([`binary_witt_factorization_at_depth`](../Edition/P/ExplicitBounds/B/BinaryWittFactorizationAtFiniteDepth.lean#L14-L31),
`P.M36574:9–25`): `(wittEvalForm p n F).coeff j` equals `(∏ i, linearWittForm p n (α_i) (β_i)).coeff j` for `j < n`, with
`(α_i)₀ ≠ 0` (via `Or.inl`) and pairwise separated determinants. This is `wittFactorizationStatement`
([`P.M75506:44–51`](../Edition/P/ExplicitBounds/R/RothMethodComponentStatements.lean#L53-L60)).

### 3. Separated Witt factor ideal estimates (`P.M41817`, `P.M53972`, `P.M47548`)

The next stage transfers one-factor ideal membership to the product. Give the `(slot, level)` coordinates of `wittMul` the weight
`p^level` on one slot and `0` on the other
([`slotWeight`](../Edition/P/ExplicitBounds/W/WittMultiplicationLeadingCoordinate.lean#L16), `P.M41817:11`). By induction on the
ghost-sum recursion, the `j`-th Witt multiplication polynomial is weighted homogeneous of weight `p^j`
([`is_weighted_homogeneous_witt_mul`](../Edition/P/ExplicitBounds/W/WittMultiplicationLeadingCoordinate.lean#L51-L86),
`P.M41817:46–81`); in particular a monomial using the left coordinate at level `i` with exponent `e` forces `e·p^i ≤ p^j`
([`left_exponent_mul_pow_le`](../Edition/P/ExplicitBounds/W/WittMultiplicationLeadingCoordinate.lean#L94-L101), `P.M41817:89–96`).
Monomials using the left `j`-th coordinate use it exactly once and no other left coordinate
([`eval_monomial_factor_left_coeff`](../Edition/P/ExplicitBounds/W/WittMultiplicationLeadingCoordinate.lean#L122-L147),
`P.M41817:117–142`), while lower monomials vanish when the first `j` coefficients of the left factor vanish
([`eval_lower_monomial_eq_zero`](../Edition/P/ExplicitBounds/W/WittMultiplicationLeadingCoordinate.lean#L169-L189),
`P.M41817:164–184`). Testing against `V^j(1)` isolates the leading term:

$$
(l\cdot U)_j = l_j\cdot (U_0)^{p^j} + \text{(lower terms in }l_0,\dots,l_{j-1}),
$$

([`coeff_mul_eq_leading_add_sum`](../Edition/P/ExplicitBounds/W/WittMultiplicationLeadingCoordinate.lean#L217-L243),
`P.M41817:212–238`).

Define the weighted coefficient ideal of a Witt vector `f` at weight `w` as the span of its coefficient monomials of
`wittMonomialDegree ≥ w` ([`weightedCoeffIdeal`](../Edition/P/ExplicitBounds/W/WeightedWittCoefficientIdeals.lean#L22-L23),
`P.M53972:17–18`). A product of two elements in these ideals lies in the ideal at the sum of their weights
([`mul_mem_weighted_coeff_ideal`](../Edition/P/ExplicitBounds/W/WeightedWittCoefficientIdeals.lean#L59-L74), `P.M53972:54–69`).
For `n ≥ 1` and natural `t`, the approximation ideal at threshold `t` equals the
weighted coefficient ideal at `t·p^(n−1)`. They are spanned by the
same monomials, after rescaling `indexWeight` by `p^(n−1)`
([`weight_ideal_eq_weighted_coeff_ideal`](../Edition/P/ExplicitBounds/W/WeightedWittCoefficientIdeals.lean#L110-L161),
`P.M53972:105–156`). Induction on `j` using the leading-term formula shows `(U_0)^{(j+1)p^j}·l_j` lies in the product ideal
([`coeff_zero_pow_mul_coeff_mem_product`](../Edition/P/ExplicitBounds/W/WeightedWittCoefficientIdeals.lean#L168-L217),
`P.M53972:163–212`), and extending from coefficients to all monomials of `Q`, splitting each monomial index into a sub-index of
weight in `[t·p^(n−1), t·p^(n−1) + p^(n−1))`, gives the transfer lemma:

> if `Q ∈ weightedCoeffIdeal n l (t·p^(n−1))`, then
> `(U_0)^(n·p^(n−1)·(t+1))·Q ∈ weightedCoeffIdeal n (l·U) (t·p^(n−1))`

([`coeff_zero_pow_mul_mem_product_ideal`](../Edition/P/ExplicitBounds/W/WeightedWittCoefficientIdeals.lean#L247-L302),
`P.M53972:242–297`).

Separation enters through determinants. If all pairwise products `v_i·v_k` (`i ≠ k`) lie in an ideal of weight `N`, then any
monomial `∏ v_i^(e_i)` with `2s ≤ Σe_i` and each `e_i + s ≤ Σe_i` lies in weight `s·N`
([`mixed_prod_mem_weighted_coeff_ideal`](../Edition/P/ExplicitBounds/S/SeparatedWittFactorIdealEstimates.lean#L18-L21),
`P.M47548:13–16`). Also, for separated linear forms `L_k = a_k·x + b_k·y`, the power `y^(|s|−1)` lies in the span of the
omitted-factor products `∏_{k≠i} L_k`: when adjoining `c` to a nonempty set `s`, multiply
`(a_i·b_c − a_c·b_i)·y = a_i·L_c − a_c·L_i` by `∏_{k∈s, k≠i} L_k` and divide
by the nonzero determinant. The two terms now omit `i` and `c` respectively
([`pow_mem_span_omitted_linear_products`](../Edition/P/ExplicitBounds/S/SeparatedWittFactorIdealEstimates.lean#L108-L113),
`P.M47548:103–108`, key identity at
[`P.M47548:129–151`](../Edition/P/ExplicitBounds/S/SeparatedWittFactorIdealEstimates.lean#L134-L156)).

For `n,d ≥ 1`, fix `Q` of exact weight in every factor ideal at `t`.
For the `d` separated factors `l_i` of §2, put `U_i = ∏_{k≠i} l_k`, and `u_i = (U_i)₀`. Transfer along `l_i·U_i = ∏ l_k` shows
`(u_i)^(n·p^(n−1)·(t+1))·Q` is in the product ideal whenever `Q` is in the `i`-th factor ideal, and pairwise `(u_i·u_k)^(p^(n−1))`
is in the product ideal at weight `p^(n−1)`, since `U_i·U_k` is the full product times factors
([`P.M47548:166–201`](../Edition/P/ExplicitBounds/S/SeparatedWittFactorIdealEstimates.lean#L171-L207)). The zeroth coefficients
`(l_i)₀` are the separated linear forms in the two level-`0` variables, their determinants are nonzero
([`P.M47548:215–240`](../Edition/P/ExplicitBounds/S/SeparatedWittFactorIdealEstimates.lean#L224-L253)), so the omitted-product
span gives `(Frob X₁)^(d−1) = Σ_i r_i^(p^(n−1))·u_i^(p^(n−1))` (same range). Raising to `(n+2)(t+1)` and expanding, each monomial
`∏(u_i^(p^(n−1)))^(e_i)` with `Σe_i = (n+2)(t+1)` either has some `e_i ≥ n(t+1)`, in which case the transfer lemma applies to that
factor, or all `e_i < n(t+1)`, in which case the mixed-product lemma applies with `s = t`. Hence `(Frob X₁)^((d−1)(n+2)(t+1))·Q`
is in the product approximation ideal at `t`
([`P.M47548:241–279`](../Edition/P/ExplicitBounds/S/SeparatedWittFactorIdealEstimates.lean#L254-L292)), which is
`productVanishingStatement` ([`P.M75506:68–76`](../Edition/P/ExplicitBounds/R/RothMethodComponentStatements.lean#L78-L86)).

### 4. Counting, derivative shift, assembly (`P.M49390`, `P.M06143`, `P.M48899`, `P.M09670`, `P.M22246`, `P.M22415`)

**The auxiliary polynomial.** Index sets are `indicesOfExactWeight p n e = {a | indexWeight p 1 a = e}` and the low first-slot
subset `exactWeightIndicesFirstSlotLt p n e ν`
([`P.M49390:10–14`](../Edition/P/ExplicitBounds/W/WittIndexCountingAndEmbeddingCriteria.lean#L15-L20)). The embedding criterion
asks for an algebra map `σ` that is injective, preserves exact weight, and carries the first-variable approximation ideal at `ν`
into the ideal of a linear Witt form `α·X₀ + β·X₁`, for every `α, β` not both zero at level `0`
([`InjectiveCoordinateChange`](../Edition/P/ExplicitBounds/W/WittIndexCountingAndEmbeddingCriteria.lean#L22-L34),
`P.M49390:16–25`). It is supplied by a Witt matrix pullback: if `IsUnit B.det`, `matrixPullback B` is injective
([`P.M06143:111–118`](../Edition/P/ExplicitBounds/W/WittLinearFormEmbeddingByMatrices.lean#L126-L133)); it preserves exact weight
because Witt coordinates pull back to weighted homogeneous polynomials of the same weight
([`P.M06143:143–151`](../Edition/P/ExplicitBounds/W/WittLinearFormEmbeddingByMatrices.lean#L158-L167)); and it carries the
first-variable ideal to the linear-form ideal, since the zeroth row of `B` is that linear form
([`P.M06143:167–181`](../Edition/P/ExplicitBounds/W/WittLinearFormEmbeddingByMatrices.lean#L186-L204)). Taking `B = !![α, β; 0,
1]` (determinant `α`) or `!![α, β; 1, 0]` (determinant `−β`) according to which of `(α)₀, (β)₀` is nonzero proves the criterion
([`exists_injective_coordinate_change`](../Edition/P/ExplicitBounds/W/WittLinearFormEmbeddingByMatrices.lean#L208-L221),
`P.M06143:185–198`).

For each `σ_i`, let `U_i` be the image of the span of the exact-weight
monomials of first-slot weight `≥ ν`. Each `U_i` has the same finrank
as that monomial space, and lies in the `i`-th linear approximation ideal
([`P.M48899:117–129`](../Edition/P/ExplicitBounds/A/AuxiliaryPolynomialByDimensionCount.lean#L131-L144)). A finrank induction over
subsets of factors shows the exact-weight space has finrank at most the intersection's finrank plus `|s|·(#low-slot indices)`; if
`d·(#low) < (#exact)`, the intersection of the exact-weight space with all `U_i` is nonzero
([`P.M48899:130–163`](../Edition/P/ExplicitBounds/A/AuxiliaryPolynomialByDimensionCount.lean#L145-L178)). Any nonzero `Q` there is
a nonzero exact-weight-`e` polynomial in every linear-form ideal at `ν` — `existsAuxPolynomial`
([`P.M75506:52–57`](../Edition/P/ExplicitBounds/R/RothMethodComponentStatements.lean#L61-L67)) — and
([`aux_exists_of_count`](../Edition/P/ExplicitBounds/A/AuxiliaryPolynomialByDimensionCount.lean#L180-L187), `P.M48899:165–172`)
reduces this to the counting inequality.

The counting inequality is proved by tilting. Split off the base index `(1, 0)`; the remaining `2n−1` indices carry tilted weights
`(1 + lam·1_{first slot})·coordWeight`
([`tiltedWeight`](../Edition/P/ExplicitBounds/L/LatticePointCountingForAuxiliary.lean#L80-L86), `P.M09670:74–80`). Restricted to
non-base indices, an exact-weight index has tilted weight `indexWeight₁(a) − a(base)·coordWeight(base) + lam·indexWeight_first(a)`
([`weight_restrictNonbase`](../Edition/P/ExplicitBounds/L/LatticePointCountingForAuxiliary.lean#L95-L108), `P.M09670:89–102`), so
low-first-slot indices inject into tilted-weight vectors bounded by `e + lam·ν`, counted by the volume bound
([`ncard_lowSlot_le`](../Edition/P/ExplicitBounds/L/LatticePointCountingForAuxiliary.lean#L178-L207), `P.M09670:172–201`).
Conversely, a non-base vector of untilted weight strictly below `e` can be completed
by the required base exponent to give an exact-weight index
([`indexWeight_completeIndex`](../Edition/P/ExplicitBounds/L/LatticePointCountingForAuxiliary.lean#L226-L255),
`P.M09670:220–249`), and volume gives the lower bound `e^(2n−1) / ((2n−1)!·∏coordWeight) ≤ #(exact)`
([`ncard_exactWeight_ge`](../Edition/P/ExplicitBounds/L/LatticePointCountingForAuxiliary.lean#L257-L268), `P.M09670:251–262`).
For `n ≥ 1`, `e > 0` and `lam ≥ 0` the volume comparison uses exponent `2n−1`.
Since `e + lam·ν + 2(2 + lam) ≥ e`, it suffices to assume `d·(e + lam·ν + 2(2 + lam))^(2n) < (1 +
lam)^n · e^(2n)` ([`count_comparison_of_params`](../Edition/P/ExplicitBounds/L/LatticePointCountingForAuxiliary.lean#L270-L308),
`P.M09670:264–302`), packaged as `auxExistenceCountingStatement` by
([`aux_existence_counting_holds`](../Edition/P/ExplicitBounds/L/LatticePointCountingForAuxiliary.lean#L312-L314),
`P.M09670:306–308`).

**Derivative shift.** Witt derivatives lose index weight, no more: if `Q` is in the linear-form approximation ideal at `ν` and
`indexWeight I ≤ c`, then `D I Q` is in the ideal at `ν − c`
([`derivativeLossStatement`](../Edition/P/ExplicitBounds/R/RothMethodComponentStatements.lean#L88-L95), `P.M75506:78–83`). The
proof pulls `Q` back by Witt addition, where every monomial of weighted degree `≥ ν` lands in the coefficientwise filtration at
`ν` ([`additionPullback_eval_mem`](../Edition/P/ExplicitBounds/A/ApproximationIdealFiltrationAndDerivatives.lean#L299-L328),
`P.M22246:260–287`), then reads off `D I Q` as a coefficient of the addition pullback
(`diff_eq_coeff_addition_pullback`), so the threshold drops
by at most `indexWeight I ≤ c`
([`derivative_loss_holds`](../Edition/P/ExplicitBounds/A/ApproximationIdealFiltrationAndDerivatives.lean#L331-L354),
`P.M22246:290–312`).

**Nonvanishing of the certificate.** At positive depth the zeroth Witt coordinates are the images of
the integers in the residue field
([`eval_witt_variable_zero_at_integer`](../Edition/P/ExplicitBounds/I/IntegerWittProductNonvanishing.lean#L15-L26),
`P.M22415:10–20`). Hence for `p ∤ x·y` the evaluation of `(Frob (X₀·X₁))^(2H)` at the graph point `(x, y, F(x, y))` is a power of
`x·y ≠ 0` modulo `p`, in particular nonzero
([`eval_product_frobenius_power_ne_zero`](../Edition/P/ExplicitBounds/I/IntegerWittProductNonvanishing.lean#L28-L40),
`P.M22415:22–34`), i.e. `frobeniusEvalNonzeroStatement`.

**Assembly into `w428036`.** Take a nonzero homogeneous `f` of degree `δ` with `Frob f`
in the derivative ideal of `Q` at cutoff `c`. Use the monomial combination
statement with `δ + K ≤ H` and `5H + e ≤ k`. The first reduction lemma says
that under the given upper bounds on `τ 0` and `τ 1`, if for every
multi-index `I` of weight `≤ c` the
shifted product `Frob(X₁)^K · D I Q` reduces modulo relations to a `null … 1` polynomial, then `(Frob (X₀·X₁))^(2H)` itself lies
in `null … 2` at the thresholds of `w307991`
([`frobenius_monomial_power_reduction`](../Edition/P/ExplicitBounds/M/MonomialPowerReductionViaFrobenius.lean#L139-L163),
`P.M46983:131–151`). Second, that shift hypothesis is discharged: take `D I Q` in each linear ideal at `t₀` by derivative loss
(losing `indexWeight I`, using `t₀ + indexWeight I ≤ ν`), apply the product transfer of §3 with `K ≥ (d−1)(n+2)(t₀+1)` to reach
the ideal of `wittEvalForm F`, and reduce modulo the graph relations with
weight bound `K + e`. The exact weight before reduction is `K + e − indexWeight I`.
At the first `null` step the two multipliers are `Frob(X₁)^K` and `1`
([`derived_aux_reduction_step`](../Edition/P/ExplicitBounds/R/ReductionStepForDerivedAuxiliary.lean#L56-L81), `P.M27913:50–72`,
derivative and product steps at [`P.M27913:77–90`](../Edition/P/ExplicitBounds/R/ReductionStepForDerivedAuxiliary.lean#L86-L101),
graph-relation reduction at [`P.M27913:92–99`](../Edition/P/ExplicitBounds/R/ReductionStepForDerivedAuxiliary.lean#L104-L111),
and the two cases at [`P.M27913:146–147`](../Edition/P/ExplicitBounds/R/ReductionStepForDerivedAuxiliary.lean#L163-L164)).
The second step checks `Frob(X₀)^(3H)` and `Frob(X₁)^(3H)` using the two
monomial combinations in
[`P.M46983:272–294`](../Edition/P/ExplicitBounds/M/MonomialPowerReductionViaFrobenius.lean#L299-L323).

The assembly theorem now reads as a procedure
([`binary_auxiliary_of_component_bounds`](../Edition/P/ExplicitBounds/B/BinaryAuxiliaryConstructionAssembly.lean#L26-L49),
`P.M10971:21–43`): get `D` from good reduction, enlarge `(2d)^3 ≤ k` by the parameter constraints to bound `integerLogHeight D`;
for a prime `p > k` with `p ∤ x·y·D` get squarefree reduction and `p ∤ F(1, 0)`.
The strict bound on `p` allows the homogeneous certificate theorem to be applied
at weight `e`. Now factor into separated Witt linears; take the counted `Q`; take the
homogeneous certificate `f` with `Frob f` in the derivative ideal of `Q` at
cutoff `c = 4n−1`; output the witness `Frob(X₀·X₁)^(2h)`, which lies in the
`null` space by the two reduction lemmas and evaluates nonzero by `p ∤ x·y`. The constraints feeding this are
`parameterConstraints`: `1 ≤ n`, `t₀ + 4n ≤ ν + 1`, `(d−1)(n+2)(t₀+1) ≤ K`, certificate bound `+ K + 4n ≤ h`, `5h + e ≤ k`, and
`(2d)^3 ≤ k` ([`P.M75506:122–125`](../Edition/P/ExplicitBounds/R/RothMethodComponentStatements.lean#L137-L140)), and the assembled
statement is `assemblyStatement`: the eight component statements imply for `d ≥ 3` and `κ ≥ 0` that
`parameterConstraints` and `existsAuxPolynomial n d e ν` imply
`RothNonvanishingHypothesis` (`w428036`)
([`P.M75506:140–145`](../Edition/P/ExplicitBounds/R/RothMethodComponentStatements.lean#L155-L160)).

**Parameters, and the name check for `w690265`.** Assume `n ≥ 2`, `d ≥ 3`,
`ThueSiegelAdmissibleChernoff n d κ` and `1/(t+1) ≤ d−κ`.
The parameters are chosen with `e = 32·n·d²·(t+1)`, `K = (d−1)(n+2)(e+1)`, `h =
polynomialHTwoBound`, `k = polynomialRothIndexBound`, and `lam = κ − 2`, yielding both `RothParameterConditions` (`w053542`) at `κ
+ 1/(t+1)` and `parameterConstraints`, plus the counting inequality
([`binary_parameters_of_simple_kappa`](../Edition/P/ExplicitBounds/A/AdmissibleBinaryParameterConstruction.lean#L99-L110),
`P.M33124:94–105`, final tuple at
[`P.M33124:205–214`](../Edition/P/ExplicitBounds/A/AdmissibleBinaryParameterConstruction.lean#L211-L220)).
`simple_roth_bound_of_components` then packages `⟨K, h, e, t₀, w053542, w428036⟩`
([`P.M75506:158–167`](../Edition/P/ExplicitBounds/R/RothMethodComponentStatements.lean#L173-L183)), and `P.M57823` instantiates
every component concretely — `good_reduction_holds`, `binary_witt_factorization_at_depth`,
`separated_factors_product_ideal_bound`, `aux_existence_counting_holds`, `derivative_loss_holds`,
`eval_product_frobenius_power_ne_zero`, and the remaining elimination, combination, and relation inputs — in
([`simple_binary_parameters_exist`](../Edition/P/ExplicitBounds/E/ExplicitRothBoundConclusion.lean#L28-L32), `P.M57823:22–26`).

One precision matters. `w690265` (`P.M10391:68–71`) is `RothParametersExist adm`, using the exponential index bound `w581183 n d
t`. The concrete theorem just cited proves the polynomial-index analogue `RothParametersExistWith polynomialRothIndexBound
ThueSiegelAdmissibleChernoff` (`w799813 w002529 w433496` in `P.M57823:22`): exactly the same `∃ K h e t₀, w053542 ∧ w428036` at
increased `κ + 1/(t+1)`, with the polynomial index bound in place of `w581183`. So the traced chain proves the `w428036` component
and the `w690265`-shaped parameter existence, in its polynomial-bound Chernoff form; it is not cited here as a proof of the
literal exponential-index `w690265`.

## Accounting for the exponent

For $d\ge3$ the key choices are

$$
N=12(\ell(d)+1)T^2+2,\qquad
\kappa=2+\frac{5}{6T},\qquad
\beta=\frac1{12T}.
$$

`P.M10391 24–28` uses the integer parameter $12n+11$ so that its successor is $12T$. The admissibility test in `P.M21204 33` requires $d[4(\kappa-1)]^N\le\kappa^{2N}$. To see why $N$ works, set $s=((\kappa-2)/\kappa)^2$. Then $4(\kappa-1)/\kappa^2=1-s$, and $12T^2s\ge1$. Each block of $12T^2$ powers costs at most $e^{-1}\le1/2$, so $\ell(d)+1$ blocks suffice (`P.M16800 246–316`).

For $|\alpha-x/y|\le1$, `P.M13979 9–14` bounds $|F(x,y)|$ from above by $y^d B|\alpha-x/y|$ with $B=dL(L+1)^d$. Combining with the lower bound and $M\ge y$ gives

$$
|\alpha-x/y|>\frac{y^{-2-11/(12T)}}{B}.
$$

Here $d-\kappa-\beta\ge0$ matters when replacing $M$ by $y$ (`P.M16800 160–187` and `P.M16800 201–243`). The remaining $1/(12T)$ in the public exponent absorbs $B$.

**Unreduced fractions require a separate check.** Reducing to $x'/y'$ can leave $y'$ below the required threshold. `P.M16800 100–130` applies the stronger bound when $d\ge3$ and $y'$ is large enough, using $\log B\le(\log y)/(12T)$. Otherwise the nonzero integer $F(x',y')$ has absolute value at least one, giving $|\alpha-x'/y'|\ge 1/(B(y')^d)$ (`P.M13979 44–72`). `P.M16800 131–158` handles small $y'$ and the entire quadratic case with this estimate.

Finally set $P=\ell(dT)+2$. `P.M00090 25–27` and `P.M00090 75–76` control the auxiliary parameter by $2^{45PN}$ and the selection bound by $2^{2^{51}P^2N^3}$. Since $N\le12PT^2$, we have $P^2N^3\le1728P^5T^6$. `P.M00090 110–142` includes the remaining factors in the stated multiplier. This accounts for the sixth and fifth powers without claiming they are optimal.

### The explicit threshold, step by step (`P.M00090`)

The paragraph above compresses archive project-11 `P.M00090` into three citations; this subsection opens the module. It has 144 archive lines, six private helpers and three theorems. Apart from the final comparison with the hypothesis and one sign check, all of it is natural-number arithmetic. Its [reading edition](../Edition/P/ExplicitBounds/E/ExplicitRationalApproximationBounds.lean#L12-L153) wraps six archive lines (35, 71, 79, 83, 121 and 136), so its line numbers run five to eleven above the archive numbers cited here. Notation is as above: $T=n+1$, $P=\ell(dT)+2$ and $N=12(\ell(d)+1)T^2+2$. In the Lean text the public $n$ is the variable `t`, and $N$ is `chernoffDimensionParameter d t` (`w591814`, [`P.M10391:24`](../Edition/P/Roth/R/RothParameterStatements.lean#L30)). The two auxiliary theorems have a variable of their own called `n`; it is written $m$ below, because $n$ is already taken.

**Which number has to be bounded.** [`P.M00090:98–99`](../Edition/P/ExplicitBounds/E/ExplicitRationalApproximationBounds.lean#L107-L108) states `RothTypeApproximationWithConstant` (`w006371`, [`P.M21204:46`](../Edition/P/Roth/B/BinomialTailThueSiegelVariants.lean#L53)) for the public multiplier $C=2^{2^{64}T^6P^5}$. [`P.M00090:101–107`](../Edition/P/ExplicitBounds/E/ExplicitRationalApproximationBounds.lean#L110-L116) builds a different constant. `binary_growth_of_prime_selection` (`w160844`, [`P.M02176:37–46`](../Edition/P/ExplicitBounds/B/BinaryGrowthAndRothBoundAssembly.lean#L43-L55)) is applied with `J₀` and `Q` both set to `enlargeGrowth explicitGrowth 3 2` (`w761092 w257939 3 2`), and `binary_growth_to_approximation` (`w730895`, [`P.M16800:318–326`](../Edition/P/ExplicitBounds/B/BinaryGrowthToRothApproximation.lean#L327-L337)) turns the resulting bound for binary forms into a Roth bound. The selection input on lines 103–106 is the shared theorem of the next section. Unfolding `logHeightThresholdConstant`, `fullRangeConstant` and `rothConstantFromChernoff` ([`P.M10391:16–28`](../Edition/P/Roth/R/RothParameterStatements.lean#L22-L34)) shows that the constant produced is

$$
C_0=(d+4)\Bigl(\bigl((2B+1)(k+1)^2+1\bigr)(d+2)^2+8(d+2)T\Bigr),
$$

where $k$ is `polynomialRothIndexBound` (`w002529`, [`P.M74725:8–12`](../Edition/P/Roth/P/PolynomialTowerParameters.lean#L13-L17)) at dimension $N$, degree $d$ and step parameter $12n+11$, and $B$ is `enlargeGrowth explicitGrowth 3 2` evaluated at $N$ and $k$. The hypothesis of the theorem is $C\,(1+\log L)\le\log y$, so [`P.M00090:108–109`](../Edition/P/ExplicitBounds/E/ExplicitRationalApproximationBounds.lean#L117-L118) reduces the claim to two goals: $C_0\le C$ in `ℕ`, and $0\le1+\log L$. The second is [`P.M00090:140–142`](../Edition/P/ExplicitBounds/E/ExplicitRationalApproximationBounds.lean#L151-L153): `univariateCoeffL1Norm f` (`v804937`) is rewritten as the cast of the integer $\sum_i|f_i|$, and `Real.log_intCast_nonneg` applies. The rest of the module proves the first.

**Six helpers keep every bound a power of two.** [`P.M00090:7–23`](../Edition/P/ExplicitBounds/E/ExplicitRationalApproximationBounds.lean#L12-L28) supplies the only tools. For $x\le2^a$ and $y\le2^b$: `mul_le_two_pow` (`v908994`) gives $xy\le2^{a+b}$; `pow_le_two_pow` (`v315885`) gives $x^k\le2^{ak}$; `raise_exponent` (`w968797`) replaces $a$ by any larger exponent; `add_le_two_pow` (`v637389`) gives $x+y\le2^{a+1}$ when $b\le a$; `succ_le_two_pow` (`v330263`) is its case $y=1$; and `le_two_pow_self` (`w660243`) is $x\le2^x$. Each proof term below is a nest of these six, with `omega` (helped a few times by `ring` or `nlinarith`) comparing the exponents, so it is enough to follow exponents.

**The index bound $k\le2^{45PN}$.** `roth_aux_degree_le_two_pow` (`w431419`, [`P.M00090:75–96`](../Edition/P/ExplicitBounds/E/ExplicitRationalApproximationBounds.lean#L82-L105)) assumes $3\le P$, $26\le m$, $m\le2^{5P}$, $d\le2^P$ and $dT\le2^P$, and proves that `polynomialRothIndexBound` at dimension $m$ is at most $2^{45Pm}$. At step parameter $12n+11$, `rothBaseParameter` (`w886195`, [`P.M10391:8`](../Edition/P/Roth/R/RothParameterStatements.lean#L14)) is $e=32md^2\cdot12T=384\,m\,d\,(dT)\le2^{7P+9}$ (`he`, [`P.M00090:78–80`](../Edition/P/ExplicitBounds/E/ExplicitRationalApproximationBounds.lean#L85-L88)). The certificate degree `polynomialCertificateDegreeBound` (`w909624`, [`P.M74725:8`](../Edition/P/Roth/P/PolynomialTowerParameters.lean#L13)) is $(e+2(m-1)+4)^{4(m-1)+2}$ here. Its base is at most $e+4m\le2^{11P}$ and its exponent at most $4m$, so it is at most $2^{44Pm}$ (`hE`, [`P.M00090:82–85`](../Edition/P/ExplicitBounds/E/ExplicitRationalApproximationBounds.lean#L90-L94)). The correction $(d-1)(m+2)(e+1)$ (`rothDegreeCorrection`, `w356611`, [`P.M10391:12`](../Edition/P/Roth/R/RothParameterStatements.lean#L18)) is at most $2^{13P+12}$, which is below the same power because $26P\le Pm$ (`hK`, [`P.M00090:86–88`](../Edition/P/ExplicitBounds/E/ExplicitRationalApproximationBounds.lean#L95-L97)); so are $4m$, $e$ and $8(d+2)$ ([`P.M00090:89–92`](../Edition/P/ExplicitBounds/E/ExplicitRationalApproximationBounds.lean#L98-L101)). By its definition, $k$ is six times the sum of the certificate degree, the correction and $4m$, plus $e+8(d+2)$: twenty terms, each at most $2^{44Pm}$. Hence it is at most $32\cdot2^{44Pm}\le2^{45Pm}$ ([`P.M00090:93–96`](../Edition/P/ExplicitBounds/E/ExplicitRationalApproximationBounds.lean#L102-L105)).

**The selection bound $B\le2^{2^{51}P^2N^3}$.** `roth_selection_growth_le_two_pow` (`w641949`, [`P.M00090:25–73`](../Edition/P/ExplicitBounds/E/ExplicitRationalApproximationBounds.lean#L30-L80)) keeps $3\le P$ and $26\le m\le2^{5P}$, adds $k\le2^{45Pm}$, and proves $B\le2^{2^{51}P^2m^3}$ for $B$ = `enlargeGrowth explicitGrowth 3 2 n k`. Line 28 unfolds `enlargeGrowth`, `scaledGrowth` and `amplifiedGrowth` ([`P.M67108:9–13`](../Edition/P/PrimeSelection/L/LiftBoundReductionStatements.lean#L15-L19)) together with `amplificationFactor` and `squareEnvelope` ([`P.M09223:20–22`](../Edition/P/PolynomialCriteria/E/ExplicitPrimeSelectionAndRadicalBounds.lean#L26-L28)). At $a=3$ and $s=2$ the nested arguments are $(4s+2)a=30$ and $(2s+3)\cdot30=210$ (line 29). Put $X=2\cdot1000k^8+2$, $R=X^{4620m+40}$, $E=X^{20}$ (`inputScale 2 (1000 * k ^ 8)`, `w673512`) and $D$ = `auxiliaryHeight 210 n E` (`w885786`, [`P.M67108:7–8`](../Edition/P/PrimeSelection/L/LiftBoundReductionStatements.lean#L13-L14)). Then

$$
B=\Bigl(10^4k^8\bigl((G(m,(R+1)D^2)+1)\,R+1\bigr)\Bigr)^2,
$$

where $G$ is `explicitGrowth` (`w257939`, [`P.M12451:6`](../Edition/P/PrimeSelection/T/TowerBoundAssembly.lean#L12)). The proof bounds the pieces from the inside out. Write $W=P^2m^2$.

- `hX` ([`P.M00090:33–36`](../Edition/P/ExplicitBounds/E/ExplicitRationalApproximationBounds.lean#L38-L42)): line 33 gives $k^8\le2^{360Pm}$, so $X\le2^{361Pm}$.
- `hR` ([`P.M00090:37–39`](../Edition/P/ExplicitBounds/E/ExplicitRationalApproximationBounds.lean#L43-L45)): $4620m+40\le4622m$ and $361\cdot4622=1668542$, so $R\le2^{1668542\,Pm^2}$.
- `hE` ([`P.M00090:40`](../Edition/P/ExplicitBounds/E/ExplicitRationalApproximationBounds.lean#L46)): $E\le2^{7220Pm}$.
- `hD` ([`P.M00090:41–57`](../Edition/P/ExplicitBounds/E/ExplicitRationalApproximationBounds.lean#L47-L63)): $D=4\cdot2^{u}\,v^{210m}$ with $u=210(\ell(m)+2)m^2\rho^2$, $v=128m^3\rho^2(210m)^4E^4$ and $\rho$ = `logRadius (210 * n)`. Since $6\cdot210m\le2^{5P+11}$, `logRadius_sq_le` (`w042108`, [`P.M06157:19–27`](../Edition/P/PrimeSelection/E/ExplicitPowerOfTwoBounds.lean#L25-L33)) gives $\rho^2\le8(5P+11)+26\le78P$ (`hd`), and $\ell(m)+2\le6P$ (`hl`). So $u\le98280\,W$ (`h₁`), $v\le2^{28890Pm}$ (`h₂`) and $v^{210m}\le2^{6066900\,Pm^2}$ (`h₃`). Line 31 records $3Pm^2\le W$, which is $P\ge3$, and with it $D\le2^{2130000\,W}$.
- `hQ` ([`P.M00090:62–64`](../Edition/P/ExplicitBounds/E/ExplicitRationalApproximationBounds.lean#L68-L70)): $\bigl(100\,((R+1)D^2)^3\bigr)^{200}\cdot3^{100m^2}\le2^{2^{32}W}$.
- `hK` ([`P.M00090:65–67`](../Edition/P/ExplicitBounds/E/ExplicitRationalApproximationBounds.lean#L71-L73)): `growthParameter n * 530` $\le2^{17}m$, where `growthParameter n` is $84m+94+\max(m,2000)$ ([`P.M54950:15`](../Edition/P/Arithmetic/L/LevelInductionApproximationFramework.lean#L20), [`P.M69332:6`](../Edition/P/ExplicitBounds/E/ExplicitLargeScaleThreshold.lean#L11)).
- `hL` ([`P.M00090:68–69`](../Edition/P/ExplicitBounds/E/ExplicitRationalApproximationBounds.lean#L74-L75)): $G(m,x)$ is the left side of `hQ`, with $x$ in place of $(R+1)D^2$, raised to the power `growthParameter n * 530`. So $G(m,(R+1)D^2)\le2^{2^{49}Wm}$.
- [`P.M00090:71–73`](../Edition/P/ExplicitBounds/E/ExplicitRationalApproximationBounds.lean#L77-L80): $B\le2^{2(2^{49}Wm+1668542\,Pm^2+360Pm+16)}\le2^{2^{51}Wm}$.

**Substituting $N$.** [`P.M00090:110–127`](../Edition/P/ExplicitBounds/E/ExplicitRationalApproximationBounds.lean#L119-L137) checks the hypotheses at $m=N$. From $dT<2^{\ell(dT)+1}$ comes $dT\le2^P$ (lines 110 and 118). Since $d\ge2$ gives $\ell(d)\ge1$, we get $P\ge3$ (line 117) and $N\ge26$ (`n₁`, line 119). `n₂` (line 120) is $N\le12PT^2$, and lines 121–123 turn it into $N\le2^{4+P+2P}\le2^{5P}$, using $P\le2^P$ and $T\le dT\le2^P$. Lines 124–125 apply the two theorems: $k\le2^{45PN}$ (`hk`) and $B\le2^{2^{51}P^2N^3}$ (`hB`). `top` (lines 126–127) cubes `n₂`: $P^2N^3\le P^2(12PT^2)^3=1728\,T^6P^5$.

**The final exponent.** [`P.M00090:128–139`](../Edition/P/ExplicitBounds/E/ExplicitRationalApproximationBounds.lean#L138-L150) bounds $C_0$ factor by factor. `low` and `u` (lines 128–131) are $PN\le P^2N^3$ and $26P\le PN$. Lines 132–133 give $d+4\le2^{P+1}$ and $d+2\le2^{P+1}$, and lines 134–135 restate the goal with $P$ in place of $\ell(dT)+2$. In the closing term (lines 136–139), $2B+1\le2^{2^{51}P^2N^3+2}$, $(k+1)^2\le2^{90PN+2}$, $(d+2)^2\le2^{2P+2}$ and $8(d+2)T\le2^{2P+4}$, so

$$
C_0\le2^{\,2^{51}P^2N^3+90PN+3P+9}.
$$

By `top`, `low` and `u` this exponent is at most $(2^{51}+91)\cdot1728\,T^6P^5$, and `omega` compares it with $2^{64}T^6P^5$. Since $1728\cdot2^{51}=27\cdot2^{57}<2^{62}$, the factor $2^{64}$ is a round bound with a factor of more than four to spare. Like the powers $T^6$ and $P^5$, it is not claimed to be optimal.

## A shared theorem to inspect

`P.M00090 101–107` and the [subspace argument](EffectiveSubspace.md) in `P.M21481 40–62` both invoke `w873140.w794403`. It appears in `P.M51623 32–33` beside the rational abc results. Its proof uses an auxiliary estimate and a family of lifts directly. The [reading edition of the uniform selection step](../Integration/UniformSelection.lean#L44-L51) spells out those inputs. This separates a shared mathematical dependency from the mere fact that several theorems occupy one module.

For the contradiction, use part 10 of the [MIT archives](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) and the [source inventory](../CONTRIBUTING.md#trace-the-mathematics).

```sh
python3 scripts/inventory.py --read . project-11 P.M07083 | cat -n | sed -n '168,247p'
```
