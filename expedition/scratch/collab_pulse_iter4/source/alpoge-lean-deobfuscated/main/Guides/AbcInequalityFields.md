# Number-field abc through a relative bound and a binary cubic

The three estimates in `AbcInequalityFields` have two quite different sources. For the first two, **set the base field equal to $\mathbb Q$** in a relative inequality. For the third, **apply an estimate for squarefree binary forms to $XY(X-Y)$**. The second move explains both the radical in the statement and the shift of one in the exponent parameter.

This is a walkthrough of the Alpöge–Anonymous–Claude release. All module references are to `project-13` unless marked otherwise. The [reading edition](../EntryPoints/project-13/AbcInequalityFields.lean#L18-L57) renames the imported results. No new project build or independent verification of the underlying estimates is claimed here.

## What the three bounds say

For a number field $F$, let $d=[F:\mathbb Q]$, $D=\log|\operatorname{disc}F|/d$, and $L=1+\log d$. With $x\in F\setminus\{0,1\}$ put

$$
h=\frac{\operatorname{logHeight}_1(x)}d,\qquad
R=\frac1d\sum_{\substack{v\text{ finite}\\v(x)\ne1\ \text{or}\ v(x-1)\ne1}}\log N\mathfrak p_v.
$$

The valuations are multiplicative. The sum uses the absolute norm of each prime ideal, with each selected place counted once. These are `Statements.AbcInequalityFields 15–21`. Write $T_0(z)=z$ and $T_{j+1}(z)=2^{T_j(z)}$ as at lines 31–33. Let $\varepsilon_n=1/(n+1)$, with $n$ a natural number.

| Public definition | Lines | Bound |
| --- | --- | --- |
| `SharpInequalityAllDegrees` | 45–47, 57–58 | $h\le(1+\varepsilon_n)(R+D)+T_3(((d+3)!)^{80(d+1)}(n+2)^{d+1})$ |
| `SharpInequalityFixedDegree` | 68 | $h\le(1+\varepsilon_n)(R+D)+T_2(((d+3)!)^{160}(n+2)^2)$ |
| `InequalityFixedDegree` | 76–78 | $h\le(1+\varepsilon_t)R+C_t(D+L^{B_t})$, with $C_t=T_2(2^{16}(t+2))$ and $B_t=2^{2^{13}(t+2)}$ |

Both sharp bounds quantify over **every** $d,n$ and then every field whose degree is $d$. The name “fixed degree” does not restrict the second result to one chosen number field. In the third result $t$ and $F$ are quantified directly, and the coefficient of $D$ grows with $t$. The logarithmic dependence on the degree sits inside the error term.

The public conjunction at lines 82–85 is right-associated. In `Statements.AbcInequalityFieldsProved 7–22`, seven comparisons are by `rfl`. The `type_of%` expression identifies the statement with the conjunction of the three proof types. Lines 24–27 actually build the nested pair of proofs. The first term applies a theorem to an input. The second and third are direct references.

For project 13 use parts 11 and 12 of the [MIT archives](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) and the [inventory command](../CONTRIBUTING.md#trace-the-mathematics).

```sh
python3 scripts/inventory.py --read . project-13 P.M79240 | cat -n
python3 scripts/inventory.py --read . project-13 P.M11723 | cat -n | sed -n '37,69p'
```

## Why the first two constants survive specialization

In `P.M29007 6–12`, the relative bound over $F/k$ takes the form

$$
h\le(1+\varepsilon_n)(R+D)+C\left(
\frac{\log|\operatorname{disc} k|}{[k:\mathbb Q]}+
(1+\log[k:\mathbb Q])^E\right).
$$

For $k=\mathbb Q$ the bracket is $0+1^E=1$. The extension degree becomes the absolute degree of $F$. The hypothesis `hF` rewrites the denominator $[F:\mathbb Q]$ in $D$ to the explicit $d$ required by `P.M24050 9–11`. The radical and height remain those of $x$ in $F$. This operation specializes the base field while leaving the top field arbitrary. It does not invoke the [rational abc theorem](../RATIONAL_ABC.md).

* **First conjunct.** `P.M26645 22–35` supplies `w290036`, the second projection of a pair containing two relative estimates. `P.M79240 7–11` applies this input at $\mathbb Q$, rewrites the degree, and simplifies the discriminant and tower. With $Z=((d+3)!)^{80(d+1)}(n+2)^{d+1}$ the relative constants were $C=T_3(Z)$ and $E=T_2(Z)$. Only $C$ remains.
* **Second conjunct.** `P.M23062 54–56` supplies `w343941` to `w981245` in `P.M01979 7–15`. This time the relative constants are $T_2(U)$ and $2^U$, with $U=((d+3)!)^{160}(n+2)^2$. This is the relative theorem featured in [the companion guide](AbcInequalityRelative.md). The first conjunct uses a separate descent with different numerical estimates.

### Where the triple power of two comes from

Follow `P.M63413 134–145`. Its `main` first proves an estimate with recursively defined constants. The last line enlarges both constants by monotonicity. To see the source of the growth, write $a$ for the $d$ nonleading coefficients of the characteristic polynomial of multiplication by $x$ over $k$ (`P.M04379 164–166`).

1. A counterexample gives $h-R-D\ge h/(n+2)$ (`P.M65039 92–112`). The induction at lines 113–167 considers polynomial constraints through $a$ with $s$ free coordinates and a size bound $T_2(\ell)$. At $s=0$ a strict upper bound for the sum of coefficient heights plus $d$ contradicts the lower bound $h$ (`P.M04379 342–344, 365–368`).
2. At positive $s$, the relation obtained in `P.M46469 406–474` has the degree and coefficient-height bounds specified in `P.M04379 379–381`. With $W(\ell)$ denoting `w476793 d n ℓ`, its degree is at most $T_2(W(\ell))$ and its coefficient heights are at most $h/(Q+1)$. The proof chooses $Q$ using the next recursive coefficient (`P.M65039 145–156`). This lets it impose another equation, decrease $s$ by one, and update $\ell$ to $f(\ell)=W(\ell)+d+3$.
3. Start with all $d$ coordinates free and $\ell_0=d+n+2$ (`P.M65039 168–180`). Set $X=f^{\circ d}(\ell_0)$. In `P.M04379 383–389` the exponent is $T_2(X)$ and the coefficient is twice the recursive value `v075329 d n d (d+n+2)`. The induction estimates in `P.M65039 225–232, 263–269` bound that value by $T_3(X+d+13)$ and give
   $X\le(((d+3)!)^{76}(n+2))^d(d+n+2)$.
4. Lines 308–334 of `P.M65039` establish $X+d+13<Z$. The strict inequality leaves room for the factor of two in front of the recursive value. This yields the announced $T_3(Z)$ and $T_2(Z)$.

## Third conjunct · how the cubic sees the radical

`P.M30189 22–33` constructs an input `w282740`, applies `w205976` and rearranges the error term. To understand the mathematics, read the intervening implications backwards from `P.M11723 120–137`.

**Start with a general binary form.** For $G$ homogeneous of degree $q\ge3$ over $\mathcal O_F$, squarefree over $F$, define

$$
N_G(a,b)=\frac1d\sum_{v(G(a,b))<\max(v(a),v(b))^q}\log N\mathfrak p_v.
$$

The definition uses the integral valuations (`P.M57941 14–19`). The power of the maximum removes the effect of rescaling both coordinates. The estimate `w074723` in `P.M55066 28–40` takes $H\ge0$ with each coefficient's house at most $e^H$. For $b\ne0$, $G(a,b)\ne0$, and $x=a/b$, it says

$$
C(H+L^E+D)\le h\quad\Longrightarrow\quad(q-2-\delta)h\le N_G(a,b).
$$

**Choose the cubic.** In `P.M11723 37–60`, fraction-field surjectivity writes $x=a/b$ with $a,b\in\mathcal O_F$ and $b\ne0$. The exclusions on $x$ give $a\ne0$ and $a\ne b$. No coprimality assumption is needed. Take $G=XY(X-Y)$. Its nonzero coefficients are $1,-1$, so $H=0$ works (lines 16–35). Its three factors are squarefree and pairwise relatively prime over the field (`P.M42151 144–156`).

**Compare the supports.** If $v(x)=v(x-1)=1$, then $v(a)=v(b)=v(a-b)$. Thus $v(G(a,b))=\max(v(a),v(b))^3$, excluding that place from the strict test. Hence $N_G(a,b)\le R$. The proof also puts the support of $R$ inside the prime divisors of the nonzero product $ab(a-b)$, so both finite sums can be compared by inclusion (`P.M42151 69–121`).

**Recover the slope.** Below $C(L^E+D)$ the additive error alone covers $h$. At or above it, use $q=3$ and $\delta=1/(t+2)$. The parameter in `P.M11723 136–137` is deliberately $t+1$, because

$$
\left(1+\frac1{t+1}\right)\left(3-2-\frac1{t+2}\right)=1.
$$

Thus $(1-\delta)h\le N_G(a,b)\le R$ gives $h\le(1+\varepsilon_t)R$ in the large case (lines 60–69). The preliminary constants at `P.M55066 16–21` are enlarged in `P.M11723 217–219, 274–278, 288–293`. For $\ell=1488(t+2)$ the exponent is at most $2^{3\ell+83}\le B_t$, while the coefficient is bounded by $C_t$. This enlargement uses $D\ge0$ and $L\ge1$.

## Inside the binary-form estimate

The difficult implication is `w024765` at `P.M84219 72–249`. The proof assumes the large-height hypothesis and negates the lower bound for $N_G$. Here is where those assumptions enter.

* **Construct the data.** Lines 79–143 use the height threshold to control auxiliary sizes and replace $G$ by $G'(X,Y)=G(X-jY,Y)$ (`P.M09725 20–22`). Lines 151–165 use the small value of $N_G$ when establishing one of two numerical constraints on selected coordinates.
* **Keep one coordinate invertible.** Lines 172–237 check the hypotheses of a reduction result for auxiliary equations. Its content is in `P.M47063 26–44`. For a prescribed nonzero product of controlled size, it supplies a prime $p>k$ and a ring map $\sigma:\mathcal O_F\to W(\overline{\mathbb F}_p)$ under which that product is a unit. Here $k$ is a numerical cutoff. The Witt-vector type and residue field are given in `P.M47063 10` and `P.M13756 20`. In particular, the factor $\sigma(z_{\mathrm{inl}\,0})$ is a unit.
* **Force a contradiction.** At lines 238–249 the certificate supplies a transformed coordinate power belonging to the collection of polynomials guaranteed to evaluate to zero. The equality `hρ` transports that membership to the actual mapped equations. But evaluation of this transformed power at a unit is nonzero by `P.M47644 24–27` and `P.M70271 95–99`. This is where the choice of product matters.

The reduction theorem and certificate are substantial inputs. One route into the former goes from `P.M30189 22–29` through `P.M23577 7–10` to `P.M74154 36–47`, where two **distinct** primes occur. The auxiliary prime there is bounded by $2J^{10}$. It has a different role from the final prime $p$ and from the degree $q$ of a binary form.

See the line-anchored passage translation below for the three statements in order and the role of each prime.

### The shift, the scale and the six units

Follow [`binary_form_bound_of_witt_vanishing`](../Edition/P/NumberFields/C/ConstraintWeightsForBinaryFormRadicals.lean#L77-L254). The line numbers below refer to `P.M84219` in project 13 unless another module is named.

Assume $q\ge3$. Write $d=[F:\mathbb Q]$, $D_F=\log|\operatorname{disc}F|/d$, $h=h(a/b)$ and $N=N_G(a,b)$. Let $\operatorname{lh}(x)$ be the logarithmic house `w168457` and $\lambda(x)=\log\max(1,|N_{F/\mathbb Q}(x)|)/d$ the normalized logarithmic norm (`P.M47063 12–13`). Lines 81–89 of `P.M84219` fix the integer parameters before the field enters. They choose $\ell=6(n+1)(q+1)(s+1)$, then $m$ and $\kappa$ at $\ell$, $r=6q(n+1)$, the cutoff $k$ (`w160667`, `P.M70210 10–12`), $Q=B(k)$ and $K=4q(m+1)$ (`P.M66040 39`). The arithmetic lemma `w098952` (stated in `P.M70210 44–51`, proved starting at `P.M17004 35`) gives, among other inequalities,

$$
q+r^4+K+1\le k,\qquad m+1\le k,\qquad 10(2K+9q)\le k,\qquad r\ge2.
$$

Lines 166–171 add $r^2+11\le k$, the number of coordinates.

**The height threshold.** Put $o=100(q+r)^5(H+1+\log d+D_F)$ (`P.M09725 37–38`) and $\Phi=100(q+r)^5(3W+9+Q)+Q$, where $W$ is the natural number `w701306` of `P.M66040 40`. Assume $\Phi\bigl(H+(1+\log d)^{e_0}+D_F\bigr)\le h$ and suppose the claimed lower bound for $N$ fails (`P.M55066 33–40`, lines 78–80 here). Since $e_0\ge1$ and $1+\log d\ge1$, lines 114–122 give

$$
\Phi H+\Phi(1+\log d+D_F)=(3W+9+Q)\,o+Q\,(H+1+\log d+D_F)\le h .
$$

Hence $(3W+9+Q)\,o\le h$, and lines 128–131 extract $o\le h$, $(3W+8)\,o\le h$ and $Qo\le h$. Line 123 also gives $Q((1+\log d)^{e_0}+D_F)\le h$, the size condition later demanded by `hB`.

**The shift.** At line 133 the inequality $o\le h$, with $r\ge2$, is the height hypothesis of the witness-system input `w072961` (`P.M09725 40–48`). It returns $j\in\mathbb N$, a real $A$, coordinates $z$ indexed by $r^2+11$ symbols, and $s_0,n_0,M\in\mathcal O_F$ satisfying the conditions of `P.M09725 24–35` for

$$
G'(X,Y)=G(X-jY,Y).
$$

The proof does not compute $j$. The conditions require $G'(0,1)=G(-j,1)\ne0$, which excludes at most $q$ integers because $G(T,1)$ is a nonzero polynomial of degree at most $q$. They also bound by $o$ the logarithmic houses of $n_0$, $M$ and every coefficient of $G'$, and $r\operatorname{lh}(s_0)$. Writing $z_i$ for the coordinate at $\mathrm{inl}\,i$, two of the five relations in `P.M09725 12–18` read

$$
z_4z_2+z_5z_7=s_0,\qquad z_8z_0+z_9z_1=M.
$$

The radical enters the conditions only through $K(h-o)+(1-2/r)A-N-o\le\lambda(z_7)$. Line 159 weakens the strict inequality from the contradiction hypothesis to $N\le(q-2-\tfrac{1}{n+1})h$. Lines 160–161 and 191–201 use it to obtain the weighted constraint for $z_7$. The constraint for $z_0$ (lines 202–207) uses $h-o\le\lambda(z_0)$, the nonvanishing of $z_0$ and the second numerical bound (lines 162–165), independently of $N$. Both steps keep the same shift $j$.

**The scale.** Line 139 sets $J=10(2K+9q)\,h$ (`P.M70210 19`, with its first argument fixed at 1, independently of the field degree $d$). Lines 147–150 give $J>0$, $8(K+q+1)h\le J$, $90qh\le J$ and $2h\le J$. The second feeds the coordinate weights at lines 151–157, and the last, with line 123, gives the size condition of `hB` at line 176. Thus $k$ depends only on $q,s,n$ and the two auxiliary functions, while $J$ is linear in the height.

**The six factors.** The product passed to the reduction theorem at line 236 is

$$
\Pi=s_0\,n_0\,M\,z_0\,G'(0,1)\,\beta .
$$

Here $\beta$ comes from `w618993` (lines 137–138, statement `P.M47644 29–37`). With $g(T)=G'(1,T)$ there are $u,w\in\mathcal O_F[T]$ such that $ug+wg'=\beta$, $\beta\ne0$ and $\operatorname{lh}(\beta)\le8q^2(o+1)$. The other five factors are nonzero by the witness conditions (lines 208–211). Their logarithmic houses are at most $o,o,o,h+o,o$. For $G'(0,1)$ this is the bound on the coefficient of $Y^q$ (lines 220–223). The logarithmic house is subadditive and dominates $\lambda$ (`P.M47644 21–22`). With $o\le h$, $90q\le k$ and $90qh\le J$, lines 212–235 obtain $\lambda(\Pi)\le kJ$. These are the two hypotheses on the product in `P.M47063 35–44`. The reduction theorem returns a prime $p>k$ and $\sigma:\mathcal O_F\to W(\overline{\mathbb F}_p)$ with $\sigma(\Pi)$ a unit. A product in a commutative ring is a unit exactly when each factor is, so line 238 splits it into six units. Each has its own consumer.

* $\sigma(G'(0,1))$ and $\sigma(\beta)$ are the unit hypotheses of the factorization lemma `w948340` (line 240, statement `P.M47644 39–46`). It writes the mapped form as $\sigma(G'(0,1))\prod_v(Y-\theta_vX)$ with distinct zeroth coefficients $\theta_v(0)$. The Bézout relation maps across $\sigma$. Since its right side $\sigma(\beta)$ is a unit, the two reduced polynomials are coprime.
* $\sigma(s_0)$, $\sigma(n_0)$ and $\sigma(M)$, together with $\sigma(G'(0,1))$, are hypotheses of the certificate `w851393.w944140` (lines 241–243). By the relations above, a unit $\sigma(M)$ makes $\sigma(z_0),\sigma(z_1)$ generate the unit ideal, and a unit $\sigma(s_0)$ does the same for $\sigma(z_2),\sigma(z_7)$.
* $\sigma(z_0)$ is the unit evaluated at line 249.

The last unit closes the argument of [the final Witt evaluation](#why-the-final-witt-evaluation-must-be-both-zero-and-nonzero). Once `hρ` (lines 244–248) identifies the certificate's polynomials with the mapped equations, the vanishing assertion gives zero for the transformed power of the $z_0$ coordinate. Since $\sigma(z_0)$ is a unit, `w308051` (`P.M70271 95–99`) makes the same evaluation nonzero. Omitting any factor from $\Pi$ would leave one of these inputs unverified.

## Line-anchored passage translation: one route into the reduction theorem

<!-- passage-translation:start -->
The passage below is translated directly from the archive source. Every citation
`P.Mxxxxx:a–b` refers to lines `a–b` of the original obfuscated module in
project-13, recoverable byte-for-byte (SHA-256 checked against the source
inventory) with `python3 scripts/edition.py --restore project-13 P.Mxxxxx`.
No Lean build is claimed here. The verification is source-level. Renamed counterparts
live in the reading edition and are cited as `Edition/...lean:a–b`.

The route is three statements deep. The innermost one is the reduction theorem
itself. The middle one is a specialization that feeds it the right hypotheses.
The outermost one is the proof of the middle statement, assembled from named
components. The point the guide stresses is preserved throughout: there are two
different primes in the innermost statement. The small auxiliary prime `q` is
bounded by `2 * J ^ 10` and is different from the final prime `p` of the Witt
map. Neither prime is the degree `q` of a binary form in the slope section
above. That is the same letter used for a third, unrelated quantity.

### Identifier dictionary

| Symbol | Source anchor | Lean excerpt or abbreviated form | Mathematical meaning |
| --- | --- | --- | --- |
| `w561528` | `P.M74154:36–47` | `def w561528 (F : Type) [Field F] [NumberField F] (T : w673368) (s : w816080) (m Q : ℕ) (J : ℝ) : Prop := ∀ M : 𝓞 F, M ≠ 0 → w370835 M ≤ m * J → ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧ ∀ y e, w639301 T Q J q M y e → ∃ L : w182208 T s m (fun v l => w370835 (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)), ∃ (p : ℕ) ..., p ≠ q ∧ IsUnit (τ M) ∧ ...` | the reduction theorem with certificate: reading name `PrimeApproximationForRuleSystem` |
| `w175935` | `P.M23577:7–10` | `def w175935 : Prop := ∀ (F : Type) [Field F] [NumberField F] (T : w673368) (s : w816080) (m : ℕ) (J : ℝ), E.w541061.v724991 T s m → w184612 T → v538031 (w397788 T.n) (w700570 T.n m) F ≤ J → w561528 F T s m (w700570 T.n m) J` | the specialization: three hypotheses give the reduction theorem at the explicit parameter: reading name `LatticeRealizationOfStageHypotheses` |
| `w282740` | `P.M30189:22–29` | `theorem w282740 : v033979.w175935 := fun F _ _ T s m J hyp one w513829 => w682013.v992012.w014521 (...) F T s m J hyp one (by rwa [w682013.v992012.w569167, add_comm])` | the proof of the specialization: reading name `core_slope_hypothesis` |
| `w700570` | `P.M55066:10` | `def w700570 (n m : ℕ) : ℕ := (200 * m ^ 3) ^ w397788 n` | the explicit parameter Q at which the specialization lands |
| `w397788` | `P.M55066:9` | `def w397788 (n : ℕ) : ℕ := 12000 * n * (E.w969710.v533259 n * 530) ^ 2` | the exponent in that parameter |
| `w370835` | `P.M47063:12–13` | `def w370835 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ := v023688 (Algebra.norm ℤ x) / Module.finrank ℚ F` | logarithmic norm size of an algebraic integer, per degree |
| `v608917` | `P.M47063:10` | `abbrev v608917 (p : ℕ) [Fact p.Prime] : Type := WittVector p (w080701.w702044 p)` | Witt vectors over the residue field closure at p |

### The reduction theorem (`P.M74154:36–47`)

Fix the rule system `T`, the scaling `s`, the size `m`, the parameter `Q` and
the scale `J`. The statement `w561528` says: for every nonzero algebraic
integer `M` with `w370835 M ≤ m * J`, there is a prime `q ≤ 2 * J ^ 10` such
that for all data `y, e` satisfying the admissibility predicate `w639301`
(boundedness of the coordinates relative to `Q`, `J`, `q` and `M`):

1. There are certificate data `L` of the type `w182208` at accuracy parameters
   `35 * m ^ 3` and `1 / (1200 * m ^ 6)`. Coordinates of `L` are indexed by the
   same index set as `y`, with sizes `w370835 (y v l) / J`.
2. There are Witt data at a prime `p`: a Witt ring model `W`, combinations
   `ζ, ξ`, a real scale `σ` with `m ≤ σ` and `σ ^ 3 ≤ p`, a sample space `A`
   with maps `Z, w`, and a ring homomorphism `τ : 𝓞 F →+* v608917 p` into Witt
   vectors. For `l : ℝ≥0`, the three further conditions are `w565755 ζ ξ (σ ^ 2) l`,
   `w369767 (fun ω α => Z α ω)` and `w012146 (Matrix.of w)`.

Two conditions carry the content used later. The first is `p ≠ q`. The second
is `IsUnit (τ M)`: the prescribed product `M` stays a unit after the Witt map.
In the binary-form proof above, `M` is the product whose invertibility is kept
(`z` with `σ(z)` a unit in the guide's notation, at `P.M84219 172–237`), and
this unit statement is what the final evaluation contradiction consumes. The
last clause is the approximation inequality (`P.M74154:44–47`): for every
twisted point `y'` with `(q : v608917 p) ^ e v l * y' v l = τ (y v l)` for all
indices, and every `x` in the atom collection `w395860 T s`, the two evaluations
of `x` differ by at most `w756867 x * (1 / (1200 * m ^ 6))`. This is where the
auxiliary prime `q` does its work. The twist by powers of `q` is how `y'` is
recovered from `τ (y)`, and the inequality says the certificate evaluation is
stable under that recovery, at the stated accuracy.

### The specialization (`P.M23577:7–10`) and its proof (`P.M30189:22–29`)

Statement `w175935` packages exactly the three hypotheses needed to invoke
`w561528` at `Q = w700570 T.n m`. Given `F`, `T`, `s`, `m` and `J`, assume the
stage hypotheses `E.w541061.v724991 T s m`, the placement condition
`w184612 T`, and the normalized bound
`v538031 (w397788 T.n) (w700570 T.n m) F ≤ J`. Then `w561528 F T s m Q J` holds
at `Q = (200 * m ^ 3) ^ w397788 T.n`, with `w397788 n = 12000 * n * (v533259 n *
530) ^ 2` (`P.M55066:9–10`). Here `T.n` and `m` fix `Q` before the reduction chooses `q`.
The bound on the auxiliary prime in this statement is `q ≤ 2 * J ^ 10`.

Theorem `w282740` (`P.M30189:22–29`) proves `w175935` in term mode. It applies
the assembled component `w682013.v992012.w014521` to a list of named inputs
(an elimination component, two structural components, a bundled hypothesis
package, and the concluding component applied to `F T s m J hyp one`), with one
rewrite by `w682013.v992012.w569167` and `add_comm` to match the normalized
bound. The reading edition is `core_slope_hypothesis` at
`Edition/P/NumberFields/B/BoundedAbcInequalities.lean:27`, and
the facing definitions are at
`Edition/P/NumberFields/E/ExplicitAlmostSuperadditivityHypothesis.lean:12–18`
and `Edition/P/NumberFields/S/ScaledLatticeRealizationAndFrobeniusData.lean:48–63`.

A precision the guide's phrasing needs: this route proves the packaged form
`w561528`. The binary-form proof at `P.M84219 172–237` consumes the reduction
result in the form stated at `P.M47063:26–44` (the reduction definition
`w923919` at lines 35–42: given
vanishing data and monomial data within their bounds, there are a prime
`p > k` and a Witt map `σ` with `σ(M)` a unit and the mapped vanishing). The first statement controls evaluation errors. The second produces exact
vanishing. Deriving the second from the first requires further arguments
outside this passage.

### Upstream results used here

The following list records which inputs the proof uses. We trace several steps of the weighted presentation argument below.

- The components assembled in `w282740` (`P.M30189:22–29`) include the elimination
  input, the structural components, the bundled package built from
  `w283248 w364862 w688988` and `w832248 w565755.w501920`, and the concluding
  component `w682013.v992012.w652370`. The [weighted presentation](#how-bound_of_encoding_properties-supplies-the-weighted-presentation)
  below explains how the proof uses these inputs.
- The definitions feeding `w561528`: the admissibility predicate `w639301`,
  the certificate type `w182208`, the atom collection `w395860`, and the
  comparison quantities `w756867`, `w919496`. Used at their types only.
- The three hypotheses of `w175935`: `E.w541061.v724991`, `w184612`, and the
  normalized bound `v538031`. Where they are discharged in applications is
  outside this passage.
- The relation between `w561528` and the reduction form at
  `P.M47063:26–44` (`w923919`, lines 35–42) consumed in the binary-form proof.

### How `bound_of_encoding_properties` supplies the weighted presentation

The assembly consumes [`bound_of_encoding_properties`](../Edition/P/NumberFields/B/BoundedAbcInequalities.lean#L27-L34) as one of its structural inputs.
Its proof is a single application ([`LocalIdealGeneratorsAndMonomialOrder.lean:429`](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L429)):

```lean
theorem bound_of_encoding_properties : weightedPresentationStatement :=
  weighted_presentation_of_inputs encoding_and_denominator_properties
```

The argument `encoding_and_denominator_properties` fills the structure [`WeightedPresentationInputs`](../Edition/P/NumberFields/W/WeightedPresentationAndCountingInputs.lean#L13-L44) field by field ([lines 394–427](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L394-L427)).
Some fields name a single theorem. Others apply an assembly theorem to several inputs.

Start with [the final assembly](#the-final-assembly) to see what the proof needs.
The [presentation](#shifted-presentation-assembly) supplies controlled generators.
The [Taylor shift flag](#assembling-the-taylor-shift-flag) supplies polynomials whose coefficients vanish above a chosen rank.

<details>

<summary>Find a field of <code>WeightedPresentationInputs</code> in the proof (31 fields)</summary>

| Lean field | Where it is filled | Argument |
| --- | --- | --- |
| `code` | [Line 395](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L395) | [Bounded squarefree trace duals](#bounded-squarefree-trace-duals) |
| `codeBound2` | [Line 396](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L396) | [The approximation count assembly](#the-approximation-count-assembly) |
| `denominator` | [Line 398](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L398) | [Denominator clearing](#denominator-clearing) |
| `finite` | [Line 399](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L399) | [Residue classes from base digits](#residue-classes-from-base-digits) |
| `infinite` | [Line 400](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L400) | [Squarefree remainder at infinite places](#squarefree-remainder-at-infinite-places) |
| `kernel` | [Line 401](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L401) | [Integer kernel approximation](#integer-kernel-approximation) |
| `jacobianMatrix` | [Line 402](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L402) | [Assembling the bounded presentation](#assembling-the-bounded-presentation) |
| `shrink2` | [Line 403](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L403) | [The weighted polynomial estimates](#the-weighted-polynomial-estimates) |
| `extend` | [Line 404](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L404) | [Shifting and extending a bounded presentation](#shifting-and-extending-a-bounded-presentation) |
| `value` | [Line 405](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L405) | [Weighted value lifts from the frame](#weighted-value-lifts-from-the-frame) |
| `generators` | [Line 406](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L406) | [Kernel generators from value lifts](#kernel-generators-from-value-lifts) |
| `conclusion7` | [Line 407](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L407) | [Linear Taylor relations from trace duals](#linear-taylor-relations-from-trace-duals) |
| `conductor` | [Line 409](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L409) | [The cubic conductor scaling](#the-cubic-conductor-scaling) |
| `maximal` | [Line 410](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L410) | [Maximal generators over a prime](#maximal-generators-over-a-prime) |
| `base17` | [Line 411](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L411) | [Local generators from a surjective evaluation map](#local-generators-from-a-surjective-evaluation-map) |
| `power` | [Line 412](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L412) | [Taylor vanishing gives a kernel power](#taylor-vanishing-gives-a-kernel-power) |
| `symbol` | [Line 413](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L413) | [Leading jet lift by elimination](#leading-jet-lift-by-elimination) |
| `germs` | [Line 414](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L414) | [Approximate jets from trace interpolation](#approximate-jets-from-trace-interpolation) |
| `jets` | [Line 415](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L415) | [The exact jet lift from approximate lifts](#the-exact-jet-lift-from-approximate-lifts) |
| `integral3` | [Line 416](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L416) | [Linear relations from gradients](#linear-relations-from-gradients) |
| `normal` | [Line 417](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L417) | [Bounded shear data](#bounded-shear-data) |
| `inverse` | [Line 418](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L418) | [The shear inverse](#the-shear-inverse) |
| `parameter` | [Line 419](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L419) | [Small coordinate solutions by iteration](#small-coordinate-solutions-by-iteration) |
| `small` | [Line 420](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L420) | [Bounded representatives from the small solution](#bounded-representatives-from-the-small-solution) |
| `monomial` | [Line 421](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L421) | [The monomial coefficient identity](#the-monomial-coefficient-identity) |
| `shift` | [Line 422](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L422) | [Dyadic jet shift](#dyadic-jet-shift) |
| `order` | [Line 423](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L423) | [The monomial ranking and counts](#the-monomial-ranking-and-counts) |
| `flag` | [Line 424](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L424) | [Assembling the Taylor shift flag](#assembling-the-taylor-shift-flag) |
| `construct_replicated_shift_flag` | [Line 425](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L425) | [The replicated shift flag](#the-replicated-shift-flag) |
| `presentation` | [Line 426](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L426) | [Shifted presentation assembly](#shifted-presentation-assembly) |
| `data` | [Line 427](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L427) | [The final assembly](#the-final-assembly) |

</details>

The `order` field is `bounded_exponent_order`, proved in the same module at [line 388](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L388) from `bounded_exponent_order_properties`.

The reduction [`weighted_presentation_of_inputs`](../Edition/P/NumberFields/W/WeightedPresentationAndCountingInputs.lean#L46-L55) then wires the package together.
It first forms `conclusion7` from `shrink2` and `value`.
It applies `jacobianMatrix` to `code`, `codeBound2`, `denominator`, `finite`, `infinite` and `kernel`, then `presentation` to that result with the code and extend fields.
It applies `flag` to the conductor field, a jet term built from `shrink2`, the symbol calculation and the germs estimate, and the normal, inverse, shift and order fields. Inside the symbol calculation, `base17` consumes `maximal`, and `power` consumes that result. The shift term combines the small, parameter and monomial fields.
Finally `data` takes the presentation result, the value field, `conclusion7`, `integral3`, the flag result and the replicated shift flag field, and returns `weightedPresentationStatement`.
This reduction assembles the field theorems. The argument above uses their statements.

#### Bounded squarefree trace duals

The `code` field is filled at [line 395](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L395) by [`exists_bounded_squarefree_trace_duals`](../Edition/P/NumberFields/B/BinaryPlaceTraceDualConstruction.lean#L427-L531).
Its type is [`boundedTraceFrameStatement`](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L44-L49).
Fix a number field $F$ and a natural number $g$ with $8\cdot\mathrm{dual}\cdot[F:\mathbb Q]\cdot\mu\le g$.
Here $\mathrm{dual}$ is `dual_core_variant F` and $\mu$ is `idealApproximationConstant F`.
The statement gives algebraic integers $s_j\in\mathcal O_F$, indexed by $j$ below $\mathrm{dual}+1$, and coefficient families $c_i$.
Each $s_j$ has house at most $2g$ and value at least $g/2$ at every infinite place.
The values $\mathrm{value2}\ s\ (c_i)$ form a [bounded trace dual frame](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L18-L22) at $G=(2g)^{\mathrm{dual}}g$.
Each $c_i$ also has the weighted coefficient bound at $\log(2g)$ with bound $2G$.

The proof first sets $t=\mu/g$.
The size hypothesis gives $(1+t)^{\mathrm{dual}+1}-1\le 3/(8[F:\mathbb Q])$ ([lines 437–453](../Edition/P/NumberFields/B/BinaryPlaceTraceDualConstruction.lean#L437-L453)).
Each $s_j$ approximates a prescribed target at every infinite place, with error at most $\mu$ ([lines 454–462](../Edition/P/NumberFields/B/BinaryPlaceTraceDualConstruction.lean#L454-L462)).
The [target](../Edition/P/NumberFields/B/BinaryPlaceTraceDualConstruction.lean#L305-L308) has norm $g$ at every infinite place.
Its last coordinate is $g$ at a real place and $gi$ at a complex place.
The other coordinates are signed copies of $g$, with the sign read from the place.
The approximation step is [`exists_integer_approx_embedding`](../Edition/P/NumberFields/B/BinaryPlaceTraceDualConstruction.lean#L45-L63).
It takes a target $\tau$ at each infinite place, real at real places.
It returns an algebraic integer within $\mu$ of the target at every place.
The proof applies the fractional ideal approximation theorem to the unit ideal with all weights equal to $1$ ([lines 424–427](../Edition/P/NumberFields/F/FractionalIdealLatticeApproximation.lean#L424-L427)).
The mixed point has the real parts of $\tau$ at real places and $\tau$ itself at complex places.
Membership in the unit fractional ideal makes the approximant an algebraic integer.
At a real place the place norm is the absolute real difference, and the target is real, so it equals the complex distance.
At a complex place the place norm is the complex distance directly.
The fractional ideal approximation theorem is used at its statement here.
Since $16\mu\le g$, the error bound gives the house bound $2g$ and the lower bound $g/2$ for each $s_j$ ([lines 478–487](../Edition/P/NumberFields/B/BinaryPlaceTraceDualConstruction.lean#L478-L487)).

The coefficients are [selector coefficients](../Edition/P/NumberFields/B/BinaryPlaceTraceDualConstruction.lean#L300-L303).
For a subset $J$, the coefficient is a product of slopes over $J$ times a product of constants over the complement.
The error bound is [`selector_value_error_bound`](../Edition/P/NumberFields/B/BinaryPlaceTraceDualConstruction.lean#L322-L414).
Its scale is the same $G=(2g)^{\mathrm{dual}}g$.
Normalizing each affine factor gives the value as $G$ times a product of $\mathrm{dual}+1$ factors.
The bit coordinates are scaled by $2g$ and the last coordinate by $g$.
The matching ideal factors multiply to the place coordinate vector.
At the selected place each bit selector $(1+\mathrm{sign}\cdot\mathrm{sign})/2$ equals $1$, and the last factor is $1$ or $i$.
At any other place some binary digit separates the two places, since there are fewer than $2^{\mathrm{dual}}$ places, and that selector factor is $0$ ([lines 83–104](../Edition/P/NumberFields/B/BinaryPlaceTraceDualConstruction.lean#L83-L104)).
Each ideal factor has absolute value at most $1$.
Each normalized factor differs from its ideal factor by at most $\mu/g$.
For a bit coordinate the difference is a sign times the approximation error divided by $2g$.
For the last coordinate it is either zero or the approximation error divided by $g$.
A product perturbation bound, proved by induction on the factors, then gives relative error at most $(1+\mu/g)^{\mathrm{dual}+1}-1$ ([lines 115–139](../Edition/P/NumberFields/B/BinaryPlaceTraceDualConstruction.lean#L115-L139)).
It bounds the distance from each value $\mathrm{value2}\ s\ (c_i)$ to $G$ times a place coordinate vector.
Summing over the $[F:\mathbb Q]$ place coordinates gives total error at most $3G/4$ at each infinite place ([lines 488–508](../Edition/P/NumberFields/B/BinaryPlaceTraceDualConstruction.lean#L488-L508)).
The conversion is [`bounded_trace_duals_of_approximation`](../Edition/P/NumberFields/B/BinaryPlaceTraceDualConstruction.lean#L233-L284).
It takes values with house at most $2G$ whose total distance to $G$ times the place coordinate vectors is at most $3G/4$ at each place.
A weighted place estimate then bounds every $x$ by its trace pairings ([lines 154–226](../Edition/P/NumberFields/B/BinaryPlaceTraceDualConstruction.lean#L154-L226)).
It says $G/4$ times $\sum_w \mathrm{mult}(w)\,w(x)$ is at most $\sum_k |\mathrm{Tr}(x b_k)|$.
The trace splits into a main term $G M_k$ from the scaled coordinate vector and an error term $R_k$.
Writing $S$ for the weighted place sum, the real and imaginary parts at each place give $\sum_k |M_k|\ge S$. The absolute main terms therefore sum to at least $GS$.
The error terms total at most $3GS/4$ by the approximation hypothesis. Subtracting leaves at least $GS/4$.
So the trace pairing map $x\mapsto(\mathrm{Tr}(x b_k))_k$ is injective.
After reindexing by the given equivalence, equal dimensions make it an equivalence, and the dual family is the preimage of the standard basis.
Its pairings are therefore $1$ on the diagonal and $0$ off it.
The house of a dual element is at most its weighted place sum ([lines 227–232](../Edition/P/NumberFields/B/BinaryPlaceTraceDualConstruction.lean#L227-L232)).
The estimate with total pairing $1$ then gives house times $G$ at most $4$.
Together with the house input, that is the bounded trace dual frame.
For the coefficient bound, each slope has absolute value at most $1$ and each constant has absolute value at most $g$ ([lines 509–531](../Edition/P/NumberFields/B/BinaryPlaceTraceDualConstruction.lean#L509-L531)).
The weight $e^{\log(2g)|J|}=(2g)^{|J|}$ contributes one factor of $2g$ to each slope in $J$. Each weighted slope and each constant on the complement has absolute value at most $2g$.
There are $\mathrm{dual}+1$ factors in all, so the product is at most $(2g)^{\mathrm{dual}+1}=2G$.

#### The approximation count assembly

The `codeBound2` field is filled at [lines 396–397](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L396-L397).
The fill applies [`assemble_approximation_count_bound`](../Edition/P/NumberFields/T/TraceDualCoversAndApproximationCounts.lean#L192-L280) to five inputs.
The inputs are a house ball count, a trace dual cover, an ideal box count, an approximation count bound, and a common approximation statement.
Those five inputs are used at their statements here.
The output type is [`traceDualMultiplierStatement`](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L50-L55).
Write $d=[F:\mathbb Q]$ and let $L$ denote `logApproximationScale F`. Fix a bounded trace dual frame $b$ with bound $G\ge1$. Assume $2\log(2dG)+2L+5\le D$ and $0<\varepsilon\le e^{-9D}$.
The statement gives an algebraic integer $s\in\mathcal O_F$ with house at most $e^{7D}$.
For every $g$ with integral trace pairings against $b$, one more condition applies.
If $sg$ is [near a trace dual](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L15-L17) within $\varepsilon$, then $g$ has a [bounded denominator approximation](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L23-L26) at $e^{7D}$, $\varepsilon$ and $D$.

The cover input gives a finite set $T$ of representatives for $g$ up to integral trace pairings ([line 195](../Edition/P/NumberFields/T/TraceDualCoversAndApproximationCounts.lean#L195)).
Call a representative bad when it has no bounded denominator approximation.
The proof chooses $s$ by counting ([lines 207–254](../Edition/P/NumberFields/T/TraceDualCoversAndApproximationCounts.lean#L207-L254)).
Suppose that for every $s\in\mathcal O_F$ with house at most $e^{7D}/2$, there were a bad $t$ for which $st$ is within $\varepsilon$ of a trace dual for $b$.
Then the house ball would be covered by the sets of such $s$, one set per bad $t$.
The count bound `approximation_count_le_of_cover` caps each such set at $|T|(1+8e^{6D})^{[F:\mathbb Q]}$.
That lemma is used at its statement here.
The cover size bound and the scale hypothesis on $D$ make the total smaller than the house ball count.
So some $s$ avoids every bad representative.

Now fix $g$ as in the statement.
The cover gives a representative $t$ with $g-t$ having integral trace pairings ([lines 255–265](../Edition/P/NumberFields/T/TraceDualCoversAndApproximationCounts.lean#L255-L265)).
Nearness of $sg$ to a trace dual then transfers to nearness of $st$.
So $t$ is not bad, by the choice of $s$.
It has a bounded denominator approximation with some $y$ and ideal $I$.
Replacing $y$ by $y+(g-t)$ keeps the same ideal and the same error sum ([lines 266–280](../Edition/P/NumberFields/T/TraceDualCoversAndApproximationCounts.lean#L266-L280)).
That gives the bounded denominator approximation for $g$.

#### Denominator clearing

The `denominator` field is filled at [line 398](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L398) by `bounded_denominator_clearing`.
That name is [`simultaneous_integral_approximation`](../Edition/P/NumberFields/D/DenominatorClearingDuplicate.lean#L281-L396).
Its type is [`SimultaneousIntegralApproximation`](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L56-L61).
Fix a set $S$ in $F$, a scale $D\ge2L+5$ where $L$ again denotes `logApproximationScale F`, and $\varepsilon$ with $0<\varepsilon\le1$.
Assume every finite subset of $S$ of size at most $5[F:\mathbb Q]D+1$ has a bounded denominator approximation for its sum with parameters $e^{7D}$, $\varepsilon$ and $D$.
The statement gives a nonzero algebraic integer $a\in\mathcal O_F$ with house at most $e^{4D}$.
For every $g$ in $S$, the product $ag$ is near a trace dual within $\varepsilon$, against the identity frame.

Write $R=e^{7D}$.
The hypothesis first gives an approximant $y_g$ for each single $g$ in $S$ ([lines 288–303](../Edition/P/NumberFields/D/DenominatorClearingDuplicate.lean#L288-L303)).
The step [`exists_bounded_approximation`](../Edition/P/NumberFields/T/TraceDenominatorIdealBounds.lean#L115-L120) only renames the ideal.
A [bounded denominator approximation](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L23-L26) gives an approximant $y$ and a nonzero ideal $I$.
A multiplier $s$ lies in $I$ exactly when $sy$ has integral trace pairings.
That membership rule defines the trace denominator ideal of $y$.
Extensionality therefore gives $I$ equal to that ideal.
A [good approximant](../Edition/P/NumberFields/T/TraceDenominatorIdealBounds.lean#L111-L113) then carries the same nonzero condition and the same bound.
The bound is the log norm of the ideal plus the weighted place errors, at most $[F:\mathbb Q]D$.
No estimate changes in this step.

The sum step [`approx_sum_of_approx_parts`](../Edition/P/NumberFields/D/DenominatorClearingDuplicate.lean#L252-L279) extends the approximants to sums over finite subsets ([line 304](../Edition/P/NumberFields/D/DenominatorClearingDuplicate.lean#L304)).
The proof runs by induction on the finite set.
For the empty set, the assumed approximation for the empty sum gives a good approximant $z$ for $0$.
Uniqueness for sums of good approximants, [`bounded_approximations_add`](../Edition/P/NumberFields/T/TraceDenominatorIdealBounds.lean#L163-L168), is used at its statement here.
Applied with both parts and the total equal to that empty-sum approximant, uniqueness gives $z=z+z$, so $z=0$.
For an inserted element $a$, the induction hypothesis makes the sum of the chosen approximants over the old set a good approximant for its sum.
The assumed approximation for the inserted sum gives some good approximant $z$ for the new sum.
Uniqueness identifies $z$ with $y_a$ plus the sum of the chosen approximants over the old set.
So the sum of the chosen approximants is itself the good approximant for the sum.
The scale hypothesis on $D$ and the bound $\varepsilon\le1$ pass into the uniqueness step.
If $S$ is empty, the proof takes $a=1$ ([lines 305–307](../Edition/P/NumberFields/D/DenominatorClearingDuplicate.lean#L305-L307)).

For each infinite place $w$, let $Z_w$ be the supremum of $w(g-y_g)$ over $g$ in $S$ ([lines 309–328](../Edition/P/NumberFields/D/DenominatorClearingDuplicate.lean#L309-L328)).
One chosen element of $S$ nearly attains each $Z_w$, up to a factor of two.
A small subset $t_0$ of $S$ controls the denominator ideals of all elements of $S$ ([lines 329–359](../Edition/P/NumberFields/D/DenominatorClearingDuplicate.lean#L329-L359)).
Its size is at most $\lceil3[F:\mathbb Q]D\rceil$.
The inputs `exists_small_inf_of_absNorm_bound` and `log_norm_inf_add_posLog_le` are used at their statements here.
Adding the place choices to $t_0$ gives a set $t$ of size at most $5[F:\mathbb Q]D+1$ ([lines 360–376](../Edition/P/NumberFields/D/DenominatorClearingDuplicate.lean#L360-L376)).
The log norm bound for $t$ then feeds the choice of $a$ ([lines 377–388](../Edition/P/NumberFields/D/DenominatorClearingDuplicate.lean#L377-L388)).
The algebraic integer $a$ lies in the infimum of the denominator ideals over $t$.
That infimum sits inside the denominator ideal of every $y_g$, for $g$ in $S$.
So $ay_g$ has integral trace pairings.
The choice of $a$ also gives $w(a)Z_w\le\varepsilon$ at every infinite place.
Hence $w(ag-ay_g)\le\varepsilon$ at every infinite place, which is the required nearness ([lines 389–395](../Edition/P/NumberFields/D/DenominatorClearingDuplicate.lean#L389-L395)).
The choice of $a$ is [`exists_small_ideal_element2`](../Edition/P/NumberFields/D/DenominatorClearingDuplicate.lean#L35-L134).
Its input is a nonzero ideal $J$, nonnegative place targets $Z_w$, and a budget.
The budget bounds the log norm of $J$ plus the weighted terms $\mathrm{posLog}(e^{7D}Z_w/(4\varepsilon))$ by $2[F:\mathbb Q]D$.
Set $p_w=\mathrm{posLog}(e^{4D}Z_w/\varepsilon)$ and $N_w=e^{4D-p_w-\log(3\mu)}$, where $\mu$ is the ideal approximation constant.
The scale hypothesis gives $D\ge5$, hence $4e^{4D}\le e^{7D}$ and $p_w\le\mathrm{posLog}(e^{7D}Z_w/(4\varepsilon))$.
The budget then bounds the norm of $J$ by the product of the $N_w$ raised to the place multiplicities.
The $\log(3\mu)$ term is absorbed by the scale hypothesis, through the discriminant constant bounds used at their statement.
The lattice step `small_ideal_element_of_approximation` is also used at its statement.
Applied to $J$ as a fractional ideal with radii $N_w$, it returns an element $a$ of $J$ with $\mu N_w\le w(a)\le3\mu N_w$ at every infinite place.
The upper bound equals $e^{4D-p_w}$ by the choice of $N_w$.
The lower bound at any one place makes $a$ nonzero.
Since $p_w\ge0$, the upper bound gives $w(a)\le e^{4D}$.
It also gives $w(a)Z_w\le e^{4D-p_w}Z_w=(e^{4D}Z_w/\varepsilon)\varepsilon e^{-p_w}\le\varepsilon$, because $e^{p_w}$ is at least $e^{4D}Z_w/\varepsilon$.

#### Local generators from a surjective evaluation map

The `base17` field of the encoding package is filled at [line 411](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L411) by [`local_generators_of_surjective_aeval`](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L163-L202).
Its type is `localKernelGeneratorsReduction`, the implication from `maximalIdealGeneratorsStatement` to `localKernelGeneratorsStatement` ([`ArithmeticPresentationAndJetLiftingInputs.lean:282`](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L282)).
The input says a maximal ideal in $\mathbb{Z}[x_1,\ldots,x_r]$ containing a prime number is generated by $r+1$ polynomials.
The output concerns the ideal of relations among the chosen elements.
Given a number field $F$, a tuple $s=(s_1,\ldots,s_r)$ of $\mathcal{O}_F$ whose squarefree monomials span $\mathcal{O}_F$ over $\mathbb{Z}$, and a maximal ideal $M$ containing every polynomial relation among the $s_i$, there are $r$ relations $f_i$ and a multiplier $t\notin M$.
For every relation $P$, the product $tP$ lies in the span of the $f_i$ ([lines 119–127](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L119-L127)).
So $r$ local generators suffice after one multiplier outside $M$.

The proof reduces the generator count by passing to the image of $M$.

1. Let $\varphi$ be evaluation at $s$ as a ring map. It is surjective. Every integer combination of squarefree monomials is a polynomial evaluation ([lines 158–161](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L158-L161)), and those values cover $\mathcal{O}_F$ by hypothesis (lines 164–170).
   The relation ideal is the kernel of $\varphi$ by definition (lines 171–172), and it sits inside $M$.
2. The preimage of the image ideal $\varphi(M)$ is $M$ itself (lines 173–175). Surjectivity gives the preimage as $M$ joined with the kernel, and the kernel already sits inside $M$.
3. The image ideal $\varphi(M)$ is maximal (lines 176–178). Under a surjective map it is either everything or maximal, and everything would pull back to everything, against $M$ maximal.
   It is also nonzero (lines 179–182): the zero ideal maximal would make $\mathcal{O}_F$ a field.
   The kernel is not $M$ (lines 183–185), since equality would make the image ideal zero. The kernel is prime (line 186).
4. The residue field $\mathcal{O}_F/\varphi(M)$ has prime characteristic $q$, and the constant polynomial $q$ lies in $M$ (lines 187–192). The cast of $q$ vanishes in the quotient, so it lies in $\varphi(M)$, and step 2 pulls it back into $M$.
   The input hypothesis then gives $r+1$ polynomials spanning $M$ (line 193).
5. In the Dedekind domain $\mathcal{O}_F$, the nonzero prime ideal $\varphi(M)$ has a local principal generator: some $\pi\in\varphi(M)$ and $a\notin\varphi(M)$ with $ax=c\pi$ solvable for every $x\in\varphi(M)$ ([lines 138–156](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L138-L156), applied at line 194).
   Surjectivity lifts $\pi$ and $a$ to polynomials $\pi'$ and $a'$, and step 2 gives $\pi'\in M$ and $a'\notin M$ (lines 195–198).
6. The closing lemma [`exists_local_prime_generators`](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L39-L44) takes a prime ideal strictly contained in a maximal ideal of a Noetherian ring, $r+1$ generators of the maximal ideal, and a pair $\pi',a'$ with $a'x-c\pi'$ in the prime ideal solvable for every $x$ in the maximal ideal. It returns the $r$ generators and the multiplier.
   The pair condition transfers from step 5: for $x$ in $M$, $\varphi(x)$ lies in $\varphi(M)$, so $a\varphi(x)=c\pi$ for some $c$, and lifting $c$ puts $a'x-c'\pi'$ in the kernel (lines 199–202).

The step 5 helper has a short proof ([lines 138–156](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L138-L156)).
A nonzero prime ideal $p$ in a Dedekind domain strictly contains its square.
So some $\pi$ lies in $p$ but not in $p^2$ (line 141).
The principal ideal $(\pi)$ sits inside $p$, so it factors as $(\pi)=pq$ for some ideal $q$ (lines 142–143).
That factor $q$ is not contained in $p$.
Otherwise $(\pi)=pq$ would sit inside $p^2$, against the choice of $\pi$ (lines 144–150).
Pick $a$ in $q$ but outside $p$ (line 151).
For every $x$ in $p$, the product $ax$ lies in $pq=(\pi)$ (lines 153–155).
Membership in $(\pi)$ is exactly an equation $ax=c\pi$ (line 156).
Thus $ap\subseteq(\pi)\subseteq p$. After localizing at $p$, the same $a$ is a unit, so $\pi$ generates the localized ideal.

The step 6 helper has a longer proof ([lines 39–136](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L39-L136)). Write $I$ for the prime ideal and $t$ for $a'$.
First, $\pi'\notin I$. If $\pi'$ were in $I$, the pair condition and primality would put every $x\in M$ in $I$, since $t\notin I$ (lines 50–56).
Apply the pair condition to each generator $g_i$. This gives $h_i=tg_i-c_i\pi'\in I$ (lines 57–59).
Writing $\pi'=\sum b_i g_i$ gives $(t-\sum b_i c_i)\pi'=\sum b_i h_i\in I$, so $t-\sum b_i c_i\in I$ (lines 60–69).
Some $c_j$ lies outside $M$. Otherwise $\sum b_i c_i\in M$, and the last display would put $t$ in $M$ (lines 70–73).
Also $g_j\notin I$, since $c_j\pi'=tg_j-h_j$ and neither $c_j$ nor $\pi'$ lies in $I$ (lines 74–82).

The $r$ returned generators are $f_k=e_{j.\mathrm{succAbove}\,k}$, where $e_i=c_jh_i-c_ih_j$ (lines 83–85).
Each $f_k$ lies in $I$, and every $e_i$ lies in their span $J$, because $e_j=0$ (lines 86–96).
For $P\in I$, write $P=\sum a_i g_i$. Then $c_jtP=\sum a_ie_i+wg_j$ with $w=\sum a_ic_it$. Also $w\in I$, because $wg_j\in I$ while $g_j\notin I$ (lines 98–111).
Modulo $J$, this identity puts the image of $I$ inside $M$ times that image. The step uses $c_jt\notin M$ to write $1$ as a multiple of $c_jt$ plus an element of $M$. In $R/J$ the first resulting term is a multiple of $g_j$ times the image of $w\in I$, and the second lies in $M$ times the image of $P$ (lines 112–128).
The image is finitely generated because the ring is Noetherian (line 113).
Nakayama's lemma in determinant form then gives a multiplier $t'$ congruent to $1$ modulo $M$ that kills the image. In particular $t'\notin M$. So $t'P\in J$ for every $P\in I$ (lines 129–136).

#### Maximal generators over a prime

The `maximal` field is filled at [line 410](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L410) by [`maximal_generators_over_prime`](../Edition/P/NumberFields/W/WeightedTaylorRelationsAndGenerators.lean#L422-L423) (original module `P.M22257`).
Its type is [`maximalIdealGeneratorsStatement`](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L119-L122). A maximal ideal in $\mathbb{Z}[x_1,\ldots,x_r]$ containing a prime number $p$ is generated by $r+1$ polynomials.
This is the input consumed at step 4 of the `base17` trace above.
The proof never uses $p$. Both the primality hypothesis and the membership hypothesis are discarded, and the bound holds for every maximal ideal ([lines 422–423](../Edition/P/NumberFields/W/WeightedTaylorRelationsAndGenerators.lean#L422-L423)).

The argument is induction on $r$ ([`maximal_generators_mv_polynomial_int`](../Edition/P/NumberFields/W/WeightedTaylorRelationsAndGenerators.lean#L403-L420)).
At $r=0$ there are no variables. The constant map from $\mathbb{Z}$ is surjective, so the ring is a principal ideal ring and $M$ has one generator $a$. The constant family with value $a$ spans $M$ (lines 407–412).
For the step, the equivalence `MvPolynomial.finSuccEquiv` reads polynomials in $r+1$ variables as polynomials in one variable over polynomials in $r$ variables.
Maximality pulls back along this equivalence, the one-variable step below gives $r+2$ generators, and the equivalence carries them back (lines 413–420).

The one-variable step is [`maximal_generators_polynomial_step`](../Edition/P/NumberFields/W/WeightedTaylorRelationsAndGenerators.lean#L346-L390).
Let $A$ be a Jacobson ring in which every maximal ideal has $n+1$ generators, and let $N$ be a maximal ideal of $A[X]$. The claim is that $N$ has $n+2$ generators.

1. Contract $N$ along the constant map $C\colon A\to A[X]$. The contraction is maximal because $A$ is Jacobson, by the Mathlib lemma `Polynomial.isMaximal_comap_C_of_isJacobsonRing` (lines 350–351). The hypothesis on $A$ gives generators $g$ of the contraction (line 352).
2. Reduce coefficients modulo the contraction. This gives a surjective map $\varphi\colon A[X]\to (A/\text{contraction})[X]$ (lines 353–355). The target is a polynomial ring over a field, so the image ideal $\varphi(N)$ is principal. Lift its generator back to a polynomial $f$ (lines 356–357).
3. The kernel of $\varphi$ sits inside the span of the constant generators $C\circ g$. Every coefficient of a kernel element lies in the contraction, which the $g$ span (lines 358–364). That span also sits inside $N$, since each $g_i$ contracts from $N$ (lines 365–369). It follows that $f\in N$. Its image lies in $\varphi(N)$, the preimage of $\varphi(N)$ is $N$ joined with the kernel, and both parts land in $N$ (lines 370–374).
4. The returned generators are $f$ together with the constant generators $C\circ g$ (lines 375–376). They lie in $N$ by step 3. For the other inclusion, take $x\in N$. Its image $\varphi(x)$ is a multiple of the principal generator, and lifting the multiplier gives $c'$ with $x-c'f$ in the kernel of $\varphi$, hence in the span of $C\circ g$ (lines 381–390).

The induction needs $\mathbb{Z}$ to be a Jacobson ring ([`int_is_jacobson_ring`](../Edition/P/NumberFields/W/WeightedTaylorRelationsAndGenerators.lean#L392-L401)).
For the zero ideal, membership in the Jacobson radical makes $1+x^2$ a unit, which forces $x=0$ (lines 394–399).
A nonzero prime ideal of $\mathbb{Z}$ is maximal, and a maximal ideal is its own Jacobson radical (lines 400–401).

#### The monomial coefficient identity

The `monomial` field is filled at [line 421](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L421) by [`coeff_aeval_prod_of_not_related`](../Edition/P/NumberFields/T/TruncatedWeightLeadingMonomials.lean#L234-L256).
Its type is [`representativeCoefficientsStatement`](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L239-L243).
Work over any commutative ring. Fix distinct coordinates $i_1,i_2$, [truncated inverses](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L175-L178) $\Phi,G$, and representatives $\Gamma$ satisfying the [triangular congruences](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L194-L198).
For exponent vectors $\mu,\nu$ with $\nu$ of degree below $m$, if $\nu$ is no greater than $\mu$ in the pair order, the $\nu$ coefficient of $\Phi(\prod_i \Gamma_i^{\mu_i})$ is $1$ when $\nu=\mu$ and $0$ otherwise.
Compare the pairs $(\deg\alpha-\alpha_{i_1},\alpha_{i_2})$ lexicographically ([lines 168–169](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L168-L169)).

The proof gives the substituted product a leading monomial.
Give exponent $\alpha$ the weight $f(\alpha)=(m+2)(\deg\alpha-\alpha_{i_1})+\alpha_{i_2}$.
The truncated weight ideal at level $t$ holds the polynomials whose terms below degree $m$ all score at least $t$ ([lines 15–27](../Edition/P/NumberFields/T/TruncatedWeightLeadingMonomials.lean#L15-L27)).
A polynomial has leading monomial $\alpha$ when subtracting that monomial lands in the ideal one level above $f(\alpha)$ ([lines 80–82](../Edition/P/NumberFields/T/TruncatedWeightLeadingMonomials.lean#L80-L82)).
Leading monomials multiply, and so do finite products of them ([lines 89–122](../Edition/P/NumberFields/T/TruncatedWeightLeadingMonomials.lean#L89-L122)).

Each substituted representative $\Phi(\Gamma_i)$ has leading monomial $X_i$ ([lines 167–232](../Edition/P/NumberFields/T/TruncatedWeightLeadingMonomials.lean#L167-L232)).
The inverse relation gives $\Phi(G_i)\equiv X_i$ in all degrees below $m$.
Write $I=(G_j : j\ne i_1)$. Modulo terms of degree at least $m$, the difference $\Gamma_i-G_i$ belongs to $I$ for $i=i_1$, to $I^2$ for $i=i_2$, and to $I^2+(G_{i_2})$ otherwise.
In degrees below $m$, the substituted generators of $I$ have weight at least $m+2$ and the substituted $G_{i_2}$ has weight at least $m+3$. Thus the three errors have weights at least $m+2$, $2(m+2)$ and $m+3$ respectively, strictly greater than $0$, $m+3$ and $m+2$ for the corresponding variables.
Raising to the powers $\mu_i$ and multiplying gives leading monomial $\mu$ for the whole product (lines 238–245).

The last step is a weight comparison.
When $\nu$ is no greater in the pair order than $\mu$ and $\nu$ has degree below $m$, the weight satisfies $f(\nu)\le f(\mu)$ ([lines 152–165](../Edition/P/NumberFields/T/TruncatedWeightLeadingMonomials.lean#L152-L165)).
If the difference from the monomial $\mu$ had a nonzero $\nu$ coefficient, the ideal membership would force $f(\mu)+1\le f(\nu)$.
That contradicts the comparison, so the difference has $\nu$ coefficient $0$ (lines 246–250).
The coefficient of the product at $\nu$ is then the coefficient of the monomial $\mu$ there, which is the stated $1$ or $0$ (lines 251–256).

#### The monomial ranking and counts

The `order` field is filled at [line 423](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L423) by [`bounded_exponent_order`](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L388), which is [`bounded_exponent_order_properties`](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L332-L386).
Its type is [`monomialRankingAndCountStatement`](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L256-L260).
Fix $r$, $m$ and coordinates $i_1,i_2$. Let $E$ be the exponent vectors of degree $d$ satisfying $1\le d<m$ ([lines 162–163](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L162-L163)).
The statement gives four facts about $E$: a rank injective on $E$ that respects the [refined monomial order](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L168-L171), a vanishing weighted sum, the bound $|E|\le(r+1)^m$, and at most $m$ exponents concentrated on $i_1$.

The rank starts from a three-digit number in base $m+1$ ([lines 234–235](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L234-L235)):
$\bigl((m-(\deg\mu-\mu_{i_1}))(m+1)+(m-\mu_{i_2})\bigr)(m+1)+\mu_{i_1}$.
The first two digits reverse their comparisons, while the last keeps its usual order. A larger $\deg\mu-\mu_{i_1}$ makes the first digit smaller. A larger $\mu_{i_2}$ makes the second digit smaller. A smaller $\mu_{i_1}$ makes the last digit smaller.
So an earlier exponent in the order gets a smaller digit number ([lines 237–252](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L237-L252)).

Digit numbers can collide, so the proof adds a tie-breaker ([lines 336–356](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L336-L356)).
Each $\mu\in E$ also gets its index in $E$, a number below $|E|$. The rank is the digit number times $|E|$, plus that index.
Equal ranks force equal digit numbers first, since the index is too small to carry. Then the indices agree, and equal indices mean equal exponents.
The order comparison survives the same way. A smaller digit number stays smaller after scaling, whatever the index adds.

The weighted sum, taken in $\mathbb R$, is $\sum_{\mu\in E}(m-\deg\mu)(\mu_{i_1}-\mu_{i_2})$.
Swapping the coordinates $i_1$ and $i_2$ permutes $E$ and preserves degrees ([lines 253–268](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L253-L268)).
Under the swap, the $\mu_{i_1}$ sum and the $\mu_{i_2}$ sum exchange places. Their difference is therefore zero ([lines 357–370](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L357-L370)).

For the count, $E$ sits inside the exponents of degree at most $m$.
Those exponents number at most $(r+1)^m$ by induction on $m$ ([lines 283–319](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L283-L319)).
Each exponent of degree at most $k+1$ comes from one of degree at most $k$ by adding nothing or one unit vector. That is $r+1$ choices at each step.
An exponent with $\deg\mu=\mu_{i_1}$ is a pure power of the $i_1$ coordinate ([lines 321–330](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L321-L330)).
Its degree lies in $[1,m)$, so there are at most $m$ of them ([lines 374–386](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L374-L386)).

#### Integer kernel approximation

The `kernel` field is filled at [line 401](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L401) by [`integer_kernel_approximation`](../Edition/P/NumberFields/K/KernelApproximationAndIntegralLifts.lean#L47-L49).
Its type is [`integerKernelApproximationStatement`](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L75-L79).
Fix an integer matrix $M$ with $d$ rows and $N$ columns, and $\varepsilon>0$.
Assume a test on integer vectors $\xi$ that lie within $\varepsilon$ in each coordinate of a real row combination of $M$.
Every such $\xi$ pairs to zero with every integer vector in the kernel of $M$.
Then every real vector $x$ in the kernel of $M$ has an integer kernel vector $k$ within $N^2/\varepsilon$ in each coordinate.

The proof is one application of a reduction to three inputs ([lines 47–49](../Edition/P/NumberFields/K/KernelApproximationAndIntegralLifts.lean#L47-L49)).
The first input gives a basis of the kernel that works over both $\mathbb{Z}$ and $\mathbb{R}$ ([lines 349–354](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L349-L354)).
The second input represents a linear functional taking integer values on the integer kernel by an integer vector with the same pairings there ([lines 356–358](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L356-L358)).
The third input is the row span fact below ([lines 360–362](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L360-L362)).
The reduction is [`kernel_bound_of_basis_duality_rounding`](../Edition/P/NumberFields/C/CodifferentBoundsAndKernelLattices.lean#L276-L317).
Take the basis $b$ from the first input, so $x$ lies in its real span.
A nonzero vector $y$ in that span with integer pairings against the integer span has $\|y\|\ge\varepsilon$.
Otherwise the pairing input writes the pairings of $y$ on the kernel through an integer vector $\xi$.
Then $\xi-y$ annihilates the real kernel, so the row span fact writes it as a row combination.
The test hypothesis applies to $\xi$, since each coordinate of $y$ is below $\varepsilon$ in absolute value.
So $\xi$, and therefore $y$, pairs to zero with every basis vector, and $y$ pairs to zero with itself.
A lattice approximation step then gives an integer combination $u$ of the basis within $n\sqrt n/(2\varepsilon)$ of $x$, where $n$ is the number of basis vectors.
Real independence gives $n\le N$, so each coordinate of $x-u$ is at most $N^2/\varepsilon$.

The first input is [`exists_integral_kernel_basis`](../Edition/P/NumberFields/C/CodifferentBoundsAndKernelLattices.lean#L366-L437).
The kernel of $M$ over $\mathbb{Z}$ is a submodule of a free module over a principal ideal domain, so it has a basis $b$.
That basis spans the integer kernel by construction, and integer independence gives real independence.
For the real span, a projection $\rho$ onto the kernel comes with vectors $w$ whose images under $M$ are real independent.
Every unit vector splits into a kernel part, an integer combination of $b$, plus an integer combination of the $w$ vectors.
Writing $x$ through that splitting gives real coefficients on $b$ and on $w$.
Applying $M$ kills the $b$ part and $x$ itself, so the $w$ coefficients give a vanishing combination of the independent images $Mw$.
Those coefficients are zero, and $x$ is a real combination of $b$ alone.

The second input is [`extend_integral_pairing_on_kernel`](../Edition/P/NumberFields/W/WeightedPresentationAndCountingInputs.lean#L431-L462).
Apply the same projection $\rho$ to each unit vector, giving integer kernel vectors $e_j$.
The hypothesis says $y$ pairs with each $e_j$ to an integer $m_j$.
An integer kernel vector $k$ equals its projection, and linearity writes that projection as $\sum_j k_j e_j$.
Pairing with $y$ and swapping the sums gives $\sum_j m_j k_j$, so the integer vector $m$ has the same pairings as $y$ on the kernel.

The projection comes from [`exists_kernel_projection_complement`](../Edition/P/NumberFields/C/CodifferentBoundsAndKernelLattices.lean#L325-L358).
Let $f$ be multiplication by $M$ on integer vectors.
Its range is a submodule of $\mathbb{Z}^d$, so it has a basis $U_1,\dots,U_r$, and each $U_l$ is $Mw_l$ for some integer vector $w_l$ ([lines 331–333](../Edition/P/NumberFields/C/CodifferentBoundsAndKernelLattices.lean#L331-L333)).
Write $c_l(z)$ for the coordinates of $Mz$ in the basis $U$, and set $\rho(z)=z-\sum_l c_l(z)w_l$ ([lines 334–339](../Edition/P/NumberFields/C/CodifferentBoundsAndKernelLattices.lean#L334-L339)).
Then $z=\rho(z)+\sum_l c_l(z)w_l$ by definition, which is the splitting used above ([lines 340–341](../Edition/P/NumberFields/C/CodifferentBoundsAndKernelLattices.lean#L340-L341)).
The images $Mw_l=U_l$ form a basis, so they are independent over $\mathbb{Z}$ and therefore over $\mathbb{R}$ ([lines 342–347](../Edition/P/NumberFields/C/CodifferentBoundsAndKernelLattices.lean#L342-L347)).
Applying $M$ gives $M\rho(z)=Mz-\sum_l c_l(z)U_l=0$, because the coordinates rebuild $Mz$ ([lines 348–355](../Edition/P/NumberFields/C/CodifferentBoundsAndKernelLattices.lean#L348-L355)).
For a kernel vector $k$ every coordinate $c_l(k)$ is zero, so $\rho(k)=k$ ([lines 356–358](../Edition/P/NumberFields/C/CodifferentBoundsAndKernelLattices.lean#L356-L358)).

The lattice approximation step is [`lattice_approx_of_dual_bound`](../Edition/P/NumberFields/F/FractionalIdealLatticeApproximation.lean#L280-L308), applied with the bound $1/\varepsilon$.
Its hypothesis is the one proved above: every nonzero $y$ in the real span with integer pairings against the integer span has $\|y\|\ge\varepsilon$.
First it replaces $b$ by a reduced basis $b'$ with the same integer span, hence the same real span, so the hypothesis carries over ([lines 284–290](../Edition/P/NumberFields/F/FractionalIdealLatticeApproximation.lean#L284-L290)).
The reduction property and that hypothesis bound every Gram–Schmidt vector $b'^*_i$ by $\|b'^*_i\|\le n/\varepsilon$ ([line 291](../Edition/P/NumberFields/F/FractionalIdealLatticeApproximation.lean#L291)).
A rounding argument gives $u$ in the integer span with $\|x-u\|^2\le\frac14\sum_i\|b'^*_i\|^2$ ([lines 292–293](../Edition/P/NumberFields/F/FractionalIdealLatticeApproximation.lean#L292-L293)).
The sum is at most $n(n/\varepsilon)^2$, so $\|x-u\|\le n\sqrt n/(2\varepsilon)$ ([lines 298–308](../Edition/P/NumberFields/F/FractionalIdealLatticeApproximation.lean#L298-L308)).

The rounding argument is [`gramSchmidt_lattice_approximation`](../Edition/P/NumberFields/F/FractionalIdealLatticeApproximation.lean#L264-L270), the case of all $n$ basis vectors in [`exists_lattice_approx_prefix`](../Edition/P/NumberFields/F/FractionalIdealLatticeApproximation.lean#L204-L260).
That lemma inducts on the number $k$ of leading basis vectors used.
With no vectors the span is zero, and $0$ approximates it exactly ([lines 209–212](../Edition/P/NumberFields/F/FractionalIdealLatticeApproximation.lean#L209-L212)).
For the step, write $y=a\,b_i+w$ with $w$ in the span of the earlier vectors, and let $m$ be $a$ rounded to the nearest integer ([lines 224–228](../Edition/P/NumberFields/F/FractionalIdealLatticeApproximation.lean#L224-L228)).
The vector $b_i-b^*_i$ lies in the earlier span, so the induction approximates $w+(a-m)(b_i-b^*_i)$ there by an integer combination $x$ ([lines 229–233](../Edition/P/NumberFields/F/FractionalIdealLatticeApproximation.lean#L229-L233)).
The candidate is $m\,b_i+x$ ([lines 234–236](../Edition/P/NumberFields/F/FractionalIdealLatticeApproximation.lean#L234-L236)).
Its error is $\bigl(w+(a-m)(b_i-b^*_i)-x\bigr)+(a-m)b^*_i$, and the first part lies in the earlier span, which is orthogonal to $b^*_i$ ([lines 237–244](../Edition/P/NumberFields/F/FractionalIdealLatticeApproximation.lean#L237-L244)).
Pythagoras and $(a-m)^2\le\frac14$ add at most $\frac14\|b^*_i\|^2$ to the earlier bound ([lines 245–253](../Edition/P/NumberFields/F/FractionalIdealLatticeApproximation.lean#L245-L253)).
Once $k$ reaches the number of basis vectors, the set of vectors stops growing and nothing changes ([lines 254–260](../Edition/P/NumberFields/F/FractionalIdealLatticeApproximation.lean#L254-L260)).

The Gram–Schmidt bound is [`gram_schmidt_le_of_dual_minimum`](../Edition/P/NumberFields/S/ShortDualVectorsAndReducedBases.lean#L340-L377).
Fix $i$, let $m=n-i$ count the Gram–Schmidt vectors from $b'^*_i$ on, and let $P=\prod_{k\ge i}\|b'^*_k\|$ ([lines 341–356](../Edition/P/NumberFields/S/ShortDualVectorsAndReducedBases.lean#L341-L356)).
Because $b'$ is reduced, [`gram_schmidt_pow_le_interval_prod`](../Edition/P/NumberFields/S/ShortDualVectorsAndReducedBases.lean#L101-L105) on the indices from $i$ to the last one gives $\|b'^*_i\|^m\le\sqrt m^{\,m}P$ ([lines 351–352](../Edition/P/NumberFields/S/ShortDualVectorsAndReducedBases.lean#L351-L352)).
[`exists_short_dual_vector_tail`](../Edition/P/NumberFields/S/ShortDualVectorsAndReducedBases.lean#L230-L233) gives a nonzero $y$ in the real span, with integer pairings against the integer span, and $\|y\|^mP\le\sqrt m^{\,m}$ ([line 353](../Edition/P/NumberFields/S/ShortDualVectorsAndReducedBases.lean#L353)).
Multiplying the two bounds gives $(\|y\|\,\|b'^*_i\|)^m\le m^m$, so $\|y\|\,\|b'^*_i\|\le m$ ([lines 360–367](../Edition/P/NumberFields/S/ShortDualVectorsAndReducedBases.lean#L360-L367)).
In Lean the hypothesis gives $1\le\rho\,\|y\|$. Here $\rho=1/\varepsilon$, so $\|y\|\ge\varepsilon$ ([lines 368–372](../Edition/P/NumberFields/S/ShortDualVectorsAndReducedBases.lean#L368-L372)).
So $\|b'^*_i\|\le m/\varepsilon\le n/\varepsilon$ ([lines 373–377](../Edition/P/NumberFields/S/ShortDualVectorsAndReducedBases.lean#L373-L377)).

The reduced basis, the two Gram–Schmidt facts just used, and the basis facts for submodules over a principal ideal domain stay cited by statement here.

The row span fact says this.
If a real vector $z$ pairs to zero with every real vector in the kernel of $M$, then $z$ is a real combination of the rows of $M$.
Its proof is [`mem_row_span_of_annihilates_kernel`](../Edition/P/NumberFields/K/KernelApproximationAndIntegralLifts.lean#L14-L41).
View $M$ over $\mathbb{R}$ and let $f$ be multiplication by $M$.
Let $\varphi(x)=\sum_j z_jx_j$ ([lines 17–22](../Edition/P/NumberFields/K/KernelApproximationAndIntegralLifts.lean#L17-L22)).
Then $\varphi$ vanishes on the kernel of $f$.
The hypothesis applies because each coordinate of $Mx=0$ is one row equation ([lines 23–29](../Edition/P/NumberFields/K/KernelApproximationAndIntegralLifts.lean#L23-L29)).
A Mathlib duality lemma then writes $\varphi$ as a functional $\psi$ on $\mathbb{R}^d$ composed with $f$ ([lines 30–31](../Edition/P/NumberFields/K/KernelApproximationAndIntegralLifts.lean#L30-L31)).
Set $y_i=\psi(e_i)$, where $e_i$ is the $i$-th unit vector ([line 32](../Edition/P/NumberFields/K/KernelApproximationAndIntegralLifts.lean#L32)).
Evaluating at the unit vector $e_j$ gives $z_j=\varphi(e_j)=\psi(fe_j)$.
The vector $fe_j$ is column $j$ of $M$, which is $\sum_i M_{ij}e_i$.
So $z_j=\sum_i y_iM_{ij}$, as required ([lines 33–41](../Edition/P/NumberFields/K/KernelApproximationAndIntegralLifts.lean#L33-L41)).

#### The weighted polynomial estimates

The `shrink2` field is filled at [line 403](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L403) by [`weighted_polynomial_estimates`](../Edition/P/NumberFields/W/WeightedPolynomialCoefficientBounds.lean#L335), which is [`weighted_estimates_from_norm`](../Edition/P/NumberFields/W/WeightedPolynomialCoefficientBounds.lean#L330-L333).
Its type is [`weightedPolynomialEstimates`](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L87-L93).
Fix a number field $F$, an $r$-tuple $s$ of elements of $\mathcal{O}_F$ with each house at most $e^\ell$, and bounds $B,B'$.
A polynomial $P$ has the [weighted bound](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L33-L34) at level $k$ when its degree in each variable is at most $k$ and every coefficient satisfies $|c_\mu|e^{\ell\deg\mu}\le B$.
The statement gives three estimates.
The Taylor expansion of $P$ at $s$ has, for every cutoff $m$, the [jet bound](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L31-L32) $e^{2kr}B$ on terms of total degree below $m$. The product of two bounded polynomials has bound $e^{kr}BB'$ at level $k+k'$, and every bounded squarefree coefficient family $c$ is realized by a polynomial at level $1$ with bound $B$ whose value at $s$ is the family value.
The proof assembles one lemma for each estimate ([lines 330–333](../Edition/P/NumberFields/W/WeightedPolynomialCoefficientBounds.lean#L330-L333)).

For the Taylor estimate ([lines 192–216](../Edition/P/NumberFields/W/WeightedPolynomialCoefficientBounds.lean#L192-L216)), each jet coefficient is bounded by a weighted norm sum over the support of $P$.
That sum bound is used at its statement here.
Each support term contributes at most $B2^{kr}$, since the coefficient bound gives $B$ and a support exponent has degree at most $kr$.
The support has at most $(k+1)^r$ exponents, and both $(k+1)^r$ and $2^{kr}$ are at most $e^{kr}$.
Multiplying the two losses gives $e^{2kr}B$.

For the product estimate ([lines 219–268](../Edition/P/NumberFields/W/WeightedPolynomialCoefficientBounds.lean#L219-L268)), the degree in each variable is bounded by the sum of the two degree bounds.
A product coefficient is a sum over pairs of exponents adding to $\nu$.
Splitting the weight $e^{\ell\deg\nu}$ across each pair bounds every term by $BB'$.
Only pairs with the first exponent in the support of $P$ can contribute, and there are at most $(k+1)^r\le e^{kr}$ of those.
So the product bound is $e^{kr}BB'$.

For the realization estimate ([lines 313–328](../Edition/P/NumberFields/W/WeightedPolynomialCoefficientBounds.lean#L313-L328)), the polynomial is the sum over subsets $J$ of $c_J$ times the squarefree monomial for $J$.
Its degree in each variable is at most $1$.
Each coefficient is either some $c_J$, with degree $|J|$, or zero, so the coefficient hypothesis on $c$ gives the bound $B$.
Evaluating at $s$ returns the family value term by term.

#### The shear inverse

The `inverse` field is filled at [line 418](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L418) by [`exists_truncated_shear_inverse`](../Edition/P/NumberFields/B/BoundedTaylorLiftsAndShearInversion.lean#L477-L496).
Its type is [`shearInverseStatement`](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L221-L223).
Work over any commutative ring.
Fix a coordinate $i_1$, constants $a_j$ with $a_{i_1}=0$, and polynomials $h_i$ with no terms of degree below $2$.
The [sheared coordinates](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L172-L174) apply the substitution $X_j\mapsto X_j-a_jX_{i_1}$ to $X_i+h_i$.
The statement gives coordinates $\Phi$ that invert them below degree $m$.
Both families have zero constant term.
Substituting one family into the other returns every polynomial $\eta$ up to terms of degree at least $m$, in both orders ([lines 175–178](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L175-L178)).

Write $F_i=X_i+h_i$.
Each $h_i$ vanishes below degree $2$, so $F_i-X_i$ does too, and $F_i$ has no constant term ([lines 479–483](../Edition/P/NumberFields/B/BoundedTaylorLiftsAndShearInversion.lean#L479-L483)).
Modulo terms of degree at least $m$, a finite geometric sum gives the inverse substitution.
The [coordinate lift](../Edition/P/NumberFields/B/BoundedTaylorLiftsAndShearInversion.lean#L403-L405) is $\sum_{n<m}(1-\sigma_F)^nX_i$, where $\sigma_F$ substitutes $F$ for $X$.
Each defect factor $1-\sigma_F$ [raises the vanishing order by at least one](../Edition/P/NumberFields/B/BoundedTaylorLiftsAndShearInversion.lean#L393-L401). A polynomial vanishing below degree $k$ vanishes below degree $k+n$ after $n$ applications.
So the sum inverts $\sigma_F$ below degree $m$ in both orders ([lines 426–431](../Edition/P/NumberFields/B/BoundedTaylorLiftsAndShearInversion.lean#L426-L431) and [lines 447–452](../Edition/P/NumberFields/B/BoundedTaylorLiftsAndShearInversion.lean#L447-L452)).
The shear substitution and its negative cancel exactly, using $a_{i_1}=0$ ([lines 457–465](../Edition/P/NumberFields/B/BoundedTaylorLiftsAndShearInversion.lean#L457-L465)).
So $\Phi$ is the lift applied after the negative shear.
That is, $\Phi_i$ substitutes the lift into $X_i+a_iX_{i_1}$ ([line 485](../Edition/P/NumberFields/B/BoundedTaylorLiftsAndShearInversion.lean#L485)).
One composition cancels the two shears and leaves the lift after $F$ ([lines 488–491](../Edition/P/NumberFields/B/BoundedTaylorLiftsAndShearInversion.lean#L488-L491)).
The other leaves $F$ after the lift, conjugated by the shear ([lines 492–496](../Edition/P/NumberFields/B/BoundedTaylorLiftsAndShearInversion.lean#L492-L496)).
Both agree with $\eta$ below degree $m$.
The constant terms vanish because every coordinate involved vanishes below degree $1$ ([lines 486–487](../Edition/P/NumberFields/B/BoundedTaylorLiftsAndShearInversion.lean#L486-L487)).

#### The cubic conductor scaling

The `conductor` field is filled at [line 409](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L409) by [`taylor_generation_cubic_scaling`](../Edition/P/NumberFields/O/OrderIdealsAndTruncatedTaylorLifts.lean#L265-L304).
Its type is [`scaledJetSurjectivityStatement`](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L114-L118).
Fix a tuple $s$ whose [squarefree monomials](../Edition/P/NumberFields/W/WeightedIntegralLiftsAndShiftFlags.lean#L19-L20) span $\mathcal{O}_F$ over $\mathbb Z$, and an element $\delta\in\mathcal{O}_F$.
Assume each scaled variable $\delta X_i$ agrees below degree $2$ with the [Taylor expansion](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L27-L28) of some integer polynomial $Q_i$, where agreement below a degree means equal coefficients in lower degrees ([lines 29–30](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L29-L30)).
Then for every $m$ and every polynomial $\eta$ over $\mathcal O_F$, some integer polynomial has Taylor expansion agreeing with $\delta^{m^3}\eta$ below degree $m$.

The case $m=0$ is empty, so take $m\ge1$ (lines 267–268).
Surjectivity of the squarefree values lifts $\delta$ to an integer polynomial: some $D$ has $\mathrm{aeval}\ s\ D=\delta$ ([lines 149–154](../Edition/P/NumberFields/O/OrderIdealsAndTruncatedTaylorLifts.lean#L149-L154), applied at line 270).
Write $d$ for the Taylor expansion of $D$. Its constant term is $\delta$, so the error $C\delta-d$ vanishes below degree $1$ (lines 271–275).
The scaled variables satisfy the same kind of estimate one degree higher: $dX_i$ differs from the Taylor expansion of $Q_i$ only in degree at least $2$ (lines 276–281).
That step adds two errors. The product $(C\delta-d)X_i$ vanishes below degree $2$ because each factor vanishes below degree $1$. The hypothesis on $Q_i$ supplies the rest.

Now expand $C(\delta^{m^3})=(d+(C\delta-d))^{m^3}$ by the binomial theorem and multiply by $\eta$ (lines 282–285).
Each term has the form $\binom{m^3}{k}d^k(C\delta-d)^{m^3-k}\eta$ for some $k\le m^3$.
The proof sorts the terms by which factor is large.

1. If $m\le m^3-k$, the error power already vanishes below degree $m$ (lines 286–294). The whole term then vanishes below degree $m$, so the zero polynomial represents it.
2. Otherwise $k$ is close to $m^3$, and a short arithmetic lemma gives $m^2\le k$ ([lines 251–261](../Edition/P/NumberFields/O/OrderIdealsAndTruncatedTaylorLifts.lean#L251-L261), applied at line 295).
   A square power lemma says $d^{m^2}$ times any polynomial is represented below degree $m$ ([lines 233–249](../Edition/P/NumberFields/O/OrderIdealsAndTruncatedTaylorLifts.lean#L233-L249)).
   The step from $j$ to $j+1$ multiplies the previous representative by $D^{2j+1}$ and adds a correction divisible by $D^{j+1}$. The exponent grows from $j^2$ to $j^2+2j+1=(j+1)^2$.
   Multiplying that representation by the Taylor expansion of $D^{k-m^2}$ raises $d^{m^2}$ to $d^k$ and keeps the agreement below degree $m$ (lines 296–302).

Representations add, so the full sum is represented below degree $m$.
Converting back from vanishing error to equal coefficients gives the stated agreement (lines 303–304).
The cubic exponent is what makes the split work: every binomial term has either at least $m$ error factors or at least $m^2$ factors of $d$.

#### The replicated shift flag

The `construct_replicated_shift_flag` field is filled at [line 425](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L425) by [`replicated_shift_flag_reduction`](../Edition/P/NumberFields/P/ProfileSubstitutionAndReplicatedFlags.lean#L363), which is [`construct_replicated_shift_flag`](../Edition/P/NumberFields/P/ProfileSubstitutionAndReplicatedFlags.lean#L246-L361).
Its type is [`repeatedVariableShiftFlagStatement`](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L268-L271).
Given a Taylor shift flag for $s$ in $r$ variables, it builds a weighted shift flag for the replicated tuple in $rk$ variables, where each $s_i$ is repeated $k$ times.
The parameters $m$, $\ell$, $H$ and $E$ stay the same. The inputs assume $m\le k$, $k'\le k$, $0\le\ell$ and $\ell m\le H$.

Among subsets $I$ of size $1\le |I|<m$, call $I$ a profile subset when it is the canonical subset encoding its block degree $\mu$ ([line 15](../Edition/P/NumberFields/P/ProfileSubstitutionAndReplicatedFlags.lean#L15)).
Profile subsets correspond to exponent vectors $\mu$ of positive degree below $m$. The other subsets are extra coordinates created by replication.
The construction treats the two kinds differently (lines 256–266).
Profile subsets inherit the step, weight and shift data of $\mu$ from the given flag.
Other subsets get step $1$ and weight $\ell|I|$, with shift data built directly below.

The matrix $g$ has substitution rows at profile subsets and identity rows elsewhere ([lines 41–44](../Edition/P/NumberFields/P/ProfileSubstitutionAndReplicatedFlags.lean#L41-L44)).
Its determinant is a unit ([lines 47–94](../Edition/P/NumberFields/P/ProfileSubstitutionAndReplicatedFlags.lean#L47-L94)).
The matrix is block triangular. The non-profile block is the identity.
The profile block is the substitution matrix of $\Phi$, and the truncated inverse $G$ supplies its inverse.
A nonzero entry forces $|I'|\le|I|$ (lines 267–274): off the identity rows, a substitution coefficient vanishes when the row degree is smaller.

The rank puts every non-profile subset below every profile subset ([lines 96–99](../Edition/P/NumberFields/P/ProfileSubstitutionAndReplicatedFlags.lean#L96-L99)).
Below the cut, rank grows with $|I|$. Above it, rank is the old rank of $\mu$ shifted by the cut.
The step and weight bounds are direct (lines 275–286).
Off profile subsets, the house of $1$ is $1\le e^H$, and $\lvert\ell\,|I|\rvert\le\ell m\le H$.

For the shift at a profile subset, the old flag gives a polynomial $P$ (lines 287–308).
The bound $k'\le k$ ensures that each exponent fits into its block. The [profile coefficients](../Edition/P/NumberFields/P/ProfileSubstitutionAndReplicatedFlags.lean#L184-L195) place the coefficients of $P$ on the corresponding profile subsets. Flattening this new family recovers $P$.
The value stays zero, the coefficient at $I$ is $N$ times the old step, and higher profile coefficients vanish by the old rank condition.
No non-profile subset has higher rank, so nothing else needs checking.
The weight bound transfers from $P$ to its profile coefficients.

For the shift at a non-profile subset $I$, the coefficients are $N$ at $I$ and $-N$ at the profile subset with the same block degree ([lines 158–159](../Edition/P/NumberFields/P/ProfileSubstitutionAndReplicatedFlags.lean#L158-L159), used at lines 309–349).
Equal block degrees make the flattened value zero.
Derivative identities give coefficient $N$ at $I$, which is $N$ times the step $1$.
Higher profile coefficients vanish because the flattened polynomial is zero.
A higher non-profile rank forces at least as many elements, and the derivative coefficient then vanishes unless the subsets agree.
The weight bound is direct, since the coefficients sit at two subsets of the same size.

The total splits over the two kinds of subsets (lines 350–361).
Non-profile terms vanish, because the weight there is exactly $\ell|I|$.
Profile terms match the old total over exponent vectors, which is at most $E$.
So replication adds coordinates without changing the parameters or the total.

#### The final assembly

The `data` field is filled at [line 427](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L427) by [`weighted_presentation_reduction`](../Edition/P/NumberFields/W/WeightedPresentationReduction.lean#L235-L341) (original module `P.M41342`).
Its type is [`weightedPresentationReduction`](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L293-L295).
Its six inputs are a shifted presentation, a value lift, a different lift, a distinguished coordinate, a Taylor shift flag, and replication.
The output is [`weightedPresentationStatement`](../Edition/P/NumberFields/W/WeightedIntegralLiftsAndShiftFlags.lean#L57-L73), for a number field $F$, a positive integer $n$ and a natural number $K$.

First pick a small element of the different ideal.
[`exists_small_nonzero_different`](../Edition/P/NumberFields/W/WeightedPresentationReduction.lean#L60-L61) gives $\delta\ne0$ in the different, with house at most $e^{L}$, where $L$ is the log approximation scale.
The distinguished coordinate input turns $\delta$ into $\theta$ (line 239).
Its house is at most the ideal constant times the square of the house of $\delta$, hence at most $e^{3L}$ (lines 241–250).

The shifted presentation input is applied at $\theta$ (line 251).
It gives $r$ coordinates $s$, two indices, an integer shift $v$, and a scale $\ell$.
The count satisfies $r\le 9g$, where $d=[F:\mathbb Q]$ and [the field parameter](../Edition/P/NumberFields/W/WeightedIntegralLiftsAndShiftFlags.lean#L15) is $g=\lceil\log_2 d\rceil+2$.
Also $s_{i_1}=\theta+v$, no coordinate is an integer of absolute value at most $K$, and $s$ carries a frame at $\Lambda=2\cdot10^6g^2X$ (lines 251–262).
Here $X=L+\log(K+1)$.

Two representation facts follow.
The different lift represents each $\delta X_i$ below degree $2$ (lines 266–269). The proof drops the bound part of that input.
The frame makes the evaluation map on integer combinations of squarefree monomials surjective (line 265).
So the $\theta$ property gives, for each $i$, a value $a$ with $X_i-aX_{i_1}$ represented below degree $2$ (line 270).

These two facts feed the flag input.
For each $m$, it gives a Taylor shift flag for $s$ at width $4m$ (line 271).
The replication input then repeats each coordinate $4n$ times.
That step needs $m\le n$, so $4m\le4n$, and a size check $\ell m\le500(m+1)^5(\Lambda+g)$ (lines 300–324).
Monotonicity allows the [stated height bound and total weight bound](../Edition/P/NumberFields/W/WeightedIntegralLiftsAndShiftFlags.lean#L64-L70). The latter is $n^5 L$ plus the lift bound.

The returned tuple has $r(4n)$ coordinates, each a repeat of some $s_i$ (line 325).
Its count is at most $40ng$ (lines 327–330).
House bounds and the off-integer property come from $s$ directly.
The size bound uses $\ell r\le\Lambda$ from the frame (lines 331–333).

Last, take any $x$ in the ring of integers.
The value lift writes $x$ with [weighted coefficients](../Edition/P/NumberFields/W/WeightedIntegralLiftsAndShiftFlags.lean#L38-L39) $|c_J|e^{\ell |J|}$ bounded by $8d^2$ times the house of $x$, plus $e^{2\Lambda}$ (line 335).
[`exists_replicated_coefficients`](../Edition/P/NumberFields/W/WeightedPresentationReduction.lean#L205-L233) moves those coefficients to the replicated tuple.
It puts each set in the first copy of its coordinates, so the value and the bound do not change.
Two inequalities give the required bound. The first is $8d^2\le e^{\text{lift bound}}$ (lines 291–299). The second says that $2\Lambda$ is below the height bound (lines 284–286).

#### Taylor vanishing gives a kernel power

The `power` field is filled at [line 412](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L412) by [`taylor_vanishing_of_generator_property`](../Edition/P/NumberFields/T/TaylorLinearizationAndIdealPowerInduction.lean#L338-L362).
Its type is [`taylorVanishingReduction`](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L283): the local generators statement implies [`taylorVanishingImpliesKernelPower`](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L128-L132).
That output says the following. Fix coordinates $s$ with surjective evaluation, a nonzero $\delta$, and representations of each $\delta X_i$ below degree $2$.
If the Taylor expansion of $P$ agrees with $0$ below degree $a$, then $P$ lies in the $a$-th power of the evaluation ideal.

The proof is induction on $a$ (lines 340–343). The case $a=0$ is trivial.
For the step, the induction hypothesis puts $P$ in the $n$-th power (line 343).
The vanishing hypothesis gives a stronger exponent after shifting variables. Over the field, the shifted polynomial belongs to the $(n+1)$-st power of the variable ideal (line 344).
Suppose $P$ is not in the $(n+1)$-th power.
Then the colon ideal of that power by $P$ is not everything, since $1$ in the colon would put $P$ in the power (lines 346–351).
Take a maximal ideal $M$ containing the colon (line 352).

Two cases finish the step.
First suppose the evaluation ideal sits inside $M$.
The local generators input gives relations $f_i$ in the evaluation ideal and a multiplier $t\notin M$ clearing every relation into their span (line 354).
A cited helper combines those generators with the two power memberships above. It gives $t^nP$ in the $(n+1)$-th power (line 355).
So $t^n$ lies in the colon, hence in $M$. Primality of $M$ then puts $t$ in $M$, against the choice of $t$ (lines 356–357).
Next suppose some relation $u$ lies outside $M$.
Then $u^{n+1}$ lies in the $(n+1)$-th power, so $u^{n+1}$ lies in the colon and hence in $M$.
Primality again puts $u$ in $M$, a contradiction (lines 358–362).
The two cited helpers are used at their statements. Their proofs stay upstream.

#### The exact jet lift from approximate lifts

The `jets` field is filled at [line 415](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L415) by [`bounded_taylor_lift_assembly`](../Edition/P/NumberFields/I/IntegralApproximationAndTaylorElimination.lean#L530), which is [`taylor_lift_of_elimination_steps`](../Edition/P/NumberFields/I/IntegralApproximationAndTaylorElimination.lean#L515-L528).
Its type is [`exactJetLiftReduction`](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L287).
Weighted polynomial estimates, a lift of the leading jet and an approximate lift give [`exactJetLiftStatement`](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L142-L145).
Fix a bounded integral presentation with frame and a polynomial $P$ whose Taylor jet below degree $m$ has weighted bound $B\ge0$.
It returns $P'$ with the same jet below degree $m$ and a weighted polynomial bound at degree $4m$.
The bound is $e^{30m^3(r+g)}B+e^{200m^3\Lambda}$, where $g$ is the field parameter.

The approximate lift input runs first, on the Taylor expansion of $P$ (line 518).
It gives $P_0$ whose jet differs from the jet of $P$ by at most $e^{10m\Lambda}$, with a polynomial bound at degree $3m$.
So the jet of $P-P_0$ has bound $e^{10m\Lambda}$ (lines 519–520).
The elimination lemma produces a correction $R$ with the same Taylor coefficients as $P-P_0$ below degree $m$ and a polynomial bound at degree $4m$ (lines 522–523).
The answer is $P'=P_0+R$ (line 524).
Its jet agrees with the jet of $P$ below degree $m$, since the jet of $R$ supplies exactly the difference (lines 525–527).
A cited addition lemma merges the two polynomial bounds. A cited exponential estimate absorbs the smaller terms into $e^{200m^3\Lambda}$ (line 528).
The elimination, addition, and exponential lemmas are used at their statements.

#### Linear relations from gradients

The `integral3` field is filled at [line 416](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L416) by [`bounded_linear_taylor_relations`](../Edition/P/NumberFields/B/BoundedTaylorRelationsFromGradients.lean#L372), which is [`linear_taylor_relations_of_gradients`](../Edition/P/NumberFields/B/BoundedTaylorRelationsFromGradients.lean#L341-L370).
Its type is [`distinguishedCoordinateStatement`](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L146-L153).
Given a nonzero $\delta$, it produces a coordinate $\theta$ with house at most the ideal constant times the square of the house of $\delta$.
It also gives a linear relation property. Suppose one coordinate $s_{i_1}$ equals $\theta$ plus an integer, evaluation is surjective, and each $\delta X_i$ is represented below degree $2$.
Then each $X_i-aX_{i_1}$ is represented below degree $2$ for some $a$ in the ring of integers.

A cited lemma supplies $\theta$ and its house bound (line 343).
Fix the coordinates and the representations of the $\delta X_i$.
The constant term of each representation is $0$ and its linear part is $\delta$ at coordinate $i$ (lines 348–356).
So $\delta$ times each unit vector lies in the span of the gradients of relations at $s$.
A cited span lemma then puts each unit vector in the sum of two pieces: multiples of the unit vector at $i_1$, and the gradient span (lines 358–359).
Write the unit vector at $i$ as $a$ times the unit vector at $i_1$, plus a gradient-span element (lines 360–361).
A cited lemma turns that element into a relation $P$ whose gradient it is, with value $0$ at $s$ (line 362).
The Taylor expansion of $P$ then agrees with $X_i-aX_{i_1}$ below degree $2$: constant terms match, and linear coefficients match by the gradient equation (lines 363–370).
The uniformizer, span, and gradient lemmas are used at their statements.

#### Kernel generators from value lifts

The `generators` field is filled at [line 406](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L406) by [`bounded_kernel_relations`](../Edition/P/NumberFields/B/BoundedSquarefreeKernelRelations.lean#L357), which is [`bounded_kernel_relations_of_lifts`](../Edition/P/NumberFields/B/BoundedSquarefreeKernelRelations.lean#L269-L355).
Its type is [`boundedKernelGeneratorsReduction`](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L280): the weighted polynomial estimates and the value lift give [`boundedKernelGeneratorsStatement`](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L104-L108).
That output starts from a bounded presentation frame for $s$ at parameters $\ell$ and $\Lambda$.
It returns $4^r$ polynomials $\kappa_j$ whose span is the evaluation ideal of $s$.
Each $\kappa_j$ has weighted bound $e^{8\Lambda}$ at level $2$.
The estimates input is not used. The proof discards it and uses only the lift.

A cited basis result supplies an integral basis $\omega$ with house controls ([line 271](../Edition/P/NumberFields/B/BoundedSquarefreeKernelRelations.lean#L271)).
The lift writes each $\omega_i$ with weighted coefficients $L_i$ (line 272).
The map $\sigma$ sends $x$ to the combination of the $L_i$ with the coordinates of $x$ in the basis $\omega$ (line 273).
Evaluating the squarefree sum of $\sigma x$ at $s$ returns $x$ ([lines 274–286](../Edition/P/NumberFields/B/BoundedSquarefreeKernelRelations.lean#L274-L286)).
Each lift evaluates to its basis element, and the coordinates rebuild $x$.

The generators are indexed by pairs $(J,J')$ of subsets, reindexed by an equivalence with $\mathrm{Fin}\,(4^r)$ ([lines 287–291](../Edition/P/NumberFields/B/BoundedSquarefreeKernelRelations.lean#L287-L291)).
The relation for a pair is the product of the two squarefree monomials minus the squarefree sum of $\sigma$ applied to the product of the corresponding coordinates ([lines 76–78](../Edition/P/NumberFields/B/BoundedSquarefreeKernelRelations.lean#L76-L78)).
A cited span lemma says these relations span the evaluation ideal, using that $\sigma$ is a section (line 292).

For the bound, write $x$ for the product of the coordinates in $J$ and $J'$.
Each partial product has house at most $e^\Lambda$, since $\ell|J|\le\Lambda$ and $\ell|J'|\le\Lambda$.
So $x$ has house at most $e^{2\Lambda}$ ([lines 320–333](../Edition/P/NumberFields/B/BoundedSquarefreeKernelRelations.lean#L320-L333)).
The coefficients $\sigma x$ then have a weighted bound from the basis coordinate bound and the lift bounds ([lines 334–343](../Edition/P/NumberFields/B/BoundedSquarefreeKernelRelations.lean#L334-L343)).
A cited degree and weight estimate for the relation, plus a cited error estimate using the frame size condition, closes at $e^{8\Lambda}$ ([lines 344–355](../Edition/P/NumberFields/B/BoundedSquarefreeKernelRelations.lean#L344-L355)).
The basis, span, and estimate lemmas are used at their statements.

#### Bounded shear data

The `normal` field is filled at [line 417](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L417) by [`bounded_taylor_shear_data`](../Edition/P/NumberFields/B/BoundedTaylorLiftsAndShearInversion.lean#L246), which is [`exists_bounded_taylor_shear_data`](../Edition/P/NumberFields/B/BoundedTaylorLiftsAndShearInversion.lean#L157-L244).
Its type is [`boundedShearExistenceStatement`](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L215-L220).
Fix distinct indices $i_1$ and $i_2$, a nonzero $\gamma$, and bounds $\beta\le A$ with $2\le m$.
Assume every polynomial $\eta$ has a lift $P$ whose Taylor expansion agrees with $\gamma\eta$ below degree $m$.
For each $i$, also assume there are $a_i^0$ and an integral polynomial $P_i^0$ whose Taylor expansion agrees with $X_i-a_i^0X_{i_1}$ below degree $2$.
Assume the ideal approximation constant times the house of $\gamma$ is at most $e^\beta$.
The output is a [`BoundedTaylorRelations`](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L182-L190) record: shear coefficients $a$, corrections $h$, and their bounds and relations.

Two cited choice lemmas adjust the linear coefficients.
One shifts any element by a multiple of $\gamma$ to house at most $e^\beta$.
The other picks the shift at $i_2$ so every infinite place value lies between $e^A$ and $3e^A$ ([lines 160–161](../Edition/P/NumberFields/B/BoundedTaylorLiftsAndShearInversion.lean#L160-L161)).
Set $a_{i_1}=0$ and $a_i=a_i^0+\gamma t_i$ for $i\ne i_1$, where $t_i$ is the chosen shift ([lines 162–166](../Edition/P/NumberFields/B/BoundedTaylorLiftsAndShearInversion.lean#L162-L166)).

The correction starts from the residual $q_i$ of the degree $2$ lift.
That residual vanishes below degree $2$.
Applying the inverse shear gives $g_i$, still vanishing below degree $2$ ([lines 167–177](../Edition/P/NumberFields/B/BoundedTaylorLiftsAndShearInversion.lean#L167-L177)).
Set $h_{i_1}=0$. For $i\ne i_1$, $h_i$ keeps the terms of $g_i$ below degree $m$ and replaces each nonzero coefficient $c$ by $c+\gamma\tau(c)$.
The companion $U_i$ replaces each such coefficient by $-\tau(c)$ ([lines 171–173](../Edition/P/NumberFields/B/BoundedTaylorLiftsAndShearInversion.lean#L171-L173)).
For $i\ne i_1$, comparing coefficients shows that $g_i-h_i-\gamma U_i$ vanishes below degree $m$ ([lines 178–188](../Edition/P/NumberFields/B/BoundedTaylorLiftsAndShearInversion.lean#L178-L188)).

The record fields then read off the construction ([lines 189–244](../Edition/P/NumberFields/B/BoundedTaylorLiftsAndShearInversion.lean#L189-L244)).
House bounds away from $i_2$ and coefficient bounds for $h$ come from the shift choice.
Place bounds at $i_2$ come from the coset choice.
Vanishing below degree $2$ and total degree below $m$ come from $g_i$ and the truncation.
For the relation at $i\ne i_1$, the lift hypothesis supplies $P'$ for the remaining $\gamma$ multiple.
Then $P_i^0+P'$ has Taylor expansion agreeing with the sheared coordinate below degree $m$.
The choice and shear preservation lemmas are used at their statements.

#### Small coordinate solutions by iteration

The `parameter` field is filled at [line 419](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L419) by [`bounded_implicit_approximation`](../Edition/P/NumberFields/I/ImplicitPolynomialApproximationBounds.lean#L470), which is [`implicit_approximation_by_iteration`](../Edition/P/NumberFields/I/ImplicitPolynomialApproximationBounds.lean#L383-L468).
Its type is [`smallCoordinateSolutionStatement`](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L224-L232).
Fix distinct indices $i_1$ and $i_2$ and a bounded Taylor relations record $N$.
Assume $\ell$ and $\beta$ are nonnegative and $\ell+3\beta+3m(r+3)\le A$.
The output is a family $x$ of polynomials over $F$.
Each $x_i$ has weighted house sum at most $2e^{\ell-A}$ and zero constant coefficient.
Each $X_i-a_iX_{i_1}-x_i$ lies in the ideal generated by the jets away from $i_1$, plus terms of degree at least $m$.
Also $a_{i_2}x_{i_1}+x_{i_2}=X_{i_2}$.
For $i\ne i_1$, the residual $x_i$ plus $h_i$ evaluated at $x$ has degree at least $m$ in every term.

Each correction $h_i$ vanishes below degree $2$, so it lies in the square of the variable ideal ([lines 384–394](../Edition/P/NumberFields/I/ImplicitPolynomialApproximationBounds.lean#L384-L394)).
The place bounds make $a_{i_2}$ nonzero, with house of its inverse at most $e^{-A}$ ([lines 395–406](../Edition/P/NumberFields/I/ImplicitPolynomialApproximationBounds.lean#L395-L406)).
Write $\rho=2e^{\ell-A}$. The exponent budget gives $\rho\le1$ ([lines 407–419](../Edition/P/NumberFields/I/ImplicitPolynomialApproximationBounds.lean#L407-L419)).

The contraction step is the heart of the proof.
If every $z_i$ has weighted house sum at most $\rho$, then $h_i$ evaluated at $z$ has weighted house sum at most $\rho/2$ ([lines 420–447](../Edition/P/NumberFields/I/ImplicitPolynomialApproximationBounds.lean#L420-L447)).
Coefficients of $h_i$ have house at most $e^\beta$, and its support has at most $m^r$ exponents.
A cited quadratic estimate bounds the evaluation by $m^re^\beta\rho^2$.
The budget gives $m^re^\beta\rho\le1/2$, which leaves $\rho/2$.

The jets of $N$ are then written as the linear shear term plus $h_i$ evaluated at that term ([lines 448–460](../Edition/P/NumberFields/I/ImplicitPolynomialApproximationBounds.lean#L448-L460)).
The answer is the cited implicit iterate at step $m+1$ ([lines 461–468](../Edition/P/NumberFields/I/ImplicitPolynomialApproximationBounds.lean#L461-L468)).
Its size bound uses the contraction step and the inverse house bound.
Zero constant coefficient, the span membership, the linear identity at $i_2$, and the residual degree come from cited iterate lemmas.
Those lemmas and the quadratic estimate are used at their statements.

#### Residue classes from base digits

The `finite` field is filled at [line 399](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L399) by [`exists_bounded_residue_encoding`](../Edition/P/NumberFields/R/ResidueEncodingAndTraceDualBounds.lean#L290).
That name is [`bounded_residue_encoding_by_digits`](../Edition/P/NumberFields/R/ResidueEncodingAndTraceDualBounds.lean#L169-L289).
Its type is [`boundedResidueLiftStatement`](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L62-L65).
Fix a nonzero $a$ with house at most $e^A$.
The output is a tuple $t$ with $3$ blocks of $\mathrm{dual}$ entries.
Each entry has house at most $\mathrm{idealConstant}\cdot e^A$.
Every $x$ then agrees modulo $a$ with a squarefree-monomial value of $t$.
The integer coefficients are at most $2^{\mathrm{dual}}(e^A+2)$ in absolute value.

The proof starts with a selector tuple $u$ and an element $\theta$.
Modulo $a$, each $x$ is a sum over subsets $g$ of selector factors `leadingCoefficientSpace u g` times integer polynomials in $\theta$ ([lines 247–262](../Edition/P/NumberFields/R/ResidueEncodingAndTraceDualBounds.lean#L247-L262)).
A positive multiple $M$ of $a$ is chosen below $H^{2^{\mathrm{dual}}}$, where $H=\lfloor e^A\rfloor+1$.
The three raw blocks are $u_j$, $\theta^{2^j}$, and $H^{2^j}$.
Each raw entry is replaced by a congruent entry with house at most $\mathrm{idealConstant}\cdot\mathrm{house}(a)$ ([lines 190–198](../Edition/P/NumberFields/R/ResidueEncodingAndTraceDualBounds.lean#L190-L198)).

For the coefficients, each coefficient of these polynomials is reduced modulo $M$.
Reduction modulo $M$ does not change the class modulo $a$, since $a$ divides $M$.
The reduced coefficient is written in base $H$.
Its digits are placed by an inclusion-exclusion sum over subsets ([lines 209–212](../Edition/P/NumberFields/R/ResidueEncodingAndTraceDualBounds.lean#L209-L212)).
A cited three-block identity turns those digits back into the coefficient polynomials in $\theta$ ([lines 243–262](../Edition/P/NumberFields/R/ResidueEncodingAndTraceDualBounds.lean#L243-L262)).
Each digit is below $H$, so each digit is at most $e^A$.
At most $2^{\mathrm{dual}}$ signed digits are added, which gives the coefficient bound ([lines 263–289](../Edition/P/NumberFields/R/ResidueEncodingAndTraceDualBounds.lean#L263-L289)).
The selector representation, the multiple $M$, the entry reduction, and the three-block identity are used at their statements.

#### Linear Taylor relations from trace duals

The `conclusion7` field is filled at [lines 407–408](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L407-L408).
It applies [`weighted_relations_of_taylor_bounds`](../Edition/P/NumberFields/W/WeightedTaylorRelationsAndGenerators.lean#L74-L194) to three inputs.
Those inputs are a trace dual basis, a linear jet identity, and polynomial weight bound laws.
The result still takes the `shrink2` and `value` fields as inputs.
Its output type is [`differentLinearLiftStatement`](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L109-L113).
Fix a presentation, an index $i$, and $\delta$ in the different ideal with house at most $e^\Lambda$.
The output is a polynomial $P$ whose Taylor expansion agrees with $\delta X_i$ below degree $2$.
The weighted bound for $P$ is at level $4$ with constant $e^{40\Lambda}$.

Take an integral basis $\omega$ and its trace duals $\omega'$.
Since $\delta$ is in the different, each $\delta\omega'_j$ is an algebraic integer $z_j$ ([lines 75–78](../Edition/P/NumberFields/W/WeightedTaylorRelationsAndGenerators.lean#L75-L78)).
The `value` field writes each $\omega_j$ and each $z_j$ with bounded coefficients.
The third part of `shrink2` turns those coefficients into level $1$ polynomials $\Omega_j$ and $L_j$ ([lines 81–89](../Edition/P/NumberFields/W/WeightedTaylorRelationsAndGenerators.lean#L81-L89)).
Multiplication by $s_i$ on the basis gives an integer matrix $t_{jk}$.
The lifts satisfy the two matrix identities for $\Omega$ and $L$, with $t$ transposed in the second one ([lines 90–105](../Edition/P/NumberFields/W/WeightedTaylorRelationsAndGenerators.lean#L90-L105)).
They also satisfy $\sum_j \Omega_j(s)L_j(s)=\delta$, from $\sum_j\omega_j\omega'_j=1$ ([lines 106–115](../Edition/P/NumberFields/W/WeightedTaylorRelationsAndGenerators.lean#L106-L115)).
The linear jet input then gives the stated congruence for $\sum_j (X_i\Omega_j-\sum_k t_{jk}\Omega_k)L_j$.

Write $E=e^\Lambda$.
The presentation size gives $8\le E$, rank at most $E$, and the basis and constant bounds used below ([lines 24–73](../Edition/P/NumberFields/W/WeightedTaylorRelationsAndGenerators.lean#L24-L73)).
The lifts $\Omega_j$ have bound $E^3$, and the lifts $L_j$ have bound $E^4$.
Each matrix entry $t_{jk}$ is at most $E^3$ in absolute value ([lines 141–162](../Edition/P/NumberFields/W/WeightedTaylorRelationsAndGenerators.lean#L141-L162)).
So each product term has level $3$ bound $E^{14}$ ([lines 163–190](../Edition/P/NumberFields/W/WeightedTaylorRelationsAndGenerators.lean#L163-L190)).
Summing over the basis costs one more factor of $E$.
The total is below $E^{40}=e^{40\Lambda}$ at level $4$ ([lines 191–194](../Edition/P/NumberFields/W/WeightedTaylorRelationsAndGenerators.lean#L191-L194)).
The trace dual basis, the linear jet identity, and the weight bound laws are used at their statements.

#### Approximate jets from trace interpolation

The `germs` field is filled at [line 414](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L414) by [`trace_interpolation_polynomial_exists`](../Edition/P/NumberFields/T/TracePolynomialTaylorInterpolation.lean#L385-L517).
It takes the `shrink2` field as its only field input.
Its output type is [`approximateJetLiftStatement`](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L138-L141).
Fix a presentation, a level $m$, and a jet $\eta$ with weighted bound $B\ge0$.
The output is an integer polynomial $P$.
The residual jet $\eta$ minus the Taylor expansion of $P$ has bound $e^{10m\Lambda}$.
The polynomial $P$ has level $3m$ bound $e^{30m^3(r+\mathrm{dual})}B+e^{3m\Lambda}$.

At $m=0$ the proof returns $P=0$ ([lines 387–391](../Edition/P/NumberFields/T/TracePolynomialTaylorInterpolation.lean#L387-L391)).
For $m\ge1$, take the frame coefficients $c_i$ and trace duals $b'_i$ from the presentation.
The third part of `shrink2` lifts each $c_i$ to a level $1$ polynomial $\Pi_i$ ([lines 392–396](../Edition/P/NumberFields/T/TracePolynomialTaylorInterpolation.lean#L392-L396)).
Form $\Psi$ as a cutoff product.
The first factor applies `binomialCutoff m` to $\sum_i b'_i\Pi_i$.
The other factor is the Taylor sum of $\eta$ in the variables $X_i-s_i$, using only degrees below $m$ ([lines 397–399](../Edition/P/NumberFields/T/TracePolynomialTaylorInterpolation.lean#L397-L399)).
Then $Q$ takes the trace of each coefficient of $\Psi$, and $P$ rounds each trace to an integer ([lines 400–419](../Edition/P/NumberFields/T/TracePolynomialTaylorInterpolation.lean#L400-L419)).

Every exponent in $\Psi$ has each coordinate at most $3m$ ([lines 420–425](../Edition/P/NumberFields/T/TracePolynomialTaylorInterpolation.lean#L420-L425)).
So $P$ has the stated level $3m$ degree bound.
A cited trace identity says the low-degree coefficients of the Taylor expansion of $Q$ match $\eta$ ([lines 462–470](../Edition/P/NumberFields/T/TracePolynomialTaylorInterpolation.lean#L462-L470)).
The difference $R$ between $Q$ and $P$ has coefficient house at most $1/2$, by rounding.
A cited shifted bound turns that into the residual bound $e^{10m\Lambda}$ ([lines 438–461](../Edition/P/NumberFields/T/TracePolynomialTaylorInterpolation.lean#L438-L461)).
For the size of $P$, each rounded trace is at most rank times the coefficient house, plus $1/2$.
The weighted house bound for $\Psi$ and a cited size estimate give the stated constant ([lines 430–437](../Edition/P/NumberFields/T/TracePolynomialTaylorInterpolation.lean#L430-L437), [lines 478–515](../Edition/P/NumberFields/T/TracePolynomialTaylorInterpolation.lean#L478-L515)).
The frame data, the cutoff and trace identities, and the size estimates are used at their statements.

#### Shifting and extending a bounded presentation

The `extend` field is filled at [line 404](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L404) by [`bounded_presentation_of_shift`](../Edition/P/NumberFields/K/KernelApproximationAndIntegralLifts.lean#L165-L239).
Its type is [`translatedPresentationExtension`](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L94-L99).
The tuple $s'$ has $r'$ generators.
An embedding $e$ picks out $r$ of them, and each picked generator is $s_i+v_i$ for an integer $v_i$.
Assume $s$ has a bounded presentation at scale $\Lambda$, with $1\le\ell$, $\ell r'\le\Lambda$, $|v_i|\le e^\ell$, and every $s'_i$ of house at most $e^\ell$.
The output is a bounded presentation for $s'$ at scale $10\Lambda+5$.
A bounded presentation has two clauses ([lines 22–27](../Edition/P/NumberFields/W/WeightedIntegralLiftsAndShiftFlags.lean#L22-L27)): every algebraic integer lifts to squarefree coefficients with a bound, and real coefficients representing zero at every embedding are near integer coefficients representing zero.

Both clauses use one helper ([lines 141–163](../Edition/P/NumberFields/K/KernelApproximationAndIntegralLifts.lean#L141-L163)).
It lifts $x$ in the $s$ coordinates, then rewrites the coefficients for the shifted generators.
The rewritten coefficients represent $x$ in the $s'$ coordinates and are at most $e^{4\Lambda}(1+\mathrm{house}(x))$.
The lift clause is that bound, weakened to $e^{10\Lambda+5}$ ([lines 170–174](../Edition/P/NumberFields/K/KernelApproximationAndIntegralLifts.lean#L170-L174)).

For the approximation clause, round each real coefficient $x_J$ to an integer $n_J$.
The rounded value has house at most $e^{2\Lambda}$ ([lines 175–218](../Edition/P/NumberFields/K/KernelApproximationAndIntegralLifts.lean#L175-L218)).
At each embedding, the rounding errors are at most $1/2$, each squarefree monomial in $s'$ is at most $e^{\ell r'}$, and there are $2^{r'}$ terms.
The helper lifts the rounded value to coefficients $c'$.
The answer $n-c'$ represents zero.
Its distance from $x$ is at most $1/2+e^{4\Lambda}(1+e^{2\Lambda})$, which the scale bounds absorb into $e^{10\Lambda+5}$ ([lines 219–239](../Edition/P/NumberFields/K/KernelApproximationAndIntegralLifts.lean#L219-L239)).
The shifted coefficient estimate inside the helper is used at its statement.

#### Weighted value lifts from the frame

The `value` field is filled at [line 405](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L405) by [`bounded_value_lift_of_presentation`](../Edition/P/NumberFields/K/KernelApproximationAndIntegralLifts.lean#L294-L372).
Its type is [`weightedValueLiftStatement`](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L100-L103).
Given a bounded presentation with frame at parameters $\ell$ and $\Lambda$, every algebraic integer $x$ has squarefree coefficients $c$ with value $x$ and weighted bound $8d^2\mathrm{house}(x)+e^{2\Lambda}$, where $d=[F:\mathbb Q]$.

The frame gives coefficient families $c_i$, a scale $G$, and trace duals $b'_i$ to the values of the $c_i$ ([lines 296–301](../Edition/P/NumberFields/K/KernelApproximationAndIntegralLifts.lean#L296-L301)).
Set $q_i=\mathrm{Tr}(b'_ix)$ and $X_J=\sum_i q_ic_{iJ}$.
Then $x$ is the sum of the $q_i$ times the frame values, so $X$ represents $x$ with real coefficients.
The presentation also lifts $x$ to integer coefficients $c_0$.
Hence $X-c_0$ represents zero at every embedding ([lines 302–317](../Edition/P/NumberFields/K/KernelApproximationAndIntegralLifts.lean#L302-L317)).
The controlled approximation clause gives integer coefficients $c_1$ representing zero, within $e^\Lambda$ of $X-c_0$ ([line 318](../Edition/P/NumberFields/K/KernelApproximationAndIntegralLifts.lean#L318)).
The answer is $c_0+c_1$, and its value is $x$ ([lines 319–322](../Edition/P/NumberFields/K/KernelApproximationAndIntegralLifts.lean#L319-L322)).

For the bound, $2G|q_i|\le 8d\,\mathrm{house}(x)$ ([lines 323–333](../Edition/P/NumberFields/K/KernelApproximationAndIntegralLifts.lean#L323-L333)).
The trace bound gives a factor $d$, and the frame gives $\mathrm{house}(b'_i)G\le4$.
Summing over the $d$ frame families, with each weighted frame coefficient at most $2G$, gives $|X_J|e^{\ell|J|}\le 8d^2\mathrm{house}(x)$ ([lines 334–351](../Edition/P/NumberFields/K/KernelApproximationAndIntegralLifts.lean#L334-L351)).
The answer differs from $X_J$ by at most $e^\Lambda$, and $e^\Lambda e^{\ell|J|}\le e^{2\Lambda}$ since $\ell r\le\Lambda$ ([lines 352–372](../Edition/P/NumberFields/K/KernelApproximationAndIntegralLifts.lean#L352-L372)).
The trace dual expansion and trace bound lemmas are used at their statements.

#### Assembling the bounded presentation

The `jacobianMatrix` field is filled at [line 402](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L402) by [`parameter_choice_assembly2`](../Edition/P/NumberFields/A/ApproximationParameterEstimates.lean#L357-L490).
Its type is [`boundedPresentationReduction`](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L80-L82): the trace dual frame, trace dual multiplier, simultaneous approximation, residue encoding, frame decomposition, and integer kernel inputs give a bounded presentation.
The output statement is [`boundedPresentationStatement`](../Edition/P/NumberFields/W/WeightedIntegralLiftsAndShiftFlags.lean#L29-L32).
Write $\ell$ for the dual core variant, $X$ for the log approximation scale, and $d$ for the degree.
The proof sets $D=16\ell X$, $A=4D$, and $\Lambda=10^5\ell^2X$ ([lines 362–383](../Edition/P/NumberFields/A/ApproximationParameterEstimates.lean#L362-L383)).

The frame input gives $\ell+1$ generators $s^c$ with a trace dual frame at $G=(2g)^\ell g$, where $g$ is $\lceil 8\ell d\cdot\mathrm{idealApproximationConstant}(F)\rceil$ ([lines 364–369](../Edition/P/NumberFields/A/ApproximationParameterEstimates.lean#L364-L369)).
The multiplier input gives one more generator $s'$ of house at most $e^{7D}$ ([lines 388–389](../Edition/P/NumberFields/A/ApproximationParameterEstimates.lean#L388-L389)).
The simultaneous approximation input gives a nonzero $a$ of house at most $e^A$.
If $h$ pairs integrally with the frame and $s'h$ is near its trace dual, then $ah$ is near the trace dual of $\mathcal O_F$ ([lines 390–403](../Edition/P/NumberFields/A/ApproximationParameterEstimates.lean#L390-L403)).
The residue encoding input gives $3\ell$ generators for residues modulo $a$ ([line 404](../Edition/P/NumberFields/A/ApproximationParameterEstimates.lean#L404)).
The frame decomposition input gives $\ell+1$ more generators adapted to $a$ ([lines 406–407](../Edition/P/NumberFields/A/ApproximationParameterEstimates.lean#L406-L407)).

The presentation tuple appends the four blocks: $s^c$, then $s'$, then the residue generators, then the decomposition generators ([lines 408–420](../Edition/P/NumberFields/A/ApproximationParameterEstimates.lean#L408-L420)).
That is $5\ell+3$ generators, at most $7\ell$ since $\ell\ge2$.
Every generator has house at most $e^{200\ell X}$ ([lines 425–447](../Edition/P/NumberFields/A/ApproximationParameterEstimates.lean#L425-L447)).
A cited assembly lemma then reduces the presentation clauses to one approximation obligation, with the integer kernel input passed to it ([lines 452–453](../Edition/P/NumberFields/A/ApproximationParameterEstimates.lean#L452-L453)).
Given approximation data, a cited lemma produces $h$ matching the trace data.
The omitted generator $s'$ puts $h$ in the set that $a$ controls.
For each $x\in\mathcal O_F$, the residue and decomposition blocks give an integer within $1/4$ of $\mathrm{Tr}(hx)$ by the total error estimate. Since this holds for every $x$, the traces are integral ([lines 454–490](../Edition/P/NumberFields/A/ApproximationParameterEstimates.lean#L454-L490)).
The scale bounds and the approximation lemmas in this last step are used at their statements.

#### Squarefree remainder at infinite places

The `infinite` field is filled at [line 400](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L400) by [`exists_bounded_squarefree_remainder`](../Edition/P/NumberFields/S/SquarefreeExpansionByProductChains.lean#L236-L403).
Its type is [`boundedFrameDecompositionStatement`](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L66-L73).
Fix a bounded trace dual frame $b$ with bound $G\ge1$, a nonzero $a$ with house at most $e^A$, and $\log$ approximation scale plus $\log(2G)$ at most $A$.
Write $d$ for the dual core variant of $F$.
The output is a tuple $t$ of $d+1$ integers, each with house at most $e^{3A}$.
For every $x$, the product $ax$ splits as $\sum_i \mathrm{value2}\ t\ (c_i)\, b_i + ax_1$.
The remainder $x_1$ has house at most $e^{10dA}$.
Each coefficient $c_iJ$ is at most $e^{10dA}(1+\mathrm{house}(ax))$ in absolute value.

For each infinite place $w$, set $\lambda_w=A-\log w(a)$.
A cited place lemma gives $\lambda_w\ge0$ and a weighted sum bound for the $\lambda_w$.
Cited place lemmas then give $z$ with $w(az)$ between $\mu e^A$ and $3\mu e^A$, and integers $u_i$ with $w(u_i)$ between $\mu e^{A-\lambda_w2^i/2^d}$ and three times that.
Here $\mu$ is the ideal approximation constant.
The tuple $t$ has last coordinate $az$ and other coordinates $u_i$ ([lines 273–291](../Edition/P/NumberFields/S/SquarefreeExpansionByProductChains.lean#L273-L291)).

For $k<2^d$, the bits of $k$ choose a mask on the coordinates of $t$.
The chain term $M_k$ is the product of the chosen coordinates, with $g=\lceil\mu e^A\rceil$ in each unchosen place.
The last coordinate is always chosen, so $a$ divides every $M_k$.
At each place, $w(M_k)$ lies between $E^{d+1}e^{-\lambda_w k/2^d}$ and $(4E)^{d+1}e^{-\lambda_w k/2^d}$, where $E=\mu e^A$ ([lines 292–342](../Edition/P/NumberFields/S/SquarefreeExpansionByProductChains.lean#L292-L342)).
A private lemma turns those bounds into a ratio bound between consecutive terms, a lower bound at $k=0$, and an end bound against $w(a)$ ([lines 184–234](../Edition/P/NumberFields/S/SquarefreeExpansionByProductChains.lean#L184-L234)).

A second private lemma applies a cited expansion lemma along the chain ([lines 15–103](../Edition/P/NumberFields/S/SquarefreeExpansionByProductChains.lean#L15-L103)).
It regroups the expansion coefficients by mask.
The powers of $g$ from unchosen places fold into the coefficients.
The remainder is divisible by $a$, and the quotient is $x_1$.
A power bound lemma then folds the chain constants into $e^{10dA}$ ([lines 133–181](../Edition/P/NumberFields/S/SquarefreeExpansionByProductChains.lean#L133-L181)).
The cited place and expansion lemmas are used at their statements.

#### Dyadic jet shift

The `shift` field is filled at [line 422](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L422) by [`dyadic_jet_substitution_assembly`](../Edition/P/NumberFields/T/TranslatedMonomialsAndDyadicJets.lean#L522), which is [`dyadic_jet_substitution_of_bounds`](../Edition/P/NumberFields/T/TranslatedMonomialsAndDyadicJets.lean#L288-L520).
Its type is [`boundedTaylorShiftReduction`](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L289).
The two inputs are the bounded representatives statement and the representative coefficients statement.
Fix an exponent $\mu$ of degree between $1$ and $m-1$, and an integer $M$.
The output is a polynomial $P$ in the evaluation ideal at $s$.
After the truncated inverse substitution $\Phi$, the coefficient of $P$'s Taylor expansion at $\mu$ is $M\gamma$ when $\mu$ is concentrated at $i_1$, and $M$ otherwise.
For every other positive-degree exponent $\nu$ below degree $m$, the coefficient vanishes unless `RefinedMonomialOrder i₁ i₂ ν μ` holds.
Put $b=\gamma$ for a pure $i_1$ power and $b=1$ otherwise. The weighted jet bound is $|M|\,\mathrm{house}(b)\,8^m e^{\ell\deg\mu-(\mu_{i_1}-\mu_{i_2})A}+e^{6m^2 A}$.

The representatives input gives $\Gamma$ with triangular congruences and the three weighted house bounds at $i_1$, $i_2$, and the other coordinates.
The coefficients input then reads the product $\prod_i\Gamma_i^{\mu_i}$ after substitution.
Its coefficient at $\mu$ is $1$, and it vanishes at other exponents of degree below $m$ with no greater weight pair ([lines 303–312](../Edition/P/NumberFields/T/TranslatedMonomialsAndDyadicJets.lean#L303-L312)).

The proof builds a second polynomial $Q$ from relation generators.
When $\mu$ is not concentrated at $i_1$, $Q$ is $X_{i_1}^{\mu_{i_1}}$ times the relation generators raised to $\mu_i$.
Its substituted Taylor expansion agrees below degree $m$ with $(s_{i_1}+X_{i_1})^{\mu_{i_1}}\prod_{i\ne i_1}X_i^{\mu_i}$.
A private triangular lemma gives coefficient $1$ at $\mu$ and vanishing off the refined order ([lines 61–114](../Edition/P/NumberFields/T/TranslatedMonomialsAndDyadicJets.lean#L61-L114)).
When $\mu$ is concentrated at $i_1$, $Q$ is zero instead.

Set $W=Mb\prod_i\Gamma_i^{\mu_i}$. The correction uses precisely the positive-degree exponents $\nu$ below degree $m$ satisfying `RefinedMonomialOrder i₁ i₂ ν μ`.
For each such exponent the proof picks an algebraic integer $c_\nu$ so that $\gamma c_\nu$ is within $e^\beta$ in house of the coefficient gap between the substituted $W$ and the substituted Taylor expansion of $MQ$.
The multipliers $c_\nu$ form a jet $z$, with an extra $M$ at $\mu$ in the concentrated case.
The covering hypothesis lifts $\gamma$ times the substituted $z$ to a polynomial $P'$.
The answer is $P=MQ+P'$ ([lines 343–375](../Edition/P/NumberFields/T/TranslatedMonomialsAndDyadicJets.lean#L343-L375)).
Write $T$ for the Taylor expansion of $P$ over the field. Below degree $m$, the proof obtains $T(\Phi')=W(\Phi')+E$ with error jet $E$.
Each error coefficient has house at most $e^\beta$.
The constant coefficient vanishes, so $P$ lies in the evaluation ideal.
The coefficient at $\mu$ and the vanishing off the order read off the same identity ([lines 376–462](../Edition/P/NumberFields/T/TranslatedMonomialsAndDyadicJets.lean#L376-L462)).

For the bound, substitute the inverse $G'$ to obtain $T=W+E(G')$ below degree $m$ ([lines 414–426](../Edition/P/NumberFields/T/TranslatedMonomialsAndDyadicJets.lean#L414-L426)).
The unscaled $\Gamma$ product has weighted house sum at most $8^{\deg\mu}e^{\ell\deg\mu-(\mu_{i_1}-\mu_{i_2})A}$ ([lines 189–224](../Edition/P/NumberFields/T/TranslatedMonomialsAndDyadicJets.lean#L189-L224)). The proof multiplies by the bound on $Mb$ and uses $8^{\deg\mu}\le8^m$ ([lines 486–501](../Edition/P/NumberFields/T/TranslatedMonomialsAndDyadicJets.lean#L486-L501)).
Substituting the Taylor relations into $E$ costs at most $e^{6m^2A}$ ([lines 137–187](../Edition/P/NumberFields/T/TranslatedMonomialsAndDyadicJets.lean#L137-L187), [lines 226–278](../Edition/P/NumberFields/T/TranslatedMonomialsAndDyadicJets.lean#L226-L278)).
The cited inverse, congruence, and house lemmas are used at their statements.

#### Shifted presentation assembly

The `presentation` field is filled at [line 426](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L426) by [`bounded_presentation_reduction`](../Edition/P/NumberFields/B/BoundedIntegralPresentationAssembly.lean#L369), which is [`assemble_bounded_presentation`](../Edition/P/NumberFields/B/BoundedIntegralPresentationAssembly.lean#L221-L367).
Its type is [`shiftedPresentationReduction`](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L278-L279).
The three inputs are the bounded presentation statement, the bounded trace frame statement, and the translated presentation extension.
Fix $K$ and $\theta$ with house at most $e^{3D}$, where $D$ is the log approximation scale.
The output is a tuple $s'$ of length at most $9d$, with two distinct indices and an integer shift $v$.
One coordinate is $\theta+v$.
No coordinate equals an integer $u$ with $|u|\le K$.
The tuple carries a bounded presentation with frame at scale $2\cdot10^6d^2(D+\log(K+1))$.

The first input gives a base tuple $s_0$ of length at most $7d$.
Its coordinates have house at most $e^{200dD}$.
It carries a bounded presentation at scale $10^5d^2D$ ([lines 29–32](../Edition/P/NumberFields/W/WeightedIntegralLiftsAndShiftFlags.lean#L29-L32)).
Set $L=D+\log(K+1)$ and $g=\lceil e^{300dL}\rceil$.
The second input at $g$ gives a frame tuple $t$ of length $d+1$.
Each $t_j$ has house at most $2g$ and value at least $g/2$ at every infinite place ([lines 44–49](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L44-L49)).

Each base coordinate and $\theta$ is shifted by $K+1+\lceil\mathrm{house}(x)\rceil$.
A private lemma shows the shifted value never equals a bounded integer ([lines 78–98](../Edition/P/NumberFields/B/BoundedIntegralPresentationAssembly.lean#L78-L98)).
The frame coordinates avoid bounded integers by the place lower bound, since $g>2K$.
The new tuple $s'$ lists the shifted base, then $t$, then shifted $\theta$ ([lines 273–286](../Edition/P/NumberFields/B/BoundedIntegralPresentationAssembly.lean#L273-L286)).
Every coordinate has house at most $2g$, so the house scale is $\ell=\log(2g)$.

First weaken the base presentation to scale $\Lambda_1=10^5d^2 L$. The extension input moves it to $s'$.
It needs $1\le\ell$, shifts and coordinates bounded by $e^\ell$, and $\ell$ times the new length at most $\Lambda_1$.
Both hold by the choice of $g$ and the length bound.
The result is a bounded presentation for $s'$ at $10\Lambda_1+5$, then weakened to the stated scale ([lines 307–335](../Edition/P/NumberFields/B/BoundedIntegralPresentationAssembly.lean#L307-L335)).
The frame coefficients extend by zero from the $t$ block to all of $s'$.
Extension preserves the value and the weighted coefficient bound ([lines 31–53](../Edition/P/NumberFields/B/BoundedIntegralPresentationAssembly.lean#L31-L53)).
The three inputs are used at their statements.

#### Leading jet lift by elimination

The `symbol` field is filled at [line 413](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L413) by [`taylor_elimination_step_assembly`](../Edition/P/NumberFields/D/DifferentIdealAndEliminationBounds.lean#L276-L519).
It takes the `shrink2`, `value`, `generators`, `conclusion7`, and `power` fields as inputs.
Its output type is [`leadingJetLiftStatement`](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L133-L137).
Fix a presentation and a polynomial $P$ whose Taylor expansion vanishes below degree $a$.
Assume the jet of $P$ has weighted bound $B\ge1$ at level $a+1$.
The output is a polynomial $P'$ with the same jet below degree $a+1$.
Its weighted bound is at level $4a+1$ with constant $e^{70(a+1)^2\Lambda}B$.

Take a bounded element $\delta$ of the different ideal ([line 291](../Edition/P/NumberFields/D/DifferentIdealAndEliminationBounds.lean#L291)).
The `conclusion7` field gives chart lifts whose jets agree with $\delta X_i$ below degree $2$ ([line 293](../Edition/P/NumberFields/D/DifferentIdealAndEliminationBounds.lean#L293)).
The `power` field then puts $P$ in the $a$-th power of the evaluation ideal ([line 295](../Edition/P/NumberFields/D/DifferentIdealAndEliminationBounds.lean#L295)).
The `generators` field gives $4^r$ bounded generators $\kappa_j$ of that ideal ([line 296](../Edition/P/NumberFields/D/DifferentIdealAndEliminationBounds.lean#L296)).
A cited expansion writes the jet of $P$ below degree $a+1$ as a sum over products of $a$ generators, with coefficients $q_f$ ([line 301](../Edition/P/NumberFields/D/DifferentIdealAndEliminationBounds.lean#L301)).

Each coefficient is split as $q_f$ equals a remainder plus $c_f\delta^a$ ([lines 303–311](../Edition/P/NumberFields/D/DifferentIdealAndEliminationBounds.lean#L303-L311)).
The remainder has house at most $e^{(a+1)\Lambda}$ ([lines 312–330](../Edition/P/NumberFields/D/DifferentIdealAndEliminationBounds.lean#L312-L330)).
The quotient part collects into a jet $\eta$ that vanishes below degree $a$ ([lines 335–351](../Edition/P/NumberFields/D/DifferentIdealAndEliminationBounds.lean#L335-L351)).
So the jet of $P$ is the remainder sum plus $\delta^a\eta$, below degree $a+1$.

The answer $P'$ has two sums ([lines 395–396](../Edition/P/NumberFields/D/DifferentIdealAndEliminationBounds.lean#L395-L396)).
The first sum lifts each remainder to an integer polynomial and multiplies by the same product of generators.
The second sum runs over exponents $\mu$ of degree $a$.
It lifts the coefficient $\eta_\mu$ and multiplies by the matching product of chart lifts.
That product has jet $\delta^a$ times the monomial $\mu$, below degree $a+1$ ([lines 358–374](../Edition/P/NumberFields/D/DifferentIdealAndEliminationBounds.lean#L358-L374)).
Together the two sums rebuild the jet of $P$ ([lines 397–422](../Edition/P/NumberFields/D/DifferentIdealAndEliminationBounds.lean#L397-L422)).

Lifts of single values come from the `value` field and the third part of `shrink2` ([lines 375–381](../Edition/P/NumberFields/D/DifferentIdealAndEliminationBounds.lean#L375-L381)).
The [second part](../Edition/P/NumberFields/D/DifferentIdealAndEliminationBounds.lean#L384-L387) of `shrink2` bounds products. The [first part](../Edition/P/NumberFields/D/DifferentIdealAndEliminationBounds.lean#L461) bounds Taylor coefficients.
The coefficient $\eta_\mu$ is bounded by dividing the degree $a$ coefficient equation by $\delta^a$ ([lines 433–499](../Edition/P/NumberFields/D/DifferentIdealAndEliminationBounds.lean#L433-L499)).
The house of $\delta^{-1}$ is at most $1$, so the division costs nothing.
A cited cost estimate absorbs both sums into $e^{70(a+1)^2\Lambda}B$ ([lines 500–519](../Edition/P/NumberFields/D/DifferentIdealAndEliminationBounds.lean#L500-L519)).
The different element, the generator expansion, the coefficient split, and the cost estimate are used at their statements.

#### Bounded representatives from the small solution

The `small` field is filled at [line 420](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L420) by [`derive_from_point_reduction`](../Edition/P/NumberFields/F/FrequencyProfilesAndTaylorSubstitution.lean#L13-L289).
It takes the `parameter` field as its only field input.
Its output type is [`boundedRepresentativesStatement`](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L232-L239).
Fix distinct indices $i_1$ and $i_2$ and a bounded Taylor relations record $N$.
Assume $\ell$ and $\beta$ are nonnegative and $\ell+3\beta+3m(r+3)\le A$.
The output is a family $\Gamma$ of polynomials over $F$.
It is triangularly congruent to the jets of $N$, in the sense of [`TriangularCongruence`](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L194-L198).
The weighted house sums are at most $8e^{\ell-A}$ at $i_1$, $8e^{\ell+A}$ at $i_2$, and $8e^\ell$ elsewhere.

At $m=0$ the proof returns $\Gamma=0$, since every term has degree at least $0$ ([lines 16–19](../Edition/P/NumberFields/F/FrequencyProfilesAndTaylorSubstitution.lean#L16-L19)).
For $m\ge1$, start from the small solution $x$ given by the `parameter` field ([line 15](../Edition/P/NumberFields/F/FrequencyProfilesAndTaylorSubstitution.lean#L15)).
Write $\delta_j=X_j-a_jX_{i_1}-x_j$ for the defect of $x$ from the linear shear.
Each defect lies in the jet ideal plus terms of degree at least $m$ ([lines 46–47](../Edition/P/NumberFields/F/FrequencyProfilesAndTaylorSubstitution.lean#L46-L47)).
Write $e_{ij}$ for the derivative of $h_i$ in direction $j$, evaluated at $x$.
For $i\ne i_1$, the first-order correction $T_i=\delta_i+\sum_j e_{ij}\delta_j$ then matches the jet of $N$ at $i$ modulo $I^2+L$, where $I$ is the jet ideal and $L$ consists of terms of degree at least $m$ ([lines 55–68](../Edition/P/NumberFields/F/FrequencyProfilesAndTaylorSubstitution.lean#L55-L68)).
The error is $x_i+h_i(x)\in L$ plus a Taylor remainder quadratic in the defects.

One direction still needs care.
Write $k_j=X_j-x_j-a_jx_{i_1}$ and $w=X_{i_1}-x_{i_1}$.
Then $T_i$ splits as $k_i+\sum_j e_{ij}k_j-S_iw$, where $S_i=a_i+\sum_j e_{ij}a_j$ ([lines 105–114](../Edition/P/NumberFields/F/FrequencyProfilesAndTaylorSubstitution.lean#L105-L114)).
At $i_2$ the factor $S_{i_2}$ is $a_{i_2}(1+\varepsilon)$ for a small correction $\varepsilon$ ([lines 92–98](../Edition/P/NumberFields/F/FrequencyProfilesAndTaylorSubstitution.lean#L92-L98)).
A finite geometric sum $u$ inverts it modulo terms of degree at least $m$ ([lines 99–106](../Edition/P/NumberFields/F/FrequencyProfilesAndTaylorSubstitution.lean#L99-L106)).
For $i\ne i_2$, the quotients $q_i=S_iu$ have weighted house sum at most $1$ ([lines 215–222](../Edition/P/NumberFields/F/FrequencyProfilesAndTaylorSubstitution.lean#L215-L222)).

The answer sets $\Gamma_{i_1}=x_{i_1}$ and $\Gamma_{i_2}=T_{i_2}$ ([lines 115–119](../Edition/P/NumberFields/F/FrequencyProfilesAndTaylorSubstitution.lean#L115-L119)).
For $i\ne i_1,i_2$, the proof sets $\Gamma_i=k_i+\sum_j(e_{ij}-q_i e_{i_2j})k_j$.
This equals $T_i-q_i T_{i_2}$ modulo $L$ since the omitted $w$ term has coefficient $-S_i(-\varepsilon)^m$ ([lines 270–282](../Edition/P/NumberFields/F/FrequencyProfilesAndTaylorSubstitution.lean#L270-L282)).
The three house bounds follow from the size of $x$, the size of the defects, and the bound on $q_i$ ([lines 223–260](../Edition/P/NumberFields/F/FrequencyProfilesAndTaylorSubstitution.lean#L223-L260)).
The exponent budget enters through a cited parameter estimate ([line 124](../Edition/P/NumberFields/F/FrequencyProfilesAndTaylorSubstitution.lean#L124)).
The Taylor remainder bound, the derivative bound, and the parameter estimate are used at their statements.

#### Assembling the Taylor shift flag

The `flag` field is filled at [line 424](../Edition/P/NumberFields/L/LocalIdealGeneratorsAndMonomialOrder.lean#L424) by [`assemble_truncated_shift_estimates`](../Edition/P/NumberFields/T/TruncatedTaylorShiftEstimates.lean#L180-L415).
It takes the `conductor`, `jets`, `normal`, `inverse`, `shift`, and `order` fields as inputs.
Its output type is [`taylorShiftFlagExistenceStatement`](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L261-L267).
Fix a presentation, distinct indices $i_1$ and $i_2$, and a nonzero $\delta$ of bounded house.
Assume each $\delta X_i$ and each sheared coordinate has a lift below degree $2$.
The output is a weighted Taylor shift flag, in the sense of [`WeightedTaylorShiftFlag`](../Edition/P/NumberFields/A/ArithmeticPresentationAndJetLiftingInputs.lean#L199-L213).
Its height bound is $500(m+1)^5(\Lambda+\mathrm{dual})$.
Its total weight bound is $m^5$ times the log scale, plus $40m^4(r+\mathrm{dual})(r+1)^m$.

At $m<2$ there are no positive degree exponents below $m$.
The proof returns the identity flag, with step $1$ and weight $0$ ([lines 200–215](../Edition/P/NumberFields/T/TruncatedTaylorShiftEstimates.lean#L200-L215)).
For $m\ge2$, set $\gamma=\delta^{m^3}$.
The `conductor` field lifts every jet to a multiple of $\gamma$, below degree $m$ ([line 223](../Edition/P/NumberFields/T/TruncatedTaylorShiftEstimates.lean#L223)).
Set $\beta$ to the log of the ideal approximation constant, plus $m^3$ times the log scale.
Set $A=\ell+3\beta+3m(r+3)$, so $\gamma$ meets the size hypothesis at level $\beta$ ([lines 233–244](../Edition/P/NumberFields/T/TruncatedTaylorShiftEstimates.lean#L233-L244)).

The `normal` field then gives bounded Taylor relations at levels $\beta$ and $A$ ([line 245](../Edition/P/NumberFields/T/TruncatedTaylorShiftEstimates.lean#L245)).
The `inverse` field gives a truncated inverse $\Phi$ of the sheared coordinates ([line 246](../Edition/P/NumberFields/T/TruncatedTaylorShiftEstimates.lean#L246)).
For each $\mu$ with $1\le\deg\mu<m$ and each integer $N$, the `shift` field gives a polynomial in the evaluation ideal ([line 247](../Edition/P/NumberFields/T/TruncatedTaylorShiftEstimates.lean#L247)).
Its $\mu$ coefficient after substitution by $\Phi$ is $N\gamma$ when $\mu$ is a pure $i_1$ power, and $N$ otherwise.
For $\nu\ne\mu$ of positive degree below $m$, the coefficient at $\nu$ vanishes unless `RefinedMonomialOrder i₁ i₂ ν μ` holds.
The `order` field gives the rank that turns that vanishing into vanishing above $\mu$ ([line 248](../Edition/P/NumberFields/T/TruncatedTaylorShiftEstimates.lean#L248)).

The flag itself is $\Phi$ with that rank ([lines 277–278](../Edition/P/NumberFields/T/TruncatedTaylorShiftEstimates.lean#L277-L278)).
Its step at $\mu$ is $\gamma$ for a pure $i_1$ power and $1$ otherwise.
Its weight records the lift cost, the $\gamma$ cost, and the order term $-(\mu_{i_1}-\mu_{i_2})A$ ([lines 274–276](../Edition/P/NumberFields/T/TruncatedTaylorShiftEstimates.lean#L274-L276)).
For the shift property, the `jets` field replaces the shift polynomial by one with the same jet and a polynomial bound ([lines 330–332](../Edition/P/NumberFields/T/TruncatedTaylorShiftEstimates.lean#L330-L332)).
Substitution by $\Phi$ keeps coefficients below degree $m$, since each $\Phi_i$ has zero constant term ([lines 81–93](../Edition/P/NumberFields/T/TruncatedTaylorShiftEstimates.lean#L81-L93)).
The bound then splits into $|N|e^{\mathrm{wt}\,\mu}$ plus the height term ([lines 340–375](../Edition/P/NumberFields/T/TruncatedTaylorShiftEstimates.lean#L340-L375)).

For the total weight, the order term sums to zero over all exponents ([lines 377–382](../Edition/P/NumberFields/T/TruncatedTaylorShiftEstimates.lean#L377-L382)).
That cancellation is part of the `order` field.
The remaining terms are counted by the two bounds from the same field.
There are at most $(r+1)^m$ exponents, and at most $m$ pure $i_1$ powers ([lines 383–415](../Edition/P/NumberFields/T/TruncatedTaylorShiftEstimates.lean#L383-L415)).
The six field inputs are used at their statements.

<!-- passage-translation:end -->

Part 4 of the same archive series offers a useful comparison with `project-02 P.M83202 77–83`. Its slope-one estimate implies the third bound simply by enlarging the coefficient of $D$ from $B_t$ to $C_t$. The public Fields wrapper uses the direct `project-13` proof described above.

## Why the final Witt evaluation must be both zero and nonzero

<!-- passage-translation:start -->
[The binary-form estimate](../Edition/P/NumberFields/C/ConstraintWeightsForBinaryFormRadicals.lean#L77-L95)
is `w024765` in project 13, `P.M84219:72–249`. Its proof uses a coordinate
that survives reduction and a polynomial that vanishes on the reduced data.
The contradiction needs **the same polynomial** on both sides.

### What the statement assumes

Lines 72–77 fix $e_0\ge1$ and $q\ge3$. Along with the numerical parameters
and the function $B$, the theorem takes three inputs.

| Input | Role in this proof |
| --- | --- |
| `w184031 : w072961` | Existence of witness systems. |
| `w632393 : w316428 q s w187845 kf` | Supplies the auxiliary polynomial data at the chosen length. |
| `hB` | A projective bound for the nonzero Witt vanishing rule `w509073` at the sizes in lines 74–76. |

The conclusion is the binary-form radical bound `w074723` at
$1/(n+1)$ with parameter `w242830 B s w187845 kf q n`. Lines 78–80
introduce the field, forms and evaluation data, assume the conclusion
fails and unfold the height threshold. Lines 81–90 choose the length
$\ell$, set $m$ to `w187845 ℓ` and $\kappa$ to `kf ℓ`, and determine the
instance size $k$ and $Q=B(k)$. These choices precede the selection
of the prime.

### Which hypotheses produce the contradiction

1. **Keep six factors invertible.** Line 172 specializes `hB` to get
   `hC`. The product of $s_0,n_0,M,z(\mathrm{inl}\,0),G'(0,1)$ and
   the Bézout constant `w965044` is nonzero (208–211). Its logarithmic
   norm is at most $kJ$ (212–235). [The call to the vanishing rule](../Edition/P/NumberFields/C/ConstraintWeightsForBinaryFormRadicals.lean#L241-L244)
   at lines 236–237 supplies a prime $p>k$, a ring map $\sigma$ into
   Witt vectors, a proof that the image of the product is a unit, and
   `w225853`. Splitting the product gives six units (238–239).
2. **Identify the polynomial.** [The factorization lemma](../Edition/P/NumberFields/W/WittGraphRadicalBoundParameters.lean#L45-L52)
   uses homogeneity, the Bézout identity and the last two units. The call
   `w948340` at line 240 yields $q$ Witt vectors $\theta$ with distinct
   zeroth coefficients (`hθ`) and an equality for the mapped form
   (`w628723`). The former enters the auxiliary certificate at lines
   241–243. The latter lets lines 244–248 rewrite its membership proof
   `hE` in terms of the very equations used by `hC`.
3. **Evaluate once.** [The rule](../Edition/P/NumberFields/W/WittVanishingAndRuleInequalities.lean#L33-L51)
   says that **every** member of the specified null space evaluates to
   zero. At [line 249](../Edition/P/NumberFields/C/ConstraintWeightsForBinaryFormRadicals.lean#L254)
   the application `w225853 _ hE` gives that equality for the transformed
   coordinate power. But the fourth unit, `w026888`, makes the same
   evaluation nonzero by [`frobenius_power_eval_ne_zero`](../Edition/P/NumberFields/W/WittGraphAndBinaryFormLifting.lean#L101-L105) (`w308051`)
   (`P.M70271:95–99`). The evaluation reduces to a power of a nonzero
   element. This contradicts the equality.

The reduction theorem supplies the universal vanishing assertion. The
auxiliary certificate supplies its particular argument. Neither alone
would give the contradiction.
<!-- passage-translation:end -->

## Three proof chains, unpacked

The passage translation above stops where the binary-form proof starts. What follows traces, in
`project-13`, the three places where the guide previously appealed to a named input without opening
it: the passage from approximate evaluation to exact Witt vanishing, the witness system and the Witt
factorisation, and the recursive descent behind the first conjunct. Archive line numbers are those
of the restored `project-13` modules; links go to the reading edition, whose lines differ.

### From `w561528` to exact vanishing: `w923919` is proved, not rounded

The gap is real but it is closed in `project-13`, in four steps. The approximate statement is
[`PrimeApproximationForRuleSystem`](../Edition/P/NumberFields/S/ScaledLatticeRealizationAndFrobeniusData.lean#L48-L63),
`w561528` at `P.M74154:36–47`. Given nonzero `M` with `w370835 M ≤ m·J`, it first chooses a prime `q ≤ 2J^10`. For each admissible `y,e` it then gives a lattice model `L` at accuracy
`1/(1200·m^6)` and, for every `q`-twisted `y'`, the bound `|val(x.eval L) − val(x.eval (stage, y'))|
≤ w756867 x · (1/(1200·m^6))` for `x ∈ w395860 T s`. The exact statement consumed at
`P.M84219:74–76` is
[`nonzeroWittVanishing`](../Edition/P/NumberFields/W/WittVanishingAndRuleInequalities.lean#L42-L51),
i.e. `w509073 = w923919 (· ≠ 0)` at `P.M47063:35–44`. For inputs satisfying its height, relation and weight constraints, it gives a prime `p` and a map `σ` with
`IsUnit (σ M)`, `k < p`, and `w546075` vanishing for `σ ∘ z`, without a denominator or an error term.

**Step 1: the slope gives an approximate rule statement.**
[`lengthBoundHolds`](../Edition/P/NumberFields/E/ExplicitAbcParametersAndBoundPredicates.lean#L53-L56)
(`w731778`, `P.M55066:47–50`) has conclusion `w196341`, the
[`ruleApproximationStatement`](../Edition/P/NumberFields/W/WittVanishingAndRuleInequalities.lean#L95-L102)
at `P.M47063:87–94`, whose accuracy is `1/T.k` and whose twist is by `(WittVector.frobenius)^[T.n −
T.dep l]`. Assuming `n ≤ a`, the slope hypothesis yields the packaged rule bound via
[`length_bound_holds_of_le`](../Edition/P/NumberFields/L/LengthBoundFromSuperadditivity.lean#L17-L84)
(`w316807`, `P.M71893:12–13`). There one chooses the scaling instance `s` and the parameter
$m_T = 2\,T.k\cdot w472919(a^2,a,20\,T.k^4)$ (`P.M71893:17–20`), applies the slope `w175935`
(`P.M23577:7–10`, itself
[`core_slope_hypothesis`](../Edition/P/NumberFields/B/BoundedAbcInequalities.lean#L27-L34),
`w282740` at `P.M30189:22–29`) at that $m_T$ to obtain `q, L, p, τ` and the `1/(1200·m_T^6)`
estimate (`P.M71893:30–34`), converts the Frobenius twist by `w183539` (`P.M71893:38–40`), and feeds
the estimate to
[`approximate_rules_of_valuation_control`](../Edition/P/NumberFields/A/ApproximateRulesFromValuationControlPart3.lean#L26-L66)
(`w132419`, `P.M03919:21–29`), whose conclusion is the same approximate rule inequality at accuracy
`1/m_T`. Inside that lemma the error is not rounded: it enters a weighted-ratio estimate with the
two explicit terms `14·m·(35·m^3)·(1/(1200·m^6))/s.N` and `2·(35·m^3)·(1/(1200·m^6))`, and only then
is absorbed (`P.M03919:58–61`). A second weighted-ratio step, using the scaling bound `hs` obtained
from `w700763` at `P.M71893:17` and applied at `P.M71893:47`, passes from `1/m_T` to `1/T.k`
(`P.M71893:67–79`). The scaling bound `w680903` is used at its type here.

The three weighted-ratio lemmas are short. Write $S = \sum_f c_f$ for the weight total of a rule,
with every $c_f \ge 0$.
[`rule_inequality_perturbation`](../Edition/P/Arithmetic/R/RuleInequalityPerturbationBoundsPart2.lean#L37-L53)
(`w915868`, `P.M81095:32–48`) moves a rule inequality $(S-\gamma)R \le \sum_f c_f(a_f+b_f) + e$ to
values $R', a'_f, b'_f$ that are each within $\delta$ of $R, a_f, b_f$. A list induction,
[`weighted_pair_sum_perturbation_le`](../Edition/P/Arithmetic/R/RuleInequalityPerturbationBoundsPart2.lean#L20-L35)
(`P.M81095:15–30`), gives $\sum_f c_f(a_f+b_f) \le \sum_f c_f(a'_f+b'_f) + 2\delta S$, and
$(S-\gamma)(R'-R) \le |S-\gamma|\,\delta$, so the error becomes $e + (|S-\gamma| + 2S)\,\delta$. In
`w132419` the first explicit term above is $e$ and the second is $\delta$.
[`combined_rule_error_le_inv_m`](../Edition/P/Arithmetic/R/RuleInequalityPerturbationBoundsPart2.lean#L55-L85)
(`w739605`, `P.M81095:50–80`) then absorbs them. It assumes $1 \le k \le m$, $1 \le m\cdot s.N$,
$0 \le C \le k^2$ and $0 \le \gamma \le k$. The term $e$ equals $490/(1200\,m^2\,s.N)$, which is at
most $490/(1200\,m)$ because $m\cdot s.N \ge 1$. Since $|C-\gamma| + 2C \le 3m^2$, the second
contribution is at most $3m^2\cdot 70/(1200\,m^3) = 210/(1200\,m)$, and the two add to
$700/(1200\,m) \le 1/m$.
[`weighted_ratio_error_bound`](../Edition/P/Arithmetic/W/WeightedSumScalingErrorPart2.lean#L31-L46)
(`w733290`, `P.M54510:26–41`) is the rescaled form used at `P.M71893:67–79`. It assumes a scale
$l_0 > 0$ with $|R - l_0 D| \le \eta\, l_0$ and each $a_f, b_f$ within $\eta\, l_0$ of
$l_0 a'_f, l_0 b'_f$. The same induction,
[`weighted_sum_le_scaled_add_error`](../Edition/P/Arithmetic/W/WeightedSumScalingErrorPart2.lean#L10-L29)
(`P.M54510:5–24`), followed by division by $l_0$, gives
$(S-\gamma)D \le \sum_f c_f(a'_f+b'_f) + (|S-\gamma| + 2S)\,\eta + e/l_0$. In `w316807` the scale
$l_0$ is the scaled relative mass, $\eta = 1/(20\,T.k^4)$ and $e = 1/m_T$.

**Step 2: approximate rules give denominator vanishing.**
[`uniform_bound_of_length_bound`](../Edition/P/Arithmetic/N/NumberFieldVanishingBoundTransfers.lean#L56-L110)
(`w505443`, `P.M91207:51–53`) assumes `0 < n ≤ a` and `hM : w731778 …` at input size `5a²`. At size `a` it gives the package
[`projectiveBoundHolds`](../Edition/P/NumberFields/E/ExplicitAbcParametersAndBoundPredicates.lean#L47-L52)
(`w213642`, `P.M55066:41–46`) for
[`denominatorWittVanishing`](../Edition/P/NumberFields/W/WittVanishingAndRuleInequalities.lean#L55-L67)
(`w072665`, `P.M47063:48–60`). It chooses a prime `q ≤ 2J^10` before the admissible `y,e,ρ`, then a prime `p ≠ q` and `σ` with `k < p` and `IsUnit (σ M)`. For every `z` with `q^e·z = σ∘y`,
the conclusion `w546075 p n s k z (map σ ρ) pl g τ γ` is exact. The proof instantiates `hM` to get
`q` and then `p, σ, N` with the Frobenius-twisted approximate inequalities (`P.M91207:87–96`),
rewrites an arbitrary such `z` into stage form by
[`scaled_lift_compatibility_holds`](../Edition/P/NumberFields/W/WeightFiltrationTransferLemmas.lean#L413-L433)
(`w828961`, `P.M37811:407–427`, whose second component says the mapped relations still vanish), and
closes with `vanishing_of_membership_and_lengths` (`P.M91207:97–105`). That lemma's statement,
[`VanishingFromStageBounds`](../Edition/P/Arithmetic/W/WittPointNullMembershipIngredients.lean#L95-L106)
(`w747823`, `P.M76373:89–100`), takes approximate rule inequalities at accuracy `1/(sz k)` together
with null-membership and stage-length bounds as hypotheses and concludes `vanishesOnWittNullSpace`
with no error term. Its proof (`w812492`, `P.M17534:53–117`) is by contradiction: a nonzero stage
evaluation (`P.M17534:57–58`) is propagated to the last stage, compared by monotonicity and a
finrank ratio bound, and closed by `linarith` (`P.M17534:110–117`). So exactness comes from that
dimension contradiction, not from rounding `1/(1200·m^6)`: the error is weakened to `1/T.k` — for
`Auxiliary4` this is exactly `1/(sz k)`, the accuracy hypothesised in `w747823`.

**Step 3: denominator vanishing gives balanced vanishing.**
[`balanced_vanishing_of_remainder`](../Edition/P/Arithmetic/N/NumberFieldVanishingBoundTransfers.lean#L235-L314)
(`w401520`, `P.M91207:230–232`) uses `1 ≤ e₀` (lines 123–124), `0 < n ≤ a`, the denominator package at size `6a²`, and a bounded-integral-remainder
input `hR : w407550`. It chooses, for each `j < s`, an approximant `c j` to a power of `q` divided
by `z (u j)` from `hR` (`P.M91207:263–272`), checks admissibility of the scaled tuple
(`P.M91207:273–280`), applies the denominator form, and converts back using
`hz'` at the `inl` coordinates, i.e. a power of `q` times `z'` is `σ (z l)`
(`P.M91207:281–309`), extracting `IsUnit (σ M)` from the unit of `σ (M · ∏ z (u j))`.
The conclusion is `w265919` (`P.M47063:46`), i.e. `w923919` with `ok u := ∀ φ, house u ≤ 3‖φ u‖`.

**Step 4: balanced vanishing gives nonzero vanishing.**
[`nonzero_vanishing_of_balanced`](../Edition/P/Arithmetic/N/NumberFieldVanishingBoundTransfers.lean#L427-L478)
(`w486392`, `P.M91207:422–424`) uses `1 ≤ e₀` (lines 346–347), `0 < n ≤ a`, the balanced package at size `3a`, and a place-bounds input. For each `j` it
factors `m_j · z (u j) = U_j · V_j` with `m_j ≠ 0` and `U_j` balanced. The logarithmic houses of `U_j,V_j` exceed that of `z (u j)` by at most
`log (9·w281795 F)`, and that of `m_j` is at most `log (9·(w281795 F)^2)` (`P.M91207:431–436`). The factorisation lemma `w715643` is used at that
call site. It then applies the balanced form to the extended data at scale `2J`
(`P.M91207:458–461`), extracts `IsUnit (σ M)` from `IsUnit (σ (M · ∏ m_j))` (`P.M91207:462–463`),
converts the vanishing back (`P.M91207:464–469`, via the named lemma `w496967`), and gets each
`σ (m_j)` a unit to supply the unit argument to `w496967` (`P.M91207:470–473`); the `ok`-condition
`z (u j) ≠ 0` of `w509073` is the `hu` input hypothesis (`P.M91207:428,436`).

**Wiring.** In the abc proof these steps are assembled in term mode at `P.M11723:120–134`: `w979751`
feeds `w316807 slope …` into `w505443`, then `w401520`, then `w486392`, and `w114651` passes the
result as `hB` to `w024765` (see
[`projective_estimate_of_slope`](../Edition/P/NumberFields/E/ExplicitAbcTowerBounds.lean#L125-L139)).
`P.M84219` then specialises `hB` at `P.M84219:172–176` and consumes it at `P.M84219:236–237`.
Downstream, `w205976` (`P.M11723:288–293`) only enlarges constants in the resulting bound. The
principal remaining named inputs used at their types in this exposition are `w282740`'s inputs,
`w680903`, `w715643`, `w496967`, `w837817` (`P.M91207:297–299`),
and the hypotheses of `w747823`. With those inputs and the stated changes of parameters, the cited modules give the following sequence of reductions
`w561528 → w196341 → w072665 → w265919 → w509073`. The first step uses the uniform slope hypothesis `w175935`, not a single instance of `w561528`.

### The witness system, the bounded Bézout identity, and the Witt factorisation

Only `w072961` (used at `P.M84219:133`) is a hypothesis of `w024765` among these three; the
bounded shear Bézout identity `w618993` (applied at `P.M84219:137–138`) and the Witt factorisation
`w948340` (applied at `P.M84219:240`) are proved theorems invoked inside its proof. Their statements live
in `P.M09725` and `P.M47644`; their proofs are in `P.M36672`, `P.M70271`,
`P.M10020`, `P.M35917`, and `P.M08771`.

**The five relations.** Coordinates are indexed by
[`witnessIndex`](../Edition/P/NumberFields/G/GraphWittFamilyHeightSetup.lean#L16)
`= Fin 10 ⊕ Fin (r^2+1)` (`w966525`, `P.M09725:10`), hence $r^2+11$ in total.
Write $z_i=z(\mathrm{inl}\,i)$, $u_j=z(\mathrm{inr}\,j)$, and $G'$ for the
sheared form. The system
[`auxiliaryPolynomialSystem`](../Edition/P/NumberFields/G/GraphWittFamilyHeightSetup.lean#L18-L24)
(`w597723`, `P.M09725:12–18`) is, verbatim in content,

1. $s_0^r\,G'(z_0,z_1)=z_2^{\,r}z_3$;
2. $n_0\,G'(z_0,z_1)=\bigl(\prod_j u_j^{\mathrm{ex}\,r\,j}\bigr)z_6$;
3. $z_4z_2+z_5z_7=s_0$;
4. $z_7=z_0^{K}\prod_j u_j^{\mathrm{ex}\,r\,j-1}$;
5. $z_8z_0+z_9z_1=M$.

Here $\mathrm{ex}(r,0)=r$ and $\mathrm{ex}(r,j)=j$ for $j>0$ (`P.M48689:14`, opened at `P.M09725:8`).
The record
[`FactorizationDataConditions`](../Edition/P/NumberFields/G/GraphWittFamilyHeightSetup.lean#L30-L41)
(`w817248`, `P.M09725:24–35`) asserts through its field `rel` that $\mathrm{eval}\,z\;(w597723\ldots i)=0$
for all five $i$. Its other fields are `lead`, $G'(0,1)\ne0$, `ne`,
$s_0,n_0,M,z_0,z_7\ne0$; `w373745`, $r\,\mathrm{lh}(s_0)\le o$,
$\mathrm{lh}(n_0),\mathrm{lh}(M)\le o$, and every coefficient of $G'$ has
logarithmic house at most $o$; `range`, $0\le A\le qh+o$; `point`,
$\mathrm{lh}(z_0),\mathrm{lh}(z_1)\le h+o$ and $h-o\le\lambda(z_0)$; `unit`,
$r\,\mathrm{lh}(z_2)\le qh-A+o$ and $\mathrm{lh}(z_3)\le A+o$;
`w464261`, $K(h-o)+(1-2/r)A-N-o\le\lambda(z_7)$; and `all`,
$\mathrm{lh}(z_l)\le(K+q+1)(h+o)$ for every coordinate $l$.

**Existence of the system.** The statement
[`WitnessSystemExistence`](../Edition/P/NumberFields/G/GraphWittFamilyHeightSetup.lean#L46-L54)
(`w072961`, `P.M09725:40–48`) assumes $2\le r$, $G$ homogeneous of degree $q$,
$0\le H$ with coefficient houses at most $e^H$, $b\ne0$,
$\mathrm{eval}\,[a,b]\,G\ne0$, and
$w202772\,q\,r\,F\,H\le\mathrm{ht}(a/b)$, and returns
$j,A,z,s_0,n_0,M$ satisfying `w817248` for the shear
$G'(X,Y)=G(X-jY,Y)$ (`w051846`, `P.M09725:20–22`). Its proof is assembled in
two layers. First,
[`graph_data_of_integral_components`](../Edition/P/NumberFields/A/ArithmeticEstimatesForIntegralGraphData.lean#L143-L147)
(`w728226`, `P.M42504:137–141`) derives `w072961` from three named inputs:
a threshold comparison `w299028`, integral data `w944542`, and graph bounds
`w564528`. Second,
[`graph_data_of_place_and_remainder`](../Edition/P/NumberFields/B/BalancedCoordinatesAndGraphEstimates.lean#L437-L449)
(`w170381`, `P.M36672:432–444`) supplies those inputs from a place-bounds
hypothesis and a bounded-remainder hypothesis, using in particular a balanced
sheared pair, power scaling and bounded power decomposition, a product
relation, and a bounded linear combination; those component lemmas are used
at their types in that term. The shear itself is not arbitrary:
[`BoundedShearedPairExists`](../Edition/P/NumberFields/A/ArithmeticEstimatesForIntegralGraphData.lean#L72-L89)
(`w613604`, `P.M42504:66–83`) already gives $j\le d+q$,
$(x-jy)b=ya$, $y\ne0$, $G'(0,1)\ne0$, $G'(x,y)\ne0$, place lower bounds for
$x$, and logarithmic-house bounds for $x$, $y$, $G'(x,y)$, and every
coefficient of $G'$.

That $j$ is chosen by counting. In
[`exists_bounded_good_shear`](../Edition/P/Arithmetic/A/ArchimedeanShearSelectionAndBounds.lean#L153-L187)
(`w214889`, `P.M24989:148–182`) put $n=d+q$. The `zeros` are the
$j<n+1$ with $G(-j,1)=0$; there are at most $q$ of them
(`P.M24989:155–161`). For each infinite place $w$, the `small` indices with
$2(n+1)w(x+jy)<\max(w x,w y)$ number at most one, so over all places at most
$d$ (`P.M24989:152–160`). Since $q+d<n+1$, some $j$ in the range $n+1$ is in
neither set (`P.M24989:162–168`); for that $j$, $G'(0,1)=G(-j,1)\ne0$ and the
place estimate of `w142738` gives the required lower bound
(`P.M24989:169–182`).

**The bounded Bézout identity.** The statement is
[`BoundedShearBezout`](../Edition/P/NumberFields/W/WittGraphRadicalBoundParameters.lean#L35-L43)
(`w272142`, `P.M47644:29–37`): for $1\le q$, $G$ homogeneous and squarefree
over $F$, $G'(0,1)\ne0$, $0\le B$, and $\mathrm{lh}$ of every coefficient of
$G'$ at most $B$, there are $\beta\ne0$ and $u,w\in\mathcal O_F[T]$ with
$u\,g+w g'=\beta$ for $g(T)=G'(1,T)$ and $\mathrm{lh}(\beta)\le 8q^2(B+1)$.
At `P.M84219:137–138` it is applied with $B=o$. The proof
[`exists_bounded_shear_bezout`](../Edition/P/NumberFields/W/WittGraphAndBinaryFormLifting.lean#L115-L123)
(`w618993`, `P.M70271:109–117`) rewrites the shear as a shear matrix, transports
homogeneity and squarefreeness along it, and delegates to
[`binary_bezout_from_univariate_bounds`](../Edition/P/Arithmetic/B/BinaryShearsAndBoundedBezoutIdentities.lean#L354-L368)
(`w367093`, `P.M10020:348–362`) with three named inputs. The degree/separability
input,
[`dehomogenize_degree_and_separable`](../Edition/P/Arithmetic/B/BinaryShearsAndBoundedBezoutIdentities.lean#L291-L331)
(`w875930`, `P.M10020:285–325`), shows the dehomogenised polynomial has
degree $q$ (here the leading coefficient is $G'(0,1)\ne0$) and is separable, since otherwise a
squared factor would homogenise to a squared factor of the sheared form $G'$. The height input,
[`separable_bezout_height_bound`](../Edition/P/Arithmetic/B/BinaryFormEvaluationAndPrimeLoss.lean#L60-L122)
(`w278890`, `P.M35917:55–117`), takes the resultant Bézout identity for $f$
and $f'$ (`P.M35917:62–73`), bounds every coefficient house of $f$ and $f'$
by $x=q e^{B'}$ (`P.M35917:83–101`), bounds the Sylvester determinant by
$(q+(q-1))!\,x^{q+(q-1)}$ (`P.M35917:102–111`), and closes with
`factorial_mul_pow_le_exp`
([`factorial_mul_pow_le_exp`](../Edition/P/Arithmetic/B/BinaryFormEvaluationAndPrimeLoss.lean#L32-L58),
`w481262`, `P.M35917:27–53`), namely
$(q+(q-1))!\,(q e^{B'})^{q+(q-1)}\le e^{8q^2(B'+1)}$. This is where the
constant $8q^2(B+1)$ comes from; the third input `w232617` supplies both
`DehomogenizationIdentities` components used in `w367093` (map compatibility and the coefficient identity).

**The Witt factorisation.** The statement is
[`WittFactorizationOfBezout`](../Edition/P/NumberFields/W/WittGraphRadicalBoundParameters.lean#L45-L52)
(`w541874`, `P.M47644:39–46`). Let $p$ be prime and $G$ homogeneous of degree $q\ge1$. Given the Bézout identity over $\mathcal O_F$
and units $\sigma(G(0,1))$, $\sigma(\beta)$, there are
$\theta:\mathrm{Fin}\,q\to W(\overline{\mathbb F}_p)$, injective on zeroth
coefficients, with $\mathrm{map}\,\sigma\,G=
\sigma(G(0,1))\prod_v(Y-\theta_vX)$ in the form
[`splitBinaryForm`](../Edition/P/NumberFields/W/WittNullSpaceAuxiliaryConditions.lean#L25-L26)
(`w328949`, `P.M08980:20–21`). The proof
[`exists_witt_factorization`](../Edition/P/NumberFields/W/WittGraphAndBinaryFormLifting.lean#L146-L157)
(`w948340`, `P.M70271:140–151`) maps the Bézout identity across $\sigma$
(`P.M70271:143–148`) and applies the core splitting
[`witt_form_splitting`](../Edition/P/Arithmetic/S/StageEstimatesAndWittFormSplitting.lean#L384-L445)
(`w080047`, `P.M08771:379–440`) to $\mathrm{map}\,\sigma\,G$. There the
dehomogenised $f$ has degree $q$ and leading coefficient $\sigma(G(0,1))$;
reducing coefficients by $\mathrm{constantCoeff}$ preserves degree, sends
$\beta$ to a nonzero constant, and turns the Bézout identity into
separability of the reduced polynomial (`P.M08771:382–401`). Hence it has
$q$ distinct residue roots (`P.M08771:402–411`), the derivative is nonzero at
each (`P.M08771:415–419`), and each simple residue root lifts by Hensel's
lemma for the $(p)$-adic Witt ring to a root $\theta_v$ with
$(\theta_v)_0$ that root
([`exists_witt_root_of_simple_residue_root`](../Edition/P/Arithmetic/S/StageEstimatesAndWittFormSplitting.lean#L340-L376),
`w223989`, `P.M08771:335–371`). The $q$ lifted roots exhaust the roots of
$f$, giving $f=C(\sigma(G(0,1)))\prod_v(X-\theta_v)$, and homogenising back
(`P.M08771:438–440`) gives the stated binary factorisation. At
`P.M84219:240` the two unit hypotheses are exactly the fifth and sixth factors
of $\Pi$ split at `P.M84219:238–239`; distinctness of the $(\theta_v)_0$ is
what the certificate at `P.M84219:241–243` consumes.

### The recursive descent behind the first conjunct
The induction is `hMainInduct` inside [`height_bound_of_system_descent`](../Edition/P/Arithmetic/I/IteratedProjectiveLevelBounds.lean#L97-L117)
(`w113920`, `P.M65039:92–112`), proving [`TowerHeightBound`](../Edition/P/Arithmetic/C/CharpolyTangentHeightDescent.lean#L406-L408) (`w631774`,
`P.M04379:400–402`) from its named components `w155274`, `w634614`, `w336088`, `w111832`, and `w151413`. Fix a counterexample $x_0$ over $k$ of
relative degree $d$, with $a$ the $d$ nonleading characteristic-polynomial coefficients
[`lmulCharpolyCoeffs`](../Edition/P/Arithmetic/C/CharpolyTangentHeightDescent.lean#L170) (`w913974`, `P.M04379:164`). The induction state at
`P.M65039:113–116` is $\forall s\,L\,\mathcal L\,c$, $\mathcal L.s=s$ ($s$ still-free coordinates among the $d$ coefficients), $d+n+2\le L$, $\mathcal
L$ of size $2^{2^L}$, regular at $a$, $2^{2^{f^{[s]}L}}\le w497112$ where $f(L)=W(L)+d+3$ and $W(L)=w476793\,d\,n\,L$, and
$(v075329\,d\,n\,s\,L)\cdot(v319926\,c+w067547\,(w497112\,d\,n)\,k)\le\mathrm{ht}(x_0)$, implies `False`. Here $v319926\,c=1+\sum\mathrm{ht}(c_i)$
(`P.M04379:34`), [`descend_point_through_preimmersion`](../Edition/P/Arithmetic/C/CharpolyTangentHeightDescent.lean#L389-L395) is $v075329$
(`P.M04379:383–389`), and [`factorialTowerBound`](../Edition/P/Arithmetic/T/TangentHeightAndRootInvariantStatements.lean#L66) is $W$, namely
$\mathrm{towerExponent}(((d+3)!^6)^3,\,2(n+2),\,L+8(d+3))$ with $\mathrm{towerExponent}(K,k,L)=10^{12}(K+1)^3k(L+1)$
([`towerExponent`](../Edition/P/Arithmetic/T/TangentHeightAndRootInvariantStatements.lean#L28), `P.M57360:23,31,61`). The counterexample assumption
gives $\mathrm{ht}(x_0)/(n+2)\le w481695\,x_0$ (`P.M65039:104–112`).

**Base case $s=0$.** The component `w336088` ([`zeroDimHeightBound`](../Edition/P/Arithmetic/C/CharpolyTangentHeightDescent.lean#L348-L350),
`P.M04379:342–344`) says $\sum_l\mathrm{ht}(a_l)+d<G\,g\cdot v319926\,c$ when $\mathcal L.s=0$. At `P.M65039:119–130` it is applied with
$G=v538031\,d\,3$, $g=2^{2^L}$, together with $\mathrm{ht}(x_0)\le\sum_l\mathrm{ht}(a_l)+d$, the first part of `w111832`
([`charpolyCoeffHeightComparison`](../Edition/P/Arithmetic/C/CharpolyTangentHeightDescent.lean#L371-L375), `P.M04379:365–369`). Since
$v075329\,d\,n\,0\,L=v538031\,d\,3\,(2^{2^L})$ (`P.M04379:384`), the state inequality at $s=0$ is contradicted by `linarith`.

**Inductive step.** Let $W=W(L)$ and $Q_T=2(2^{2^W}+1)^d\cdot v075329\,d\,n\,s\,(W+d+3)$. The component `w151413`
([`HeightComparison`](../Edition/P/Arithmetic/C/CharpolyTangentHeightDescent.lean#L382-L387), `P.M04379:376–381`) is applied at $Q_T$
(`P.M65039:146–152`). Monotonicity in the scale exponent and $2^{2^W}\le w497112$ give the required height inequality (`P.M65039:137–149`). The result is a bounded
relation $w739731\,(2^{2^W})\,(\mathrm{ht}(x_0)/(Q_T+1))\,(a\circ\mathcal L.e)$. Then `w634614`
([`RegularStateReduction`](../Edition/P/Arithmetic/C/CharpolyTangentHeightDescent.lean#L339-L344), `P.M04379:333–338`) produces $\mathcal L',c'$
regular at $a$, of size $(2^{2^W}+2)^{d+3}$, with $\mathcal L'.s+1=\mathcal L.s$ — one fewer free coordinate — and $v319926\,c'\le
v319926\,c+(2^{2^W}+1)^d\cdot\mathrm{ht}(x_0)/(Q_T+1)$ (`P.M65039:155–156`). The size bound is enlarged to $2^{2^{W+d+3}}$ by `w087642` (`P.M65039:20–30`,
used at `P.M65039:167`), and the height budget is transported by `w980788` (`P.M65039:67–71`, at `P.M65039:157–165`) and `w786316` (`P.M65039:73–90`,
at `P.M65039:166–167`), so the induction hypothesis applies at $(s,W+d+3)$.

Inside `w151413`, the extra polynomial constraint is the $\xi$-dichotomy in
[`height_estimate_of_lifting_data`](../Edition/P/Arithmetic/J/JacobianLiftingAndHeightEstimates.lean#L412-L480) (`w653428 : w678471`,
`P.M46469:406–474`; `w678471` is `P.M04379:397–399`). If a free coordinate of $a$ vanishes, that case is closed directly (`P.M46469:416–419`).
Otherwise one takes a tangent matrix $v$ from `w116457` (`P.M46469:421`) and the family $\xi$ from `v625783` (`P.M46469:422`) and splits by `w094405` (`P.M04379:346–351`): either
the bounded relation already holds (`P.M46469:430–432`), or the tangent-lift relation `w419946 ξ a v` holds (`P.M46469:433`). In the second case the
extension `w679797` represents each nonzero value $\xi_i(a)$ among its coordinates, and each coordinate is $P(a)$ for a bounded integer
polynomial $P$ (`P.M04379:358–363`, applied at `P.M46469:434–435`); the height-gap bound at $\mathrm{ht}(x_0)/(2(n+2))$ (`P.M46469:441–453`) and the
coefficient bound from `w111832` (`P.M46469:454–458`) then feed `w885023`, yielding the bounded relation for $a\circ\mathcal L.e$
(`P.M46469:468–474`). The proofs of `w336088` and `w634614` themselves are components assembled elsewhere (`P.M63413:134–145`); here only their
statements and call sites are used.

**Closing the constants.** Three proved estimates in `P.M65039` finish. First, $W(L)+d+3\le((d+3)!)^{76}(n+2)L$ for $d+2\le L$ (`w038460`,
`P.M65039:190–212`), hence the $d$-fold iterate satisfies $X:=f^{[d]}(d+n+2)\le\bigl(((d+3)!)^{76}(n+2)\bigr)^d(d+n+2)$ (`w692167`,
`P.M65039:225–232`; [`level_iterate_le_factorial_power_mul`](../Edition/P/Arithmetic/I/IteratedProjectiveLevelBounds.lean#L230-L237)). Second, given
the growth input `w575420` and $d+2\le L$, $v075329\,d\,n\,s\,L\le 2^{2^{2^{f^{[s]}L+s+13}}}$ (`w713612`, `P.M65039:263–306`;
[`recursive_level_triple_exp_bound`](../Edition/P/Arithmetic/I/IteratedProjectiveLevelBounds.lean#L268-L311)), whose base case is
$v538031\,d\,3\,(2^{2^L})\le2^{2^{2^{L+13}}}$ (`w201310`, `P.M65039:234–261`). Third, with $Z=((d+3)!)^{80(d+1)}(n+2)^{d+1}$ one has $X+d+13<Z$
(`P.M65039:311–323`), so $2\cdot v075329\,d\,n\,d\,(d+n+2)\le2\cdot2^{2^{2^{X+d+13}}} =2^{2^{2^{X+d+13}}+1}\le2^{2^{2^Z}}=T_3(Z)$ and
$w497112=2^{2^X}\le2^{2^Z}=T_2(Z)$ (`P.M65039:326–334`;
[`explicit_projective_level_bound`](../Edition/P/Arithmetic/I/IteratedProjectiveLevelBounds.lean#L313-L339), proving `w224391` at `P.M04379:403–405`).
The start $s=d$, $L=d+n+2$, $\mathcal L=v008273\,d$ (`P.M65039:40–46`) has parameter height $1$ (`P.M65039:59–62`), and $w236386=2\cdot
v075329\,d\,n\,d\,(d+n+2)$ (`P.M04379:388`, `P.M65039:168–180`) is the recursive coefficient before enlargement to the displayed first-conjunct constant.
