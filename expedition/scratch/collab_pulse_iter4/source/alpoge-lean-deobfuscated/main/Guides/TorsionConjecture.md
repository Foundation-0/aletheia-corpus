# Uniform torsion and the role of complex conjugation

The proof bounds more than the $K$-rational torsion. It first bounds a set of geometric torsion points fixed by a specified subgroup of the Galois group, then injects the rational torsion into that set. The key counting trick is to use a factorial to put all the points at one level **without** paying for all the torsion at that level.

The [entry point](../EntryPoints/project-01/TorsionConjecture.lean#L67-L85) is in project 01. This guide follows the Alpöge–Anonymous–Claude source and records a reading of the proof without a fresh Lean build or independent verification.

## Which points are counted?

Let $\Omega=\overline{\mathbb Q}$. The source takes $K$ to be a number field inside $\Omega$, and $A/K$ a group object over $\operatorname{Spec}K$ whose structure map is proper and geometrically integral. Its dimension $a$ is read from the topological Krull dimension (`Statements.TorsionConjecture 13–19` and `Statements.TorsionConjecture 27–31`).

Choose **upper bounds** $a\le g$ and $[K:\mathbb Q]\le d$. Set

$$
C_g=\operatorname{ack}(6,g+9),\qquad B(g,d)=(C_g d)^{C_g}.
$$

For fixed $g$ this is polynomial in $d$. The exponent and the factor in the base are the same integer (`Statements.TorsionConjecture 43`). For $d=0$ the field-degree hypothesis is impossible. The public statement imposes no positivity hypothesis on $a$.

Define a set of algebraic numbers
$$
U=\{x\in\Omega:\ \exists y\in\Omega,\ \forall e:\Omega\hookrightarrow\mathbb C,\ e(y)=\overline{e(x)}\}.
$$

The **same** $y$ must work for every embedding. Write $H_K$ for the automorphisms of $\Omega$ over $K$ fixing every element of $U$. The two inequalities in `TorsionCM` are

$$
\#\{P\in A(\Omega)_{\rm tors}:\ \forall s\in H_K,\ sP=P\}\le B(g,d),
\qquad
\# A(K)_{\rm tors}\le B(g,d).
$$

The source uses `Set.encard`, so a finite upper bound includes finiteness. These are cardinality bounds on the whole sets, uniform in the variety. The predicate `IsCM` in this statement applies to an algebraic **number**. There is no complex multiplication hypothesis on $A$ (`Statements.TorsionConjecture 59–72` and `Statements.TorsionConjecture 81–86`).

The separate `CMFieldProperties` conjunct supplies three kinds of witnesses (`Statements.TorsionConjecture 74–75` and `P.M49195 7–26`).

* A root of unity $\zeta$ has $y=\zeta^{-1}$ because every complex image has norm one.
* An element of a totally real number field has $y=x$.
* For a CM field one takes the field's complex conjugation applied to $x$ and uses its compatibility with each embedding.

These are inclusions in $U$. No converse characterization of $U$ is needed.

## Turning fixed points into matrix equations

Write $I=\operatorname{Fin}(a)\sqcup\operatorname{Fin}(a)$, with $2a$ indices (`P.M64548 8`). For each positive $n$ the source uses an injective homomorphism
$$
t_n:(\mathbb Z/n)^I\longrightarrow A(\Omega)
$$
whose image is exactly the points killed by $n$. The Galois action is represented by matrices $\rho_n$ in these coordinates (`P.M97374 14–17` and `P.M97374 32–36`). Lean writes the group law on points multiplicatively, so `P ^ n = 1` is $nP=0$ here.

Fix an embedding $e:\Omega\hookrightarrow\mathbb C$. The proof works with a group of automorphisms $s$ of $\mathbb C$ fixing an auxiliary field, a restriction $r$ satisfying $e(r(s)x)=s(e(x))$, and the operation $c(s)=\mathrm{conj}\circ s\circ\mathrm{conj}$ (`P.M74371 88`, `P.M74371 100` and `P.M97374 41`). If $x\in U$ has witness $y$, then
$$
e(r(c(s))x)=\overline{s(e(y))}
=\overline{e(r(s)y)}=e(r(s)x).
$$

The last equality uses the same witness at $e\circ r(s)$. Thus $r(s)^{-1}r(c(s))\in H_K$. If $P=t_n(p)$ is fixed by $H_K$, the two matrices have the same effect on $p$,
$$
\rho_n(r(c(s)))p=\rho_n(r(s))p\qquad\text{for every }s.
$$
See `P.M76827 16–38`. This implication is enough for the upper bound.

## How a trace kills the vectors

The matrix assertion `P.M74371 85–86` says that for **each** $n>0$ there is **one** $N_n$ with $0<N_n\le X$ killing **every** vector satisfying that equality. Here $X$ is independent of $n$. The proof of this implication in `P.M58824` is worth reading separately.

Suppress $r$ in the notation. Double the representation, using $\rho$ on the first copy and $\rho\circ c$ on the second. Their real complex structures are $J$ and $-J$ with $J^2=-1$ (`P.M74371 38–48` and `P.M74371 57–59`). Let $H$ be the subgroup of pairs $(p,p)$ satisfying the equality. It is stable under the doubled action. For stability of the equality after applying $s$, apply the original equality at both $s$ and $ts$ (`P.M58824 13–15` and `P.M58824 35–51`).

Let $\Lambda$ be the inverse image of $H$ in the doubled integer lattice. The substantial input is a bounded projection for the trace pairing (`P.M74371 66–70` and `P.M90018 27–32`). It gives $0<N_n\le X$ such that whenever $x\Lambda\subseteq n\Lambda$ there is an integral matrix $y$ commuting with $\operatorname{diag}(J,-J)$, with $y\Lambda\subseteq n\Lambda$, and
$$
\operatorname{tr}((N_nx-y)z)=0
$$
for every integral $z$ commuting with that complex structure. Here the subgroup parameter in `Hom` is trivial. [The bounded projection](#where-the-bounded-projection-comes-from) explains where $N_n$ and the uniform bound $X$ come from (`P.M98369 31–65` and `P.M35410 120–123`).

Now lift $p$ to an integral vector $q$ and fix an index $k$. Define
$$
x(u,v)=(u_k-v_k)(q,q).
$$

For $(u,v)\in\Lambda$, the difference $u_k-v_k$ is divisible by $n$ and $(q,q)\in\Lambda$. Thus $x$ qualifies for the projection (`P.M58824 53–59` and `P.M58824 96–120`). Write $y$ in blocks with upper left $A_0$ and lower left $C$.

1. Taking $z$ to be projection onto the first copy yields $\operatorname{tr} A_0=N_nq_k$ (`P.M58824 61–73` and `P.M58824 121–130`).
2. Applying $y$ to $n$ times each first-copy basis vector and dividing by $n$ gives a vector of $\Lambda$. Thus the corresponding entries in the two halves agree modulo $n$, so $\operatorname{tr}A_0\equiv\operatorname{tr}C\pmod n$ (`P.M58824 131–145`).
3. Commutation with the complex structure gives $CJ=-JC$. Therefore $JCJ=C$, whereas cyclicity gives $\operatorname{tr}(JCJ)=\operatorname{tr}(CJ^2)=-\operatorname{tr}C$. Hence $\operatorname{tr}C=0$ (`P.M58824 75–91`).

This proves $N_np_k=0$ for every $k$ (`P.M58824 146–150`).

### Why one multiplier works for every vector at a fixed level

<!-- passage-translation:start -->
The [conditional torsion theorem](../Edition/P/AdditionalResults/P/PreliminaryMatrixHeightHypotheses.lean#L38)
uses $J^2=-1$ and the [bounded projection hypothesis](../Edition/P/AdditionalResults/P/ProfiniteGaloisRepresentationData.lean#L73-L76)
for the doubled representation with trivial subgroup. In project 01,
`P.M58824:96–150` proves it as `w872523.P.tor`. The order of choices
in [lines 97–103](../Edition/P/AdditionalResults/D/DiagonalTorsionAndFrobeniusAction.lean#L102-L108)
is the key. Fix $n>0$, build the subgroup $H$, then choose
$0<N\le X$ **before** the vector $p$ and the coordinate $k$.
The [conclusion](../Edition/P/AdditionalResults/P/ProfiniteGaloisRepresentationData.lean#L91-L92)
allows $N$ to depend on $n$.

#### Why the subgroup is stable

Write $\rho_n$ for reduction modulo $n$. Here $c$ need only be a group
endomorphism. [The diagonal equalizer](../Edition/P/AdditionalResults/D/DiagonalTorsionAndFrobeniusAction.lean#L18-L56)
consists of pairs $(p,p)$ for which $\rho_n(c(s))p=\rho_n(s)p$ for
every $s$. Applying the doubled action at $s$ leaves the two halves equal.
For any $t$, the new common vector satisfies

$$
\rho_n(c(t))\rho_n(s)p
=\rho_n(c(t))\rho_n(c(s))p
=\rho_n(c(ts))p
=\rho_n(ts)p
=\rho_n(t)\rho_n(s)p.
$$

These are the two checks in `P.M58824:35–51`. The equalizer condition
is used first at $s$, then at $ts$.

#### Two uses of divisibility by the level

1. **To apply the projection.** Lift $p$ to an integer vector $q$.
   For $(u,v)\in\Lambda$, write $u_k-v_k=nt$. The
   [difference matrix](../Edition/P/AdditionalResults/D/DiagonalTorsionAndFrobeniusAction.lean#L58-L64)
   sends $(u,v)$ to $n\,t(q,q)$. Since $t(q,q)$ reduces into $H$,
   this lies in $n\Lambda$ (lines 104–120). The projection now
   supplies a matrix $y$ satisfying the same lattice condition.
2. **To compare the two traces.** Each $n e_{\mathrm{inl}\,i}$ reduces
   to zero, so $y(n e_{\mathrm{inl}\,i})=n m'$ for some $m'\in\Lambda$.
   Cancel $n$ over the integers. The column $y e_{\mathrm{inl}\,i}$ itself
   lies in $\Lambda$, so its two halves agree modulo $n$
   ([lines 131–145](../Edition/P/AdditionalResults/D/DiagonalTorsionAndFrobeniusAction.lean#L136-L150)).

Write $A_0,C_0$ for the upper-left and lower-left blocks of $y$.
Testing trace orthogonality against the projection onto the first copy
gives $Nq_k=\operatorname{tr}A_0$ (lines 121–130). The column argument
gives $\operatorname{tr}A_0\equiv\operatorname{tr}C_0\pmod n$.
Finally, [the lower-left block anticommutes with $J$](../Edition/P/AdditionalResults/D/DiagonalTorsionAndFrobeniusAction.lean#L80-L96).
Since $J^2=-1$, we get $JC_0J=C_0$, but cyclicity gives
$\operatorname{tr}(JC_0J)=-\operatorname{tr}C_0$. Thus the trace
vanishes over the reals and hence over the integers. [Reducing the result](../Edition/P/AdditionalResults/D/DiagonalTorsionAndFrobeniusAction.lean#L151-L155)
gives $Np_k=0$ modulo $n$, including when $n$ is even.
<!-- passage-translation:end -->

## Where the bounded projection comes from

The matrix assertion is the `tor` field of `v296077` (`P.M74371 107–115`). The subsections below trace how it is proved with a bound independent of $n$.

A record `w911996 Γ ι` is a real matrix $j$ with a homomorphism $\rho$ from $\Gamma$ to $\iota\times\iota$ matrices over `w603599` (`P.M74371 31–33`). The ring `w603599` consists of the compatible residue sequences in $\prod_N\mathbb Z/N$ (`P.M74371 15–17`). For records $L,L'$ and a subgroup $\Delta$, `Hom L L' Δ` is the group of integral $a$ with $aj=j'a$ and $a\rho(s)=\rho'(s)a$ for $s\in\Delta$ (`P.M74371 47–48`). Call $L_1$ isogenous to $L$ if both have the same rank and some $T\in$ `Hom L₁ L ⊤` has $T'T=\delta\cdot1$ for an integral $T'$ and some $\delta>0$ (`P.M74371 55–56`). Reduction mod $n$ of a matrix over `w603599` is `w293067 n` (`P.M74371 23`). Write $W_j(R,t)=(t+2)^{E(j,R)}$ (`P.M74371 18`), as in the last section. For a group $\Gamma$, `One` quantifies over one record and `v033979` over two records sharing $\Gamma$. The index types are finite (`P.M74371 117–121`).

Three projection properties appear. `Proj U N` says $N>0$ and every integral $x$ has some $y\in U$ with $\operatorname{tr}((Nx-y)z)=0$ for all $z\in U$ (`P.M74371 61`). `v359527 L Δ X` asks for such an $N\le X$ on `Hom L₁ L₁ Δ` for **every** $L_1$ isogenous to $L$ on the same index type $\iota$ (`P.M74371 62`). The lattice form `w614323 L Δ X` is the property used in the previous section (`P.M74371 66–70`). For every positive $n$ and every subgroup $H$ stable under $\rho$ modulo $n$, $\Lambda$ is the set of integral $m$ whose reduction mod $n$ lies in $H$, and $x\Lambda\subseteq n\Lambda$ is `w646443 n H x` (`P.M74371 67–68`).

### From isogenous records to the lattice

`v233583` proves `w369628` from `w627975` (`P.M98369 31`). The conclusion says that `v359527 L Δ X` implies `w614323 L Δ X` (`P.M90018 29`). The hypothesis presents $\Lambda$ by matrices. For each $H$ stable under $\rho$ mod $n$ it gives a record $L_1$, $T\in$ `Hom L₁ L ⊤` and $T'\in$ `Hom L L₁ ⊤` with $T'T=TT'=n\cdot1$ and $\Lambda=T\mathbb Z^\iota$ (`P.M90018 27–28`). It is proved at `P.M10388 129`. There $L_1$ has $j_1=n^{-1}T'jT$ and $n\rho_1(s)=T'\rho(s)T$ (`P.M10388 115–116`).

1. Fix $n$ and $H$, and take $L_1,T,T'$ (`P.M98369 32–33`).
2. $T$ with $\delta=n$ and $T'T=n\cdot 1$ makes $L_1$ isogenous to $L$. The hypothesis gives $0<N\le X$ and a projection on `Hom L₁ L₁ Δ` for every integral $x_1$ (`P.M98369 34`). $N$ is fixed before $x$ is chosen (`P.M98369 35`).
3. Let $x\Lambda\subseteq n\Lambda$. Each column $Te_i$ lies in $\Lambda$, so $xTe_i=nTq_i$ for an integral $q_i$ (`P.M98369 36–43`). With $x_1$ the matrix whose columns are the $q_i$, $xT=nTx_1$ (`P.M98369 44–47`).
4. Multiplying on the right by $T'$ gives $nTx_1T'=xTT'=nx$. Cancelling $n$ gives $x=Tx_1T'$ (`P.M98369 48–53`).
5. Project $x_1$ on $L_1$ to get $y_1$ (`P.M98369 54`). Return $y=Ty_1T'$. It lies in `Hom L L Δ` because `Hom` at $\top$ is contained in `Hom` at $\Delta$ and products of intertwiners are intertwiners (`P.M98369 12–26` and `P.M98369 55`).
6. If $m=Tq'$ then $ym=Ty_1T'Tq'=nT(y_1q')$, so $y\Lambda\subseteq n\Lambda$ (`P.M98369 56–60`).
7. For $z\in$ `Hom L L Δ` the matrix $T'zT$ lies in `Hom L₁ L₁ Δ`. Cyclicity of the trace gives $\operatorname{tr}((Nx-y)z)=\operatorname{tr}((Nx_1-y_1)T'zT)=0$ (`P.M98369 61–65`).

$N$ depends on $n$ and $H$ through $L_1$. The bound $N\le X$ does not, because $X$ bounds the projection on every isogenous record.

### The doubled record and its bound

`w505831` proves `w836032` from the structure `w772755` (`P.M35410 98`). The twenty fields of `w772755` are statements used as inputs (`P.M35410 10–30`). Its fields `key` and `tor` have types `w369628` and `w804198` (`P.M35410 14` and `P.M35410 17`). The conclusion `w836032` asks for `v296077 L L' r c` at the bound $X=W_{60}(R,[k:\mathbb Q])$ (`P.M90018 94–96`). Here $r$ maps the automorphisms of $\mathbb C$ fixing $k$ to $\Gamma$ (`P.M74371 88`), and $c(s)=\mathrm{conj}\circ s\circ\mathrm{conj}$ (`P.M74371 100`).

Let $L$ satisfy `w767388 k r χ L` (`P.M74371 103–106`). The operation `v663963 r` composes $\rho$ with $r$ (`P.M74371 43`). The operation `w199037 c` replaces $(j,\rho)$ by $(-j,\rho\circ c)$ (`P.M74371 44`). The operation `v078602` is the block diagonal sum (`P.M74371 38–39`). Write $M$ for the sum of $L\circ r$ and its conjugate. Its complex structure is $\operatorname{diag}(J,-J)$.

1. `tor` reduces the matrix assertion at $X$ to $J^2=-1$ and `w614323 M ⊥ X` (`P.M90018 32` and `P.M35410 120`). $J^2=-1$ is the first clause of `v601406` inside the field `w455305 : w704041 χ L` of `w767388` (`P.M74371 57–59` and `P.M74371 104`).
2. `key` reduces `w614323 M ⊥ X` to `v359527 M ⊥ X` (`P.M35410 120`). This is the previous subsection with $\Delta=\bot$.
3. Let $L_1$ be isogenous to $M$. The record $L\circ r$ has the realisation property `w704268` from `w767388` (`P.M74371 91–94` and `P.M74371 106`). The fields `w783170` and `w496204` pass it to the conjugate record and to the sum. The field `w672774` passes it along the isogeny to $L_1$ (`P.M35410 122` and `P.M90018 83–88`).
4. `v537254` then gives $N\le W_{18}(R,[k:\mathbb Q])$ with `Proj` on `Hom (.w708695 L₁.j) (.w708695 L₁.j) ⊥` (`P.M35410 121–122`). Its size hypothesis $4\cdot2\#\iota\le32(g+1)^2$ follows from $\#\iota\le2g$ and $16g\le32(g+1)^2$ (`P.M35410 104–106` and `P.M35410 121`).
5. `.w708695 j` is the record with complex structure $j$ over the trivial group (`P.M74371 45`). With $\Delta=\bot$ the Galois condition in `Hom` is tested only at $s=1$, where it holds. So `Hom L₁ L₁ ⊥` equals `Hom (.w708695 L₁.j) (.w708695 L₁.j) ⊥` (`P.M35410 53–55`). Step 4 gives the required projection. Step 6 supplies the bound for `v359527` (`P.M35410 123`).
6. The local bound `up` gives $W_a(R,[k:\mathbb Q])\le W_{60}(R,[k:\mathbb Q])$ for $a<59$. It raises $W_{18}$ to $W_{60}$ (`P.M35410 101–102` and `P.M35410 123`).

So the trace test in the previous section only uses $z$ commuting with $\operatorname{diag}(J,-J)$. The complex structure determines this subgroup. The bound $W_{18}(R,[k:\mathbb Q])$ also uses the realization `w704268 k L₁` over $k$ (`P.M35410 64–73, 121–122`).

The first conclusion of `v537254` combines `w362200`, `w641078`, `w125672`, `w314679` and `num` (`P.M35410 66–73`). The exponents come from the following steps. `w641078` supplies the bound $W_{16}(R,[k:\mathbb Q])$ and `w125672` replaces a bound $t$ by $W_9(R,t)$ (`P.M35410 67`, `P.M35410 70`, `P.M90018 67` and `P.M90018 72`). `w314679` then gives $N\le W_4(R,Y)$ for $Y=W_9(R,W_{16}(R,[k:\mathbb Q]))$ (`P.M35410 72` and `P.M90018 74–75`). Line 71 shows $Y\le W_{17}(R,[k:\mathbb Q])$. Line 73 gives $N\le W_{18}(R,[k:\mathbb Q])$. Both use the first clause of `w181703` (`P.M90018 60`).

### From the auxiliary field to $d$

`v844889` takes a field $k_1$ for the first variety and $k_2$ for the second (`P.M84879 51–52`). Each comes from `w907607`, with $[k_i:\mathbb Q]\le E(1,R)[K:\mathbb Q]$ (`P.M74162 33–35`). The field $k$ contains both. It satisfies $[k:\mathbb Q]\le([k_1:\mathbb Q][k_2:\mathbb Q])^2$ and carries a $c$ as above (`P.M84879 53` and `P.M90018 91–92`). With $[K:\mathbb Q]\le d$ this gives
$$
[k:\mathbb Q]\le\bigl(E(1,R)d\cdot E(1,R)d\bigr)^2\le W_2(R,d)
$$
(`P.M84879 59–61` and `P.M90018 62`). The first clause of `w181703` with indices $60,2,61$ gives $W_{60}(R,[k:\mathbb Q])\le W_{61}(R,d)$ (`P.M90018 60` and `P.M84879 59`). `v296077.mono` moves all eight fields, including `tor`, to the larger bound (`P.M35410 48–52` and `P.M84879 58`). This is the $X=W_{61}(R,d)$ used below.

### Where the inputs are supplied

`P.M29306 63` proves `w627975` from `w713147 : w023956` by `P.w313001`. Here `w023956` lists properties of `w603599` (`P.M90018 13–15`) and `w713147` is its proof (`P.M29306 58`).

In the reading edition `w023956` is `ApproximationStatement`, `w713147` is `base_input`, and the proof is [`base_input_of_profinite_integers`](../Edition/P/AdditionalResults/P/ProfiniteIntegerDivisibilityAndUnits.lean#L113-L115) in `P.M23414`.
It assembles the five clauses in order. The moduli $N,N',n$ are positive integers and $x_N$ denotes the component in $\mathbb Z/N\mathbb Z$.

1. Membership in `w603599` can be tested against integer values.
   First `mem_profinite_iff` unfolds the subring definition. A family lies in `w603599` exactly when casting the component at $N'$ down to $N$ gives the component at $N$, for every $N\mid N'$ ([lines 13–16](../Edition/P/AdditionalResults/P/ProfiniteIntegerDivisibilityAndUnits.lean#L13-L16)).
   Then `one2` converts this to the integer test. If the component at $N'$ equals an integer $m$, its cast to $N$ is still $m$, and the converse applies the test to the least residue of the component at $N'$ ([lines 24–32](../Edition/P/AdditionalResults/P/ProfiniteIntegerDivisibilityAndUnits.lean#L24-L32)).
2. `w603599` has no torsion as a $\mathbb Z$-module.
   If $m\ne0$ and $m\cdot x=0$, fix $N$ and look at the component at $|m|N$. The equation there gives $|m|N\mid m\cdot\mathrm{val}(x_{|m|N})$. Cancelling $|m|$ gives $N\mid\mathrm{val}(x_{|m|N})$, and casting down to $N$ gives $x_N=0$ ([lines 34–51](../Edition/P/AdditionalResults/P/ProfiniteIntegerDivisibilityAndUnits.lean#L34-L51)).
3. The component $x_n$ vanishes exactly when $x$ is divisible by $n$ inside `w603599`.
   For the forward direction the quotient is built componentwise as the class of $\mathrm{val}(x_{nN})/n$ modulo $N$. The vanishing of $x_n$ makes each numerator divisible by $n$. Compatibility of the $y_N$ follows from compatibility of $x$ after cancelling a factor $n$ in a congruence, and $n y_N=x_N$ by construction ([lines 55–78](../Edition/P/AdditionalResults/P/ProfiniteIntegerDivisibilityAndUnits.lean#L55-L78)).
   The reverse direction is $n y_n=0$ in $\mathbb Z/n$ ([lines 79–81](../Edition/P/AdditionalResults/P/ProfiniteIntegerDivisibilityAndUnits.lean#L79-L81)).
4. If $a\cdot x=b$ in `w603599` then $a\mid b$ in $\mathbb Z$.
   The equation holds in every component $\mathbb Z/N\mathbb Z$. For $a=0$, taking $N=|b|+1$ forces $b=0$, and for $a\ne0$, taking $N=|a|$ gives $|a|\mid b$ ([lines 83–96](../Edition/P/AdditionalResults/P/ProfiniteIntegerDivisibilityAndUnits.lean#L83-L96)).
5. A componentwise unit is a unit.
   Choose a unit representing each component and take its inverse. Compatibility of $x$ and the cast homomorphisms show these inverses form a compatible family, and that family is the inverse of $x$ ([lines 98–109](../Edition/P/AdditionalResults/P/ProfiniteIntegerDivisibilityAndUnits.lean#L98-L109)).

`P.M29306 64` applies `v233583` to obtain `w369628`. `P.M29306 67` takes `w804198` from `P.tor` (`P.M58824 96`). These fill the `key` and `tor` fields of `w926195 : w772755` (`P.M29306 109–110`). Then `w505831 w926195` is the first field of `w433116 : w130799` (`P.M29306 111–112`). The structure `w130799` lists the inputs of `P.M84879` (`P.M84879 12–32`). `v844889` uses it as `o.w502884` (`P.M84879 13` and `P.M84879 56`).

### Source dictionary

| Symbol | Source anchor | Lean excerpt or abbreviated form | Mathematical meaning |
| --- | --- | --- | --- |
| `w911996` | `P.M74371 31–33` | `structure w911996 (Γ ι : Type) [Group Γ] [Fintype ι] [DecidableEq ι] where j : Matrix ι ι ℝ ρ : Γ →* Matrix ι ι w603599` | record of a complex structure and a Galois action |
| `w603599` | `P.M74371 15–17` | `def w603599 : Subring (∀ N : ℕ+, ZMod N) := ⨅ (N : ℕ+) (N' : ℕ+) (h : (N : ℕ) ∣ N'), RingHom.eqLocus ...` | compatible residue sequences |
| `Hom` | `P.M74371 47–48` | `def Hom (Δ : Subgroup Γ) : AddSubgroup (Matrix κ ι ℤ) where carrier := {a \| v930430 ℝ a * L.j = L'.j * v930430 ℝ a ∧ ∀ s ∈ Δ, v930430 w603599 a * L.ρ s = L'.ρ s * v930430 w603599 a}` | integral intertwiners on $\Delta$ |
| `v930430` | `P.M74371 22` | `abbrev v930430 (R : Type) [Ring R] (a : Matrix κ ι ℤ) : Matrix κ ι R := a.map (Int.cast : ℤ → R)` | entrywise cast of an integral matrix |
| `w310676` | `P.M74371 55` | `def w310676 (a : Matrix κ ι ℤ) (δ : ℕ) : Prop := 0 < δ ∧ ∃ a' : Matrix ι κ ℤ, a' * a = δ • 1` | left inverse up to a positive integer |
| `w571054` | `P.M74371 56` | `def w571054 : Prop := Fintype.card ι = Fintype.card κ ∧ ∃ T ∈ Hom L L' ⊤, ∃ δ, w310676 T δ` | $L$ is isogenous to $L'$ |
| `Proj` | `P.M74371 61` | `def Proj (U : AddSubgroup (Matrix ι ι ℤ)) (N : ℕ) : Prop := 0 < N ∧ ∀ x, ∃ y ∈ U, ∀ z ∈ U, ((N • x - y) * z).trace = 0` | projection with multiplier $N$ for the trace pairing |
| `v359527` | `P.M74371 62` | `def v359527 (Δ : Subgroup Γ) (X : ℕ) : Prop := ∀ L₁ : w911996 Γ ι, w571054 L₁ L → ∃ N ≤ X, Proj (Hom L₁ L₁ Δ) N` | multiplier at most $X$ on every isogenous record with the same index type |
| `Stab` | `P.M74371 66` | `def Stab (n : ℕ+) (H : AddSubgroup (ι → ZMod n)) : Prop := ∀ s, ∀ p ∈ H, w293067 n (L.ρ s) *ᵥ p ∈ H` | $H$ is stable under $\rho$ mod $n$ |
| `w646443` | `P.M74371 67–68` | `def w646443 (n : ℕ+) (H : AddSubgroup (ι → ZMod n)) (x : Matrix ι ι ℤ) : Prop := ∀ m : ι → ℤ, (fun i => (m i : ZMod n)) ∈ H → ∃ m' : ι → ℤ, (fun i => (m' i : ZMod n)) ∈ H ∧ x *ᵥ m = (n : ℕ) • m'` | $x\Lambda\subseteq n\Lambda$ |
| `w614323` | `P.M74371 69–70` | `def w614323 (Δ : Subgroup Γ) (X : ℕ) : Prop := ∀ n H, Stab L n H → ∃ N, 0 < N ∧ N ≤ X ∧ ∀ x, w646443 n H x → ∃ y ∈ Hom L L Δ, w646443 n H y ∧ ∀ z ∈ Hom L L Δ, ((N • x - y) * z).trace = 0` | lattice projection with $N\le X$ at every level |
| `w627975` | `P.M90018 27–28` | `def w627975 : Prop := One fun {Γ ι} _ _ _ L => ∀ n H, Stab L n H → ∃ L₁ : w911996 Γ ι, ∃ T ∈ Hom L₁ L ⊤, ∃ T' ∈ Hom L L₁ ⊤, T' * T = (n : ℕ) • 1 ∧ T * T' = (n : ℕ) • 1 ∧ ∀ m : ι → ℤ, (fun i => (m i : ZMod n)) ∈ H ↔ ∃ q, m = T *ᵥ q` | lattice presentation $\Lambda=T\mathbb Z^\iota$ |
| `w369628` | `P.M90018 29` | `def w369628 : Prop := One fun L => ∀ Δ X, v359527 L Δ X → w614323 L Δ X` | isogenous projections give lattice projections |
| `v233583` | `P.M98369 31` | `theorem w872523.P.v233583 (hS : w627975) : w369628 := by` | the transport argument |
| `w313001` | `P.M10388 129` | `theorem w872523.P.w313001 (w208075 : w872523.w023956) : w872523.w627975 := ...` | proof of the lattice presentation |
| `v078602` | `P.M74371 38` | `def w911996.v078602 : w911996 Γ (ι ⊕ κ) := ⟨fromBlocks L.j 0 0 L'.j, ⟨⟨fun s => fromBlocks (L.ρ s) 0 0 (L'.ρ s), ...` | block diagonal sum |
| `v663963` | `P.M74371 43` | `def w911996.v663963 (r : Γ' →* Γ) : w911996 Γ' ι := ⟨L.j, L.ρ.comp r⟩` | restriction along $r$ |
| `w199037` | `P.M74371 44` | `def w911996.w199037 (c : Γ →* Γ) : w911996 Γ ι := ⟨-L.j, L.ρ.comp c⟩` | conjugate record |
| `w708695` | `P.M74371 45` | `def w911996.w708695 (j : Matrix ι ι ℝ) : w911996 Unit ι := ⟨j, 1⟩` | complex structure alone |
| `w323364` | `P.M35410 53` | `theorem w323364 : Hom L L' ⊥ = Hom (.w708695 L.j) (.w708695 L'.j) ⊥ := by` | at $\Delta=\bot$ only $j$ matters |
| `v601406` | `P.M74371 57–58` | `def v601406 (χ : Γ → w603599) (L : w911996 Γ ι) (E : Matrix ι ι ℤ) : Prop := L.j * L.j = -1 ∧ ...` | its first clause is $J^2=-1$ |
| `w293067` | `P.M74371 23` | `def w293067 (n : ℕ+) (u : Matrix κ ι w603599) : Matrix κ ι (ZMod n) := u.map fun x => x.1 n` | reduction mod $n$ |
| `w704041` | `P.M74371 59` | `def w704041 (χ : Γ → w603599) (L : w911996 Γ ι) : Prop := ∃ E, v601406 χ L E` | some `v601406` witness exists |
| `w767388` | `P.M74371 103–106` | `structure w767388 (k : w870640) (r : w409063 k →* Γ) (χ : Γ → w603599) (L : w911996 Γ ι) : Prop where w455305 : w704041 χ L ... w083164 : w704268 k (L.v663963 r)` | hypotheses on each variety's record |
| `One`, `v033979` | `P.M74371 117–121` | `def One (P : ∀ {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι], w911996 Γ ι → Prop) : Prop := ...` | quantify over all groups, index types and records |
| `w704268` | `P.M74371 91–94` | `def w704268 (k : w870640) (L : w911996 (w409063 k) ι) : Prop := ∃ (h : ℕ) ... h = 4 * Fintype.card ι ∧ ...` | realisation property over $k$, used through its closure fields |
| `w409063` | `P.M74371 88` | `def w409063 (k : w870640) : Subgroup (RingAut ℂ) := fixingSubgroup (RingAut ℂ) (k : Set ℂ)` | automorphisms of $\mathbb C$ fixing $k$ |
| `w357444` | `P.M74371 100` | `def w357444 {k : w870640} (c : w409063 k →* w409063 k) : Prop := ∀ σ z, (c σ).1 z = starRingEnd ℂ (σ.1 (starRingEnd ℂ z))` | $c(s)=\mathrm{conj}\circ s\circ\mathrm{conj}$ |
| `v261831` | `P.M74371 85–86` | `def v261831 (c : Γ →* Γ) (X : ℕ) : Prop := ∀ n : ℕ+, ∃ N, 0 < N ∧ N ≤ X ∧ ∀ p : ι → ZMod n, (∀ s, w293067 n (L.ρ (c s)) *ᵥ p = w293067 n (L.ρ s) *ᵥ p) → N • p = 0` | the matrix assertion |
| `v296077` | `P.M74371 107–115` | `structure v296077 {k : w870640} (r : w409063 k →* Γ) (c : w409063 k →* w409063 k) (X : ℕ) : Prop where ... tor : v261831 (L.v663963 r) c X` | eight bounded conclusions, `tor` last |
| `w804198` | `P.M90018 32` | `def w804198 : Prop := One fun L => ∀ c X, L.j * L.j = -1 → w614323 (L.v078602 (L.w199037 c)) ⊥ X → v261831 L c X` | statement proved by `P.tor` |
| `P.tor` | `P.M58824 96` | `theorem w872523.P.tor : w872523.w804198 := by` | the trace argument of the previous section |
| `w772755` | `P.M35410 10–30` | `structure w772755 : Prop where ... key : w369628 ... tor : w804198 ... num : w181703 ...` | twenty input statements |
| `w836032` | `P.M90018 94–96` | `def w836032 : Prop := v033979 fun {Γ ι κ} _ _ _ _ _ L L' => ∀ (g R : ℕ) (k : w870640) (r : w409063 k →* Γ) c χ, card ι ≤ 2 * g → ... → v296077 L L' r c (w857491 60 R (finrank ℚ k))` | all eight conclusions at $W_{60}(R,[k:\mathbb Q])$ |
| `w505831` | `P.M35410 98` | `theorem w505831 (o : w772755) : w836032 := by` | the doubled-record argument |
| `v537254` | `P.M35410 64–65` | `theorem v537254 {L : w911996 (w409063 k) ι} (l : 4 * card ι ≤ h) (m : w704268 k L) : (∃ N ≤ w857491 18 R (finrank ℚ k), Proj (Hom (.w708695 L.j) (.w708695 L.j) ⊥) N) ∧ ...` | projection for $j$ alone with $N\le W_{18}$ |
| `w857491` | `P.M74371 18` | `def w857491 (k R X : ℕ) : ℕ := (X + 2) ^ w299695.E k R` | $W_k(R,X)$ |
| `w181703` | `P.M90018 60–63` | `def w181703 : Prop := (∀ a b c R X Y, w524132 R → a < c → b < c → X ≤ w857491 b R Y → w857491 a R X ≤ w857491 c R Y) ∧` | composition rule for the $W_j$ |
| `w030980` | `P.M90018 83–84` | `def w030980 : Prop := ∀ (k : w870640) ... w704268 k L → w704268 k L' → w704268 k (L.v078602 L')` | type of `w496204`: sums keep `w704268` |
| `w014681` | `P.M90018 85–86` | `def w014681 : Prop := ∀ (k : w870640) (ι : Type) [Fintype ι] [DecidableEq ι] (L : w911996 (w409063 k) ι) c, w357444 c → w704268 k L → w704268 k (L.w199037 c)` | type of `w783170`: conjugation keeps `w704268` |
| `w480319` | `P.M90018 87–88` | `def w480319 : Prop := ... (∀ L' : w911996 (w409063 k) κ, w571054 L' L → w704268 k L → w704268 k L') ∧ ...` | type of `w672774`: isogeny keeps `w704268` |
| `w907607` | `P.M74162 33–35` | `def w907607 : Prop := ... ∃ k : w870640, FiniteDimensional ℚ k ∧ finrank ℚ k ≤ w299695.E 1 R * finrank ℚ K ∧ ...` | auxiliary field of degree at most $E(1,R)[K:\mathbb Q]$ |
| `w663842` | `P.M90018 91–92` | `def w663842 : Prop := ∀ k₁ k₂ : w870640, FiniteDimensional ℚ k₁ → FiniteDimensional ℚ k₂ → ∃ k : w870640, k₁ ≤ k ∧ k₂ ≤ k ∧ FiniteDimensional ℚ k ∧ finrank ℚ k ≤ (finrank ℚ k₁ * finrank ℚ k₂) ^ 2 ∧ ∃ c : w409063 k →* w409063 k, w357444 c` | common field with a conjugation |
| `v844889` | `P.M84879 47–49` | `theorem v844889 ... (l : finrank ℚ K ≤ d) ... : ∃ (k : w870640) (r : ...) (c : _), v949032 e r ∧ w357444 c ∧ v296077 Φ.L Φ'.L r c (w857491 61 R d)` | all eight conclusions at $W_{61}(R,d)$ |
| `v296077.mono` | `P.M35410 48` | `theorem v296077.mono {c} (l : X ≤ Y) (p : v296077 L L' r c X) : v296077 L L' r c Y :=` | the bound can be raised |

In `v844889`, $e$ is the fixed embedding, `Φ.L` and `Φ'.L` are the records of the two varieties (`P.M97374 32–33`), and `v949032 e r` is $e(r(s)x)=s(e(x))$ (`P.M97374 41`). The name `w870640` is the type of the field $k$, opened at `P.M74371 11`. The condition `w524132 R` is the first clause of `Sc` (`P.M74371 101`). Neither is unfolded here.

This is a source review only. No Lean build is claimed. The statements traced directly in the source are `v233583` (`P.M98369 31–65`), the conjunct `tor` of `w505831` (`P.M35410 98–123`), the identity `w323364` (`P.M35410 53–55`), the exponent count in `v537254` (`P.M35410 71–73`), the degree count in `v844889` (`P.M84879 51–53, 59–61`) and the assembly (`P.M29306 58, 63–64, 67` and `P.M29306 109–112`). The cited inputs include `res`, `w455305` and `w831843` (`P.M84879 54–58`), and the statements behind `w627975` (`P.M10388 129`), `w907607`, `w181703`, `w663842` and the fields `w362200`, `w641078`, `w125672`, `w314679`, `w496204`, `w783170` and `w672774` of `w772755`. Their own proofs were not traced for this section, apart from the definition of $L_1$ at `P.M10388 115–116` and the five clauses of `w023956` traced above.

## Why the factorial disappears

At first the multiplier can depend on the order of the point. Apply the matrix assertion at $n=\operatorname{ord}(P)$. Then $N_nP=0$, so $P$ is killed by $m=X!$. Apply the assertion **again**, now at the single level $m$. The multiplier $N_m\le X$ is common to the whole set (`P.M76827 66–90`).

In $\mathbb Z/m$ there are at most $N_m$ elements killed by $N_m$. Coordinatewise counting gives at most $N_m^{2a}\le X^{2a}$ possibilities, even though the ambient group has $m^{2a}$ elements (`P.M76827 91–100`). The map on $K$-points given by base extension is injective, preserves finite order and lands in the points fixed by all of $\operatorname{Gal}(\Omega/K)$. This proves the second bound from the first (`P.M76827 40–61` and `P.M76827 101–107`).

## Where the explicit exponent enters

The matrix machinery uses $W_j(R,t)=(t+2)^{E(j,R)}$, with the recursive exponent in `P.M64480 16–19` and `P.M74371 18`. The auxiliary field and restriction constructed in `P.M84879 47–61` give $X=W_{61}(R,d)$. The estimates in `P.M90018 60–63` and `P.M84879 63–65` allow
$$
X^{2a}\le W_1(R,X)\le W_{99}(R,d)\le B(g,d).
$$

For the final inequality take $h=32(g+1)^2$ and $R=\operatorname{ack}(5,(\operatorname{ack}(5,h+99))!+999)$. The source bounds $E(99,R)$ by $C_g$ and $d+2$ by $C_gd$ for $d>0$ (`P.M63965 87–102` and `P.M63965 109–125`).

Finally `P.M84879 111–130` applies the matrix argument inside a stronger two-variety theorem. The public proof takes the second variety equal to the first and projects the fifth of six conjuncts (`P.M21270 73–78`, `P.M29306 99–116` and `Statements.TorsionConjectureProved 32–45`). The separate assertion about CM numbers is paired with that projection.

## Pinpointed assemblies: specialization, CM-fixed counting, and the Ackermann scale

The chains below are proved in the reading edition from the inputs named
in each case: specialization is definitional, counting takes $\Phi$, $r$, $c$
and the matrix multiplier as hypotheses, and Ackermann takes growth lemmas
from imported `GrowthBounds`. Traced: consumption, order of choices, bounds.

### Specializing the two-variety theorem to the pair $(A,A)$

For a number field $K$ with $[K:\mathbb Q]\le d$ and $\dim A,\dim B\le g$, the two-variety statement has six conjuncts at the common
bound `bound g d`, where `bound g d = (ack 6 (g+9) * d) ^ ack 6 (g+9)`
([public statement](../Edition/Statements/TorsionConjecture.lean#L43),
[imported copy](../Edition/P/AdditionalResults/L/LatticeOrdersAndComplexStructures.lean#L15)):
`KernelCardBounds`, `GaloisMapsLiftToHom`, `StableSubgroupProjector`,
`GaloisSpansEndomorphisms`, `importedTorsionCM`, and `LadicPrimeBound`
([six conjuncts](../Edition/P/AdditionalResults/A/AbelianVarietyUniformBoundStatements.lean#L79-L81)).
The kernel conjunct works both over $K$ and after base change. In each case, if a morphism with finite
geometric kernel exists, one exists with kernel cardinality at most the bound (see [line 48](../Edition/P/AdditionalResults/A/AbelianVarietyUniformBoundStatements.lean#L48-L48));
the torsion conjunct is the pair of `encard` bounds defining
`importedTorsionCM`
([lines 62–64](../Edition/P/AdditionalResults/A/AbelianVarietyUniformBoundStatements.lean#L62-L64));
the last conjunct bounds a prime $\ell$ from a prime-power fixed-point
hypothesis when $\dim A\ne0$
([lines 66–68](../Edition/P/AdditionalResults/A/AbelianVarietyUniformBoundStatements.lean#L66-L68)).

Specialization is one term. With $B:=A$ both dimension hypotheses are the
single `hg : A.dim2 ≤ g`, and the fifth conjunct is extracted by
$\mathtt{(h\ g\ d\ K\ A\ A\ hd\ hg\ hg).2.2.2.2.1}$. Since `∧` associates
right, the four `.2`s discard `KernelCardBounds`, `GaloisMapsLiftToHom`,
`StableSubgroupProjector`, `GaloisSpansEndomorphisms` in order, and `.1`
selects `importedTorsionCM` from `importedTorsionCM ∧ LadicPrimeBound`
([specialization term](../Edition/Statements/TorsionConjectureProved.lean#L45-L46)).
No bound is weakened: the same `bound g d` is used, and the discarded
conjuncts are assembled from shared inputs below. The sixth uses the fifth.

Transport to the public statement is definitional. The six public and
imported definitions (`Algebraic`, `Ground`, `specMap`, `bound`, `IsCM`,
`CMFieldProperties`) are equal by `rfl`
([definitions_eq](../Edition/Statements/TorsionConjectureProved.lean#L15-L22)).
The variety structures are converted field-by-field (`toGrp`, `proper`,
`integral`) in both directions, and both round trips are `rfl`
([conversions](../Edition/Statements/TorsionConjectureProved.lean#L24-L37)).
Hence `Torsion ↔ Clause` is proved by applying the hypothesis in one
direction and the conversion in the other
([torsionIffImportedClause](../Edition/Statements/TorsionConjectureProved.lean#L42-L43)),
and the full public statement factors as
`Statement ↔ Clause ∧ (type of cmFieldPropertiesProof)` by
`and_congr torsionIffImportedClause Iff.rfl`
([iff](../Edition/Statements/TorsionConjectureProved.lean#L48-L49)).
The theorem is then the pair of the specialized clause and the CM-field
proof ([published_result](../Edition/Statements/TorsionConjectureProved.lean#L51-L52)).

It remains to see where `twoVarietyResultProof` comes from.
`two_variety_result_of_hypotheses` proves it from a `CombinedHypotheses`
record `o` (twenty named fields, including `num`, `fifth_supplement_of_cm_action`
and `fixed_torsion_bound_of_cm_properties`
([record](../Edition/P/AdditionalResults/A/AbelianVarietyConclusionHypotheses.lean#L17-L37))).
Inside the proof, the scale $R$ is chosen from `o.num.2.2 g`
([line 117](../Edition/P/AdditionalResults/A/AbelianVarietyConclusionHypotheses.lean#L116-L118)),
the intermediate bounds are derived from `scale2 99 R d ≤ bound g d`
([lines 68–70](../Edition/P/AdditionalResults/A/AbelianVarietyConclusionHypotheses.lean#L68-L70)),
and the counting hypothesis
`scale2 61 R d ^ card (symplecticIndex A.dim2) ≤ bound g d` is obtained
from the level-bound component of `o.num`
([lines 126–128](../Edition/P/AdditionalResults/A/AbelianVarietyConclusionHypotheses.lean#L126-L128)).
The pair-bounds conclusion `P` is raised from `scale2 61 R d` to
`bound g d` by `.mono` ([line 128](../Edition/P/AdditionalResults/A/AbelianVarietyConclusionHypotheses.lean#L128-L128)),
and the fifth component of the final tuple is
`o.fifth_supplement_of_cm_action … hr hc w P.tor`, i.e. the
$X^{\mathrm{card}}\le Y$ counting reduction of the next section applied to
the `tor` field at level `scale2 61 R d`
([line 131](../Edition/P/AdditionalResults/A/AbelianVarietyConclusionHypotheses.lean#L131-L131)).
The returned tuple is exactly the six conjuncts, in order: the kernel
pair, the lift, the projector, the spanning statement, `T`, and finally
`fixed_torsion_bound_of_cm_properties … T`
([lines 132–135](../Edition/P/AdditionalResults/A/AbelianVarietyConclusionHypotheses.lean#L132-L135)).
The record `o` itself is assembled by named one-line proofs
(`fifth_supplement` from `P.fifth_supplement_of_cm_action`,
`cmFieldPropertiesProof` from `P.cm_field_properties`,
`common_statement_consequence` from
`P.fixed_torsion_bound_of_cm_properties cmFieldPropertiesProof`, and
finally `combined_hypotheses` and
`twoVarietyResultProof := two_variety_result_of_hypotheses combined_hypotheses`)
([assembly lines 103–105](../Edition/P/AdditionalResults/A/AbelianVarietyBoundAssembly.lean#L103-L105),
[lines 116–121](../Edition/P/AdditionalResults/A/AbelianVarietyBoundAssembly.lean#L116-L121)).
Those named proofs are inputs here; the specialization and tuple
assembly above are what is proved in these two files.

The CM-field conjunct paired in `published_result` is proved directly.
For a root of unity $\zeta$ with $\zeta^n=1$ for some $n>0$, `‖e ζ‖ = 1` by
`Complex.norm_eq_one_of_pow_eq_one`, and the witness $y=\zeta^{-1}$
satisfies $e(y)=\overline{e(\zeta)}$ by `map_inv₀` and
`Complex.inv_eq_conj`
([root-of-unity case](../Edition/P/AdditionalResults/T/TorsionCMFieldProperties.lean#L15-L19)).
For a totally real field the witness is $x$ itself: the embedding
$e\circ\mathrm{algebraMap}$ is real by
`IsTotallyReal.complexEmbedding_isReal`, so $e(x)$ is a real cast and is
fixed by conjugation
([totally-real case](../Edition/P/AdditionalResults/T/TorsionCMFieldProperties.lean#L21-L26)).
For a CM field the witness is the field's own `complexConj`, transported
along the same embedding by `IsCMField.complexEmbedding_complexConj`
([CM case](../Edition/P/AdditionalResults/T/TorsionCMFieldProperties.lean#L27-L31)).
Only the first conclusion is consumed by the sixth conjunct:
`fixed_torsion_bound_of_cm_properties` uses `hW.1 ζ hζ` to put the CM-fixing subgroup
inside the roots-of-unity-fixing subgroup. This enlarges the fixed set and bounds $\ell$
by the CM-fixed `encard` in `hT.1`
([enlargement](../Edition/P/AdditionalResults/P/PrimeGroupFixedTorsionBounds.lean#L99-L107)).
The bound $\ell\le\#\mathrm{Fix}$ is orbit counting: for a finite $p$-group
$S$ on $(\mathbb Z/p)^\beta$ with $\beta$ finite and nonempty and $0$ fixed,
$|\mathrm{Fix}|\equiv|(\mathbb Z/p)^\beta|\equiv0\pmod p$ and the fixed set
is nonempty, so its positive cardinality is at least $p$
([prime_le_encard_fixed_points](../Edition/P/AdditionalResults/P/PrimeGroupFixedTorsionBounds.lean#L40-L54));
the $p$-group is the image of $H$ under the modular permutation action,
which is a $p$-group because for each $s\in H$ some $s^{p^k}$ fixes every $p$-torsion point
([lines 69–76](../Edition/P/AdditionalResults/P/PrimeGroupFixedTorsionBounds.lean#L69-L76)).

### From CM-fixed points to coordinates: the factorial re-application

The counting reduction has the form: given a level structure $\Phi$
($L$, the torsion family $t$, its parametrization property, and the Galois
law $\mathrm{act}_2\,s\,(t_n p)=t_n(\rho_n(s)p)$,
[lines 38–42](../Edition/P/AdditionalResults/T/TorsionParametrizationReductions.lean#L38-L42)),
an embedding-compatible $r$, the endomorphism $c$ induced by complex conjugation, a bound
$X^{\#\mathrm{indices}}\le Y$, and the matrix assertion `DiagonalTorsion`
at $X$ — for every $n>0$ some $0<N\le X$ kills every $p$ with
$\rho_n(r(c\,s))p=\rho_n(r(s))p$ for all $s$
([lines 91–92](../Edition/P/AdditionalResults/P/ProfiniteGaloisRepresentationData.lean#L91-L92)) —
conclude `importedTorsionCM Y A`
([TorsionCountReduction](../Edition/P/AdditionalResults/T/TorsionParametrizationReductions.lean#L63-L64)).
Everything in this subsection is proved from those hypotheses; their
existence is the input.

Let $U$ be the set of CM numbers. First, $r(c\,s)$ and $r(s)$ agree on $U$. If $y$ witnesses
$x\in U$, i.e. $e(y)=\overline{e(x)}$ for all embeddings, then applying
this at $e\circ r(s)$ gives $e(r(s)y)=\overline{e(r(s)x)}$, and the
four-step calculation
$e(r(c\,s)x)=(c\,s)(e(x))=\overline{s(\overline{e(x)})}
 =\overline{e(r(s)y)}=e(r(s)x)$
followed by injectivity of $e$ gives $r(c\,s)x=r(s)x$
([apply_conj_eq_of_fixed](../Edition/P/AdditionalResults/A/ArithmeticActionOnCMTorsion.lean#L21-L29)).
Consequently $(r\,s)^{-1}r(c\,s)$ fixes $U$ pointwise
([lines 35–36](../Edition/P/AdditionalResults/A/ArithmeticActionOnCMTorsion.lean#L35-L36)).
If $P=t_n(p)$ is fixed by every $U$-fixing automorphism, the Galois law
$\Phi.\mathrm{law}$ and injectivity of $t_n$ give
$\rho_n((r\,s)^{-1}r(c\,s))p=p$, and inserting
$(r\,s)(r\,s)^{-1}$ before $r(c\,s)$ (`mul_inv_cancel_left`), using
`map_mul`, multiplicativity of reduction mod $n$, and
`mulVec_mulVec`, yields
$\rho_n(r(c\,s))p=\rho_n(r(s))p$
([mul_vec_eq_of_cm_fixed_torsion](../Edition/P/AdditionalResults/A/ArithmeticActionOnCMTorsion.lean#L37-L43),
[reduction is multiplicative](../Edition/P/AdditionalResults/A/ArithmeticActionOnCMTorsion.lean#L15-L17)).
This is the hypothesis of the matrix assertion, with the comap record
$\Phi.L.\mathrm{comap2}\ r$.

The factorial step is inside `fifth_supplement_of_cm_action`. It first
fixes $m=X!$ and obtains the common multiplier $N$ at level $m$ from the
matrix assertion ([lines 74–75](../Edition/P/AdditionalResults/A/ArithmeticActionOnCMTorsion.lean#L74-L75)).
It also proves a `key` lemma: every CM-fixed $P$ with $P^n=1$ is
$t_n(p)$ for some $p$ satisfying the matrix equality — existence of $p$
is the range characterization of the torsion parametrization
([line 23](../Edition/P/AdditionalResults/T/TorsionParametrizationReductions.lean#L22-L23)),
applied via `(Φ.tEmbedding n).2`
([key lemma](../Edition/P/AdditionalResults/A/ArithmeticActionOnCMTorsion.lean#L76-L82)).
For the inclusion of the CM-fixed torsion set in $t_m$-coordinates, apply
`key` at $n_0=\mathrm{orderOf}\,P$ (positive since $P$ has finite order),
then apply the matrix assertion again at $n_0$ to get
$0<N_{n_0}\le X$ with $P^{N_{n_0}}=1$ via `map_pow` and `ofAdd_nsmul`
([lines 87–90](../Edition/P/AdditionalResults/A/ArithmeticActionOnCMTorsion.lean#L87-L90)).
Since $N_{n_0}\mid X!$ (`Nat.dvd_factorial`), $P^{X!}=1$ by
`pow_mul`, so `key` at $m$ writes $P=t_m(p)$, and the level-$m$
multiplier $N$ gives `N • p = 0` coordinatewise
([lines 91–95](../Edition/P/AdditionalResults/A/ArithmeticActionOnCMTorsion.lean#L91-L95)).
Hence the whole CM-fixed torsion set is contained in the image of the finite set
of $p$ with $N{\cdot}p=0$ in every coordinate
([lines 83–85](../Edition/P/AdditionalResults/A/ArithmeticActionOnCMTorsion.lean#L83-L85)).

Counting that finite set uses only $0<N\le X$ and $X^{\#}\le Y$: each
coordinate contributes at most $N$ residues killed by $N$
(`IsAddCyclic.card_nsmul_eq_zero_le`), the product over all coordinates
is at most $N^{\#}$, and raising $N\le X$ to the $\#$ gives
$N^{\#}\le X^{\#}\le Y$; `Set.encard` monotonicity and
`Set.encard_image_le` turn the inclusion into
$\#\{P\ \mathrm{torsion\ and\ CM\!-\!fixed}\}\le Y$
([lines 96–105](../Edition/P/AdditionalResults/A/ArithmeticActionOnCMTorsion.lean#L96-L105)).
The rational bound is a subset argument, not a recount. Base change
$P\mapsto P\circ\mathtt{prob}\,K$ from $K$-points to geometric points is
injective because a flat surjective structure map is an epimorphism and
`cancel_epi` applies
([lines 48–53](../Edition/P/AdditionalResults/A/ArithmeticActionOnCMTorsion.lean#L48-L53));
it preserves finite order (`pow` transport) and lands in CM-fixed points
because every arithmetic automorphism fixes a base-changed point (the
same `s.commutes` computation as in the definition of `act2`)
([lines 55–66](../Edition/P/AdditionalResults/A/ArithmeticActionOnCMTorsion.lean#L55-L66)).
Therefore `#A(K)_tors = #(image) ≤ #(CM-fixed set) ≤ Y` by
`InjOn.encard_image` and `Set.encard_le_encard`
([lines 106–112](../Edition/P/AdditionalResults/A/ArithmeticActionOnCMTorsion.lean#L106-L112)).
Note the order of quantifiers that makes this work: $N_{n_0}$ and $N_m$
depend on $n_0$ and $m$ respectively, but $N_m\le X$ is chosen before $P$,
before $n_0$, and before any coordinate — which is why one finite set at
the single level $X!$ bounds all CM-fixed torsion.

### Assembling `ack 6 (g + 9)`

Write $W_a(R,t)=(t+2)^{E(a,R)}$ for the scale (`scale2` in Lean, unfolded
in every proof below). The numerical package proved in
`AckermannGrowthBounds` is the conjunction `NumericalBounds`. Under `ContainsSpecialLinear2 R` it gives the nesting
rule $X\le W_b(R,Y)\Rightarrow W_a(R,X)\le W_c(R,Y)$ for $a,b<c$
([line 66](../Edition/P/AdditionalResults/P/PreliminaryMatrixHeightHypotheses.lean#L66-L66)),
the level identities and $X^n\le W_1(R,X)$ for $n\le R$. It also gives the key existence claim
([lines 67–69](../Edition/P/AdditionalResults/P/PreliminaryMatrixHeightHypotheses.lean#L67-L69)):
for every $g$ there is $R$ with `Sc (32(g+1)^2) R` and
$W_{99}(R,d)\le\mathrm{bound}(g,d)$ for all $d>0$. The file proves all
three components (`nested_bound_le_higher_level`, `level_bound_properties`,
`exists_scale_le_bound`). The first two proofs and the weight bound behind the
third are traced below. Three of the growth lemmas they use are traced after the weight bound.
The three components are packaged into one result
([lines 134–136](../Edition/P/AdditionalResults/A/AckermannGrowthBounds.lean#L134-L136));
the assembly supplies them as `o.num`, and derives
$W_{61}(R,d)\le\mathrm{bound}$ and
$W_1(R,W_{61}(R,d))\le\mathrm{bound}$ from $W_{99}$ by two applications of
the nesting rule ([intermediate bounds](../Edition/P/AdditionalResults/A/AbelianVarietyConclusionHypotheses.lean#L68-L70)).

The nesting proof raises both exponents to the larger level first. Write
$M=E(\max(a,b),R)$. Monotonicity in the level gives $E(a,R)\le M$ and
$E(b,R)\le M$, so $X\le W_b(R,Y)$ gives $X+2\le(Y+2)^M+2$. One extra power
absorbs the added two, since $Y+2\ge2$. Hence
$W_a(R,X)=(X+2)^{E(a,R)}\le((Y+2)^{M+1})^M=(Y+2)^{(M+1)M}$. The exponent
product is at most the tower step at $M$, by the weight calculus at height
two and monotonicity of the tower in its height. That tower step is
$E(\max(a,b)+1,R)$, which is at most $E(c,R)$ because $\max(a,b)<c$. This
gives $W_a(R,X)\le W_c(R,Y)$
([nested_bound_le_higher_level](../Edition/P/AdditionalResults/A/AckermannGrowthBounds.lean#L33-L56)).

The level identities are direct exponent comparisons. The scale dominates
its argument because $X\le X+2\le(X+2)^{E(a,R)}$ and the exponent is at
least one. Shifting the scale parameter raises the level because the
exponent functions compose. For $n\le R$, the bound $4^{n^2}X\le W_1(R,X)$
uses $4\le(X+2)^2$ and $X\le X+2$ to reach the exponent $2n^2+1$. A weight
construction from $n\le R$ bounds that exponent by $E(1,R)$. The bound
$X^n\le W_1(R,X)$ uses $X\le X+2$ and $n\le R\le E(1,R)$. For the squared
bound, $E(1,R)X\le(X+2)^{E(1,R)+1}$ because $E(1,R)$ is below the matching
power of two. Multiplying two copies of the bound and then squaring gives
the exponent $4(E(1,R)+1)$. A second weight construction bounds it by $E(2,R)$
([level_bound_properties](../Edition/P/AdditionalResults/A/AckermannGrowthBounds.lean#L58-L90)).

The weight bound turns an allowed construction into an Ackermann bound. If
$a$ is built from $n$ by the allowed operations at weight $99$, and $n$ is
large in the stated sense, then $a$ is at most the tower of height $99$ at
$n$. The tower is at most the fourth Ackermann function at $n+99$. The
shift $n+99$ is itself at most the fifth Ackermann function at $n$, from
the closed form at level two and the largeness hypothesis. Monotonicity
then gives $a\le\mathrm{ack}\,5(\mathrm{ack}\,5\,n)$. The factorial variant
replaces the inner shift by $z!+999$, using $z\le z!$
([change_support_weight_bound](../Edition/P/AdditionalResults/A/AckermannGrowthBounds.lean#L24-L31)).

Three growth lemmas behind those traces have short proofs of their own.
Write $\mathrm{tower}(k,x)$ for the height $k$ exponential tower at $x$,
so $\mathrm{tower}(0,x)=x$ and
$\mathrm{tower}(k+1,x)=2^{\mathrm{tower}(k,x)}$
([tower step](../Edition/P/AdditionalResults/I/IteratedExponentialTowerCalculus.lean#L15-L15)).

The tower bound says $\mathrm{tower}(k,x)\le\mathrm{ack}\,4\,(x+k)$ for
every height $k$ and base $x$. The proof is induction on $k$. At height
zero the claim is $x\le\mathrm{ack}\,4\,x$, since the fourth Ackermann
function exceeds its argument. For the step, one more tower level
exponentiates: $\mathrm{tower}(k+1,x)=2^{\mathrm{tower}(k,x)}$. One more
Ackermann argument also exponentiates, because
$\mathrm{ack}\,4\,(x+k+1)=\mathrm{ack}\,3\,(\mathrm{ack}\,4\,(x+k))$ and
the third level has the closed form $\mathrm{ack}\,3\,m=2^{m+3}-3$. The
induction hypothesis bounds the exponent on the tower side by the
exponent on the Ackermann side, and the factor $8$ from the $+3$ absorbs
the $-3$
([tower_le_ack_four3](../Edition/P/AdditionalResults/T/TowerAndAckermannComparisons.lean#L40-L49)).

The iterate bound says that $R\le\mathrm{ack}\,5\,x$ implies
$E(k,R)\le\mathrm{ack}\,5\,(x+2k)$, where $E(0,R)=R$ and
$E(k+1,R)=\mathrm{tower}(E(k,R),E(k,R))$
([iterate step](../Edition/P/AdditionalResults/I/IteratedExponentialTowerCalculus.lean#L27-L27)).
The proof is induction on $k$, and the base case is the hypothesis. For
the step, the tower bound at height and base $E(k,R)$ gives
$E(k+1,R)\le\mathrm{ack}\,4\,(2E(k,R))$. Doubling is absorbed by the
second Ackermann level, whose closed form is $\mathrm{ack}\,2\,m=2m+3$,
and monotonicity in the level raises that to the fourth level at the
induction bound. Two extra arguments at the fifth level supply the two
fourth level layers this needs, since
$\mathrm{ack}\,5\,(x+2k+2)=\mathrm{ack}\,4\,(\mathrm{ack}\,4\,(\mathrm{ack}\,5\,(x+2k)))$.
Each iterate therefore costs exactly two arguments
([iterate_le_ack_five](../Edition/P/AdditionalResults/T/TowerAndAckermannComparisons.lean#L50-L56)).

The shift bound says $n+99\le\mathrm{ack}\,5\,n$ once $n$ is large, where
large means $65536\le n$
([largeness](../Edition/P/AdditionalResults/T/TowerBoundReductionHypotheses.lean#L21-L21)).
Monotonicity in the level gives $\mathrm{ack}\,2\,n\le\mathrm{ack}\,5\,n$,
and the closed form $\mathrm{ack}\,2\,n=2n+3$ then leaves only
$n+99\le2n+3$, which the largeness hypothesis settles with room to spare
([lines 24–28](../Edition/P/AdditionalResults/A/AckermannGrowthBounds.lean#L24-L28)).
The monotonicity facts and the closed forms at levels two and three are
Mathlib lemmas, not results of the edition: `ack_le_ack`, `ack_two`
($\mathrm{ack}\,2\,n=2n+3$) and `ack_three`
($\mathrm{ack}\,3\,n=2^{n+3}-3$).

The scale is $R=\mathrm{ack}\,5((\mathrm{ack}\,5(H+99))!+999)$ with
$H=32(g+1)^2$, chosen in `scale_of_ack_factorial`
([lines 92–104](../Edition/P/AdditionalResults/A/AckermannGrowthBounds.lean#L92-L104)).
Its proof first shows `ContainsSpecialLinear2 (ack 5 (H+99))` from the
computed values $\mathrm{ack}\,4\,0=13$, $\mathrm{ack}\,4\,1=65533$ and
$\mathrm{ack}\,5\,1=\mathrm{ack}\,4(\mathrm{ack}\,4\,1)$
([lines 15–22](../Edition/P/AdditionalResults/A/AckermannGrowthBounds.lean#L15-L22)),
then discharges the three `Sc` conditions by monotonicity of `ack 5`,
of factorials, and the `Le 99` combinators (`Le.pairSub`, `Le.add`,
`Le.mul`, `Le.pow`) fed with $h'\le H\le\mathrm{ack}\,5(H+99)$.

The exponent bound $E(99,R)\le\mathrm{ack}\,6(g+9)$ is a six-step climb in
`iterated_exp_le_ack_six`. The hypothesis
$32(g+1)^2+99\le\mathrm{ack}\,6(g+2)$ is obtained from
`change_support_weight_bound`: `Le 99 (ack 6 g) (32(g+1)^2+99)` by the
same combinators from $g\le\mathrm{ack}\,6\,g$, a tower bound
(`tower_le_ack_four3`), and $n+99\le\mathrm{ack}\,5\,n$ from
`ack_two` and `ContainsSpecialLinear2`
([lines 24–28](../Edition/P/AdditionalResults/A/AckermannGrowthBounds.lean#L24-L28),
[lines 108–113](../Edition/P/AdditionalResults/A/AckermannGrowthBounds.lean#L108-L113)).
Each further application of $\mathrm{ack}\,5(\mathrm{ack}\,6\,k)=
\mathrm{ack}\,6(k+1)$ ([line 13](../Edition/P/AdditionalResults/A/AckermannGrowthBounds.lean#L13-L13))
raises the index by one: $s_2$ gives
$\mathrm{ack}\,5(32(g+1)^2+99)\le\mathrm{ack}\,6(g+3)$, and the factorial
step gives $(\mathrm{ack}\,5(\cdots))!+1197\le\mathrm{ack}\,6(g+5)$
([lines 114–119](../Edition/P/AdditionalResults/A/AckermannGrowthBounds.lean#L114-L119)).
The final calculation is
$E(99,R)\le\mathrm{ack}\,5((\mathrm{ack}\,5(\cdots))!+999+2\cdot99)
 \le\mathrm{ack}\,5(\mathrm{ack}\,6(g+5))=\mathrm{ack}\,6(g+6)
 \le\mathrm{ack}\,6(g+9)$,
where the first inequality is the imported `iterate_le_ack_five` and
$999+2\cdot99=1197$ matches the factorial step
([lines 120–123](../Edition/P/AdditionalResults/A/AckermannGrowthBounds.lean#L120-L123)).
Finally, for $d>0$, $d+2\le\mathrm{ack}\,6(g+9)\cdot d$ because
`ContainsSpecialLinear2 (ack 6 (g+9))` (unfolded and closed by
`nlinarith`), and monotonicity in base and exponent gives
$W_{99}(R,d)=(d+2)^{E(99,R)}\le(\mathrm{ack}\,6(g+9)\cdot d)^{\mathrm{ack}\,6(g+9)}
 =\mathrm{bound}(g,d)$
([lines 125–130](../Edition/P/AdditionalResults/A/AckermannGrowthBounds.lean#L125-L130)).

For the common-level argument, use [MIT source](https://math.mit.edu/~drew/alpoge-anon-claude/source/index.html) part 2 and the [source inventory](../CONTRIBUTING.md#trace-the-mathematics).

```sh
python3 scripts/inventory.py --copies project-01 P.M76827
python3 scripts/inventory.py --read . project-01 P.M76827 | cat -n | sed -n '66,107p'
```
