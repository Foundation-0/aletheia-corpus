# Weak combinators, first jets over a length-two ring, and Witt carry

## 1. Executive verdict

| Tag | Question | Exact answer |
|---|---|---|
| N1 | Which cube vertices terminate? | Exactly the four with no duplication. Every nonempty subbasis has a sharp classification below. |
| N2 | Does the ordered bit guarantee literal leaf order with copying? | No. Copying a two-leaf argument gives an inversion. The bit measures order of argument blocks in each rule. |
| N1 | Does $BW$ obstruct divergence? | $WWW$ returns in one step. The minimum is three leaves in $W,BW,BCW$. |
| N1 | What are the two $SK$ thresholds? | Seven for an infinite reduction, nine for a positive-length return. Exactly two of 16,896 seven-leaf trees diverge. All 109,824 eight-leaf trees are excluded from return. |
| N1 | What is sharp for $B$ alone? | Zero up to three leaves, one at four, $n-4$ thereafter. |
| N1, N2 | Does the cube determine type inhabitation? | The finite matrices below classify full strength within each vertex. Even maximal ordered bases miss a simple ordered theorem when closed right arguments are allowed. |
| N0 | Are polynomial functions Taylor functions? | The classes coincide for every prime and every positive arity. Their common cardinality is $p^{(n+2)p^n}$. |
| N1 | When is a chain-rule calculus forced to be Taylor? | On a composition- and tuple-closed class containing polynomial maps with the usual coordinate and ring rules. The converse proof uses a restriction to the ideal $pR$. |
| N2 | Does the full formal derivative descend? | It fails even for the zero function. The residue gradient and the corresponding map on $pR$ descend. |
| N0, N2 | Does single use imply absence of Witt carry? | No. On Teichmüller inputs the only carry-free linear sums are zero and a single Teichmüller-scaled coordinate. |

N0 denotes established mathematics or its direct application. N1 denotes a theorem, exact classification or certificate proved here, without a claim of historical priority. N2 marks a refuted assertion. All bounds concern finite, nonempty trees with unrestricted choice of redex. The nontermination results concern **untyped** trees.

The companion program checks finite certificates by exhaustive traversal, saturation, integer arithmetic and unification. The proofs below justify the algorithms and the extensions to unbounded parameters. The program is not a proof assistant for the universal statements.

## 2. Rules and the corrected cube

**N0 — Convention.** Application associates to the left. Size $n$ counts all leaves, including operator leaves. There are $n-1$ applications and $2n-1$ total nodes. A step replaces an exact instance of one left side anywhere in a tree. Extra arguments belong to the surrounding context. No extensionality or implicit expansion is used. A payload leaf is a marked inert variable occurrence. Operators are consumed when fired. In the table $|u|$ counts all leaves of the indicated argument.

| Redex | Result | Output word of argument indices | Change of size |
|---|---|---|---:|
| $I x$ | $x$ | 1 | $-1$ |
| $B x y z$ | $x(yz)$ | 123 | $-1$ |
| $C x y z$ | $x z y$ | 132 | $-1$ |
| $W x y$ | $x y y$ | 122 | $\lvert y\rvert-1$ |
| $K x y$ | $x$ | 1 | $-1-\lvert y\rvert$ |
| $S x y z$ | $x z(y z)$ | 1323 | $\lvert z\rvert-1$ |

A planar duplicator with rule $W_p f x\to f x x$ is treated as the same operator as $W$. A different rule would need its own word and type. The finite census uses the six distinct primitive labels above. In particular $SK$ is erasing.

**N1 — Classification.** A bit is one when its prohibition holds. For a subset $A$, $e=1$ iff $K$ is absent, $d=1$ iff both $W,S$ are absent, and $r=1$ iff both $C,S$ are absent. Equivalently each argument occurs at least once, at most once, or the index word is weakly increasing, respectively. Each test is imposed on every available rule. The largest basis in a row contains precisely the compatible primitives. The last column counts subsets with the full row’s closed type theory, proved in §5.

| $edr$ | Largest basis | Subsets | Payload multiplicities | Frontier guarantee | Worst case for largest basis | Full type strength |
|---|---|---:|---|---|---|---:|
| 111 | $IB$ | 4 | equal | identical | $n-1$ | 1 |
| 110 | $IBC$ | 4 | equal | permutation | $n-1$ | 1 |
| 101 | $IBW$ | 4 | nondecreasing | block copies | divergent | 1 |
| 100 | $IBCWS$ | 20 | nondecreasing | copies and exchanges | divergent | 3 |
| 011 | $IBK$ | 4 | nonincreasing | subsequence | $n-1$ | 1 |
| 010 | $IBCK$ | 4 | nonincreasing | selection and permutation | $n-1$ | 2 |
| 001 | $IBWK$ | 4 | unrestricted | block copies and deletions | divergent | 2 |
| 000 | $IBCWKS$ | 20 | unrestricted | copies, exchanges and deletions | divergent | 18 |

The empty basis counts in 111 and has no closed trees. $I,B$ are independent choices and $K$ is fixed by $e$. When $d=r=0$, either $S$ is present and $W,C$ are arbitrary or $S$ is absent and both are required. Each other pair fixes all three.

**Proof of the invariants.** Substitute the payload frontier of argument $i$ for each occurrence of $i$ in the word. Prefix and suffix outside the redex are unchanged. This gives an exact recursive description even with coincident labels. Counting marked occurrences proves the multiset inequalities componentwise. Iteration gives the asserted invariants and the exact net size change by summing the last column. Under $r=1$ the only nontrivial word operations are deletion and adjacent repetition of a contiguous block. Under $e=r=1$ the original word is a subsequence of every descendant. Distinct fresh variables in one redex witness necessity of each bit. Exact multiset preservation on every step requires $e=d=1$. In all bases a step has size at most $2n-1$, hence size after $t$ steps is at most $1+2^t(n-1)$. The table gives sharper local equalities.

**N2 — Literal order.** $W f(a b)\to f(a b)(a b)$ has frontier $f a b a b$. The first $b$ precedes the second $a$. A copied block of length two is minimal for this defect, requiring four leaves here. Thus a demand that *every* descendant of an earlier occurrence precede *every* descendant of a later one excludes $W$ too. With that interpretation the proposed independent eight-vertex cube does not exist. Block order is a rule property and is weaker than such a global order. For instance a subsequent deletion can act on a proper part of a copy.

## 3. Termination, with sharp subbasis bounds

**N1 — Dichotomy.** A basis is strongly normalizing on all finite trees iff $d=1$. In the forward obstruction, $W W W\to W W W$, and a basis containing $S$ has the pure-$S$ infinite path of §4. If $d=1$, every step loses at least one leaf. This argument includes open terms. Closed witnesses attain the following maxima $H_A(n)$ at each $n\ge1$ for all nonempty affine subbases. Write $u_+=\max(u,0)$.

| Basis condition, in order | $H_A(n)$ |
|---|---|
| $I\in A$ | $n-1$ |
| $I\notin A,\ C,K\in A$ | $(n-2)_+$ |
| $I,K\notin A,\ C\in A$ | $(n-3)_+$ |
| $K$ alone | $\lfloor(n-1)/2\rfloor$ |
| $BK$ | $1$ at $n=3$, otherwise $(n-3)_+$ |
| $B$ alone | $1$ at $n=4$, otherwise $(n-4)_+$ |

**Proof.** Left-associated strings of $I$'s attain the first bound. Without $I$, a $B,C$ step requires at least four leaves and leaves at least three. Each $K$ step costs at least two. Thus a path using $K$ has at most $n-2$ steps, and one without it has at most $n-3$ if nonempty. A left spine with at least two arguments $f y x$ expands backwards to $C f x y$, which again has enough arguments. Start with $C C C$ or with $K C C$ followed by its final $K$ contraction. This gives both $C$ rows. For $K$ alone use left strings of $K$'s, losing exactly two leaves per step.

For $BK$, attaining $n-2$ at $n\ge4$ requires a final singleton and exactly one $K$ step erasing one leaf. This must be the last step, from $K a b$ with atomic $a,b$. A preceding $B$ step ending at size three has result $f(g x)$, which has the wrong shape. This proves the upper bound. For $B$ alone a path to size three must pass through $B B B B$. At size five the only possible placements of a four-leaf redex are the left or right child of the root, in which case the resulting tree contains $B(B B)$, or the redex is at the root, in which case its right child after firing is composite. Neither result is $B B B B$. This proves the improved bound starting at five. A single $B$ step works at four.

Here are the backwards paths proving sharpness. In each line the next tree contracts in one step to the preceding one. Compact notation uses individual capital letters as atoms.

    B(B(BB))   B(BBBB)   BB(BBB)B   B(BB)(BB)BB   B(B(BB))BBBB

The last tree is the initial tree applied to four more $B$'s. Repeat the same path inside the left prefix, keeping the existing suffix. Every intermediate length is realized. For $BK$ begin with the following path.

    KB(KBB)   B(KB)(KB)B   BBKB(KB)B   B(BBKB)KBB
    BB(BBK)BKBB   B(BB)(BB)KBKBB   B(B(BB))BBKBKBB

The initial term reduces in two steps by contracting the inner $K$ first. The last has the repeatable prefix above. The smaller sizes use $KBB$ and $KBBB$ or have no redex. This proves all rows. The verifier also exhausts sizes through six for alphabets of at least three symbols and through seven for smaller alphabets.

**N1 — Smallest direct loops.** In $W,BW,BCW$ the minimum for divergence and for return is three. There is no redex below three, and among three-leaf trees only $W a b$ can fire. Equality of $a b b$ and $W a b$ forces $a=b=W$. Thus exchange is unnecessary. In each largest duplicating basis the minimum is also three, since at two leaves only $I$ can fire and it strictly shrinks the term.

## 4. The two $SK$ minima

**N1 — Census and certificates.** Here $I$ is *not* a primitive. Divergence means existence of an infinite path. A return means $t\to^+t$ with the original tree as endpoint. A tree that merely reaches a cycle need not itself return.

### 4.1 Seven leaves

Generate all $n$-leaf trees by splitting the two child sizes as $i,n-i$ and taking their Cartesian product. The one-leaf list is $S,K$. Uniqueness of the root split proves exhaustiveness without repetitions, giving $2^n\operatorname{Cat}_{n-1}$, with $\operatorname{Cat}_j=\binom{2j}{j}/(j+1)$. Equivalently, the generating series satisfies $T=2z+T^2$ with constant term zero.

| Leaves | Trees | Certified strongly normalizing | Largest finite height | Divergent |
|---:|---:|---:|---:|---:|
| 1 | 2 | 2 | 0 | 0 |
| 2 | 4 | 4 | 0 | 0 |
| 3 | 16 | 16 | 1 | 0 |
| 4 | 80 | 80 | 2 | 0 |
| 5 | 448 | 448 | 4 | 0 |
| 6 | 2,688 | 2,688 | 7 | 0 |
| 7 | 16,896 | 16,894 | 42 | 2 |

For every root except the following two, the program recursively computes the maximum of zero and $1+H(u)$ for **every** immediate reduct $u$, including steps inside arguments that may later be erased. A value is stored only after all recursive calls finish. The completed table contains 78,654 distinct trees including intermediate ones. Induction in completion order proves both the strict rank decrease and attainability of the height. Exhausted recursion fuel raises an error. It never supplies a verdict.

The two exceptions in compact notation are $t=\mathrm{SSS(SS)SS}$ and $u=\mathrm{S(SS)SSSS}$. Define
$$
 A=S(SS)S,\qquad D=S A S,\qquad E=S(SS)D.
$$
Head reduction contracts the saturated prefix of the left spine and leaves any extra arguments in place. Direct expansion gives $u\to t$ and the following eight head steps.
$$
\begin{aligned}
t&\to S(SS)(S(SS))S S\to S S S A S\to S A(S A)S\\
 &\to A S D\to S S S(SS)D\to S(SS)(S(SS))D\\
 &\to S S D E\to S E(D E).
\end{aligned}
$$
Let $\mathcal L$ be generated by $E$, $S x$ for $x\in\mathcal L$, and $x y$ for $x,y\in\mathcal L$. For any $x,y,z\in\mathcal L$, $x y z$ reaches a tree containing $D w$ for some $w\in\mathcal L$. Induct on the construction of $x$.

* $E y z\to^3 D y z(y(D y)z)$.
* $(S a)y z\to a z(y z)$, so apply the induction hypothesis to $a$.
* In $(a b)y z$ apply the hypothesis to the prefix $a b y$.

For $x\in\mathcal L$, set $V=x(S x)(S x)$ and $U=S x V$. Both belong to $\mathcal L$. Five head steps give
$$
 D x\to A x(S x)\to S S x(S x)(S x)
 \to S(S x)(x(S x))(S x)\to S x(S x)V\to x V U.
$$
The preceding induction restores a subterm $D w$. Starting with $D E$ and reducing in the current context gives infinitely many positive-length segments. The verifier checks all displayed head identities with inert symbols. This establishes divergence without extrapolating a long trace.

### 4.2 Why a short head computation excludes return

**N1 — Head lemma.** If a term has finite head length $h$, an arbitrary step never increases that length, and a head step lowers it by one. At length zero the unsaturated spine stays unsaturated under every step. At positive length a non-head step occurs in an argument of the spine. Doing it before the head step gives the same result as first doing the head step and then reducing its zero, one or two surviving copies. This is direct substitution in $K,S$, including trailing arguments. Induct on $h$, applying the smaller-length assertion successively to those copies. The new length is at most $1+(h-1)$, as claimed.

A return from such a term cannot include a head step. The unchanged spine then confines all steps to the original arguments. At least one smaller argument would return. Thus under a smaller-size exclusion, finite head length suffices even if an argument diverges.

**N1 — Pure $S$.** No pure-$S$ term returns at any size. Size never decreases, so a return would have to copy an atom at every step. Sum the numbers of right edges on the paths to all leaves. In $S x y S\to x S(y S)$ the contribution of $x$ is unchanged, each leaf of $y$ gains one right edge, and the old final atom of right depth one is replaced by atoms of right depths one and two while the leading depth-zero $S$ disappears. The sum increases by $\lvert y\rvert+2$. The context contributes the same on both sides since size is unchanged.

### 4.3 Eight leaves

Smaller returns are excluded by §4.1 and the pure-$S$ argument. The disjoint partition at eight leaves is as follows.

| Test | Count |
|---|---:|
| Pure $S$ | 429 |
| Contains $K$, head computation ends within 30 steps | 109,374 |
| Remaining, excluded by the grammar certificate | 21 |
| Total | 109,824 |

The head test checks for an unsaturated spine at each distance from 0 through 30 inclusive. The residual group is defined by this finite test. No claim of infinite head length is needed. For reproducibility, its complete list is below, grouped by forced prefix length.

    1   S(SSS)S(SSK)    S(SSK)S(SSS)    S(SSK)S(SSK)    SSS(SS)S(SK)
        SSS(S(SSS))K    SSS(S(SSK))S    SSK(S(SSS))S    SSK(S(SSS))K
        SSK(S(SSK))S    SSK(S(SSK))K    S(SS)S(SSS)K    S(SS)S(SSK)S
        S(SS)S(SSK)K    S(S(SSK))(SS)S  S(SSS)S(SS)K    SSS(S(SS))SK
        S(S(SS))(SS)SK  S(S(SSS))SSK
    2   S(SS)SSS(SK)    S(SS)S(SS)SK
    3   S(S(SS))SSSK

**N1 — Grammar certificate.** For initial $t$ the listed steps to $v$ each have exactly one redex and no intermediate tree equals $t$. Introduce states $q_w$ for the distinct subtrees of $v$, and one auxiliary state $*$. A production is an atom or an ordered pair of states. Initialize $q_a\to a$ for atoms and $q_{lr}\to(q_l,q_r)$ for applications. Write $P(q)$ for the current productions. For states $a,b$, let $J(a,b)$ be the state for the corresponding application of subtrees if it exists, and $*$ otherwise. Whenever used, insert $(a,b)$ in $P(J(a,b))$.

Saturate the following implications for all states, retaining every previous production.

1. If $q\to(f,z), f\to(g,y), g\to K$, include $P(y)$ in $P(q)$.
2. If $q\to(f,z), f\to(g,y), g\to(h,x), h\to S$, insert $(J(x,z),J(y,z))$ in $P(q)$ with the pair insertions just specified.

There are at most $|Q|(2+|Q|^2)$ productions. Saturation terminates since each changing pass adds at least one. At the fixed point each state's language of finite derivations is closed under a root step by the two implications. Closure under a step in a child follows by induction on its depth, keeping the parent production. Thus the language at $q_v$ contains every reduct of $v$. Sharing the auxiliary state and allowing independently chosen copies can enlarge that language, which is safe for exclusion. Bottom-up membership collects all states producing each atom and then all states with a production for each possible child-state pair. In all 21 checks $q_v$ accepts $v$ and rejects $t$. The forced prefix and this rejection exclude every possible return.

### 4.4 Nine leaves

**N1 — Sharp return.** With $Z=S S K$, the following three-step cycle has a nine-leaf starting tree.
$$
 Z Z Z\to S Z(K Z)Z\to Z Z(K Z Z)\to Z Z Z.
$$
The last contraction is inside the right argument. A one-step literal fixed tree in $SK$ is impossible at any size. A $K$ step shrinks, and the left child of an exact $S$ redex has $1+|x|+\lvert y\rvert$ leaves whereas that of its reduct has $|x|+\lvert z\rvert$. Size equality of the whole redex forces $\lvert z\rvert=1$, making the left child strictly smaller. Equality in a context would require equality at the replaced subtree.

## 5. Principal types and the limits of expressive completeness

**N0 — Exact type convention.** Use simple finite arrow types, right association, fresh instantiation at each primitive occurrence, and application by modus ponens. There is no polymorphic type inside an arrow. The principal schemes, with a test formula $T$ on the last line, are
$$
\begin{array}{rl}
 I &: a\to a\\
 B &: (b\to c)\to(a\to b)\to a\to c\\
 C &: (a\to b\to c)\to b\to a\to c\\
 W &: (a\to a\to b)\to a\to b\\
 K &: a\to b\to a\\
 S &: (a\to b\to c)\to(a\to b)\to a\to c\\
 T &: ((a\to a)\to b)\to b .
\end{array}
$$
For a fixed tree, place independent instances at the leaves. At an application with child types $U,V$, introduce a fresh $X$, impose $U=V\to X$, and assign $X$ to the result. Decompose equal arrows, drop identities and substitute a variable by its equated term unless it occurs properly in that term. A proper occurrence cannot have a finite solution by size. Each substitution removes a variable, and decomposition between substitutions decreases the equation size. Each successful substitution factors every solution through it, while decomposition preserves the solution set. This proves principality on success and impossibility on failure. Applying this to the defining abstractions gives the displayed schemes. Typing the right sides with the same argument types proves subject reduction. Inhabiting a scheme means deriving its type with its indicated letters treated as arbitrary, distinct type parameters. This permits instances of more general principal types.

For every subset the closed types are exactly the substitution and modus ponens closure of its listed schemes. Induction on a tree gives a derivation, and reading a derivation as applications gives a tree, using fresh copies whenever a derivation is reused. This characterizes even the ordered rows without assuming an abstraction theorem for them.

**N0 — Comparison with implicational natural deduction.** Use typed variables, context concatenation at application, and abstraction discharging the last variable. Allow exchange when $r=0$, weakening when $e=0$, and adjacent contraction of equal types when $d=0$. Allow empty contexts, including closed right arguments. Translating each primitive to the lambda abstraction of its displayed rule gives soundness in every row. For example $W$ contracts adjacent arguments and $S$ also exchanges them. This is a typing statement about argument assumptions. Substitution of a compound argument can copy an entire context.

For the four maximal exchange rows the translation is complete. To see this, eliminate inner abstractions first. With one occurrence of $x$, abstract $x$ itself by $I$. Abstract $M N$ by $B M([x]N)$ if the occurrence is in $N$, and by $C([x]M)N$ if it is in $M$. With zero occurrences use $K M$ when abstracting $M$. With $k>1$ occurrences of the same type, give them distinct fresh names, abstract each once in reverse order, then use $W$ on the resulting function $k-1$ times, merging the first two argument positions each time. These operations preserve the required types by the schemes. The one-occurrence construction introduces no extra copy of any other free variable. The use of zero or multiple occurrences is licensed exactly by the corresponding structural permission. Thus the maximal exchange rows give linear, affine, relevant and unrestricted implicational inhabitation, respectively for 110, 010, 100 and 000. Full $SK$ abstraction also works directly, using $SKK$ for identity, $K$ for an unused variable and $S([x]M)([x]N)$ for application when $x$ occurs.

**N2 — Ordered completeness fails with this empty-context convention.** The ordered linear term $\lambda f.f(\lambda x.x)$ has type $T$. It uses no exchange, weakening or contraction. The first matrix below validates even $IBWK$ and invalidates $T$. Hence none of the four ordered rows is complete for that natural deduction system. The obstruction is present already with four atomic occurrences in the type. At smaller sizes, with two atoms the only inhabited form is $a\to a$. With three atoms the only possible inhabitants are projections at $a\to b\to a$ or $a\to b\to b$, up to identification of atoms. Indeed a type $(a\to b)\to c$ fails the Boolean valuation making all atoms false, and in $a\to b\to c$ a fresh result atom can be made false while the inputs are true. Without weakening, neither projection type is derivable even with equal atoms. In a closed beta-normal inhabitant of the latter arrow shape the body after two abstractions can only be one atomic variable, and beta reduction preserves use of all assumptions in the absence of erasure. With weakening the projections are $K$ and $K I$. This proves minimality by atomic occurrences for the maximal ordered rows.

**N1 — Exact subbasis test.** Start with the given primitives. If $S,K$ are both available, add all six. Close under the following implications.
$$
 CK\Rightarrow I,\quad WK\Rightarrow I,\quad CSI\Rightarrow W,\quad IBCW\Rightarrow S.
$$
The subset has the type strength of its largest row iff this process supplies the whole row. Here the premises denote sets. The witnesses are $C K K$, $W K$, $C S I$, and the single-use abstraction in $f,g$ of $W([x][y](f x(g y)))$. For $SK$ use the preceding abstraction. The verifier type-checks these witnesses. Replacing primitive occurrences by their inhabitants gives the positive direction.

For the converse a matrix with $q$ values has designated values $0,\ldots,k-1$. The digits below give the implication table by rows indexed from zero, with antecedent indexing rows. A formula is valid if every valuation is designated.

| $q$ | $k$ | Rows | Exactly valid among $I,B,C,W,K,S,T$ |
|---:|---:|---|---|
| 3 | 1 | 011 / 002 / 000 | $IBWK$ |
| 3 | 1 | 011 / 000 / 011 | $BCWS$ |
| 3 | 1 | 011 / 001 / 001 | $BK$ |
| 4 | 2 | 0123 / 0123 / 0303 / 0220 | $ICWST$ |
| 4 | 1 | 0323 / 0020 / 0303 / 0000 | $ICWKT$ |
| 4 | 3 | 0113 / 3133 / 3123 / 1111 | $IBWS$ |

Every entry with row $<k$ and column $\ge k$ is undesignated. Thus modus ponens preserves validity, as does substitution by evaluation. In the first matrix $a=1,b=2$ gives $a\to a=0$, $0\to2=1$, and $1\to2=2$, refuting $T$. For every one of the 64 subsets for which the construction fails, the finite test finds a row validating the subset and missing at least one required primitive. The verifier recomputes validity by all $q^3$ assignments and checks this covering condition, proving the converse and the final column of §2. This classification is of full strength within a vertex. It does not equate divergent untyped terms with typed inhabitants.

**N0 — Why typed terms terminate even with duplication.** For completeness, translate operators to their closed typed lambda definitions. Each combinator step simulates a positive number of beta steps, including inside a context. Here is the normalization argument used for this translation and the preceding minimality claim. Interpret an atom by the strongly beta-normalizing terms and $A\to B$ by the terms taking every member of the interpretation of $A$ to one of $B$. At each type the interpretation consists of strongly normalizing terms, is closed under reduction, and contains every non-abstraction whose immediate reducts are all members. At atoms these facts follow from the definition. At arrows, test on a fresh variable, which is in the domain by the third property, to obtain normalization. Closure follows by reducing the function in each application. For the third property apply the term to an arbitrary domain member and induct on that argument's maximum reduction length. The application has no root beta step, and each immediate step is covered by the hypothesis on the function or by the argument induction. Use the third property at the result type.

Substituting members for free assumptions now gives a member by induction on typing. In the abstraction case let the substituted body be $M$ with the bound variable $x$ left fresh. Both $M$ and $M[x:=u]$ are members at the result type by the induction hypothesis, for each domain member $u$. The application $(\lambda x.M)u$ is a member by the third property and induction on the sum of the maximum lengths of $M,u$. Its root reduct is covered, and reducing inside $M$ or $u$ preserves membership of the substituted body by closure, reducing all substituted copies when necessary. Finite maximum lengths exist for strongly normalizing terms since each term has finitely many immediate reducts. This finishes the argument.

## 6. Four function spaces over a length-two ring

**N0 — Fibre classification.** Let $p$ be prime, $R=\mathbb Z/p^2\mathbb Z$, $k=\mathbb F_p$, $J=pR$, and $m=p^n$ for $n\ge1$. A bar denotes reduction to $k$. The map $u\mapsto p\tilde u$ identifies $k$ additively and $R$-linearly with $J$, independently of the lift. We use $p u$ for this element. In this section $\tilde a$ is the vector of ordinary representatives $0,\ldots,p-1$. Every input has a unique form $\tilde a+p b$, $a,b\in k^n$.

There are $m^2$ inputs, hence $p^{2m^2}$ maps. Congruence preservation requires a common output residue for each of $m$ fibres and allows $m$ arbitrary high digits per fibre. This gives $p^{m(m+1)}$. A Taylor map has exactly the form
$$
 f(\tilde a+p b)=v_a+p L_a b,\qquad v_a\in R,\quad L_a\in k^{1\times n}.
$$
Indeed use the given expansion at $\tilde a$. Conversely, subtract two such formulae in the same fibre. The increment depends linearly on the difference and the slope depends only on $a$. The value at the centre and differences along the $n$ unit directions recover all parameters uniquely. Thus there are $p^{(n+2)m}$ Taylor maps. These exponents are base-$p$ logarithms of cardinalities. The spaces are $R$-modules, generally not $k$-vector spaces. In the order all, congruent, Taylor, the additive module decompositions are
$$
 R^{m^2},\qquad R^m\oplus k^{m(m-1)},\qquad R^m\oplus k^{nm}.
$$
For the middle decomposition take the value at the centre and the differences from it at the other points.

**N0 — First proof that all Taylor maps are polynomial.** Formal expansion of any monomial at $x+p h$ kills every term with at least two increments because $J^2=0$. Thus polynomial maps are Taylor with $L_{\bar x}=\overline{\nabla P(x)}$. For the converse put
$$
 H_a(X)=\prod_i (1-(X_i-\tilde a_i)^{p-1})^2,\qquad
 E_a=H_a(2-H_a).
$$
By Fermat's identity $H_a$ has residue one on its own fibre and zero elsewhere, with actual value zero off that fibre since one squared factor vanishes. On its fibre $E_a=1-(1-H_a)^2=1$. Fermat's identity follows, for nonzero residues, by multiplying all nonzero field elements before and after permuting them by that residue. Therefore the polynomial
$$
 \sum_{a\in k^n} E_a(X)\left(v_a+\sum_i\widetilde{L_{a,i}}(X_i-\tilde a_i)\right)
$$
represents the prescribed function. This also works at $p=2$, where a residue indicator alone need not be one in $R$.

**N0 — Independent factorial count.** Put $q=p^2$ and $X^{\underline j}=\prod_{i=0}^{j-1}(X-i)$. The monic degree-$q$ product vanishes everywhere. Division separately in each variable bounds degrees by $q-1$. Changing to products of falling factorials is unit triangular. The evaluation matrix on the representative grid has columns
$$
 \left(\prod_i\binom{x_i}{\alpha_i}\right)\prod_i\alpha_i!,
 \qquad 0\le\alpha_i<q .
$$
The binomial part is lower triangular with diagonal one in lexicographic order, hence invertible over $R$, even when the factorials are nonunits. Integer binomial coefficients are formed before reduction. The image of the diagonal part has base-$p$ logarithm
$$
 \sum_{\alpha}\max\left(0,2-\sum_i\left\lfloor\alpha_i/p\right\rfloor\right).
$$
No multiple of $p^2$ occurs in the factorials. There are $m$ indices of valuation zero and $nm$ of valuation one, since precisely one coordinate then lies in $[p,2p-1]$ and all others are below $p$. This gives $2m+nm$, agreeing with interpolation.

**N1 — Exact gaps.**
$$
 \mathcal F_{\rm poly}=\mathcal F_{\rm diff}
 \ \subseteq\ \mathcal F_{\rm cong}\ \subsetneq\ \mathcal F_{\rm all}.
$$
The first inclusion after the equality is strict except at $(p,n)=(2,1)$. The logarithmic gaps from right to left are $m(m-1)$ and $m(m-n-1)$. Indeed $p^n\ge2^n\ge n+1$, with equality throughout only at $p=2,n=1$. A map supported at just one input with value one violates congruence. For a congruent non-Taylor example, on the zero fibre take $p b_1^2$ for odd $p$, or $2b_1 b_n$ at $p=2,n\ge2$, and put zero elsewhere. These vanish at zero but violate linearity by testing $2e_1$ or $e_1+e_n$, respectively.

### Exact computational table

Entries in the four middle columns are cardinalities, written as exact integer powers. The last pair counts unit and valuation-one factors of a polynomial evaluation matrix.

| $p$ | $n$ | All | Congruent | Taylor | Polynomial | Factors |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 1 | $2^8$ | $2^6$ | $2^6$ | $2^6$ | 2, 2 |
| 2 | 2 | $2^{32}$ | $2^{20}$ | $2^{16}$ | $2^{16}$ | 4, 8 |
| 3 | 1 | $3^{18}$ | $3^{12}$ | $3^9$ | $3^9$ | 3, 3 |
| 3 | 2 | $3^{162}$ | $3^{90}$ | $3^{36}$ | $3^{36}$ | 9, 18 |
| 5 | 1 | $5^{50}$ | $5^{30}$ | $5^{15}$ | $5^{15}$ | 5, 5 |
| 5 | 2 | $5^{1250}$ | $5^{650}$ | $5^{100}$ | $5^{100}$ | 25, 50 |

The numerical check constructs a second matrix directly from monomials. Separate degrees below $2p$ suffice since $X^{\underline{2p}}$ is monic and vanishes on every representative by divisibility of $(2p)!$ by $p^2$. Extracting a unit pivot and clearing its column splits off one free output coordinate. Column operations could clear its row without changing the remaining rows, so discarding that row after elimination is equivalent. Once all remaining entries are multiples of $p$, divide by $p$ as integers and count pivots over $k$. These ranks agree with the full factorial count. The verifier also evaluates every indicator on every input. For $R=\mathbb Z/4$ it directly compares the sets from all 256 unary maps and all 256 coefficient lists of degrees below four. Exactly $256-64=192$ maps fail congruence.

## 7. Which derivative descends?

**N0 — The exact tangent calculus.** At $x\in R^n$ take tangent space $J^n$. The tangent map of $f:R^n\to R^s$ is
$$
 d f_x(p h)=p L_{\bar x}h=f(x+p h)-f(x).
$$
It is $R$-linear exactly when the fibre differences furnish linear maps into $J^s$. If these differences are linear at one centre per fibre, the affine formula of §6 makes the same linear part work at every point in the fibre. This proves the intrinsic iff for actual increments. The slope matrix over $k$ is unique. A matrix of lifts over $R$ is generally nonunique, and all choices give the same tangent action.

Composition is closed because the output residue of the inner map is constant throughout the input fibre. Substituting the increment into the outer expansion gives
$$
 d(g\circ f)_x=d g_{f(x)}\circ d f_x.
$$
For scalar maps the product difference is
$$
 d(fg)_x=f(x)d g_x+g(x)d f_x,
$$
since the product of the two increments vanishes. Addition is componentwise and constants have zero derivative. These equalities hold in $J$ itself, or equivalently after identifying $J$ with $k$. They also prove closure of the Taylor class under the stated operations. The verifier tests all 4,096 ordered pairs of unary Taylor functions modulo four.

**N2 — Formal differentiation into $R$ fails to descend.** On $R[X_1,\ldots,X_n]$ ordinary partial differentiation has the Leibniz rule by the monomial exponent identity and distributivity. But
$$
 P(X)=p(X^p-X),\qquad P'(X)=p(p X^{p-1}-1)=-p\quad\text{in }R
$$
give a zero function and a nowhere-zero derivative. In contrast, if two polynomials agree everywhere their gradients agree modulo $p$ on every input by the unit-direction difference formula. This is precisely the quotient information retained by the tangent space. Even at $p=2$, $2(X^2-X)$ suffices. No affine polynomial can give such a counterexample, as evaluation at zero and the unit vectors determines all affine coefficients.

**N2 — Bare identities are insufficient.** Assigning the zero linear map everywhere on all set maps satisfies the chain and product identities taken alone. It does not give the identity derivative on coordinates. Moreover, a chain rule for a single isolated function has no fixed meaning without specifying the other maps and the equality of derivatives for equal functions.

### A converse using only an extensional calculus

**N1 — Maximality theorem.** Consider a class of maps between finite powers of $R$ containing all polynomial maps, closed under tuple formation and composition. Assume equal functions have equal derivatives, derivatives are linear on $J$-directions, respect tuples and projections, satisfy the chain rule, and have the usual derivatives of constants, addition and multiplication. Equivalently for the last requirement one can impose zero on constants, additivity and the Leibniz rule with the coordinate derivatives. Every map in this class is Taylor and its derivative is the one above. Thus the Taylor maps form the largest such class. No fibre formula or residue dependence of the assigned derivative is assumed.

**Proof.** These axioms force polynomial derivatives by induction. Use the polynomial retraction
$$
 \rho(t)=t(1-t^{p-1})^2.
$$
It is zero off $J$ and equals $t$ on $J$, since $t^2=0$ there. Its tangent derivative at points of $J$ is identity, by its polynomial formula. Consequently maps agreeing on $J^d$ have identical derivatives at points there, by precomposing with coordinatewise $\rho$. Identify $J$ with $k$. Restrictions of class maps sending $J^d$ into $J^s$ now give a well-defined calculus on the corresponding field sets, closed under composition and tuples. It contains all affine maps with their ordinary derivatives by lifting coefficients and using constants in $J$.

First, every induced unary map $g:k\to k$ is affine. Otherwise interpolate its values by a polynomial of degree $2\le d\le p-1$ over $k$. Such a representation exists by summing $g(a)(1-(X-a)^{p-1})$ over $a$ and is unique by the root bound. The difference $g(t+1)-g(t)$ belongs to the induced class. Each difference of a positive degree below $p$ lowers degree by exactly one, since the old degree multiplies the leading coefficient. After $d-2$ differences a quadratic $h$ with nonzero leading coefficient $c$ belongs to the class. Necessarily $p>2$. The map
$$
 (u,v)\longmapsto (h(u+v)-h(u)-h(v)+h(0))/(2c)=uv
$$
is available by affine operations, where division denotes multiplication by a field inverse. Its derivative is forced to be $(v,u)$ by restricting successively to the two coordinate lines and using linearity. Iteration by the chain rule gives derivative zero for $t^p$ in characteristic $p$, contradicting the identity derivative of the same function $t\mapsto t$. This proves the unary assertion, including $p=2$ where there was no nonlinear unary function to begin with.

Fix a scalar component $f$, a point $x$ and any lifted direction $h\in R^n$. The map $t\mapsto p f(x+t h)$ sends $J$ into $J$. Its derivative is zero since multiplication by $p$ kills $J$. Its induced unary function is affine with its ordinary slope, so is constant. Thus $f(x+p h)\equiv f(x)\pmod p$. Now $t\mapsto f(x+t h)-f(x)$ itself sends $J$ into $J$. The induced map is affine, zero at zero, and its slope is forced at zero by the chain rule. Evaluation at $t=p$, corresponding to $1\in k$, gives
$$
 f(x+p h)-f(x)=d f_x(p h).
$$
Apply this to each component. The intrinsic result supplies residue dependence and completes the proof. The verifier independently runs the difference and polarization test on every unary field table for $p=2,3,5$, including $5^5$ tables for $p=5$.

## 8. The precise bridge and its failures

### 8.1 Formal single use

**N1 — A free operator statement.** Give each named input $x_i$ a central marker $t_i$. In the free module on application trees over $\mathbb Z[t_1,\ldots,t_n]$, extend grafting bilinearly and substitute $t_i x_i$ for each occurrence of $x_i$. For an individual syntax tree $M$ the result is
$$
 t_1^{m_1}\cdots t_n^{m_n} M,\qquad m_i=\#_M(x_i).
$$
This follows by adding the exponents of the two children. Equivalently, replace an input by $x_i+t h_i$ with fresh $h_i$. The coefficient of $t$ sums the trees obtained by replacing exactly one occurrence, by the bilinear product rule. The coefficient of $t^{m_i}$ replaces all of them and is nonzero. Consequently exact single use of each specified input is equivalent to separate homogeneous degree one in each marker, with no higher directional term in that input. Degree at most one alone also permits unused inputs. Separate linearity permits mixed terms when several inputs vary together.

For a primitive rule, treating its arguments as the inputs, the multiplicities are precisely the counts in §2. Thus $I,B,C$ preserve every marker exponent, $K$ loses one argument, and $W,S$ repeat an argument. The separate frontier records information lost on commuting the markers. This construction is a polynomial interpretation of the single-occurrence operation underlying the differential product rule. It needs no identification of an arbitrary weak combinator with a linear map in a particular categorical model of differential linear logic. In particular, a syntax tree containing a single occurrence may duplicate it after reduction, as $W f x$ does.

**N2 — First-order preservation does not recover occurrence counts.** In a chosen bilinear interpretation, a single occurrence makes the expression linear in that slot with other inputs fixed. But the cross term of $(x+p u)(y+p v)$ vanishes for the same reason the quadratic remainder of $(x+p u)^2$ vanishes. Even the repeated-use polynomial $x^2$ is Taylor at every prime. In characteristic two $x^2=x$ as a function on the residue field, despite different formal degrees. Cancellation or evaluation in a nonfree model can destroy the converse. An ordinary next digit of a sum is a different operation from taking a derivative. Neither tests single use in general.

### 8.2 Length-two Witt coordinates

**N0 — Coordinates and carry.** Write $\tau(a)=\tilde a^{\,p}\bmod p^2$ for $a\in k$. Changing a lift by a multiple of $p$ does not change its $p$-th power modulo $p^2$, by the binomial theorem. Hence $\tau$ is multiplicative, has residue $a$, and $\tau(a)^p=\tau(a)$. It is the unique fixed lift with this residue. Every ring element is uniquely $\tau(a)+p b$, with $b\in k$. In particular $b$ is the high **Witt** digit, which can differ from the high ordinary base-$p$ digit.

To see the length-two Witt identification directly, the defining ghost polynomials are $X_0$ and $X_0^p+p X_1$. Adding and multiplying these polynomial pairs over the integers, solving for the second coordinate and then reducing modulo $p$, gives
$$
\begin{aligned}
 (a,b)+(c,d)&=(a+c,\ b+d+\kappa(a,c)),\\
 (a,b)(c,d)&=(ac,\ ad+bc),\\
 \kappa(a,c)&=\frac{\tilde a^p+\tilde c^p-(\tilde a+\tilde c)^p}{p}\pmod p.
\end{aligned}
$$
Indeed the mixed binomial coefficients are divisible by $p$, and the product's second coordinate before reduction is $a^p d+c^p b+p b d$. The same formulae follow immediately from $\tau(a)+p b$ in $R$. This proves the ring identification and the carry formula without dividing by $p$ inside $k$.

**N1 — Zero high digit, all arities.** For $c_i\in R$ the linear combination
$$
 \sum_{i=1}^s c_i\tau(a_i),\quad a_i\in k\text{ independent},
$$
has zero high Witt digit identically iff all coefficients are zero or precisely one is nonzero and is a Teichmüller lift. There are $1+s(p-1)$ such tuples.

**Proof.** Setting just one input to one and all others to zero shows that each coefficient is Teichmüller. A nonzero such coefficient permutes the Teichmüller set by multiplication. With two nonzero coefficients, arbitrary sums $\tau(u)+\tau(v)$ would be Teichmüller. Reduction modulo $p$ would then force equality with $\tau(u+v)$. This would make $\tau$ additive, impossible because $p\tau(1)=p\ne0=\tau(0)$ in $R$. Multiplicativity proves sufficiency. The all-zero tuple and the choices of position and nonzero residue give the count.

| $p$ | Binary good / total | Ternary good / total |
|---:|---:|---:|
| 2 | 3 / 16 | 4 / 64 |
| 3 | 5 / 81 | 7 / 729 |
| 5 | 9 / 625 | 13 / 15,625 |

The accompanying exhaustive test ranges over all coefficients in $R$, with every residue tuple available as an input. A failing tuple may be rejected at its first bad input.

**N2 — Input restrictions matter.** If the $x_i$ instead range over all of $R$, only zero works. Testing a unit-vector input first forces each coefficient to be Teichmüller. A nonzero such coefficient is a unit, so input $p$ in that position gives a nonzero element of $J$, which cannot be Teichmüller. Already $c_1=1,x_1=p$ refutes the unrestricted formulation. With dependent inputs one also cannot use the independent-coordinate proof.

**N2 — Duplication versus addition.** Bare duplication is the diagonal $x\mapsto(x,x)$, which is linear into a product and preserves Teichmüller coordinates separately. $W$ applies a chosen consumer to those two arguments. The consumer $(u,v)\mapsto uv$ gives $\tau(a)^2=\tau(a^2)$, always free of high digit on these inputs. The consumer $(u,v)\mapsto u+v$ at $p=2,a=1$ gives $1+1=2=(0,1)$ in Witt coordinates, although $1+1=0$ in the residue field. Moreover the sum of two **distinct**, individually single-use inputs has exactly the same carry at $(1,1)$. Addition is $R$-linear as a map $R^2\to R$, though it is not bilinear in the two slots. Even the separately linear map $p x$ has nonzero high digit at $x=1$. These examples separate copying, formal multilinearity, tangent linearity and preservation of the Teichmüller section.

## 9. Reproduction and scope

**N1 — Finite verification record.** The standalone source below is also saved as verify_local13d_ski_diff_rings.py. It uses built-in integer arithmetic, finite trees and collections with no imports. Explicit failure checks remain active under optimization. The execution modes, common stdout digest and source digest are in RECEIPT.md. The complete stdout includes reduction-height histograms and the individual grammar prefix lengths. The census refers to closed $SK$ trees, with no third primitive $I$. At eight leaves it classifies returns only. The unbounded parts use the displayed proofs, including induction on the infinite family and on the grammar derivations. No finite experiment can by itself certify those quantifiers.

### verify_cloud13_ski_cube_and_diff_rings.py

```python
"""Finite certificates for LOCAL13D_SKI_DIFF_RINGS_RESULT.md. Python 3, integers only."""


def check(ok, label):
    if not ok:
        raise RuntimeError(label)


def power(a, k):
    check(k >= 0, "negative exponent")
    r = 1
    while k:
        if k % 2:
            r *= a
        a *= a
        k //= 2
    return r


def vectors(n, q):
    if not n:
        yield ()
        return
    for u in vectors(n - 1, q):
        for x in range(q):
            yield u + (x,)


def app(t, *args):
    for x in args:
        t = t, x
    return t


def parse(word):
    stack = []
    t = None
    for x in word:
        if x == '(':
            stack.append(t)
            t = None
            continue
        if x == ')':
            x, t = t, stack.pop()
        t = x if t is None else (t, x)
    check(not stack and t is not None, "parse")
    return t


def show(t):
    if isinstance(t, str):
        return t
    a, b = t
    s = show(b)
    return show(a) + (s if isinstance(b, str) else '(' + s + ')')


def leaves(t):
    return t if isinstance(t, str) else leaves(t[0]) + leaves(t[1])


def spine(t):
    a = []
    while isinstance(t, tuple):
        t, x = t
        a.append(x)
    return t, a[::-1]


rules = dict(I="x", B="x(yz)", C="xzy", W="xyy", K="x", S="xz(yz)")
arity = dict(I=1, B=3, C=3, W=2, K=2, S=3)


def contract(f, a):
    if f == 'I' or f == 'K':
        return a[0]
    if f == 'W':
        x, y = a
        return ((x, y), y)
    x, y, z = a
    if f == 'C':
        return ((x, z), y)
    if f == 'B':
        return (x, (y, z))
    check(f == 'S', "rule")
    return ((x, z), (y, z))


def reducts(t):
    if isinstance(t, tuple):
        f, a = spine(t)
        if len(a) == arity.get(f):
            yield contract(f, a)
        l, r = t
        for v in reducts(l):
            yield v, r
        for v in reducts(r):
            yield l, v


def trees(alphabet, n):
    levels = [[], list(alphabet)]
    for m in range(2, n + 1):
        levels.append([(x, y) for i in range(1, m)
                       for x in levels[i] for y in levels[m-i]])
    return levels


def subsets(s):
    for bits in vectors(len(s), 2):
        yield ''.join(x for x, take in zip(s, bits) if take)


def vertex(s):
    return ('K' not in s, not set(s) & set("WS"), not set(s) & set("CS"))


def cube():
    words = {}
    for f, k in arity.items():
        args = 'xyz'[:k]
        rhs = contract(f, args)
        check(rhs == parse(rules[f]), "rule " + f)
        words[f] = leaves(rhs)
    counts = {}
    for s in subsets("IBCWKS"):
        flags = (all(len(set(words[f])) == arity[f] for f in s),
                 all(len(set(words[f])) == len(words[f]) for f in s),
                 all(''.join(sorted(words[f])) == words[f] for f in s))
        check(flags == vertex(s), "cube")
        key = ''.join(str(int(x)) for x in flags)
        counts[key] = counts.get(key, 0) + 1
    check(sorted(counts.values()) == [4]*6 + [20]*2, "vertex counts")
    check(leaves(contract('W', ('f', ('a', 'b')))) == 'fabab', "block")
    for s in ("W", "BW", "BCW"):
        for n, ts in enumerate(trees(s, 3)[1:], 1):
            loops = []
            for t in ts:
                rs = list(reducts(t))
                check(n == 3 or not rs, "minimum W")
                if t in rs:
                    loops.append(show(t))
            if n == 3:
                check(loops == ['WWW'], "unique W loop")
    print("cube", sorted(counts.items()), "W BW BCW minimum 3")


def bound(s, n):
    if 'I' in s:
        return n-1
    if 'C' in s:
        return max(0, n-(2 if 'K' in s else 3))
    if s == 'K':
        return (n-1)//2
    if 'K' in s:
        return max(int(n == 3), n-3)
    return max(int(n == 4), n-4)


def affine():
    heights = {}

    def height(t):
        if t not in heights:
            heights[t] = max((1+height(u) for u in reducts(t)), default=0)
        return heights[t]

    for s in subsets("IBCK"):
        if s:
            limit = 6 if len(s) >= 3 else 7
            for n, ts in enumerate(trees(s, limit)[1:], 1):
                check(max(map(height, ts)) == bound(s, n), "bound " + s)
            heights.clear()

    def inverse(path):
        ts = list(map(parse, path.split()))
        for x, y in zip(ts, ts[1:]):
            check(x in reducts(y), "inverse " + show(y))
        return ts

    cycle = inverse("B(B(BB)) B(BBBB) BB(BBB)B B(BB)(BB)BB B(B(BB))BBBB")
    seed = inverse("KB(KBB) B(KB)(KB)B BBKB(KB)B B(BBKB)KBB "
                   "BB(BBK)BKBB B(BB)(BB)KBKBB B(B(BB))BBKBKBB")
    check(cycle[-1] == app(cycle[0], *"BBBB"), "B extension")
    check(seed[-1] == app(cycle[0], *"BBKBKBB"), "BK extension")
    check(height(seed[0]) == 2 and height(cycle[0]) == 0, "seeds")
    check(parse("xyz") in reducts(parse("Cxzy")), "inverse C")
    print("affine 15 subbases, B and BK inverse paths verified")


def head(t):
    f, a = spine(t)
    if f == 'S' and len(a) >= 3:
        x, y, z = a[:3]
        return app(x, z, (y, z), *a[3:])
    if f == 'K' and len(a) >= 2:
        return app(a[0], *a[2:])
    return None


def advance(t, n):
    for _ in range(n):
        t = head(t)
        check(t is not None, "head trace")
    return t


def infinite_family():
    s = 'S'
    a = parse("S(SS)S")
    d = app(s, a, s)
    e = app(s, (s, s), d)
    t = parse("SSS(SS)SS")
    u = parse("S(SS)SSSS")
    check(head(u) == t and advance(t, 8) == app(s, e, (d, e)), "entry")
    x, y, z = "xyz"
    v = app(x, (s, x), (s, x))
    w = app(s, x, v)
    check(advance((d, x), 5) == app(x, v, w), "D")
    check(advance(app(e, y, z), 3) == app(d, y, z, ((y, (d, y)), z)), "E")
    check(head(app(s, x, y, z)) == app(x, z, (y, z)), "closure")
    return {t, u}


def excludes(start, goal):
    # A state for each distinct subtree, plus one shared auxiliary state.
    prod = {'*': set()}

    def state(v):
        if v not in prod:
            prod[v] = {v if isinstance(v, str) else (state(v[0]), state(v[1]))}
        return v

    state(start)

    def pair(a, b):
        q = (a, b) if (a, b) in prod else '*'
        prod[q].add((a, b))
        return q

    def branches(q):
        return [r for r in prod[q] if isinstance(r, tuple)]

    while True:
        old = sum(map(len, prod.values()))
        for q in prod:
            for f, z in branches(q):
                for g, y in branches(f):
                    if 'K' in prod[g]:
                        prod[q].update(prod[y])
                    for h, x in branches(g):
                        if 'S' in prod[h]:
                            prod[q].add((pair(x, z), pair(y, z)))
        if old == sum(map(len, prod.values())):
            break

    def run(v):
        if isinstance(v, str):
            return {q for q in prod if v in prod[q]}
        l, r = map(run, v)
        return {q for q in prod if any(x in l and y in r for x, y in branches(q))}

    check(start in run(start), "grammar initial")
    return start not in run(goal)


def ski():
    ts = trees("SK", 8)
    divergent = infinite_family()
    heights = {}

    def height(t, fuel):
        if t not in heights:
            check(fuel > 0, "height certificate incomplete")
            heights[t] = max((1+height(v, fuel-1) for v in reducts(t)), default=0)
        return heights[t]

    for n, level in enumerate(ts[1:], 1):
        check(len(level) == len(set(level)) ==
              (2, 4, 16, 80, 448, 2688, 16896, 109824)[n-1], "census")
        if n < 8:
            good = set(level) - divergent
            # Fixed order for reproducible traversal, even with hash randomization.
            hist = {}
            for t in level:
                if t in good:
                    h = height(t, 64)
                    hist[h] = hist.get(h, 0)+1
            check(max(hist) == (0, 0, 1, 2, 4, 7, 42)[n-1], "heights")
            check(len(level)-len(good) == 2*int(n == 7), "divergence census")
            print("SK", n, len(level), "SN", len(good), sorted(hist.items()))
    check(len(heights) == 78654, "DAG")
    out = []
    pure = 0
    finite = {}
    for t in ts[8]:
        if 'K' not in leaves(t):
            pure += 1
            continue
        v = t
        for j in range(31):
            v = head(v)
            if v is None:
                finite[j] = finite.get(j, 0)+1
                break
        else:
            v = t
            for k in range(1, 4):
                rs = list(reducts(v))
                check(len(rs) == 1 and rs[0] != t, "forced prefix")
                v = rs[0]
                if excludes(v, t):
                    out.append((show(t), k))
                    break
            else:
                raise RuntimeError("unproved " + show(t))
    check((pure, sum(finite.values()), len(out)) == (429, 109374, 21), "8 split")
    check([sum(k == j for _, k in out) for j in (1, 2, 3)] == [18, 2, 1], "prefix")
    print("SK 8 109824 pure", pure, "finite head", sorted(finite.items()))
    print("grammar", out)
    z = parse("SSK")
    t = app(z, z, z)
    v = advance(t, 2)
    check(len(leaves(t)) == 9 and v == app(z, z, app('K', z, z))
          and t in reducts(v), "9 cycle")
    print("SK minima 7 divergence, 9 return")


def schemes(x, y, z, arrow):
    f = arrow
    return dict(I=f(x, x), B=f(f(y, z), f(f(x, y), f(x, z))),
                C=f(f(x, f(y, z)), f(y, f(x, z))),
                W=f(f(x, f(x, y)), f(x, y)), K=f(x, f(y, x)),
                S=f(f(x, f(y, z)), f(f(x, y), f(x, z))),
                T=f(f(f(x, x), y), y))


def arrow(a, b):
    return a, b


def inhabits(t, target):
    counter = 0
    env = {}

    def fresh():
        nonlocal counter
        counter += 1
        return counter

    def norm(a):
        if isinstance(a, tuple):
            return tuple(map(norm, a))
        return norm(env[a]) if a in env else a

    def occurs(a, b):
        return a == b or (isinstance(b, tuple) and any(occurs(a, c) for c in b))

    def equate(a, b):
        a, b = norm(a), norm(b)
        if a == b:
            return
        if isinstance(b, int):
            a, b = b, a
        if isinstance(a, int):
            if occurs(a, b):
                raise ValueError
            env[a] = b
        elif isinstance(a, tuple) and isinstance(b, tuple):
            equate(a[0], b[0])
            equate(a[1], b[1])
        else:
            raise ValueError

    def infer(v):
        if isinstance(v, str):
            return schemes(fresh(), fresh(), fresh(), arrow)[v]
        result = fresh()
        equate(infer(v[0]), (infer(v[1]), result))
        return result

    try:
        equate(infer(t), target)
        return True
    except ValueError:
        return False


def abstract(t, names, sk):
    def bind(x, v):
        if x == v:
            return parse("SKK") if sk else 'I'
        if x not in leaves(v):
            check(sk, "unused variable")
            return 'K', v
        l, r = v
        if sk:
            return app('S', bind(x, l), bind(x, r))
        if x in leaves(l):
            check(x not in leaves(r), "linear abstraction")
            return app('C', bind(x, l), r)
        return app('B', l, bind(x, r))
    for x in reversed(names):
        t = bind(x, t)
    return t


def models():
    targets = schemes('a', 'b', 'c', arrow)
    for op, rhs in rules.items():
        v = abstract(parse(rhs), 'xyz'[:arity[op]], True)
        check(set(leaves(v)) <= set("SK") and inhabits(v, targets[op]), "SK types")
    s = abstract(('W', abstract(parse("fx(gy)"), 'xy', False)), 'fg', False)
    for v, op in [(s, 'S'), (parse("CSI"), 'W'), (parse("CKK"), 'I'),
                  (parse("WK"), 'I'), (parse("CII"), 'T')]:
        check(inhabits(v, targets[op]), "derived " + op)
    for t in ("WWW", "SSS(SS)SS", "S(SS)SSSS", "SSK(SSK)(SSK)"):
        check(not inhabits(parse(t), 0), "untypable")
    tables = [(3, 1, "011002000", "IBWK"), (3, 1, "011000011", "BCWS"),
              (3, 1, "011001001", "BK"), (4, 2, "0123012303030220", "ICWST"),
              (4, 1, "0323002003030000", "ICWKT"), (4, 3, "0113313331231111", "IBWS")]
    valid = []
    for q, k, digits, expected in tables:
        def f(a, b):
            return int(digits[a*q+b])
        check(all(f(x, y) >= k for x in range(k) for y in range(k, q)), "MP")
        ok = set(targets)
        for x, y, z in vectors(3, q):
            ok &= {a for a, v in schemes(x, y, z, f).items() if v < k}
        check(ok == set(expected), "matrix " + expected)
        valid.append(ok)
    count = {}
    for s in subsets("IBCWKS"):
        e, d, r = vertex(s)
        full = set("IB" + ("" if e else "K") + ("" if d else "W")
                   + ("" if r else "C") + ("S" if not d and not r else ""))
        h = set(s)
        if set("SK") <= h:
            h = set(rules)
        if 'K' in h and h & set("CW"):
            h.add("I")
        if set("CSI") <= h:
            h.add("W")
        if set("IBCW") <= h:
            h.add("S")
        check(h <= full, "full")
        if h != full:
            check(any(set(s) <= v and not full <= v for v in valid), "separate " + s)
        key = ''.join(str(int(x)) for x in (e, d, r))
        count[key] = count.get(key, 0) + int(h == full)
    print("full type strength", sorted(count.items()))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def monomial(t, alpha):
    v = 1
    for x, k in zip(t, alpha):
        v *= power(x, k)
    return v


def matrix_counts(p, n):
    # Evaluate monomials of separate degrees < 2p, then eliminate units.
    q = p*p
    exps = list(vectors(n, 2*p))
    rows = [[monomial(t, a) % q for a in exps] for t in vectors(n, q)]
    counts = []
    for modulus in (q, p):
        rank = 0
        for j in range(len(exps)):
            i = next((k for k, r in enumerate(rows) if r[j] % p), None)
            if i is None:
                continue
            pivot = rows.pop(i)
            inv = next(x for x in range(1, modulus) if x*pivot[j] % modulus == 1)
            pivot = [x*inv % modulus for x in pivot]
            for k, r in enumerate(rows):
                if r[j]:
                    rows[k] = [(a-r[j]*b) % modulus for a, b in zip(r, pivot)]
            rank += 1
        counts.append(rank)
        check(all(x % p == 0 for r in rows for x in r), "residual")
        rows = [[x//p for x in r] for r in rows]
    return tuple(counts)


def factorial_counts(p, n):
    vals = [0, 0]
    for a in vectors(n, p*p):
        v = sum(x//p for x in a)
        if v < 2:
            vals[v] += 1
    return tuple(vals)


def interpolation(p, n):
    q = p*p
    reps = list(vectors(n, p))
    for a in reps:
        for t in vectors(n, q):
            h = 1
            for x, y in zip(t, a):
                r = 1-power(x-y, p-1)
                h = h*r*r % q
            # Correct the value to be exactly 1 throughout its own fibre.
            h = h*(2-h) % q
            match = all((x-y) % p == 0 for x, y in zip(t, a))
            check(h == int(match), "idempotent")
            for x, y in zip(t, a):
                check(h*(x-y) % q == ((x-y) % q if match else 0), "slope")


def unary_four():
    polys = {tuple(sum(c*power(x, i) for i, c in enumerate(cs)) % 4
                   for x in range(4)) for cs in vectors(4, 4)}
    congr = set()
    diff = {}
    for f in vectors(4, 4):
        if all((f[x]-f[x+2]) % 2 == 0 for x in range(2)):
            congr.add(f)
        for slope in vectors(2, 2):
            if all((f[(x+2) % 4]-f[x]-2*slope[x % 2]) % 4 == 0 for x in range(4)):
                check(f not in diff, "unique slope")
                diff[f] = slope
    check(polys == congr == set(diff) and len(diff) == 64, "Z4")
    for f, a in diff.items():
        for g, b in diff.items():
            m = tuple(x*y % 4 for x, y in zip(f, g))
            c = tuple(g[x] for x in f)
            plus = tuple((x+y) % 4 for x, y in zip(f, g))
            for i in range(2):
                check(diff[m][i] == (a[i]*g[i]+f[i]*b[i]) % 2, "Leibniz")
                check(diff[c][i] == b[f[i] % 2]*a[i] % 2, "chain")
                check(diff[plus][i] == (a[i]+b[i]) % 2, "addition")
    print("Z4 unary 256 64 64 64, failures 192, jet pairs 4096")


def differences(p):
    nonlin = 0
    for g in vectors(p, p):
        h = g
        degree = 0
        while len(set(h)) != 1:
            check(degree < p-1, "difference degree")
            h = tuple((h[(i+1) % p]-h[i]) % p for i in range(p))
            degree += 1
        if degree <= 1:
            check(all((g[u]-g[0]-u*(g[1]-g[0])) % p == 0 for u in range(p)), "affine")
        else:
            nonlin += 1
            h = g
            for _ in range(degree-2):
                h = tuple((h[(i+1) % p]-h[i]) % p for i in range(p))
            k = (h[2]-2*h[1]+h[0]) % p
            check(k and all((h[(x+y) % p]-h[x]-h[y]+h[0]-k*x*y) % p == 0
                            for x, y in vectors(2, p)), "polarization")
    check(nonlin == power(p, p)-p*p, "nonlinear count")


def witt(p):
    q = p*p
    tau = [power(x, p) % q for x in range(p)]
    check(all(x % p == i and power(x, p) % q == x for i, x in enumerate(tau)), "lifts")
    check([x for x in range(q) if power(x, p) % q == x] == tau, "all lifts")
    for a, b in vectors(2, p):
        check(tau[a]*tau[b] % q == tau[a*b % p], "multiplicative")
        high = (tau[a]+tau[b]-tau[(a+b) % p]) % q
        check(high == (power(a, p)+power(b, p)-power(a+b, p)) % q, "carry")
    check(any((tau[x]+1) % q != tau[(x+1) % p] for x in range(p)), "nonadditivity")
    for n in (2, 3):
        inputs = list(vectors(n, p))
        good = 0
        for cs in vectors(n, q):
            ok = all(sum(c*tau[x] for c, x in zip(cs, a)) % q == tau[dot(cs, a) % p]
                     for a in inputs)
            check(ok == (sum(c != 0 for c in cs) <= 1 and all(c in tau for c in cs)),
                  "Witt classification")
            good += int(ok)
        check(good == 1+n*(p-1), "Witt count")
        print("carry-free", p, n, good, "of", power(q, n))
    for x in range(q):
        check(p*(power(x, p)-x) % q == 0, "null function")
        check(p*(p*power(x, p-1)-1) % q == q-p, "nonzero derivative")
        check((power(x+p, 2)-power(x, 2)-2*p*x) % q == 0, "square")
        check((power(x, p)-(x % p)) % p == 0, "Fermat")
    if p == 2:
        check(tau[1]+tau[1] == 2 and tau[0] == 0, "binary carry")



def fibre_checks(p):
    q = p*p
    # The polynomial retraction and first-order product on every pair of jets.
    for t in range(q):
        r = t*power(1-power(t, p-1), 2) % q
        check(r == (t if t % p == 0 else 0), "retraction")
    for a, b in vectors(2, q):
        for u, v in vectors(2, p):
            check(((a+p*u)*(b+p*v)-a*b-p*(u*b+v*a)) % q == 0, "jet")
    for u, v in vectors(2, p):
        check((power(u+v, p)-power(u, p)-power(v, p)) % p == 0, "Frobenius")
    # Degree two and its collapse over the two-element field.
    check(power(1, 2) == 1 and power(2, 2) != 2, "single-use separation")
    if p == 2:
        check(all((x*x-x) % p == 0 for x in range(p)), "degree collapse")
    # A congruent, non-Taylor high digit on the first fibre, when possible.
    for n in (1, 2):
        if p == 2 and n == 1:
            continue
        def g(t):
            return (t[0]*t[-1]) % p
        points = list(vectors(n, p))
        check(not any(all(g(t) == dot(c, t) % p for t in points)
                      for c in points), "non-affine fibre")


def rings():
    unary_four()
    for p in (2, 3, 5):
        fibre_checks(p)
        differences(p)
        witt(p)
        for n in (1, 2):
            m = power(p, n)
            a, b = matrix_counts(p, n)
            check((a, b) == factorial_counts(p, n) == (m, n*m), "invariant factors")
            interpolation(p, n)
            exps = 2*m*m, m*(m+1), (n+2)*m, 2*a+b
            check((exps[1] == exps[2]) == ((p, n) == (2, 1)), "gap")
            print("ring", p, n, "p-log", exps, "unit,p", a, b)


if __name__ == '__main__':
    cube()
    affine()
    ski()
    models()
    rings()
    print("OK")
```
