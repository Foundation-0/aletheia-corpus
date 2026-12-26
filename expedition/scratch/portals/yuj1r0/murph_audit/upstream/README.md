# The Hamilton Khaki Field Murph Conjecture

By **Tuomo Kiiskinen**

[![Illustrative example. Can Murph prove n is even in time? Each system can replace three equations with one. Murph alone needs seven ticks. With TARS and Cooper she needs three.](assets/murph-banner.png)](docs/roadmap.md)

*Interstellar* inspired the thought experiment behind the conjecture. **Could we ask a question and check an AI’s proof today, yet need years to write down a proof of our own?**

$$
\boxed{\mathsf{M}\mathrel{\overset{?}{\equiv}_{\mathrm{poly}}}\mathsf{MTC}}
$$

**Can Murph alone always match the team’s shortest proof with polynomial overhead?**

Conjecture 6.2 predicts **no** and goes further. For each sound public checker, it asks for joint certificates that beat even the best pair by more than any fixed polynomial. The joint theory must also prove this gap.

[The formula](docs/murph-vs-team.md) · [Why seven ticks?](docs/roadmap.md) · [What Murph knows](docs/at-arrival.md) · [Article](paper/murph-conjecture.pdf) · [Exact conjecture](#the-exact-conjecture) · [Lean](docs/verification.md)

## Why Murph?

In *Interstellar*, TARS gathers data inside a black hole. Cooper sends it to Murph through the second hand of the [watch](https://www.hamiltonwatch.com/en-us/making-the-khaki-field-murph) he gave her. The watch brings her something she cannot measure from Earth.

We kept the watch and gave Murph a deadline. Then we took away the black hole. **If everyone starts with the same information, could Murph still need TARS and Cooper to finish a proof in time?**

In the [illustrated thought experiment](output/pdf/murph-roadmap.pdf), Murph ($S_1$), TARS ($S_2$) and Cooper ($S_3$) share nine equations over the integers, three per group. The goal is to prove that $n$ is even.

The watch carries **one equation reference per tick**. Everyone can cite any of the nine equations. Only the participant pictured above a shortcut can cite it in place of the three equations in that group. The checker accepts a submission exactly when the cited equations force $n$ to be even. It cannot use uncited equations.

Every shortcut follows by addition and subtraction. No measurement enters the proof. Murph can derive the other two shortcuts herself. Working alone, she must cite all six equations that justify them.

The clock measures **the time to submit a proof at a fixed rate**. We give everyone unlimited time to find it. The [original parity puzzle](docs/parity-relay.md) illustrates the separate question of what follows when each system has only its own premise.

## What does Murph know at the third tick?

Murph adds the three equations on the watch. She gets $2(w+x+y)=3n+6$, so $n$ is even. She can explain exactly why the conclusion follows.

Now give Murph her shortest possible solo proof **before the clock starts**. Could she get it through the watch in three ticks?

She still needs **seven** ticks. Any pair needs **five**. All three together need **three**. [Lean checks these minima](examples/Deadline.lean) over every allowed submission. Even if TARS and Cooper explain every step, Murph needs both of them to meet this deadline.

The advantage here comes from the rules for citing equations. If everyone could cite every shortcut, the advantage would disappear. The conjecture asks how far such a difference can go when the participants have different mathematical principles.

<details>
<summary>Could Murph also tell which argument TARS used?</summary>

Murph asks TARS, *Did you add them too?*

TARS could have followed the parity loop instead. If $n$ were odd, each equation would flip parity on the way from $w$ to $x$ to $y$ and back to $w$. Three flips would make $w$ disagree with itself.

Suppose TARS chooses either argument with equal probability and the chance of on-time delivery is independent of that choice. The watch shows the same three citations either way. Let $R_3=v$ be the record Murph sees when they arrive, $B_3$ the bit saying a valid certificate has arrived by tick three, and $D$ the method TARS used. Then

$$
H(B_3\mid R_3=v)=0,\qquad H(D\mid R_3=v)=1\ \text{bit}.
$$

A later log can tell Murph which argument TARS used. It leaves the seven-tick minimum unchanged. The [four possible runs](docs/at-arrival.md) show how the uncertainty about the method disappears.

</details>

## Murph alone versus the team

The watch shows why a constant factor can decide a deadline. Each shortcut expands to three equations, so Murph can always match a team submission in at most three times as many ticks.

Now ask whether the saving can **exceed every polynomial bound**. Fix a sound public checker $Q$. For a Boolean tautology $A$ (a formula true under every assignment), write $\ell_{\mathsf M}(A)$ and $\ell_{\mathsf{MTC}}(A)$ for the shortest direct proof lengths available to Murph alone and to the full team. Both include the statement, in bits.

At a [deadline](docs/murph-vs-team.md#the-deadline-version) of $b$ bits, help is decisive when

$$
\ell_{\mathsf{MTC}}(A)\le b<\ell_{\mathsf M}(A).
$$

The team can reuse Murph’s proofs. The question is whether she can always match theirs with polynomial overhead, even by a completely different argument. A **no** answer means

$$
\forall k\ge1\ \exists A\in\mathrm{TAUT}\qquad
\ell_{\mathsf M}(A)>\bigl(\ell_{\mathsf{MTC}}(A)+2\bigr)^k.
$$

For each exponent, we ask for **one statement** on which every solo proof is too long. The statement may change with the exponent. The [Big-O formulation](docs/murph-vs-team.md#the-big-o-version) takes $N$ to be the team’s budget in bits.

The paper goes further. It compares the shortest direct proof of the best pair with the shortest joint **certificate**. Theorem 5.3 gives a polynomial conversion from a certificate to a direct team proof. [This is enough to derive the solo prediction from the paper’s length claim.](docs/murph-vs-team.md#why-conjecture-62-goes-further)

## Give every pair a fair chance

For the conjecture, let everyone see the entire certificate. Give each participant a common foundation and one additional mathematical principle. A pair may use the shared rules and its two principles. Anyone can check the certificate. Which principles justify that check is a separate question.

Every participant can prove any Boolean tautology by checking all assignments. The pairs have unlimited time and complete freedom to find their own proofs.

Suppose the certificate and its statement together take $m$ bits. Could the shortest proof available to **any** pair, including the statement, take more than $(m+2)^2$ bits? What about $(m+2)^{100}$? For every exponent, could there be a problem that defeats all three pairs at once?

## Two checkers and one open question

Choose any sound polynomial-time checker $Q$ in advance. Everyone may take its reliability as a premise. The construction then defines a second checker $J$ for joint certificates.

**What the paper establishes.** Assuming consistency of the common theory $Y$, the three principles together prove that every certificate accepted by $J$ has a true conclusion. No pair proves that general guarantee. A pair could still find a short proof of each individual conclusion.

**What remains open.** For every choice of $Q$ and every positive integer $k$, the conjecture asks for a tautology with a joint certificate of total length $m$ for which every pair's shortest direct proof exceeds $(m+2)^k$. The formula can change with $Q$ and $k$. Once chosen, it must work against all three pairs, including whichever pair does best. For each $Q$, the joint theory must also prove this separation for all $k$ at once.

The length claim alone would rule out a length-optimal propositional proof system and imply $\mathrm{NP}\ne\mathrm{coNP}$, hence $\mathrm{P}\ne\mathrm{NP}$. A refutation could leave those questions open.

---

## The conjecture at three levels

### In one sentence

> Can three mathematical principles together yield proofs that even the best pair cannot always match within a polynomial bound?

### In philosophical terms

> Could the limits of what we can rationally accept extend beyond the limits of what we can independently establish?

### In mathematical terms

> For every sound polynomial-time checker $Q$ granted in advance, does the specified construction yield $L_2\npreceq_{\mathrm{poly}}L_3$, with the joint theory $U_{B,Q}$ proving that same separation? Here $L_2$ measures the shortest direct proof among all pairs and $L_3$ the shortest joint certificate. Both include the goal.

## Can mathematical knowledge be irreducibly collective?

Imagine asking an AI a mathematical question. It sends back its entire proof. We understand the question, follow every step and agree that the conclusion follows from the stated principles. What would it mean to say that we still do not *understand* the result?

The watch in *Interstellar* suggested a way to make that question precise. Give us until the last tick to justify the conclusion using principles we accept independently. We can take any route we like. **Could every proof available to us be too long, even with the AI’s proof open in front of us?**

The conjecture measures proof length under fixed rules. It leaves open how quickly a person could discover or understand a proof, and which principles a person ought to accept. A later explanation might make the argument feel obvious. Our question is what we could have written down independently by the time the answer arrived.

### What if we lacked the language to express a step?

Our original question went further. Suppose a machine develops its own mathematics and uses an assertion that distinguishes two possibilities. Could those possibilities remain indistinguishable in every language we could ever develop from our present resources?

Here the article uses $S_1$ for the entire family of systems we can construct and interpret from our present resources, and $S_2$ for the machine’s system. The family includes mathematics nobody has invented yet.

For the machine to exceed that expressive reach, **one fixed assertion** would have to escape every admissible extension of $S_1$. We can always give the assertion a name. The difficulty is to express exactly what makes it true.

[Section 2 of the article](paper/murph-conjecture.pdf) gives a way to prove such a limit once we specify the starting resources and the permitted constructions. If two possibilities agree on everything we can initially express, and each permitted construction preserves that agreement, then no sequence of those constructions can give us a sentence that distinguishes them. We still have to justify which constructions capture the full reach of human mathematics.

### From the philosophical question to a mathematical conjecture

We began by imagining an intelligence operating beyond the expressive limits of our mathematics. We then progressively removed the extraordinary assumptions.

First, we removed the need for unknown physics or access to quantum information. We gave each participant a formal language and specified exactly what could pass between them.

Then we removed the language barrier. Everyone could read every line. A mathematician could now understand a step perfectly and still ask, *Can I justify that step using the principles I accept?*

Finally, we restricted the questions to **Boolean tautologies**, statements that are true for every assignment of true and false to their variables. Each pair can eventually prove any such statement by checking every assignment. Everyone can reach the same conclusion.

| Question | Original philosophical problem | Murph Conjecture |
| --- | --- | --- |
| Can everyone express the original problem? | Yes | Yes |
| Can everyone express every intermediate assertion? | Perhaps not | Yes |
| Can everyone independently prove the conclusion? | Perhaps not | Yes, for every goal considered |
| Can everyone reproduce the efficiency of the proof? | Perhaps not | Conjecturally, even the best pair cannot always stay within a fixed polynomial bound. |
| What must remain fixed? | One assertion across all admissible extensions | One problem across all three pairs, after the checker and bound are chosen |
| How are the systems specified? | The full scope of human extensions remains unresolved. | The article fixes the construction relative to a stated presentation. |

Fix the public checker and the resulting three systems. Take a tautology and an accepted joint certificate. Choose a length limit. There are only finitely many candidate proofs within that limit, and we can check each one in each pair's system. In principle, we can decide whether even the best pair has a proof that short.

Could Murph herself prove, before the deadline, that no proof of her own would fit? That is a further question. The conjecture asks the joint theory to prove the general separation. It leaves open what Murph can prove about her own limits in time.

The leap from one such example to the conjecture is substantial. We need examples for every bound, whatever reliable checker was chosen in advance. We also need a proof of that general fact inside the joint theory for each checker. Conversely, one sound checker and one polynomial that always lets some pair match the joint certificate would refute the conjecture. The successful pair could change from problem to problem.

A solution would leave the larger question about human expressibility open. Yet even after we gave everyone a common language and guaranteed that everyone could prove every result under consideration, **we were still left with a question whose affirmative resolution would settle $P$ versus $NP$.**

---


## The exact conjecture

The following construction states Conjecture 6.2 of the [article](paper/murph-conjecture.pdf). The statement $\Psi_B(\mathcal K)$ is relative to a fixed presentation $\mathcal K$. We suppress this parameter below. We vary the public checker $Q$ while keeping the presentation fixed. The [short technical reference](docs/statement.md) also gives the separate robust version.

### 1. Fix the common theory

Set $B=\mathrm{ZFC}$, the usual axioms of set theory with choice, and take $T=B$ for the main conjecture. Fix a classical sequent calculus with cut, binary proof codes with references to earlier lines, the proof order and diagonalization below, an enumeration of polynomially clocked programs, a machine for proof checking and the circuit compiler in step 3. Use the same unpadded proof format in every theory, polynomial-time proof checking and a polynomial-time procedure for turning finite computation traces into proofs of their results. Use the same choices throughout, with uniform primitive recursive constructions as in Section 5.1.

Write $|x|$ for bit length. Encode a variable of index $n$ by $01^n0$ and use $10$ and $11$ as prefixes for negation and conjunction, respectively. Let $\mathrm{Taut}(A)$ mean that $A$ codes a well-formed Boolean formula true on every assignment. Write $\mathrm{TAUT}$ for the set of such codes. For a theory $V$, let $\mathrm{Prf}_V(p,n)$ mean that $p$ is a proof of the sentence with code $n$. With $\ulcorner F\urcorner$ the code of $F$ and $\bot$ a contradiction, put

$$
\begin{aligned}
\mathrm{Prov}_V(n)&\equiv\exists p\,\mathrm{Prf}_V(p,n),\\
\Box_V F&\equiv\mathrm{Prov}_V(\ulcorner F\urcorner),\\
\mathrm{Con}(V)&\equiv\neg\Box_V\bot.
\end{aligned}
$$

Let $Q$ range over deterministic checkers with explicit polynomial time bounds in $|A|+|p|$. Malformed program descriptions reject all inputs. A sound checker can be incomplete. Write $V+F$ for adjoining $F$ as an axiom.

$$
\mathrm{Sound}(Q)\equiv
\forall A,p\;\bigl(Q(A,p)=1\Rightarrow\mathrm{Taut}(A)\bigr).
$$

$$
R=T+\mathrm{Sound}(Q),\qquad Y=R+\mathrm{Con}(R).
$$

### 2. Construct the three principles

Search candidate $Y$-proofs in order of increasing length, breaking ties lexicographically. For each word try indices $1,2,3$ in that order. By the diagonal lemma with a parameter, choose sentences $E_i$ so that $Y$ proves the following equivalence for each $i$.

> $E_i$ holds exactly when the first pair $(p,j)$ satisfying $\mathrm{Prf}_Y(p,\ulcorner\neg E_j\urcorner)$ exists and has $j=i$.

This is a single self-referential search. It can have at most one first match. Put

$$
H_i=\neg E_i,\qquad \rho_i=(\Box_Y H_i\to H_i).
$$

Participant $i$ has $Y+\rho_i$. The pair **omitting** $i$ has $V_i$. All three together have $U$.

$$
V_i=Y+\{\rho_j:j\in\{1,2,3\},\ j\ne i\},
\qquad U=Y+\{\rho_1,\rho_2,\rho_3\}.
$$

Theorem 4.2 shows that $U$ has the same consequences as $Y+\mathrm{Con}(Y)$. If $Y$ is consistent, no $V_i$ proves $\mathrm{Con}(Y)$.

### 3. Define the joint certificate

Let $P_V(A,p)$ check a direct $V$-proof of $\mathrm{Taut}(\bar A)$, where $\bar A$ is the numeral for the formula code. A Boolean circuit $C$ takes two $b$-bit addresses and returns one cell of a $2^b$ by $2^b$ computation table for a fixed one-tape machine implementing $P_Y$. Rows represent time and columns represent tape positions.

Section 5.1 specifies an unpadded circuit encoding. List all address inputs, then gates in topological order, then outputs. Each gate has at most two inputs. Fixed tags and binary references to earlier records give $O(s\log(s+2))$ bits for $s$ records. This measures the description of the computation without charging for the entire table.

The first row contains $A$ and a candidate proof. The compiler forms $\mathrm{Local}_Y(A,C)$ by negating the formula “there is a local error.” An error witness selects an address and test, with gate values for the circuit evaluations. The tests check the initial data, proof format, tape boundaries, transitions between successive rows and final acceptance. On acceptance the machine returns to the leftmost cell and stays there. Gate variables avoid duplicating the circuit as a tree. The compiler runs in time polynomial in $|A|+|C|$.

The certificate $w=\langle C,\delta\rangle$ includes an $R$-proof $\delta$ that this local formula is a tautology. Prefix each bit of $C$ with a one, then append a zero and the proof bits. Malformed inputs are rejected. Define

$$
\begin{aligned}
J_{T,Q}(A,w)&=P_R(\mathrm{Local}_Y(A,C),\delta),\\
m&=|A|+|w|=|A|+2|C|+1+|\delta|.
\end{aligned}
$$

The public checker is $Q$. The derived checker is $J_{T,Q}$. Theorem 5.3 proves

$$
B\vdash\mathrm{Sound}(J_{T,Q})\leftrightarrow\mathrm{Con}(Y).
$$

Every tautology has a certificate. Each accepted certificate yields a direct $U$-proof with polynomial overhead. We measure the certificate itself. A shorter direct $U$-proof might exist.

### 4. Compare the shortest lengths

For fixed $T,Q$ and $A\in\mathrm{TAUT}$, define

$$
\begin{aligned}
\ell_V(A)&=\min_{p:P_V(A,p)=1}(|A|+|p|),\\
L_2(A)&=\min_{i\in\{1,2,3\}}\ell_{V_i}(A),\\
L_3(A)&=\min_{w:J_{T,Q}(A,w)=1}(|A|+|w|).
\end{aligned}
$$

Write $D_{T,Q}$ for the following arithmetic sentence, with $m=|A|+|w|$.

$$
\begin{aligned}
\forall k\ge 1\ \exists A,w\quad
&\mathrm{Taut}(A)\land J_{T,Q}(A,w)=1\\
&{}\land\forall i\in\{1,2,3\}\ \forall p\\
&\quad\bigl(P_{V_i}(A,p)=1\Rightarrow |A|+|p|>(m+2)^k\bigr).
\end{aligned}
$$

Equivalently, for each positive integer $k$ some tautology $A$ satisfies $L_2(A)>(L_3(A)+2)^k$. The shift by two absorbs constant factors. In brief,

$$
D_{T,Q}\quad\Longleftrightarrow\quad L_2\npreceq_{\mathrm{poly}}L_3.
$$

### 5. Require a proof of the gap

**Conjecture 6.2.** For $T=B=\mathrm{ZFC}$, the following sentence holds in the standard natural numbers.

$$
\boxed{
\Psi_B\equiv\forall Q\,
\Bigl(\mathrm{Sound}(Q)\Rightarrow
\bigl[D_{B,Q}\land
\mathrm{Prov}_{U_{B,Q}}(\ulcorner D_{B,Q}\urcorner)\bigr]\Bigr)
}
$$

Here $U_{B,Q}$ is the joint theory built for this checker. It must prove $D_{B,Q}$, including the quantifier over $k$. A different joint theory may supply the proof for a different $Q$. The full statement $\Psi_B$ quantifies over all of them.

## What would follow?

Suppose a single efficient propositional proof system could match every other system's shortest proofs with at most polynomial overhead. Choose it as $Q$. Each pair could record its accepting computation and invoke the shared soundness axiom. That would give a short pair proof whenever the joint certificate was short, contradicting the proposed gap.

Theorem 7.2 makes this argument precise. The length claim alone excludes a length-optimal propositional proof system. This gives the implications

$$
\Psi_B\quad\Longrightarrow\quad\mathrm{NP}\ne\mathrm{coNP}\quad\Longrightarrow\quad
\mathrm{P}\ne\mathrm{NP}.
$$

Proposition 7.3 also gives $B\vdash\Psi_B\to\mathrm{Con}(B)$. If ZFC is consistent, Gödel's second incompleteness theorem therefore rules out a ZFC proof of the full conjecture. A refutation in ZFC remains possible. The [robust version](docs/statement.md#the-robust-version) adds a separate requirement concerning programs that halt on every input.

The original question about meaning asks for **one assertion** that escapes every admissible extension. The length conjecture lets the difficult formula vary with the checker and the power. Even a proof of the conjecture would leave the original question open.

## Explore and verify

- [Article](paper/murph-conjecture.pdf) and [LaTeX source](paper/murph-conjecture.tex) contain the derivations, proofs and references.
- [Review guide](docs/review.md) describes two ways to refute the conjecture.
- [Six research notes](notes/README.md) trace the work from the janitor who witnesses a proof announcement to the three mathematical principles.
- [Lean verification guide](docs/verification.md) lists the checked results and their hypotheses. Lean verifies the finite models, the order of the quantifiers and conditional deductions. The concrete ZFC implementation, compiler verification and complexity-class reductions remain to be formalized. The conjectures are propositions in Lean and remain unproved.

With Lean 4.19.0 and Python 3.9 or newer, run

~~~sh
make check
make examples
~~~

`make check` includes the [deadline proof](examples/Deadline.lean) and [both parity arguments with the record at receipt](examples/Watch.lean).

The Lean project uses only the standard distribution. Run `make paper` with pdfLaTeX and the packages listed in the article source, including `cleveref`, to rebuild the article. The repository also contains a [short announcement](docs/announcement.md) and [share card](assets/murph-conjecture.png).
