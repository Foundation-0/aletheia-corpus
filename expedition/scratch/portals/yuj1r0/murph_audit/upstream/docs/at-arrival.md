# What does Murph know when the proof arrives?

**Could we ask a question, check an AI’s answer, and still need its help to produce a proof in time?** The watch gives a small, deductive example. It also lets us ask a different question. When the proof arrives, can we tell *how the AI got there*?

## At the third tick

Murph receives three equation references. The rules of the [watch](roadmap.md) let her check that these are legitimate consequences of the nine public equations.

$$
w+x=n,\qquad x+y=n+2,\qquad y+w=n+4.
$$

She can settle the question herself. Adding gives $2(w+x+y)=3n+6$, so $n$ is even. Now she asks TARS, *Did you add them too?*

There is another way. Suppose $n$ were odd. Each equation would force its two variables to have opposite parity. Starting at $w$ and following $w\to x\to y\to w$ would flip parity three times. That would make $w$ the opposite parity from itself. So $n$ is even.

Both arguments work. **Nothing in the three citations tells Murph which argument TARS used.** Even knowing both arguments leaves her unable to answer that historical question from the citations alone.

## One bit still missing

Here is an explicit choice of probabilities for the story. Fix the question and the protocol. TARS checks the result privately by addition or by the parity loop, each with probability $1/2$. Independently, the packet arrives by tick three or is delayed, each with probability $1/2$. A delayed run leaves the watch blank at tick three. There are no other signals. These are four possible runs of a mathematical model. The deduction that $n$ is even uses no measurements.

| TARS’s method | Murph’s record at tick three | Valid certificate received by then? | Probability |
| --- | --- | --- | --- |
| Addition | Three citations | Yes | $1/4$ |
| Parity loop | Three citations | Yes | $1/4$ |
| Addition | Blank | No | $1/4$ |
| Parity loop | Blank | No | $1/4$ |

Write $R_t$ for everything Murph can observe by time $t$, $B_t$ for the bit recording whether she has received and checked a valid certificate by then, and $D$ for the method TARS actually used. Checking is free in this model. Write $v$ for the record with all three citations.

The top two rows are the only runs compatible with $R_3=v$. Both have $B_3=1$. One uses addition and the other uses parity. With base-two Shannon entropy,

$$
\Pr(B_3=1\mid R_3=v)=1,\qquad
\boxed{H(B_3\mid R_3=v)=0,\quad H(D\mid R_3=v)=1\ \text{bit}.}
$$

The verdict has one possible value. For the method, two equally likely values give $-2(1/2)\log_2(1/2)=1$. Before delivery, $H(B_3)=1$ bit. If TARS later sends a faithful log identifying the method, $H(D\mid R_3=v,\mathrm{log})=0$. The question concerns what Murph has **at receipt**. It places no restriction on later explanations.

More generally, take any finite distribution of runs and an accepted record $v$ of positive probability. If every compatible run of positive probability has a valid delivery and at least two different methods occur among them, then

$$
H(B_t\mid R_t=v)=0,\qquad H(D\mid R_t=v)>0.
$$

The first equality alone also holds for certain failure. That is why we specify a successful record and check it. A bare “proved” message could be wrong. In the watch, Murph can verify the equations and the deduction directly. In general, acceptance establishes the conclusion only given a sound checker for the task.

The [Lean example](../examples/Watch.lean) checks both arguments and the validity of the packet. It shows that no function of this packet can recover the method across the two successful runs. It also checks recovery after disclosure. Run `make examples` to reproduce the [entropy calculation](../examples/evidence.py).

## Could she have done it alone by then?

The question changes from **which argument did they use?** to **could I give any valid argument within this budget?** For the watch, she needs seven ticks to submit her own certificate, even if she knows both arguments. The team needs three. Learning TARS’s method does nothing to change those numbers.

For the paper’s direct proof systems, let $\ell_X(A)$ count the bits in the shortest proof of $A$ available to $X$, including the statement. At a budget of $b$ bits, help makes a difference precisely when

$$
\boxed{\ell_{\mathsf{MTC}}(A)\le b<\ell_{\mathsf M}(A).}
$$

Even handing Murph the complete team proof cannot create a shorter proof under her own rules. At one bit per tick this is a deadline for submitting a ready proof. A later budget can suffice. The [polynomial question](murph-vs-team.md) asks if this can happen even when we give Murph *any fixed polynomial allowance* beyond the team’s budget.

## What the two questions leave open

- **Which method was used?** The entropy concerns a choice among substantive arguments across possible runs. If the record specifies the method, its conditional entropy is zero, even if following the reasoning takes years. Measuring understanding would require saying what counts as a successful explanation and what resources the reader has. The truth of a fixed mathematical statement does not vary across these runs.
- **What can we prove unaided?** The length comparison allows every possible solo proof. It can still matter when the full method is public. Every goal in the conjecture has a finite solo proof. Its discovery time and the time needed to understand an explanation are separate questions.
- **What does this say about humans and AI?** The formal systems model fixed rules. Applying the result to people would require justifying which rules and budgets represent unaided human mathematics. The example establishes a limit relative to a record and a deadline. Permanent inaccessibility would be a stronger claim.

[Conjecture 6.2](statement.md) lets everyone inspect the joint certificate. It requires no hidden method or probability distribution. Its length claim remains open. [Appendix A](../paper/murph-conjecture.pdf) studies what a record determines across possible histories.
