# The thought experiment behind the Murph Conjecture

[Full illustration](../output/pdf/murph-roadmap.pdf) · [Lean proof of the timing](../examples/Deadline.lean) · [Original parity puzzle](parity-relay.md) · [Conjecture 6.2](../README.md#the-exact-conjecture)

*Interstellar* inspired the question. Could Murph finish a proof with help from TARS and Cooper before she could finish it alone? Here the watch carries deductions. No one has to collect any data.

![Murph alone needs seven ticks to submit proof that n is even. With TARS and Cooper the proof fits in three.](../assets/murph-banner.png)

## Three ticks left

Murph already knows how to prove the integer $n$ is even. Her problem is getting the proof through the watch. It has room for one equation reference per tick, and she has three ticks left.

There are nine basic equations in three groups of three. Everyone can cite any of them. Each system also has one shortcut that the checker accepts in place of its own group. The team shares a single channel.

| System | Basic equations anyone may cite | Shortcut that system may cite |
| --- | --- | --- |
| Murph ($S_1$) | $w+a=n$, $a+b=n$, $b+x=n$ | $w+x=n$ |
| TARS ($S_2$) | $x+c=n+2$, $c+d=n+2$, $d+y=n+2$ | $x+y=n+2$ |
| Cooper ($S_3$) | $y+e=n+4$, $e+f=n+4$, $f+w=n+4$ | $y+w=n+4$ |

Every letter denotes an integer. In each row, add the first and third equations and subtract the middle one. The two auxiliary variables cancel, leaving the shortcut. It adds no new mathematical information.

**Alone, Murph needs seven ticks.** She cites her own shortcut and the three basic equations from each of the other two groups. That costs $1+3+3=7$.

**Together, they need three ticks.** Murph, TARS and Cooper each supply one shortcut. That costs $1+1+1=3$. Murph can use the two returned equalities without inspecting their intermediate steps. Adding the three equalities gives

$$
2(w+x+y)=3n+6.
$$

The left side is even. Since 6 is even and 3 is odd, $n$ must be even. The very same argument works for Murph alone once her longer certificate gets through.

Could Murph tell whether TARS added the equations too? A second argument uses parity alone and leaves the same three citations. [What Murph knows when the proof arrives](at-arrival.md) shows how one bit about the method can remain unknown.

## Could Murph send something shorter?

The format matters. A certificate is any selection of allowed equation references. The checker accepts exactly when the cited equations force $n$ to be even. It may use any valid deduction from those equations. It cannot silently add uncited equations. Thinking and checking are free. The clock counts only the entries on the wire.

Suppose Murph tries to save a tick on TARS's group. Even if she sends two of its three equations, they leave $x$ and $y$ completely unrelated. For example, the first and last merely set $c=n+2-x$ and $d=n+2-y$. If the first or last equation is missing instead, start at the other end and solve for both auxiliary variables.

That gap lets an odd value through. For $n=7$, choose $w=4$, $x=3$ and $y=7$. Murph's and Cooper's shortcuts hold, and any two of TARS's basic equations can be satisfied. For a missing link in Cooper's group use $w=4$, $x=3$, $y=6$. For Murph's group use $w=6$, $x=4$, $y=5$.

So every group needs its shortcut or all three of its basic equations. This proves the stated minima even if the sender mixes shortcuts and basic equations in any order. [The Lean proof](../examples/Deadline.lean) checks the lower bound and constructs certificates attaining it. Run `lake env lean examples/Deadline.lean` from the project root with Lean 4.19.0.

## From seven ticks to the formula

The example shows a strict saving, $7>3$. Yet every team shortcut can be expanded into three ordinary equations. The theorem [solo_expansion](../examples/Deadline.lean) proves that Murph can always submit a certificate at most three times as long in this format.

The [Murph-versus-team question](murph-vs-team.md) asks whether a polynomial overhead always suffices for the paper’s direct proofs. The watch shows why even a constant factor can matter. The open mathematical question asks how large the gap can grow.

## What the clock means

The [original puzzle](parity-relay.md) gave Murph only one equation. Alone, she lacked the premises to prove the claim at all. The timed example supplies everyone with all nine basic equations. Murph could derive the others' shortcuts herself, but the rules require her to cite their supporting equations when she submits a proof on her own.

This is a small illustration of proof length. The deadline is a limit on **submitting** a proof at a fixed rate. It says nothing about how long it takes to discover the argument. A format that allowed anyone to cite any shortcut would remove the advantage.

[Conjecture 6.2](../README.md#the-exact-conjecture) measures the statement and proof in bits. At one bit per tick, a ready joint certificate of total size $m$ fits by tick $(m+2)^k$ for every integer $k\ge1$. The conjecture asks whether, for each sound public checker and each such $k$, there is a single tautology for which **every** direct proof by **any** pair misses that deadline. The joint theory for each checker must also prove the gap for all $k$ at once. The watch example uses its own proof format and leaves that question open.
