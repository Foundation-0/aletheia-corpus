# The original three-equation puzzle

[The timed version](roadmap.md) · [Lean proof](../examples/Watch.lean) · [Conjecture 6.2](../README.md#the-exact-conjecture)

*Interstellar* inspired the thought experiment behind this conjecture. Could Murph finish a proof without seeing every step, even if no measurement ever entered the argument?

The three equations below illustrate that idea. In this example every premise is necessary to establish the result. In [the full conjecture](../README.md#the-exact-conjecture), even the best pair may need a much longer proof of a result that every pair can prove.

![Can Murph prove n is even? The three systems each use one equation to deduce a parity. Assuming n is odd leads to a contradiction for both possible parities of w.](../assets/parity-relay.png)

## A short narration

Imagine Murph holding the watch. This time the hands could be missing.

Murph ($S_1$) wants to prove that the integer $n$ is even. She has one equation. TARS ($S_2$) has another. Cooper ($S_3$) has a third. We can see all three, but each of them can use only their own. What they can pass on is a deduction about which number must be even or odd, under the assumptions of the current case.

Suppose $n$ is odd. Then all three sums are odd. Each has to pair an even number with an odd one.

Murph starts by supposing $w$ is even. Her equation makes $x$ odd. TARS uses that to prove $y$ is even. Cooper uses that to prove $w$ is odd.

Wait. **Which $w$?** The very one Murph started with. That is what the watch stands for. The two ends of the argument refer to the same fixed integer. It cannot be both even and odd.

She tries the only other case. Start with $w$ odd and the deduction comes back even.

Both cases fail. The three of them have proved that $n$ is even. Murph can finish the argument without ever seeing the other two equations. Even together, they still cannot tell you the value of $n$.

You have an advantage here. You can see the whole page. You might spot a different proof straight away. Add the equations. The sum on the left is twice an integer. The sum on the right is $3n+6$. So $n$ is even.

That shortcut is the reason to ask a harder question. If you cannot reproduce someone's argument, perhaps you can do better with your own.

For the actual conjecture, put all the writing in plain sight. Give each participant one extra mathematical principle and let each pair keep two. Choose problems that even one participant can solve. Let every pair try any argument it likes, for as long as it likes.

**Could all three still be needed to keep the proof short?**

## How the example works

The arrows below are valid inferences inside a single hypothetical case. A participant passes the resulting parity claim to the next one. Each row is a separate derivation.

| Murph assumes | Murph ($S_1$) uses $w+x=n$ | TARS ($S_2$) uses $x+y=n+2$ | Cooper ($S_3$) uses $y+w=n+4$ |
| --- | --- | --- | --- |
| $w$ even | $x$ odd | $y$ even | $w$ odd |
| $w$ odd | $x$ even | $y$ odd | $w$ even |

Murph sees her starting assumption, her conclusion about $x$, and the conclusion about $w$ that comes back. The middle inference about $y$ belongs to TARS. A sound rule for the joint proof lets us discharge the two cases at Murph's end. A bare message saying “odd” would provide no such justification. Murph's equation alone allows $w=2$, $x=5$, $n=7$.

In [Proposition 3.3](../paper/murph-conjecture.pdf), the shared goal $g$ here is “$n$ is even.” The three private premises are the three equations. The interface bits are the parities of $w$, $x$ and $y$. This arithmetic example realizes the return proof. It makes no claim that a particular hidden equation stays inexpressible in every richer language.

Every even value $n=2k$ works. Take $(w,x,y)=(k+1,k-1,k+3)$. Dropping any one equation also permits an odd value.

| Omitted premise | $(w,x,y)$ with $n=7$ | $w+x$ should be 7 | $x+y$ should be 9 | $y+w$ should be 11 |
| --- | --- | ---: | ---: | ---: |
| Murph's | $(6,4,5)$ | **10** | 9 | 11 |
| TARS's | $(4,3,7)$ | 7 | **10** | 11 |
| Cooper's | $(4,3,6)$ | 7 | 9 | **10** |

## Where the analogy ends

In this puzzle, removing one equation makes the conclusion uncertain. In the paper, the goals are Boolean tautologies. Every pair can always prove each one by checking all possible assignments.

Anyone can run the joint certificate checker. Assuming the common theory is consistent, all three principles together can justify its general reliability and no pair can. That is the result of Theorems 4.2 and 5.3. It leaves open how short a pair's independent proof of any particular result might be.

[Conjecture 6.2](../README.md#the-exact-conjecture) asks for a gap against **all three pairs on the same formula** for every fixed sound public checker and every polynomial bound. It also asks for a proof of the gap for all bounds in the joint theory for that checker. A single clever puzzle could never settle that question.

To check the arithmetic example, run these commands from the project root with Lean 4.19.0.

~~~sh
lake build
lake env lean examples/Watch.lean
~~~

The theorem `Watch.even_by_relay` uses the paper's `Formality.Protocol.target_by_split`. The same file checks the addition proof, all three counterexamples, and the construction for arbitrary even $n$.
