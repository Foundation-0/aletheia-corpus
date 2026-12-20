# Reviewing the Murph Conjecture

The [article](../paper/murph-conjecture.pdf) states the central problem as Conjecture 6.2. The main comparison uses the **minimum** over pairs. Bounding the maximum is a different question. See [the explicit formula](statement.md) and [verification coverage](verification.md).

## Testing the motivation

Definition 2.7 fixes a starting family and admissible constructions. To defeat a proposed witness $B$, exhibit one construction that gives a sentence with the same meaning in every relevant world. To challenge the chosen scope, identify an independently available construction omitted from the rules. A new letter with an externally assigned meaning needs an explanation of how that meaning is obtained. Proposition 2.9 gives a sufficient test for inexpressibility. Failure of the test alone does not give a translation.

The finite examples use restricted views. A reader can describe the entire model. No empirical or mathematical result in this repository establishes a limit on all future human mathematics.

## Routes to a negative answer

1. Fix the public checker that rejects every input. Prove that the common theory always matches the joint certificate in polynomial length. Such a result would already refute the universal claim.
2. More generally, exhibit any one sound public checker and one polynomial that works on every accepted true goal, allowing the successful pair to change with the goal. The simulation may be nonconstructive.
3. Allow the length gap to hold and attack the requirement of a joint proof. By Theorem 7.1 this amounts to ruling out a proof of the implication from consistency to the gap in the corresponding $Y$. A model of $Y+\mathrm{Con}(Y)+\neg D_{T,Q}$ would do so.
4. For the robust version only, a single true totality extension in which the original proposal fails also suffices.

## Three objections worth distinguishing

**An observer can check the entire record.** This is allowed. Theorem 5.3 separates running a syntactic check from justifying its general reliability. The thought experiment would change if an observer were licensed to adopt all joint premises.

**The circuit may expand to a very large table.** Expansion size alone gives no lower bound on the shortest direct proof. A pair may find a completely different argument.

**A checker could accept the output of its own joint verifier.** If that inclusion is provable in $Y$, then $Y$ derives consistency of $Y$ using its public soundness axiom and Theorem 5.3. A consistent $Y$ rules out that approach. An external length simulation may still be possible.

## What the strength result says

Let $B$ denote ZFC and $\theta$ denote $P\ne NP$. The base proves that the robust sentence $\Omega_B$ implies both $\theta$ and $\mathrm{Con}(B+\theta)$. Assuming $B+\theta$ is consistent, it cannot prove $\Omega_B$. Thus a proof of the robust conjecture settles P versus NP, while a refutation may leave it open. Under consistency of $B+\Omega_B$, the robust sentence is independent of $B+\theta$.

The nonconverse uses the extra totality quantifier in Conjecture 8.1. Its proof does not establish the consistency of the strengthened theory, an unconditional difficulty ranking, or a nonconverse for the original conjecture.

