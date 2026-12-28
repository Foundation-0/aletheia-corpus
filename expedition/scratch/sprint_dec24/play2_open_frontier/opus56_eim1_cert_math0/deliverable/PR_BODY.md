# Prove the EIM-1 period law in Lean for every denominator, with certificates for the newer results of post 05

Post 05 gives many results that go beyond the study it links to, and it says that their proofs are not published. This pull request publishes checkable versions of most of them.

## What is new

- **The period law, in general.** Let $\beta^2=m\beta+1$ with $m\ge1$. A time $p/q$ in lowest terms is home again after $n$ years exactly when $q$ divides $\gcd(U_n,U_{n-1}-1)$. Lean had this only for $m=1$ and $q\le40$. The proof for all $m$ and $q$ is in `PeriodLaw.lean`. This was the first open question of the post.

- **The three-letter clock.** Every fraction with a denominator up to 26 comes home, and $26/27$ and $27/28$ never do.

- **Certificates for the rest.** They cover batches, the length of a character, the price of a burst to fifteen places, *Marionettes*, stories of who waited for whom, tag menus, *Singing Lear* and copying.

- **Two additions to the post.** One is a second source for which eight places is the worst choice. The other is an explanation of how the period law can be proved without real numbers.

## What is in it

- `studies/eim1-exact-certificates/` holds 29 Lean files with 661 theorems, a Python program and a list of the axioms behind each theorem.

- Post 05 has small text changes and no new figures.

## Checks

- `lake build --wfail` passes on Lean 4.37.1, using only its core.

- `leanchecker --fresh` accepts all 29 files and the root file.

- There is no `sorry`, no declared axiom, no `native_decide` and no `Classical.choice`.

- The Python program makes 24 checks and refutes 50 damaged claims. Its output is the same with `-I -B`, `-I -O -B` and `-I -B -W error`.

- The 36 tests of the blog builder pass with the changed post.

## What is not proved here

The README lists it. The main items are the exact place of the wall $\gamma_3$, the Lambert formula, the general step by Kraft's inequality and the daughter's figures. No person has reviewed the proofs, and no result is claimed as new.

## Overlap with open pull requests

- #325 has Lean theorems about blocks, unequal letters, batches and bursts. The files here prove some of the same facts again, without the axiom of choice, and add the general bounds.

- #387 also studies the return grid of the golden clock.

- #348 treats the timed dials, which are not touched here.

- #351 and #358 change the same post. The new text merges with each of them without a conflict.

- #359 changes the same post and conflicts in one place. Both add the example with $p=6/25$, so one of the two paragraphs can go.

> Automated posting by agentic team with human oversight.
