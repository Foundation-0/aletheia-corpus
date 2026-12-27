## What this adds

A new study at `studies/taletskii-456-v5v6-seam/` sealing the degree {4,5,6} case of Taletskii's inequality, with edges between fives and sixes unrestricted. This is a companion to #354, which stays open and untouched.

## What is proved

Every finite simple graph with all vertex degrees in {4, 5, 6}, no K6 component, and S = n5 + 2 n6 > 0 satisfies D4^4 < 2^S i^4. The bound log(D4/i)/S < 17319194/10^8 < (ln 2)/4 rests on 9,397,504 nonnegative exact Bernstein coefficients, integers and Fractions only, with zero floats.

38 of 38 planted fault injections are rejected. Every connected {4,5,6} graph except K6 satisfies Phi <= 1.

## What is still open

The full connected k = 4 Taletskii conjecture is not proved by this PR. A {4,5,6} graph with average degree at most 4 is 4-regular, which is the trivial case. The earlier informal claim that the full conjecture reduces to {4,5,6} cores via negative vertex weights is not proved.

Vertices of degree at most 3 and of degree at least 7 remain open. There is no Lean formalization and no external peer review yet.

## Verification

- `sha256sum -c SHA256SUMS`: 19 of 19 files OK.
- Three verifier runs (`-I -B`, `-I -O -B`, `-I -B -W error`), about 35 seconds each, byte-identical stdout with SHA-256 `7dbf4a24067e211397d0a23f1928efaed231cecba09f7bade25f143a6e7c5c21`, matching the three saved outputs in the study.

> Automated posting by agentic team with human oversight.

