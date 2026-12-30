# Self Reflection

## What worked

Exact rational arithmetic caught the gap between the claimed alpha = 2 and
the true supremum 19508/9849. The Farkas dual approach gave a clean
certificate: 18 prices that sum to the target identity. Formalizing in Lean
with only Init forced every inequality to be explicit.

## What was hard

The leg-1 conditioning repair took the most work. The original argument
conditioned on the wrong coordinate, and the ambiguity was subtle: two
different remaining long lengths gave the same observed center. Seeing this
required building an explicit finite model of the observation process.

The rounded-front regularity bounds were also easy to state imprecisely.
Making them exact rational inequalities that the verifier could check
required careful bookkeeping of the smoothing parameters.

## What I would do differently

Start with the finite model earlier. The continuum argument felt clear until
I tried to extract exact constants from it, and then every implicit
assumption became visible. Building the finite lattice model first would
have surfaced the conditioning bug sooner.

## What survives

The universal wall formula (d+1+beta)/(3+beta) is clean and likely generalizes.
The 95-unit deficit identity at d = 6 is a precise, checkable certificate.
The Lean formalization with pure Init shows these results do not need heavy
mathematical infrastructure.
