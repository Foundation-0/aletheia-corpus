# Signed transport verification

The study is in `studies/abelian-signed-transport/`. The PR text is in `PR_BODY.md`.

## Lean 4.37.1

- The guarded build passed with warnings treated as errors.
- All 32 axiom reports matched the earlier run. The only dependencies were `propext`, `Classical.choice` and `Quot.sound`.
- Guarded `leanchecker --fresh AbelianSignedTransport` passed. The compiled file was removed.

## Python verification

- R4 passed with identical output and empty standard error under `-I -B`, `-I -O -B` and `-I -B -W error`.
- The abelian checks covered 263 markings, 82,663,778 tagged starts and 92 sharpness witnesses.

- On $A_4$ each binary rule covered 4,096 starts. Mask 431 entered a cycle at 6 under $G$. Mask 330 reached a fixed point at 9 under $F$.
- Direct transport had maximum transient 8 across 48 ordered noncommuting pairs of order three and 196,608 tagged starts.

## Packaging

- Strict prose and duplicate checks passed for README.md, PROOF.md and PR_BODY.md with zero failures and zero warnings each.
- All four entries in SHA256SUMS.txt passed verification.
