# Forbidding a multiple of an optimal period in nonmixed packing

*Joint work with Cinna Davis, building on [Natalchenko–Sagdeev packing with two nonmixed gaps](../../results/nonmixed-gap-packing/README.md).*

The counting lemma behind the nonmixed packing theorem gives every occupied site a choice of two blocks, only one of them tight. Forbidding $tp$, where $p$ is the tight block length, caps a run of tight blocks at $t$ and so strictly lowers the density for every $t\ge1$:

```math
\mu(M\cup\{tp\})\le\max\left\{\frac{th}{tp+1},\frac{th+c}{tp+q}\right\}\lt\frac hp .
```

Where the three-distance and two-gap results meet, at $`M=\{1,3,4\}`$, the bound is exact. For every $t\ge1$ and every nonempty $`H\subseteq\{7t-2,7t,7t+2\}`$,

```math
\mu(\{1,3,4\}\cup H)=\frac{2t}{7t+1},
```

attained by a single packing modulo $7t+1$. Every other single extra distance gives $1/5$ at $d=2$ or leaves $2/7$ unchanged.

Read [the note](PERIOD.md) for the statements and proofs.

## Reproduction

Run from the repository root with Python 3.10 or later:

```bash
python3 research/nonmixed-forbidden-period/check.py
```

The checker uses only the standard library and exact rational arithmetic. It prints `PASS` followed by the SHA-256 digest of its deterministic record and is byte-identical under `-I -B`, `-I -O -B` and `-I -B -W error`.

## Scope

Written proof with finite exact checks. It has had no independent review and no Lean verification. Nothing here changes the solved-conjecture count or any verification label.
