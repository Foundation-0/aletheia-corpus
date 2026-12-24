# Erdős 176 at every fixed positive proportion

[Fixed-length proof](PAIRED-SCALES.md) · [One coloring for all lengths](ONE-COLORING.md) · [Sources and audit](AUDIT.md) · [Integer checks](check_scales.py) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1498)

**Lean status:** full. For every positive discrepancy proportion, one signing of all integers works for every sufficiently large length, all starting points and all positive steps up to the stated exponential bound. At each fixed interior proportion the forcing length eventually exceeds every fixed exponential. [Lean source](../../lean/Conjectures/Erdos176Simultaneous.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#erdos176simultaneous)

**Negative answer.** Fix $`0<\varepsilon<1`$. For all sufficiently large $`k`$ one can two-color an interval of length

```math
 \left\lfloor\exp\left(c_\varepsilon\frac{k^{3/2}}{\sqrt{\log k}}\right)\right\rfloor
```

so that **every** $`k`$-term arithmetic progression of positive step has strictly less than $`\varepsilon k`$ absolute discrepancy. In fact one signing of all the integers works for every sufficiently large length and every positive step up to the displayed bound, with a suitable $`c_\varepsilon>0`$.

In the notation of [Erdős 176](https://www.erdosproblems.com/176), $`N(k,\varepsilon k)`$ is the least interval length forcing an absolute sum of at least $`\varepsilon k`$. Its $`k`$-th root tends to infinity for every fixed $`\varepsilon`$ in the given range. For example, take $`\varepsilon=1/2`$. Each progression has more than $`k/4`$ terms of **each** color even on intervals growing faster than any fixed exponential.

## How the proof works

Record coarse digits and fractional parts of scaled squared lengths. Two indices control each squared length. Their sum selects the precision needed to detect three repeated labels. One index alone controls the correction from reducing the coordinates modulo one. Sharing those corrections lets us count the label sequences on a progression cheaply enough to assign independent signs to the labels.

## Scope and verification

This answers the fixed-interior question posed by Erdős and Graham. The related two-color van der Waerden lower bound is a consequence. This result does not determine the optimal growth or address forcing at discrepancy two or at the square-root scale.

Written proof by OpenAI Codex for Cinna Davis's collection, 12 December 2026. No independent mathematical review. Run `python3 -I -B -O check_scales.py` in this directory for the supporting exact-arithmetic checks.
