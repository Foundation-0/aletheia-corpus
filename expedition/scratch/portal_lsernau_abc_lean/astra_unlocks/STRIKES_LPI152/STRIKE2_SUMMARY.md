# Strike 2 · LPI-152

**K = 70, unconditional.** In `AbcSharp70.lean`, `Abc.Sharp70.at70` proves for every rational x ≠ 0, 1
`absLogHeight₁ x ≤ 2 * logRadical x + 2^(2^70)`.
For positive coprime a, b with a + b = c, `abc_explicit` gives `c ≤ exp(2^(2^70)) * rad(abc)^2`.
For positive natural x, y, z and natural `N > 2^(2^70) + 6`, `fermat_last_theorem_sharp` excludes `x^N + y^N = z^N`.

**No remaining gap.** `few_of_two_le` proves the strict Gibbs count for every p ≥ 2.
For A = p^128, B = 512A, z = 5888A + 1 and w = 8105A, the mean is ≥ 4000A.
The expected excess above z is ≤ 35A. Each pole term is ≤ 128A.
The first-moment identity gives a surplus ≥ 3A − 2 > 0.
With r = 1800, the tightened vanishing threshold uses exponent 1034822493844992000000 < 2^70.

Lean 4.36.0 passed the locked single-file check from `repo/` with zero placeholders.
Exact `#print axioms` output follows.

```text
'Abc.Sharp70.few' depends on axioms: [propext, Classical.choice, Quot.sound]
'Abc.Sharp70.at70' depends on axioms: [propext, Classical.choice, Quot.sound]
'Abc.Sharp70.abc_explicit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Abc.Sharp70.fermat_last_theorem_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
```
