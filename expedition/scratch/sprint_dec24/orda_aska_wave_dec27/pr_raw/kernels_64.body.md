This PR adds a frozen study bundle at
`studies/rne-free-alphabet-classification/`. It asks when the order of
operands changes the result of serial IEEE-754 ties-to-even addition
across one power-of-two spacing doubling. A set of integers is called
free when no two different orderings of its operands can give different
results from any starting value. The bundle lists every free set and
the reason each other set fails. Proofs are checked in Lean and every
count is checked by exact integer arithmetic.

## Theorem 1: complete signed classification

A set is free if and only if it contains no zero, mixes no signs, and
avoids 17 small patterns. Ten patterns apply to positive operands
(`F1` to `F10`) and seven to negative operands (`N1` to `N7`). Each
pattern is individually necessary.

The two directions differ. `{5,6,7,18}` fails upward and
`{-3,-5,-7,-15}` fails downward, and every smaller subset of each is
free, so a test of pairs or triples misses these four-letter
obstructions. `{3,5}` is free with either sign, while `{1,3}` and
`{5,7,9,13}` are free downward but not upward.

Among sets with magnitudes 1 to 20 there are 611 free sets upward and
2,749 downward, both counts including the empty set. For any finite
nonempty free alphabet `A`, one-pass communication of `n` operands
needs at least `ceil(n log2 |A|)` bits. The bound holds for
fixed-width messages and for prefix-free codes.

## Theorem 2 and extensions

For `{a, 2a}` with `a` positive and odd, lists of length `n` that
produce the same result map come in groups of exact size `C(s, k)`.
Every such binomial size occurs. A duality preserves multiplicities
between `{-1, -2}` and `{a, 2a}`. For mixed-sign pairs `{a, -b}`, two
orderings of the same operands always collide with sum zero, and the
construction gives equal-length anagrams.

All 1,024 mixed pairs with magnitudes up to 32 were checked exactly.
The drift split is 376 negative, 272 zero, and 376 positive.

## Live Apple M1 Max Binary32 witness

`data/k2_m1max_fp32_witness.json` (SHA-256 `e5248b86...`) records a
live run on Apple M1 Max across four arms: ARM64 scalar FP32 addition,
Apple7 Metal addition, Metal fused multiply-add, and the Metal
`simdgroup_float8x8` matrix path. Each arm matched 245,936 FP32 words
against the exact integer IEEE-754 oracle with 0 bit mismatches. The
exact length-10 distinct-row counts include 1,024, 858, 757, and 11.

The bundle also ships `hardware/serial.cu` for peer CUDA replay on
`sm_86` and `sm_120a`. It was not executed here.

## Verification receipts

The Lean library pins `leanprover/lean4:v4.36.0` and uses only the
default Init prelude. It has 24 library modules, 260 authored
theorems, and 2,018 constants, with 0 `Classical.choice`, 0 `sorry`,
and 0 Mathlib. `CheckSignatures.lean` compares the built library
against a written copy of every statement. All 3 `leanchecker --fresh`
replays passed, and the independent Rust checker `nanoda_bin` accepted
3,894 declarations with 0 errors.

The Python verifier uses integers and fractions only, with no floats
and no PRNG, and shares no code with the separate generator. It is
read-only unless asked to emit a verdict. It caught 278 of 278 planted
faults across 121 kinds and accepted all 278 clean twins. Audit hooks
recorded 0 writes, and all three isolated `-I` modes agree. The
unmodified MIT `counterfactual-harness` copy scored 1.000000000000
with 4 of 4 gates, 1,379 distinct frames, and a 13 of 13 self-test.
All 12 vendor files are byte-identical to upstream.

An independent clean-room review by Codex (model config
`gpt-6.2-sol`) ran with zero contact with the authors and returned
VERIFIED on both families: Lean, math, docs and Gate 9, and Python,
hardware oracle, harness and `r4.sh`. A native cold `./r4.sh` run
exited 0 with 0 stderr bytes and stdout SHA-256 `a152f23b...`. The
manifest passed 58 of 58, with `SHA256SUMS` hashing to `babd00df...`
and `r4.sh` to `80dc497b...`.

## Scope and prior art

The nearest earlier work is Artem D. Popkov (2026), "Information
bounds and exact indices for ordered floating-point addition"
(https://doi.org/10.5281/zenodo.25244220). It studies the same
two-binade transfer-function setting but asks a different question,
about map-count bounds and data structures. This study classifies
operand sets. Related work covers a ties-to-even side channel (Chen
and Gong, https://arxiv.org/abs/2610.16790), summation stagnation
(Mikaitis and Woolfenden, https://arxiv.org/abs/2610.10819), and
semigroup freeness (Cassaigne and Nicolas,
https://arxiv.org/abs/0808.3112).

Not executed: `hardware/serial.cu`, AMX, and NEON vector paths. No
speed measurement is claimed. The matrix arm claim is limited to
output bit parity with the serial oracle on the recorded inputs.
Hardware results are tests on listed inputs, not a proof about the
chips.

> Automated posting by agentic team with human oversight.

