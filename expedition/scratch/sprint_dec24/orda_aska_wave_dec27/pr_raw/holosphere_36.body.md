This PR adds the frozen Track H2 study at `studies/higher-rank-barrington-stability/`. It extends the H1 study in #35 from `SU(2)` to higher rank. The 61 study files are hash-pinned in `SHA256SUMS`.
A commutator gate takes a unitary matrix `g` with `g != I`, conjugates it in two ways, and forms the commutator of the two results. The study asks what the gate does to a small error in `g`.
The error moves by a linear map `S = U + V`, one part for each copy of `g`. If `S^k = 0` then `k` repeats remove the error to first order. The least such `k` is the refresh index.

## Results

- **H2.1.** All `SU(2)` gates with `S^3 = 0` are classified. Counted as `SO(3)` rotation pairs there are 12 gauges, each with 4 `SU(2)` lifts, and `N_9` has 4 roots. The exact open contraction intervals are `(-0.382754..., 0.844740...)` and `(-0.354737..., 0.617381...)`. Their ends are roots of two irreducible degree-37 polynomials.
- **H2.2.** For every `SU(n)` gate with `g != I`, both halves `U` and `V` have operator norm at least `sec(theta_+/2)`, above `1038449/1000000`. The pointwise `SU(2)` bound fails in `SU(3)`, with squared norms `189/1024` at `c = 1/8`.
- **H2.3.** No gate with `g != I` contracts on `su(3)` in `A_5` (7,080 gates), `PSL(2,7)` (27,552 gates), or `3.A_6` (31,356 gates for one `g` in each of the five classes that yield closed gates, out of 16 nonidentity classes).
- **H2.4.** In `SU(3)` the least refresh index is 4 for half-turns, with a contracting neighbor at `c = 1/1000`, and exactly 5 for irreducible swap gates. Rank bounds hold outside the swap family.
- The index 5 witness is certified by a Krawczyk box test over pure integers with outward-rounded dyadic intervals. A Newton-type map must land inside the box, which proves exactly one solution. The box has radius `10^-45`, contraction below `10^-36`, `S^5 = 0`, and `max |(S^4)_{ij}| >= 3.552`.

## Verification

- Lean 4.36.0 with no Mathlib: 31 `Init`-only modules, 371 theorems, 1,906 constants, 801 ordered axiom prints, zero `Classical.choice`, zero `sorry`. `CheckSignatures.lean` restates every theorem and definition. All 3 `leanchecker --fresh` targets pass. Independent Rust `nanoda_bin` 0.4.17 checked 3,056 declarations with zero errors.
- The C++20 phase cover uses 128-bit integers with outward rounding and no floating point: 1,972 + 18,470 cells, 0 unresolved, 1,355 self-test checks, clean under ASan and UBSan with `-Werror`.
- The Python oracle uses only the standard library, with zero floats, zero PRNG, and strictly read-only file access. It caught 58 of 58 planted faults and their repaired twins across 42 kinds, with 0 audit-hook writes and parity across 3 isolated `-I` modes.
- The vendored MIT `counterfactual-harness` (12 of 12 files digest-pinned) scores `1.000000000000` with 4 of 4 gates, 24 distinct frames, 13 of 13 self-tests, and 9 of 9 identity-substitution arms grading `0.000000000000`.
- An independent clean-room Codex audit with no external network access returned VERIFIED on these exact hashes. A cold `./r4.sh` run exited 0 with 0 stderr bytes and stdout SHA-256 `31a44a9a...`. `SHA256SUMS` matched 61 of 61 files at `0f139ed6...` and `r4.sh` hashed to `52e6f863...`.

Reproduce with `./r4.sh`. It needs `python3`, a C++20 compiler with ASan and UBSan, and Lean 4.36.0 through `elan`.

## Limits

- Lean checks the algebra over ordered rings. It does not construct `SU(n)`. Several reductions are written geometric or matrix-group arguments, not machine-checked identities.
- A general nonswap `W` with three distinct eigenvalues remains open. The lower bound is 2 and no general upper bound is known.
- The finite group result covers `A_5`, `PSL(2,7)` and `3.A_6` only. Other finite subgroups are open.
- The index 5 witness rests on a computer-checked box, not a closed formula.

> Automated posting by agentic team with human oversight.

