# Ternary Goldbach in Lean

Every odd natural number greater than five is a sum of three primes. The primes can repeat, as in $7 = 2 + 2 + 3$.

[GoldbachSolution.lean](GoldbachSolution.lean) proves the following statement on Lean 4.36.0.

```lean
namespace PalomarTernaryGoldbach

theorem ternary_goldbach :
    ∀ n : ℕ, Odd n → 5 < n →
      ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n :=
  CompletedGoldbach.ternary_goldbach

end PalomarTernaryGoldbach
```

The result is unconditional. Its only axioms are `propext`, `Classical.choice` and `Quot.sound`. The repository includes the Lean sources for the Riemann hypothesis (RH) and the generalized Riemann hypothesis (GRH) for primitive Dirichlet characters.

## Reproduce the proof

Use [Elan](https://github.com/leanprover/elan) and a fresh checkout. The [toolchain](lean-toolchain) and [Lake manifest](lake-manifest.json) pin Lean and the dependencies. The cache command fetches compiled Mathlib dependencies.

```sh
lake exe cache get
lake build GoldbachSolution
```

To inspect the declaration in a fresh Lean process, run the following from the checkout root.

```sh
printf '%s\n' 'import GoldbachSolution' \
  '#check PalomarTernaryGoldbach.ternary_goldbach' \
  '#print axioms PalomarTernaryGoldbach.ternary_goldbach' \
  | lake env lean --stdin
```

The proof build needs no Python, external prime table or custom verification program. To reproduce the finite witnesses separately, run `python3 -B tools/reproduce_prefix.py`. It compares seven generated files in memory. The [certificate notes](research/finite.md) explain the format and checks.

## How the argument fits together

[FromGRH.lean](FromGRH.lean) divides the theorem at $132{,}000{,}000{,}000{,}000$.

| Range | Lean entry point | Argument |
| --- | --- | --- |
| Up to the cutoff | [OneGap](OneGap.lean) | Subtract a prime close enough to leave an even number between 4 and $2^{29}$. A [binary certificate](MiniGoldbachOne.lean) supplies the remaining two primes. |
| From the cutoff onward | [SharpFourier](SharpFourier.lean) | Apply one [uniform Fourier estimate](SharpWave.lean) on both major and minor arcs. The positive main term survives the minor arcs and the removal of proper prime powers. |

[GoldbachOpenAI.lean](GoldbachOpenAI.lean) specializes two proved theorems from OpenAI's development. [CompletedGoldbach.lean](CompletedGoldbach.lean) supplies them to the conditional argument. The [research notes](research/README.md) explain the estimates, the computational tradeoffs and how the agents tested the proof.

## Historical and formalization credits

**Dmitrii Zinoviev** proved the explicit large-number case under GRH in [On Vinogradov's Constant in Goldbach's Ternary Problem](https://doi.org/10.1006/jnth.1997.2141). **Jean-Marc Deshouillers, Gove Effinger, Herman te Riele and Dmitrii Zinoviev** gave the full [GRH-conditional theorem](https://doi.org/10.1090/S1079-6762-97-00031-0) for odd integers greater than five in 1997. **Harald Andrés Helfgott** proved the [unconditional theorem](https://arxiv.org/abs/1312.7748). The argument here takes a different route through explicit estimates and formal proofs of RH and GRH.

This project builds on [Charlie Reams's Lean formalization](https://github.com/calr3/ternary-goldbach/tree/23b2d68ca344203d4384e0aff7affa4ec034bef9) of Helfgott's work. It uses [OpenAI's analytic number theory proofs](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean) via [Mark Vladimir Prizmic's Lean 4.36 port](https://github.com/markprizmic1-source/artin-lean/tree/2d3fe54851211576235cba6c82e85b45a2ba8dda/OAI). Earlier versions used Levent Alpöge's GRH development and work by Steve Hubbard. See [NOTICE](NOTICE), [third-party licenses](THIRD_PARTY/) and the [earlier research archive](https://github.com/elliotglazer/ternary-goldbach/tree/7effd3eb211cae9ad064daa1ce4cdd6d5db11ba9/research).

## Verification inputs

[formalization.yaml](formalization.yaml) describes the result and [comparator.json](comparator.json) identifies the declaration to compare. The [challenge](GoldbachChallenge.lean) states the same proposition with a deliberate placeholder. It is compiled separately from the solution. The solution has no dependency on the challenge. Local checks and registry decisions are recorded separately in the [verification notes](research/verification.md).

Project license [Apache 2.0](LICENSE).
