# Lean formalization of the oscillating tail ratio

[FarzanAhmedHossain](https://github.com/FarzanAhmedHossain) contributed the Lean proof of the discrete counterexample to convergence with Claude Sonnet 5.6 in [PR #2806](https://github.com/1337isnot1337/solved-conjectures/pull/2806). The [submitted revision](https://github.com/1337isnot1337/solved-conjectures/commit/b39369d3f84d48f1aca83a51a5aaa958603ddb75) passed the [Lean audit and kernel replay](https://github.com/1337isnot1337/solved-conjectures/actions/runs/51223629237/job/158219750982).

The Lean module proves that [Rivero's tail-equivalence conjecture](README.md) fails, with the two levels and the constants 13 and 131 of the result page. The main statement is `RiveroTailOscillation.separated_limits`. It has no unproved hypotheses. The Lévy process in Lean is simpler than the one in [proof.md](proof.md): it has no Brownian part and its jump law is discrete.

**Lean excerpt**

```lean
theorem separated_limits :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (X : ℝ → Ω → ℝ),
      IsProbabilityMeasure μ ∧ levy μ X ∧
      (∀ᵐ ω ∂μ, Tendsto (fun t => X t ω) atTop atBot) ∧
      (∀ x : ℝ, 0 < μ {ω | ∃ t : ℝ, 0 < t ∧ x < X t ω}) ∧
      ∃ a b : ℝ, a < 13 ∧ 131 < b ∧
        Tendsto (fun n : ℕ => ratio μ X (2 ^ (n^2) - 1)) atTop (𝓝 a) ∧
        Tendsto (fun n : ℕ => ratio μ X (2 ^ (n^2) + 1)) atTop (𝓝 b)
```

In words: there is a real Lévy process $X$ which drifts to minus infinity almost surely and exceeds every real level with positive probability, such that for

```math
R(x)=\frac{\mathbb P\left(\int_0^\infty e^{X_t}\,dt\gt e^x\right)}{\mathbb P\left(\sup_{t\gt 0}X_t\gt x\right)}
```

the limits of $`R(2^{n^2}-1)`$ and $`R(2^{n^2}+1)`$ exist, the first is below 13 and the second is above 131.

The definitions are:

- `levy μ X` says that $X$ is jointly measurable, that almost surely $`X_0=0`$ and the paths are right continuous with left limits, and that $`X_{s+t}-X_s`$ is independent of the values at finitely many times up to $s$ and has the law of $`X_t`$. Time is a real variable. Joint measurability is required for all real times, and every other condition concerns only times $`t\ge0`$.
- `ratio μ X x` is $`R(x)`$. The integral is a lower Lebesgue integral, so it may be infinite. The event that the supremum exceeds $x$ is written as the existence of a time $`t\gt 0`$ with $`X_t\gt x`$.

Two further theorems have the same form.

- `separated_limits_nonarithmetic` adds that for no real $h$ is $`X_1`$ almost surely an integer multiple of $h$. The example does not depend on a lattice.
- `ratio_not_convergent` gives such a process for which $`R(x)`$ has no finite limit as $`x\to\infty`$. In particular $R$ does not converge to a positive constant.

## The process and the proof

The process is compound Poisson with rate one. Its jump is $`2^{k^2}`$ with probability

```math
2^{-20}\,2^{-k^2}\exp\left(-2^{k^2}/2\right)\qquad(k\ge1)
```

and $`-32\sqrt2`$ with the remaining probability. It is built from independent exponential waiting times and independent jumps. Independent and stationary increments are proved from the memoryless property of the waiting times.

Let $`S_j`$ be the sum of the first $j$ jumps and $`p_n`$ the probability of the jump $`2^{n^2}`$. Let $V$ be either $`e^{\sup_j S_j}`$ or the exponential functional, and let $`V'`$ be a copy of $V$ independent of $`S_j`$. The theorem `tendsto_tail_div` proves formula (5) of the written proof for the new process,

```math
\lim_{n\to\infty}\frac{\mathbb P\left(V\gt e^{2^{n^2}+t}\right)}{p_n}=\sum_{j\ge0}\mathbb P\left(e^{S_j}V'\gt e^t\right),
```

at every real $t$ such that no law in the series has an atom at $`e^t`$. The proof follows Sections 2 and 3 of the written proof: it splits the path at the first jump of size at least $`2^{n^2}`$ and bounds the part before it with the exponent $`1/2+2^{-(n-1)^2}`$. The condition on atoms holds for the exponential functional at every $t$, since the waiting times have a density. For the supremum it is proved at odd integers $t$, since $`\sqrt2`$ is irrational and the positive jumps are even.

At $`t=-1`$ the series is at least 1 for the supremum and at most 9 for the exponential functional. At $`t=1`$ it is at most $`20\cdot2^{-20}`$ for the supremum and at least $`1/27`$ for the exponential functional.

## Not covered

- The process of [proof.md](proof.md) with its Brownian part and Gaussian perturbation of the jumps. Lean therefore does not prove that a counterexample can have a nonzero Gaussian part or a smooth positive jump density.
- The statement for every $`d\ge8`$, the transform argument in Section 4, and the family with arbitrarily large quotient of the two limits in Section 5.
- The positive lower limit and the finite upper limit of $R$ over all real $x$, and the general two-sided bound in [comparison.md](comparison.md).
- Finiteness of the moments of $`X_1`$, which is not stated in Lean.
- That the positive jumps are unbounded is not a clause of the Lean theorems. It holds for the constructed process, since every jump $`2^{k^2}`$ with $`k\ge1`$ has positive probability. The theorems state only that every level is exceeded with positive probability.

## Lean source

- [Main theorems](../../lean/Conjectures/RiveroTailOscillation.lean)
- [Sample space, jump law and splitting](../../lean/Conjectures/RiveroTailOscillation/Model.lean)
- [Exponential moments](../../lean/Conjectures/RiveroTailOscillation/Moments.lean)
- [Limit theorem for the tails](../../lean/Conjectures/RiveroTailOscillation/Tail.lean)
- [Supremum, exponential functional and numerical comparison](../../lean/Conjectures/RiveroTailOscillation/Functionals.lean)
- [The path and its increments](../../lean/Conjectures/RiveroTailOscillation/Process.lean)
