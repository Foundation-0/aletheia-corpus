# Lean formalization of the dice construction and of the recurrence obstruction

[FarzanAhmedHossain](https://github.com/FarzanAhmedHossain) contributed the Lean proof of the recurrence theorem with Claude Sonnet 5.5 in [PR #2826](https://github.com/1337isnot1337/solved-conjectures/pull/2826). The [submitted revision](https://github.com/1337isnot1337/solved-conjectures/commit/6a56648169d6b013f2035dd715849a17ebb5ea13) passed the [Lean audit and kernel replay](https://github.com/1337isnot1337/solved-conjectures/actions/runs/51327606945/job/158566570039).

The target is the finite theorem in the [written proof](proof.md): for any number $n$ of dice, any horizon $m$ and any antisymmetric prescription of a winner or a tie for each pair and each roll count from 1 to $m$, one set of fair dice with positive integer labels and a common number of faces realizes it. The module proves this theorem and the stronger exact-margin statement. The recurrence obstruction of [ties.md](ties.md) is also formalized, in the modules `lean/Conjectures/JeffriesDiceTournaments/Ties*.lean`, which the main module imports; see the section on the recurrence obstruction below.

[Lean source](../../lean/Conjectures/JeffriesDiceTournaments.lean)

## Main theorems

`JeffriesDiceTournaments.exists_dice_sign_pattern` is the sign form. For every $n$, $m$ and every antisymmetric `σ : Fin n → Fin n → ℕ → SignType`, there are $F > 0$ and dice `D i : Fin F → ℕ` with positive labels such that, for each `1 ≤ t ≤ m`, the sign of the margin is `σ i j t`. When `σ i j t = 1` die $i$ wins with probability greater than $1/2$.

**Lean excerpt**

```lean
theorem exists_dice_sign_pattern (n m : ℕ) (σ : Fin n → Fin n → ℕ → SignType)
    (hσ : ∀ i j t, σ j i t = - σ i j t) :
    ∃ F : ℕ, 0 < F ∧ ∃ D : Fin n → Fin F → ℕ, (∀ i f, 0 < D i f) ∧
      ∀ i j t, 1 ≤ t → t ≤ m →
        SignType.sign (margin (D i) (D j) t) = σ i j t ∧
          (σ i j t = 1 → 1 / 2 < winProb (D i) (D j) t)
```

`JeffriesDiceTournaments.exists_dice_exact_margins` is the exact form. There is $\varepsilon > 0$ such that every antisymmetric rational array `w i j t` with `|w i j t| ≤ ε` for `1 ≤ t ≤ m` is the exact array of margins of some fair dice for all `1 ≤ t ≤ m`. In addition every draw probability, including that of a die against an independent copy of itself, is at most any prescribed $\delta > 0$.

**Lean excerpt**

```lean
theorem exists_dice_exact_margins (n m : ℕ) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ w : Fin n → Fin n → ℕ → ℚ, (∀ i j t, w j i t = - w i j t) →
      (∀ i j t, 1 ≤ t → t ≤ m → |w i j t| ≤ ε) → ∀ δ : ℚ, 0 < δ →
        ∃ F : ℕ, 0 < F ∧ ∃ D : Fin n → Fin F → ℕ, (∀ i f, 0 < D i f) ∧
          ∀ i j t, 1 ≤ t → t ≤ m →
            margin (D i) (D j) t = w i j t ∧ drawProb (D i) (D j) t ≤ δ
```

## What the definitions model

A die with $F$ faces is a function `Fin F → ℕ`, the list of its labels. An outcome of $t$ rolls is `ω : Fin t → Fin F` and `rollSum D ω` is the sum of the labels shown. `winProb D E t`, `lossProb D E t` and `drawProb D E t` count the pairs of outcomes in `(Fin t → Fin F) × (Fin t → Fin F)` where the sum for `D` is larger, smaller or equal, divided by $F^{2t}$. This is the uniform probability for independent fair rolls; no measure theory is used. `margin D E t` is `winProb D E t - lossProb D E t`. The lemma `probs_sum` shows that the three probabilities add to 1.

## How the proof is organized

The proof works with rational laws in the group ring $\mathbb{Q}[\mathbb{Z}]$. For laws $a$ and $b$, `W a b t` is the margin and `T a b t` the tie probability of the $t$-fold sums. The bridge lemmas `margin_eq_W` and `drawProb_eq_T` identify them with the counting definitions, and `dice_of_laws` turns rational laws with positive support into dice with a common number of faces.

The construction is a component-wise lexicographic variant of the paper's single construction. Each pair $i < j$ and roll count $r$ gets its own component, built in the free group ring on $\mathbb{Z}^5$ and projected to $\mathbb{Z}$ by a base expansion. Two involutions show that the component's margin vanishes for $t < r$ (`margF_lt`) and against a constant die (`margF_one`). A top-degree computation shows that its margin at $t = r$ is $2r x (1/8)^{2r}$ for the parameter $x$ (`margF_lead`). The components are combined as base-$`Q`$ digits (`comp_step`, `comp_formula`), which makes the system for the parameters triangular. `solve_triangular` solves it by induction with explicit Lipschitz and lower bounds, giving `exists_laws_exact`. A uniform refinement (`refine_step`) keeps every margin and scales each tie probability by at most $1/L$, and a common shift (`shift_step`) makes all labels positive.

## The recurrence obstruction

`JeffriesDiceTournaments.Ties.jeffries_dice_ties` (in [`TiesHardStep.lean`](../../lean/Conjectures/JeffriesDiceTournaments/TiesHardStep.lean)) is the main assertion of `ties.md` for one bounded integer-valued law: if `p` is a finitely supported probability law on the integers, for example the law of the difference of one roll of each of two dice, and `imbalance S p n` is $\Pr(S_n>0)-\Pr(S_n<0)$ for the sum of $n$ independent copies, then infinitely many ties force a tie at every roll count. The passage from two dice to their difference law (see [review.md](review.md)) is not part of the Lean statement. The definition of `imbalance` is identical to the Prove2Me mission definition, and the mission goal `Prove2MeRecurringTies.infinite_ties` follows from `jeffries_dice_ties` by unfolding.

**Lean excerpt**

```lean
theorem jeffries_dice_ties (S : Finset ℤ) (p : ℤ → ℝ) (hn : ∀ z, 0 ≤ p z)
    (hs : ∀ z ∉ S, p z = 0) (ht : ∑ z ∈ S, p z = 1)
    (hi : {n : ℕ | 0 < n ∧ imbalance S p n = 0}.Infinite) :
    (∀ z, p z = p (-z)) ∧ ∀ n : ℕ, 0 < n → imbalance S p n = 0
```

The proof reduces to `hardStep : HardStep` (a mean-zero nonsymmetric law has eventually nonvanishing imbalance; `infinite_ties_of_hardStep` in `Ties.lean` handles the nonzero-mean and symmetric cases). The proof of `hardStep` follows the written argument. After restricting to the support and reducing by the span $d$ of its differences to an aperiodic law, the imbalance is an exact integral $\frac1\pi\int_0^\pi$ of a trigonometric kernel (`TiesThreshold`, `TiesReduce`, `TiesSpan`). Near $\theta=0$ the local coordinate $F=1+w^2$ (`TiesCoord`), the pole part $\Gamma$ of the kernel (`TiesKernel`, `TiesPole`, `TiesGen`), and a Laplace expansion (`TiesLaplace`, `TiesLaplaceQ`, `TiesLeading`, `TiesWPath`, `TiesEndgame`, `TiesLocal`) give a leading term unless $`\Re\,\Gamma(ix)`$ vanishes identically; the rest of the interval is exponentially small (`TiesTail`, `TiesTailBound`). The periodic residue classes use the kernel `Kb β` (`TiesKb`, `TiesPeriodic`). If $\Gamma$ vanishes, then $\Gamma$ is odd and one of three cases occurs. For $\beta=0$ and $\beta=1/2$ a local ODE argument shows $s$ is odd, hence $F$ is even and the law symmetric (`TiesVanishB`, `TiesVanishHalf`, `TiesAlternative`, `TiesEven`). For all other $\beta\in(0,1)$ the real-analytic continuation of the written proof gives a contradiction (`TiesSigma`, `TiesKernelR`, `TiesGlobal`, `TiesBridge`). One difference from `ties.md`: for aperiodic laws and $`\beta\in\{0,1/2\}`$ the oddness argument is local and needs no continuation to $v>1$.

## Coverage

The finite theorem of the written proof is fully formalized, in the stronger exact-margin form and with strict majority for prescribed wins. The construction differs from the paper's in its details but proves the same statement. The module does not give bounds on the number of faces. `jeffries_dice_ties` proves the main assertion of the theorem in [ties.md](ties.md) with no assumed hypotheses: infinitely many ties force symmetry and a tie at every roll count. The last assertion there, that the sign is otherwise eventually constant on each residue class, is not formalized. Lean proves only that the imbalance is eventually nonzero. No step of the written proof was found to be wrong.

## Checks

The main module `JeffriesDiceTournaments.lean` compiles under the pinned toolchain with warnings treated as errors (`lake env lean -DwarningAsError=true Conjectures/JeffriesDiceTournaments.lean`) and with `lake build Conjectures.JeffriesDiceTournaments`. Every `Ties*.lean` file also compiles with `-DwarningAsError=true`. The package contains no `sorry`, no custom axioms and no `native_decide`. `#print axioms` for both main theorems of the finite construction and for `jeffries_dice_ties` reports only `propext`, `Classical.choice` and `Quot.sound`. The modules are imported by `lean/Conjectures.lean`, and `exists_dice_exact_margins`, `exists_dice_sign_pattern` and `jeffries_dice_ties` are in the axiom audit of `scripts/verify_lean.sh`.
