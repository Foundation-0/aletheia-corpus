# PR description (replace the current one)

Three classical Erdős problems on powerful numbers — [#936](https://www.erdosproblems.com/936), [#977](https://www.erdosproblems.com/977), and [#364](https://www.erdosproblems.com/364) — collapse to finite sets once the Masser–Oesterlé $abc$ conjecture is assumed, because each family produces a coprime triple $a + b = c$ whose radical is bounded by a sublinear power of $c$. The powerful predicate is `Nat.IsKFull 2` (which excludes `0` and includes `1`), and $abc$ enters as the shared hypothesis `MetaMathlibExt.AbcConjecture` rather than a definition local to this file.

### What is formalised

`library/MathlibExt/NumberTheory/ErdosPowerfulFromAbc.lean` proves each result under `(h_abc : MetaMathlibExt.AbcConjecture)`:

- **Erdős #936 (four families):** `erdos_936_two_pow_add_one`, `erdos_936_two_pow_sub_one`, `erdos_936_factorial_add_one`, and `erdos_936_factorial_sub_one` — `{n | Nat.IsKFull 2 (2^n ± 1)}` and `{n | Nat.IsKFull 2 (n! ± 1)}` are each finite. Because `Nat.IsKFull 2` excludes `0`, the minus families do not count `2^0 − 1 = 0`, `0! − 1 = 0`, or `1! − 1 = 0`, while `1` is still counted.
- **Erdős #977 (factorial variant):** `erdos_977_max_prime_fac_factorial_add_one` — `(maxPrimeFac (n! + 1) : ℝ) / n → ∞` as `n → ∞`. This is the factorial variant (`erdos_977.variants.factorial_of_abc` in Formal Conjectures, where the conditional implication from $abc$ is credited to Murty and Wong (2002)); the main #977 question concerns `2^n − 1`, and the conclusion is a divergence conditional on $abc$, not an unconditional result.
- **Erdős #364 (conditional finiteness):** `erdos_364_consecutive_powerful` — `{n | Nat.IsKFull 2 n ∧ Nat.IsKFull 2 (n+1) ∧ Nat.IsKFull 2 (n+2)}` is finite, indexed `n, n+1, n+2` to avoid a truncated-subtraction case at centre zero. Via `a = n(n+2)`, `b = 1`, `c = (n+1)^2` with `a + b = c` and `rad(a·c)^2 ≤ n(n+1)(n+2)`, $abc$ at `δ = 1/8` yields `n + 1 ≤ 64·K^4`. This proves conditional finiteness only — not nonexistence of such triples. Erdős's stronger gap conjecture (Bloom #364; Formal Conjectures `erdos_364.variants.strong`) is a different statement: for some fixed `c > 0` and every `k`, the `k`-th positive powerful number `n_k` satisfies `n_{k+2} − n_k > n_k^c` (upstream `MathlibExt.NumberTheory.ErdosProblem364StrongWanted.powerful_second_successor_gap_lower_bound`), and it remains open. Adjacent gaps do not grow without bound: `MathlibExt/NumberTheory/WalkerPowerfulPairs.lean` proves infinitely many consecutive powerful pairs at gap 1 (Walker's theorem).

The $abc$ hypothesis is the shared bridge `MathlibExt.NumberTheory.AbcConjecture` (byte-identical across #59233/#59231/#59229), unpacked via `.nat`; nothing here proves $abc$ and nothing imports `WantedExt`. The bridge cites its papers in the `[citation (locator)][key]` form, and this PR carries the two matching `docs/references.bib` entries — `chan2023powerful` and `granville2002abc` — verbatim at the same sorted positions as the other PRs, plus `murty2002abc` for the #977 attribution, so every citation key resolves.

### Sources

- T. F. Bloom, Erdős Problems, Problems #936, #977, #364, <https://www.erdosproblems.com/936>, <https://www.erdosproblems.com/977>, <https://www.erdosproblems.com/364>.
- M. Ram Murty and Siman Wong, *The ABC conjecture and prime divisors of the Lucas and Lehmer sequences*, Number Theory for the Millennium III (A K Peters, 2002), pp. 43–54 — credited in Formal Conjectures `erdos_977.variants.factorial_of_abc` for the conditional implication from $abc$ (`murty2002abc`).
- T. H. Chan, *Arithmetic Progressions Among Powerful Numbers*, Journal of Integer Sequences 26 (2023), Article 23.1.1, Conjecture 5, p. 2 — the signed-integer form of $abc$ stated in the shared bridge, <https://cs.uwaterloo.ca/journals/JIS/VOL26/Chan/chan33.pdf>.
- A. Granville and T. J. Tucker, *It's As Easy As abc*, Notices of the American Mathematical Society 49 (2002), 1224–1231, p. 1227 — the positive-integer form of $abc$ stated in the shared bridge, <https://dms.umontreal.ca/~andrew/PDF/abc.pdf>.
- Formal Conjectures, commit `052e41081fc7cd924311c33dbde51b56b2d6dd40`: `FormalConjectures/ErdosProblems/936.lean`, `977.lean`, and `364.lean` for the problem statements adapted in `ErdosPowerfulFromAbc.lean`, and `FormalConjectures/Wikipedia/ABC.lean` for the finite-exception form of $abc$ adapted in the shared bridge `AbcConjecture.lean`. Both files keep their Apache-2.0 "Portions of this file are adapted from" notices in their headers.

### Verification

Lean `v4.36.0` against Mathlib `v4.36.0` with the repository's `leanOptions`. The module compiles with exit 0 and zero warnings; `leanchecker -v` replays `MathlibExt.NumberTheory.AbcConjecture` and `MathlibExt.NumberTheory.ErdosPowerfulFromAbc` with exit 0; every public theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`; no `sorry`, `admit`, `axiom`, `native_decide`, or `unsafe`. Copyright-header, import-policy, quoted-passage, health, and public-reference checks pass.

Written with AI assistance; the Lean kernel checks every proof.

Graph: new

Place: MathlibExt/NumberTheory/AbcConjecture -> NumberTheory/diophantine-equations/higher-degree-equations | Equivalent forms of the abc conjecture

Place: MathlibExt/NumberTheory/ErdosPowerfulFromAbc -> NumberTheory/diophantine-equations/higher-degree-equations | Erdős powerful-number finiteness from abc

---

# Reply to the review

Thanks — all four points are addressed in the new head.

1. **Reuse `Nat.IsKFull 2`.** The local `IsPowerful` is gone; every statement now uses `Nat.IsKFull 2` from `MathlibExt.NumberTheory.KFull`, which excludes `0` and includes `1`. So `2^0 − 1`, `0! − 1`, and `1! − 1` (all `0`) are not counted, and `1` still is. #364 is indexed `n, n+1, n+2`, so there is no truncated-subtraction case at centre zero.
2. **Distinguish the conditional conclusions.** The docstrings now state that #977 here is the factorial variant (`erdos_977.variants.factorial_of_abc`, with the conditional implication from $abc$ credited to Murty and Wong (2002), `murty2002abc`) whose ratio tends to infinity while the main question is about `2^n − 1`; and that #364 proves conditional finiteness rather than nonexistence, distinguishing it from Erdős's stronger `n_{k+2} − n_k > n_k^c` gap conjecture (`MathlibExt.NumberTheory.ErdosProblem364StrongWanted.powerful_second_successor_gap_lower_bound` / Formal Conjectures `erdos_364.variants.strong`) and noting Walker's theorem (`WalkerPowerfulPairs.lean`) for gap-1 pairs. Each conditional theorem's `Source` paragraph carries its problem-statement credit and notes that the Lean proof here is derived independently. The adapted Formal Conjectures material is pinned to commit `052e41081fc7cd924311c33dbde51b56b2d6dd40` — `ErdosProblems/{936,977,364}.lean` in `ErdosPowerfulFromAbc.lean` and `Wikipedia/ABC.lean` in the shared bridge `AbcConjecture.lean`.
3. **Shared $abc$ proposition.** The local `def AbcConjecture` is deleted; the file takes `(h_abc : MetaMathlibExt.AbcConjecture)` from the shared bridge `MathlibExt.NumberTheory.AbcConjecture` (byte-identical across #59233/#59231/#59229) and unpacks it via `.nat`. The conjecture stays a hypothesis, nothing imports `WantedExt`, and the existing $abc$ graph node is preserved.
4. **`Graph:` / `Place:`.** Added `Graph: new` (no planned page is proved — $abc$ is assumed, so the `abc-conjecture` target is not claimed) and a `Place:` line for each new module under `NumberTheory/diophantine-equations/higher-degree-equations`. No generated graph files are included.
