# Laver inverse limit and second-order arithmetic: final report

## Verdict

Theorem 1.1 is correct as an interpretation of full second-order arithmetic in `(L, *)`, and it is
unconditional. I re-derived it without the manuscript, which was not in the brief (only its abstract-level
claims were). One side claim needs correcting: see "Gap found".

- **Proved in Lean for all `m`:** the Laver tables exist and are left distributive; the reduction maps;
  definability of composition, number codes, order, successor, membership and addition in `L`;
  the full powerset; the partition lemma; rigidity.
- **Proved on paper only:** definability of multiplication, the converse translation, and the remarks
  on countable subalgebras.

## Formulas in `{*}`

| Notion | Formula |
|---|---|
| `Comp(c,a,b)` | `∀x c*x = a*(b*x)` (so `a∘b = a*(b+1)-1`) |
| `Num(e)` | `Comp(e,e,e) ∧ ¬∀y e*y=y` |
| `Same(e,x,y)` | `∃c Comp(c,e,x) ∧ Comp(c,e,y)` |
| `e ≤ f` | `Comp(e,e,f)` |
| `Next(e,f)` | `Num(f) ∧ e<f ∧ ∀g(Num(g) ∧ e<g → f≤g)` |
| `e ∈ x` | `∀f(Next(e,f) → ∃c Comp(c,e,x) ∧ Comp(c,f,x))` |
| `Max(k,a)` | `∀c[∀n<k(n∈a → n∈c) → ∃u,d Comp(d,a,u) ∧ Same(k,d,c)]` |
| `Per(k,a,i)` | `∀u,v[∃p,q(Comp(p,a,u) ∧ Comp(q,a,v) ∧ Same(k,p,q)) ↔ Same(i,u,v)]` |
| `i+j=k` | `∃a,b[∀n<k(n∈a ↔ n∉b) ∧ Max(k,a) ∧ Max(k,b) ∧ Per(k,a,i) ∧ Per(k,b,j)]` |

Multiplication: the set of squares is the unique set starting 0, 1 whose consecutive members satisfy
`a+c = 2b+2`; then use `(i+j)^2 = i^2+j^2+2ij`.

Answers to the questions in the brief:

- `0` is the unique left identity. `1` is definable, since every integer is a definable digit set.
- The number code for `k` is `-2^k`, not `2^k`. The nonidentity idempotents of `∘` in `A_m` are
  exactly `2^m - 2^k` for `0 ≤ k < m`.
- `-2^k ∘ x = (x mod 2^k) - 2^k`, so digit `k` of `x` is 1 iff `e_k∘x = e_(k+1)∘x`. Every element is a set code.
- `Aut(A_m)` is trivial for `m = 1..5` (computed), and `Aut(L)` is trivial (Lean).

## Does it really avoid an unbounded period of 1?

Yes. The codes are the distinct 2-adic integers `-2^k`, and the row of `-2^k` has period exactly
`2^k` in every `A_m`, `m ≥ k`, by direct computation. No statement in the Lean files has a
hypothesis about the period of 1.

The danger is real at one step. The natural mask for addition, ones in positions below `i`, fails: for `i=1` it is
the element 1, which in `A_4` has three zeros but period 4 rather than 8. The partition lemma needs
masks built from aligned blocks of power-of-two length.

## Layered check of the weak points

| Layer | Question | Outcome |
|---|---|---|
| T1 | Is `∘` definable with no constant? | Yes; `c*1=c+1` makes `c` unique. Lean `isComp_iff` |
| T2 | Are there extra idempotents? | No. Lean `isNum_iff` |
| T3 | Is existence of the partition proved for all widths? | Yes. Lean `partition_lemma`; edge cases `i=0`, `j=0` included |
| T4 | Is a large cardinal or period growth hidden? | No. Axioms are only `propext`, `Classical.choice`, `Quot.sound` |

## Proof of the hard step

Absorption theorem: if a power of two `N` divides `c`, `X` has at most `N` ones and `ρ < 2^c - 1`,
then, in complement form, `2^c X + ρ` has period dividing `2^c`. The proof is a single induction
on `c`, using explicit multipliers `w` with `w • 2^r = 2^(r+k)`. It gives a shift formula, then
fullness of aligned-block masks, then the partition by the binary digits of `i-1` and `j-1`.
Details are in `deliverable/MATHEMATICS.md`.

## Gap found

The manuscript is said to distinguish `L` from its dense countable subalgebras. As a statement about
first-order theories this is false for some of them. By Löwenheim-Skolem, `L` has a countable elementary
substructure; it contains every definable element, hence all integers, so it is dense.

What survives: no countable subalgebra is isomorphic to `L`, and the computable elements form a
dense countable subalgebra with a different theory, because arithmetical comprehension fails there.

## Computation

Python, exact, exit code 0 in all three interpreter modes, identical output. No C++ was needed.

| m | exponent of period of 1 | maximal masks | idempotents of ∘ | partitions by number of zeros |
|---|---|---|---|---|
| 1 | 0 | 2 | 2 | 1 1 |
| 2 | 1 | 4 | 3 | 1 2 1 |
| 3 | 2 | 8 | 4 | 1 3 3 1 |
| 4 | 2 | 14 | 5 | 1 2 6 2 1 |
| 5 | 3 | 24 | 6 | 1 3 4 4 3 1 |
| 6 | 3 | 38 | 7 | 1 2 7 4 7 2 1 |
| 7 | 3 | 58 | 8 | 1 3 3 7 7 3 3 1 |
| 8 | 3 | 84 | 9 | 1 2 6 2 14 2 6 2 1 |

Left distributivity was checked on all triples for `m ≤ 6`; partitions were checked up to `m = 12`.

## Lean receipt

- Lean 4.37.1, core library only, 2426 lines, no `sorry`, no custom axiom, no `native_decide`.
- `lake build --wfail` succeeds. `leanchecker --fresh -v LaverInverseLimit` exits 0.
- 16 headline theorems use at most the three standard axioms; the two table checks use none.
- Kernel evaluation of the distributive law covers `A_1..A_3` only. For `A_4` and `A_5` the kernel checks
  just the row of 1, computed by a separate stored-row function that is not proved equal to `laverMul`.
  A direct kernel run through `A_4` was too slow. The general theorem covers every `m`.

## Novelty

- **N0 (known):** Laver tables, reduction maps, composition; idempotents (Drápal, via Biane); classification of
  maximal masks by binary partitions (Biane, arXiv 1810.00548); period bounds (Dougherty, math/9503204, Theorem 4.1).
- **N1 (new form or formalization):** the short self-contained proof of the absorption theorem, the explicit
  partition, and the Lean development. I did one literature search, so this is not a priority claim.
- **N2 (the main theorem):** belongs to the manuscript, not to this work. That search found no earlier source.

## Hygiene

- Both documents pass the prose gate with 0 failures and 0 warnings.
- No home paths, vendor names or internal IDs in `deliverable/`. The build cache was removed after the replay.
- Hash of `deliverable/SHA256SUMS`: `5e29b3af8544516112d13f7bf4af25a0a63e84df30c6f5434f16a9dd36a31f99`
