# Erdős–Ulam 1183(i) · A linear bound for monochromatic sublattices

Jacob Budnitz · 1 January 2027

*Compute sponsored by [Luminal](https://www.luminal.com/)*

**The answer to part (i) is Θ(n).** Let f(n) be the minimum over two-colourings of all subsets of an n-element set of the maximum cardinality of a monochromatic family closed under binary union and intersection. Then

$$
\lceil (n+1)/2\rceil \le f(n) \le C(n+1)
$$

for an absolute constant C. In fact there is a single word w from ℕ to two colours, independent of n, for which colouring A by w(|A|) gives the upper bound in every dimension. All subsets including the empty set are coloured. A family is free to omit either ambient endpoint.

**Read first.** The [illustrated guide](pdf/1183-guide.pdf) explains the argument and locates the detailed construction in Lean. The [offline reader](1183-lean.html) opens at the main theorem. Choose a declaration to see local dependencies and direct uses, or press / to search. It embeds the checked source text and 12 reading paths. It needs no server. The reader is a navigation aid. The Lean files are the mathematical proof.

## Theorems to inspect

For a version without analytic notation, start with [the direct finite statement](validation/Endpoints.lean). It uses one natural number C, one binary sequence w and the two closure operations. Its second theorem verifies both extrema in the displayed minimax definition, even in dimension zero.

The first five rows are in the `Erdos1183` namespace. The files in `validation/` are outside the import graph of the solution.

| Statement | Lean file | Meaning |
| --- | --- | --- |
| `erdos_1183.parts.i` | [Solution](Erdos1183/Solution.lean) | Formal Conjectures formulation with answer n |
| `explicit_order` | [Solution](Erdos1183/Solution.lean) | Same order with both binary closure operations written out |
| `one_rank_colouring` | [Universal](Erdos1183/Universal.lean) | One C and one word for all n and both colours |
| `universal_words` | [Universal](Erdos1183/Universal.lean) | All finite posets with positive integer weights and all eligible offsets |
| `chain_lower`, `double_f` | [Lower](Erdos1183/Lower.lean) | The elementary chain lower bound |
| `EndpointReview.resolution`, `minimax` | [Endpoints](validation/Endpoints.lean) | Both bounds and the minimum of attained maxima, with both operations explicit |
| `StatementReview.direct`, `literal` | [StatementReview](validation/StatementReview.lean) | Independent restatements using a supremum and explicit closure |
| `OriginalReview.prescribed`, `at_least` | [Original](validation/Original.lean) | Exact and minimum family size, each with or without both colours required |
| `FurtherChecks.intervals` | [Corollaries](validation/Corollaries.lean) | Local weighted inequality used in the guide |
| `FurtherChecks.eventual`, `support` | [Corollaries](validation/Corollaries.lean) | Positive dimension starting at one and a bound by the size of the actual support |
| `Erdos1183.Paired.universal_optimal` | [Paired](validation/Paired.lean) | One word attains the optimal paired slope with additive term one |
| `BlockReview.rank_iff_word` | [Blocks](validation/Blocks.lean) | A rank bound is equivalent to the weighted poset bound for each word, dimension and threshold |
| `IntervalReview.least_prefix_cost`, `optimal_local` | [Intervals](validation/Intervals.lean) | Successive differences of the paired score cover all intervals and minimize every prefix total |

The proof is nonconstructive. It gives no small numerical value for C. The order statement does not assert that f(n)/n converges. The union-only parts of problem 1183 are separate.

## Check the complete proof in one file

There is a [single-file copy](single/Erdos1183i.lean) for readers who already have the pinned versions of Lean and Mathlib. Only Mathlib is imported. It ends with the independent restatement, including the literal union and intersection version, and the 25 main axiom checks. Run this in the package directory once the dependencies are set up.

```sh
lake env lean -j2 single/Erdos1183i.lean
```

The [combining script](validation/combine.py) reads the modular sources in dependency order, collects their external imports and opens a separate section around each original file. A short list of fully qualified references avoids name collisions between files. It appends [StatementReview](validation/StatementReview.lean). It does not add the other companion results. To regenerate the file, give the script a fresh destination.

```sh
python3 validation/combine.py Rebuilt.lean
cmp Rebuilt.lean single/Erdos1183i.lean
```

Use the single-file copy separately. Importing the copy and the library together would define the same names twice. The file contains 123,634 lines. The two-thread macOS check used about 9.4 GB at peak, as reported by the operating system. Memory use varies with the platform. The modular build below lets Lake reuse earlier work on later runs.

## Rebuild with Lake

Use the project root after unpacking. The [toolchain](lean-toolchain) pins Lean 4.36.0. [Lake](lakefile.toml) and its [manifest](lake-manifest.json) pin Mathlib to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and specify its dependencies. The source archive contains no compiled objects, downloaded library code or host-specific filesystem paths.

The first command checks the release hashes before building. Neither the PDF nor the HTML reader is involved in elaboration. Python 3.9 or later and a working Lean installation with Lake are required for this sequence. Fetching missing dependencies and their caches needs network access. With the pinned dependencies already set up, the proof checks themselves work offline.

```sh
python3 validation/verify.py --integrity-only
lake exe cache get
lake build Erdos1183
lake env python3 validation/verify.py
```

The library entry point imports `Erdos1183.Universal`. To run the direct comparison without the Python driver, use `lake env lean validation/StatementReview.lean`. The additional files `Original.lean`, `Corollaries.lean`, `Paired.lean`, `Blocks.lean` and `Endpoints.lean` can each be checked directly the same way. Use the driver for `Intervals.lean`. It builds the required objects for `Paired.lean` and `Blocks.lean` first. The driver checks the exact 46 theorem names in the axiom reports and replays all local modules using Lean's kernel, starting with the external dependencies. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

For a separate replay from an empty kernel environment, including imported library declarations, run

```sh
lake env leanchecker -v --fresh Erdos1183.Universal
```

## Independent type checking

The [verification record](evidence/README.md) describes exactly which statements each test covers. The following commands export the transitive proof terms from the built modules, inspect the declarations and run additional checkers. They can take significant time and disk space. The first export is approximately 441 MB. The extended export includes the main statements and twenty-one companion statements. Both exports are generated locally from the sources.

```sh
lake env python3 validation/verify.py --skip-replay --export main --checker nanoda_bin --checker lean4lean
lake env python3 validation/verify.py --skip-replay --export extended --checker nanoda_bin --checker lean4lean
```

Here `--skip-replay` avoids repeating the local replay already included in the initial verification. Both commands still re-elaborate the companion files. The driver uses the executables beside the active Lean installation. If independent checkers are in another directory, supply `--bin DIR`. To generate and inspect an export alone, omit the `--checker` options. Outputs go into a new directory under `.lake/validation/` unless `--out DIR` specifies a fresh destination.

The combined source can also be checked through both independent programs. The following optional commands work from the package root in a POSIX shell. They put the object and the five-theorem export into a new temporary directory. The default project target is not needed.

```sh
out=$(mktemp -d)
lake env lean -j2 -R single -o "$out/Erdos1183i.olean" single/Erdos1183i.lean
lake env sh -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  exec "$(lean --print-prefix)/bin/leanexport" Erdos1183i -- \
    Erdos1183.erdos_1183.parts.i Erdos1183.explicit_order \
    Erdos1183.one_rank_colouring StatementReview.direct StatementReview.literal
' sh "$out" > "$out/single.ndjson"
python3 validation/inspect_export.py "$out/single.ndjson" \
  --need Erdos1183.erdos_1183.parts.i --need Erdos1183.explicit_order \
  --need Erdos1183.one_rank_colouring \
  --need StatementReview.direct --need StatementReview.literal
python3 validation/external.py nanoda_bin "$out/single.ndjson"
python3 validation/external.py lean4lean "$out/single.ndjson"
```

To repeat the small negative control, generate a valid export first. Work in a new temporary directory. The altered copy is deliberately ill-typed. The last command must fail with a declaration type mismatch.

```sh
tmp=$(mktemp -d)
prefix=$(lean --print-prefix)
lake env "$prefix/bin/leanexport" Erdos1183.Explicit -- Erdos1183.Explicit.zero > "$tmp/valid.ndjson"
python3 validation/inspect_export.py "$tmp/valid.ndjson" --need Erdos1183.Explicit.zero --invalid-copy "$tmp/invalid.ndjson"
python3 validation/external.py leanchecker-paranoid "$tmp/valid.ndjson"
python3 validation/external.py leanchecker-paranoid "$tmp/invalid.ndjson"
```

## Sources and scope

See the [1978 question on printed page 39](https://users.renyi.hu/~p_erdos/1978-36.pdf#page=11), [problem 1183](https://www.erdosproblems.com/1183), and the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/e0fc400b1cac0ea1fe28463a0f98848337c88849/FormalConjectures/ErdosProblems/1183.lean). The theorem answers the linear-growth question in [Question 9.3 of Bhattacharjee, Mandal and Bhattacharya](https://arxiv.org/pdf/2610.02833). For the paired statistic, [Uyar's Theorem 2](https://www.aliuyar.dev/papers/math/erdos-ulam-1183-monochromatic-sublattices.pdf) gives a common extended limit and its rank supremum. The rank bound here shows finiteness. The companion theorem gives one infinite word attaining that paired coefficient on every prefix up to the single shared endpoint. These statements concern the sum of two separately maximized families. The guide contains the remaining references and contributions statement.

Jacob Budnitz directed the research, selected the target, requested the literature review, parallel investigation and Lean verification, and set the editorial standards. OpenAI Codex and parallel AI assistants developed the arguments and formal proofs. Codex integrated and verified the work, compared sources and drafted the guide. Formal verification applies to the stated theorems. Human review of the exposition and priority assessment remains separate.

