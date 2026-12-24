The [colour-pool proof](https://github.com/orda-aska/solved-conjectures/blob/459e7e1de357099dc7e7a5e6db19cfecf0d27d22/results/bec-matched-triangle-factors/COLOUR-POOLS.md) gives a linear bound on the number of red colours at the exact Bollobás–Eldridge–Catlin gate, for every fixed quotient degree. This adds a different hypothesis to the matched-cluster results in #1397. The quotient can contain branching cycles or be an expander. The unrestricted conjecture remains open.

## What changes in the packing argument

Take integers $s\ge32$, $L\ge s+2$, $D\ge1$ and $A\ge16(D+1)$. Red has $Ls$ vertices, maximum degree at most $s$ and a proper colouring with $4(A+1)(D+1)k\le L$ for $k$ colours. Blue has $L$ clusters of size $s$, arbitrary interiors, quotient degree at most $D$ and at most $\lfloor(A-10)/2\rfloor$ external neighbours at each vertex. Then red and blue pack. Neither parity nor matching interfaces are required.

The [square-root argument](https://github.com/1337isnot1337/solved-conjectures/blob/d9d93e25cac5ba2cb484d1f7799dfd105f1ee61a/research/bec-square-root-red-chromatic-number.md) suggested passing the remainder of each colour to the next. Splitting the colours into equal pools first lets us choose the order by the actual red edge counts. Each transfer then costs at most eight blocks. We can assign every remaining position of a pool in one matching because the external degree controls both sides of its Hall test.

I also corrected two estimates. Each double-wide correction moves four columns to surviving donors. Each column already spends at least $s-1$ edges on a deleted class, which preserves the original loss bound. In the cycle proof the smaller core now has room for the last partly filled cycle even when the reserve fraction is very small. The landing-page repair remains separate in #1752.

## Other supplements and verifier repairs

- **Filipin–Fujita–Jurasić.** For odd $p>1$ and $n=(p^2-1)/8$, a triangular $D(n)$-quadruple containing $n,2n$ cannot have both other entries divisible by $p^2$. This gives non-extendibility for products of primes congruent to 3 or 5 modulo 8. The original proof now accounts for $(6,21)$ and two Taylor prefactors equal to 2.
- **Shifted Lonely Runner.** Exact perturbation profiles through $1/1000$ for Zehao Ma's 64- and 66-runner covers have seven and two affine pieces, respectively. The range update credits Callens, Ma and MV2. The 40 Lean certificates are unchanged.
- **Six-speed spectrum.** Empty input formerly produced four true flags. The field checker now validates prime and row counts, normalization, strict ordering and absence of witnesses. Tests reject six damaged manifests and fourteen malformed streams.
- **Conway–99.** The crossing argument gives at least 1,224 triangle pairs joined by two edges, with equality requiring 95 rook grids. It implies at least 210,510 induced hexagons and at most 978 triangular prisms. Existence and attainability remain open. The notes under `docs/` complement #1592.
- **Oravcová–Soták.** The supplement gives the exact multiple-colouring excess and sharp interval obstructions on the three exceptional families. The local reduction holds for $k\ge5$. The global application through eight still depends on R5–R8.
- **Agnostic VC.** For a fixed partial vote with common-Polish $F_\sigma$ disagreement sections the sharp simultaneous prefix is $kt+1$. The [subsequent Borel argument](https://github.com/1337isnot1337/solved-conjectures/blob/baf5183756629b06c26a3e3aa061f672f9e8d69e/research/steinke-zakynthinou-agnostic-vc/bounded-incidence.md) removes that topological hypothesis. The elementary proof here is pointwise in the vote.

## Local checks

Rebased onto `8b9b4119d`. The ranked table and Lean statuses are unchanged. The Brown–Mol threshold remains in #1668.

- The six added verification entry points gave byte-identical output in isolated, optimised and warnings-as-errors modes. The checks include four transfers at the edge budget, a 726-position tight Hall board, 583 small-index pairs, 25 exceptional distance sets, both runner profiles and all 2,097,152 labelled seven-vertex graphs.
- The six-speed driver replayed all 145 primes and 233,125 recorded producer rows in all three modes, recompiling the checker and rerunning the plane and leaf computations. The replay used cached enumeration output with a matching producer binary hash. A separate uncached run passed in ordinary isolated mode on the previous base. The six-speed files are identical on this rebase.
- README verification passed for 206 ranked entries. The documentation checks covered 2,223 files and the GitHub rendering check covered 29 changed Markdown files. All 16 documentation, 3 rendering and 13 site tests passed.
- Pandoc 3.8.3 built the catalogue and the site validator checked 1,393 pages, 255 results, 1,392 sitemap URLs and 75,157 MathML formulas.

These are written results with finite checks. The new packing argument had separate AI proof checks. No external refereeing or new Lean verification is claimed.
