# Lean formalization scope: four-vertex routing fact only

[FarzanAhmedHossain](https://github.com/FarzanAhmedHossain) contributed the Lean proof with Claude Sonnet 5.6 in [PR #2882](https://github.com/1337isnot1337/solved-conjectures/pull/2882). The [Lean audit and kernel replay](https://github.com/1337isnot1337/solved-conjectures/pull/2882/checks) passed before the merge.

This file records a **partial** formalization. It covers one self-contained component
theorem, the "four-vertex fact" of Section 3 of the [README](README.md). The
headline asymptotic $`\Delta_{\min}^p(n)=4n/9+O(1)`$, the four-hub bound $`n/2+3`$, the
lower bounds, the finite price certificate and the half-integral routing result are
**not formalized**. The Lean files define neither planar graphs nor path-pairable graphs.

## Formalized

The theorem `PlanarPathPairableFourRouting.four_vertex_routing`, in
[`lean/Conjectures/PlanarPathPairableRoutingMain.lean`](../../lean/Conjectures/PlanarPathPairableRoutingMain.lean).
Supply `S` and demand `D` are symmetric, zero-diagonal multiplicity matrices on
`Fin 4` (loopless multigraphs on four vertices). Assume that for every cut `X` the
demand weight across `X` is at most the supply weight across `X`, and that every vertex
has even combined supply-plus-demand degree. Then there is a finite list of simple
paths (no repeated vertex, at least two vertices) such that, for each pair `a < b`,
exactly `D a b` paths join `a` and `b`, and each edge `{u, v}` is used by the paths
at most `S u v` times in total. A path is a list of vertices, and a use in either direction
counts. Parallel edges are counted, not named, so the last bound says that distinct
copies of each edge can be assigned to the paths.

This is the statement proved in Section 3 of the README (integral routing on four hubs),
with the paths taken simple, which is the form obtained after erasing cycles.

The Lean proof is not the README's case analysis. It inducts on the total demand: a
one-step lemma (`coreStep`, proved by `omega`) shows that, when a demand `ab` is
positive, one of the five paths `ab`, `acb`, `adb`, `acdb`, `adcb` can be removed from
supply and demand while preserving the cut and parity conditions. The README
proof splits into cases by the support of the demand instead.

Credit: the written proof in Section 3 is from Cinna Davis's project. The fact itself is
known. It is the case of a four-vertex supply graph in a 1985 theorem of Lomonosov: if all
demands join pairs among four vertices and every combined supply-plus-demand degree is
even, the cut condition is sufficient for an integral multiflow in any undirected graph
([Naves and Sebő, Theorem 19](https://hal.science/hal-00313948/document#page=16)).
[Seymour's theorem on four-terminus flows](https://doi.org/10.1002/net.3230100108) is the
version for real-valued flows, without the parity condition.

## Not formalized

- The headline theorem and every statement about maximum degree of path-pairable planar graphs.
- The four-hub graph construction and the $n/2+3$ (or $n/2+1$) upper bound,
  including the probabilistic choice of assignments and the variance argument of Section 2.
- The reduction of a pairing on the four-hub graph to a supply and demand instance (Section 1)
  and the expansion of the hub routes into edge-disjoint paths of that graph (last paragraph
  of Section 3). The Lean theorem is about abstract multigraphs on four vertices.
- The lower bound, structure theorem, square-metric argument and five-hub constructions.
- The half-integral routing result and its finite computation.
- Planarity of any graph.

## Checks

Built with `lake build Conjectures.PlanarPathPairableRoutingMain` on the pinned
toolchain; the files compile with `-DwarningAsError=true`. `#print axioms` reports only
`propext`, `Classical.choice` and `Quot.sound`. A keyword grep for placeholders, native computation, new axioms and unchecked-code escapes finds nothing in the Lean files. The modules are `PlanarPathPairableRoutingCore`,
`...Defs`, `...StepsA`, `...StepsB` and `...Main`. The root file `lean/Conjectures.lean` imports `...Main`, which imports the other four directly or indirectly.
