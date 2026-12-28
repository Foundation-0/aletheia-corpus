# Three squares and a clique

**\(37 \le R(C_4,C_4,C_4,K_4) \le 48\).** The new colouring has 36 vertices. It raises the earlier local lower bound by one and the [DS1 revision 18 entry](https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf#page=64) by three. The upper bound is published.

A search through 27 December 2026 found no public bound of 37 or higher for this tuple. [Seven sources and search terms](deliverable/citations.json) document the comparison. One numerical entry improves.

- The deterministic C++17 replay reproduces the [matrix](deliverable/colouring.txt) byte for byte.
- All 530,145 square tests and 58,905 clique tests pass. Edge counts are 84, 84, 84 and 378.
- Two independent Python oracles pass in all three modes. Each run and the C++ checker reject ten mutations.

- Lean 4.37.1 imports only `Init`. The build with warnings as errors and the fresh check of `SquareClique` exit 0.
- The only dependencies reported are `propext`, `Classical.choice` and `Quot.sound`.
- All 16 manifest entries pass. The four Markdown files pass strict duplicate and prose checks with zero failures and zero warnings.

Joining copies in black gives \(R(C_4,C_4,C_4,K_{3r+1})\ge 36r+1\) for positive \(r\). Lean proves this family too. The [report](deliverable/REPORT.md) explains why the present black graph cannot accommodate a 37th vertex.

[Replay instructions](deliverable/README.md) | [Archive](square-clique-37.tar.gz)

Archive SHA-256
`04094f3a07577ab7d55140149be559607f476e8067c0c4ad16a97008f9590e37`
