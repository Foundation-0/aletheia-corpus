# Erdos #23 Odd-Girth-7 Dependency Map (commit 1b0c483, study directory `studies/erdos23-odd-girth-7-sharp/`)

## File SHA-256 (git blob content at 1b0c483)

| File | Lines | Bytes | SHA-256 |
|------|-------|-------|---------|
| Erdos23EndToEnd.lean | 2002 | 310890 | 3a87461138b740105b099a5ac89083c6e56f68656984534dbc79ed3c07a574ce |
| Erdos23Bounds.lean | 617 | 116162 | f5c7c41b8278f7d27827288d4ea730960403eb80b27c7ffc054ff72158704146 |
| verify_erdos23.py | 393 | 39329 | 0d0424f53ad7326e1adb3969262c1f77a599c69a2c670944fdde1793841a708b |
| REPORT_ERDOS23.md | 212 | 19301 | 62185bddfac20c285032972f1c01b83f2147326337210aa7f4db3342f7d4517a |

(Git blob ids: EndToEnd f6ab01f5, Bounds 7dbee450, verify 948a5f39, Report 76e58d2c.)

## Rule #5 node table

Legend: **K** = kernel-checked Lean declaration (Pure-Init, `leanchecker --fresh` RC=0); **P** = exact tested Python code (3x with `-I`); **W** = written proof.

| Node | Statement | Status |
|------|-----------|--------|
| Definitions `Simple`, `TriangleFree`, `isC5`, `C5Free`, `monoEdges`, `c7Blowup` | graph model on `Fin N`, Bool adjacency | K |
| `erdos_odd_girth_7_bipartization` (Theorem A) | simple, triangle-free, C5-free implies a 2-colouring with `49 * monoEdges <= N * N` | K |
| `c7_blowup_sharp` (A-sharpness) | balanced C7 blow-up on `7m` vertices attains `m^2 = N^2/49` | K |
| `erdos23_low_c5_bipartization` and `_ordered` (Theorem B, two versions) | `60000 * countC5 <= N^5` (ordered form `6000 * orderedC5`) implies `25 * monoEdges <= N * N` | K |
| `orderedC5_eq`, `orderedMonoPairs_eq` | factors 10 (cycles) and 2 (edges) | K |
| Sampling / flag-to-graph step, 127 and 279 colouring tables, Gram identities, Bernstein signs | certificate algebra feeding A and B | K (inside the same file) |
| Flag-SDP certificate generation (exact rationals) | produces the matrices used above | P, cross-checked against Lean tables by an independent audit |
| Order-6 SDP obstruction (why order-5 style certificates cannot give more) | negative result | P + W |
| Prior-art placement, Conj. 14.12 attribution | literature claim | W (provisional, see prior-art lock) |

## Rule #4 Atomic Certificate Boundary audit
- Theorems A, A-sharpness and B (both versions) are 100% end-to-end kernel-checked in Pure-`Init` Lean 4: no Mathlib, no `sorry`, no custom axiom, no `native_decide`, no `Lean.ofReduceBool`, no `Lean.trustCompiler`. Checked on Lean 4.36.0 and 4.37.1.
- Printed axiom dependencies are subsets of `propext`, `Classical.choice`, `Quot.sound`.
- The order-6 SDP obstruction is exact Python plus written proof. It is NOT kernel-checked and must not be presented as such.
- Boundary caveat from the audit: Lean proves exhaustive colouring coverage independently; it does not prove that the specific 127-entry list is the complete orbit list. The list was confirmed equal to Python's by independent enumeration.
- Open-problem boundary: Theorem A is the `k = 3` case of Furedi-Simonovits Conjecture 14.12 (attributed to Erdos). Erdos #23 (`k = 2`, triangle-free, `5n` vertices, `<= n^2`) remains open.
