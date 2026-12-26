## Search details

The search works with nondecreasing triples of states. A triple of edge entries
determines an arc s -> t whenever the three words are compatible. Given x,y,
the possible z are precisely (x & y) | b for b a submask of 32767 ^ (x | y).
Each edge entry is a separate object, even if the same word occurs on another
edge. Identical triples of entries impose no constraint. For all others a
diagonal destination is treated as a forbidden sink.

The variable r_s is 1 when orbit s belongs to the relation. Seed 000,001,111
and all diagonals at 1 and set 011 to zero. For a compatible nontrivial triple
with distinct entries forming the set E, require

    sum(x_e for e in E) + r_s - r_t <= len(E),

taking r_t=0 for the forbidden sink and x_e=1 for each selected entry.
This linearises the conditional relation without approximating the triple
test. Even if two entries coincide the remaining two-entry constraint is
enforced. Solve jointly for r and x, then discard the proposed r and rebuild
the least reachable relation under the surviving words.

The objective for x is the linearisation of rho^(1/15) about the current
matrix, with entry weights 10^12 rho^(1/15) l_i r_j/(15 rho l^T r)
for positive left and right Perron vectors on the recurrent component.
Approximate weights are used only for discovery. To keep the integer programs
small, first take a greedy matching of entry-disjoint witnesses for each
existing arc. Use the sum of the integer parts of their minimum weights as
a deletion cost estimate. On arcs of cost at least 1000, fix reachable
orbits and orbits leading to the forbidden sink by propagation in opposite
directions. The others can be free. Next scan every 15-bit entry on the
active states. A candidate can be ruled out for this search if the analogous
disjoint cost of its unconditional conflicts with the current entries exceeds
min(C, B + F h), where h is its weight. These restrictions only select a
neighbourhood. There is no claim of optimality. HiGHS 1.16.1 was run with a
single thread, random seed 42, warm starting from the current relation and
entries. The exact rate and validity checks are independent of the heuristic.

| Round | B | F | C | time limit (s) | other choices |
|---|---:|---:|---:|---:|---|
| first | 500 | 1 | 500000 | 30 | all ten states |
| second | 2000 | 2 | 1500000 | 25 | keep entries of weight above 10000000 |
| third, fourth, fifth | 2000 | 2 | 1500000 | 15 each | same, no additions incident to 5 |
| short | | | | | remove all entries incident to unreachable 9 |
| hi | 4000 | 4 | 190000000 | 50 | active states 0,1,2,3,4,6,7,8 |
| hi2, hi3 | 4000 | 4 | 190000000 | 20 each | same |

State 5 lost all outgoing edges in round two. The Perron root is unchanged
on deleting its remaining incoming edges, which disappeared by round three.
State 9 lost all incoming edges in round five. In .eight files 5 and 9 are
removed and 6,7,8 are renumbered as 5,6,7. The two unused labels are retained
in .aut files for consistent indexing, so ignore all-diagonal check failures
on unused labels in those intermediate files. The final .eight version must
pass the full diagonal check.

The hi3.eight candidate is especially simple to describe directly. Keep
the states 0,1,2,3,4,6,7,8 in that order. The final 353 ordered triples are
exactly the restriction of the original 709 to these states. The restriction
of the original automaton contains 2758 edge entries. Remove 329 of these,
then add 375, giving 2804 entries across 35 edges. This leaves both outgoing
lists of state 1 and all original lists of state 2 unchanged. State 3 now has
174 and 93 returns to 0 and 1 respectively, up from 150 and 71. Even though
the final relation admits this direct description, the intermediate relations
do not. For example the first round opens the orbit of (3,6,8), outside the
original largest valid relation.

The subsequent insertion pass restores one original entry and inserts
seven others. The resulting eight-state core has 2,812 entries. The seven
state extensions can be reproduced with `sh extend.sh` from a working copy
of this directory using GNU C++17 and Python 3. The final comparison uses
the sorted canonical edge lists. Ties in the heuristic depend on the C++
library. See `exchanges.txt` and `extensions.txt` for the recorded outputs.

The binary program is retained for reference. Compile change.cpp with
encode.h, set AUT to the input file, and supply a file named sens of rows
i, j and the unscaled weight separated by whitespace. The upstream
rel49.py option --sens writes this format. The arguments are 0 1000 0 B F 0 C.
SKIP5=1 and SKIP9=1 disable incident additions. solve.py accepts a time
limit and an optional fixed-weight threshold. Its inputs are items.txt
and constraints.txt. The auxiliary closure.py converts the selected list
to an automaton and takes a table of edge counts as its optional third
argument. The time-limited solver is for discovery only. The final proof
uses exclusively the files under teorth_c49a.
