# Upper bounds for codes, 27 December 2026

The [study](deliverable/README.md) improves 67 upper bounds among 658 open entries. The 32 earlier improvements concern 31 distinct cells because both ends changed at (46,8,7). The search excluded those cells and three neighbours.

The [constant weight table](https://aeb.win.tue.nl/codes/Andw.html) accounts for 32. The other 35 are [binary](https://aeb.win.tue.nl/codes/binary-1.html), [ternary](https://aeb.win.tue.nl/codes/ternary-1.html), [quaternary](https://aeb.win.tue.nl/codes/quaternary-1.html) and [quinary](https://aeb.win.tue.nl/codes/5ary-1.html). Two downloads matched on every page.

[Earlier work](deliverable/RESULTS.md) gives 30 stronger and five equal unrestricted bounds. Priority beyond the sources checked remains open. No lower bound or optimum is claimed.

| Family | Parameters in the stated order and upper bound (table → proved) |
|:---|:---|
| $A(n,d,w)$ | (20,6,9) 1363→1359 · (20,6,10) 1420→1419 · (21,6,9) 2328→2314 · (22,6,9) 3736→3733 |
| $A(n,d,w)$ | (24,6,11) 14682→14677 · (24,6,12) 15906→15901 · (25,6,11) 24630→24586 · (25,6,12) 30587→30510 |
| $A(n,d,w)$ | (26,6,11) 42017→41446 · (26,6,13) 61174→61016 · (27,6,11) 66078→65756 · (28,6,11) 104230→102987 |
| $A(n,d,w)$ | (24,10,10) 170→169 · (25,10,9) 157→154 · (25,10,10) 262→261 · (28,10,13) 2438→2435 |
| $A(n,d,w)$ | (29,12,10) 126→125 · (29,12,11) 197→196 · (29,12,12) 298→297 · (30,12,10) 159→155 |
| $A(n,d,w)$ | (30,12,11) 268→266 · (30,12,12) 492→490 · (31,12,10) 197→194 · (31,12,11) 380→379 |
| $A(n,d,w)$ | (32,12,10) 245→240 · (32,12,11) 573→564 · (32,12,14) 2140→2139 · (32,12,15) 2511→2509 |
| $A(n,d,w)$ | (32,12,16) 2652→2651 |
| $A(n,d,w)$ | (31,14,14) 167→165 · (31,14,15) 183→182 · (32,14,13) 183→181 |
| $A_{2}(n,d)$ | (18,4) 6551→6550 · (19,4) 13102→13100 |
| $A_{3}(n,d)$ | (9,3) 937→924 · (10,3) 2808→2772 · (11,3) 7029→7004 · (12,5) 1557→1549 · (14,3) 153527→153434 |
| $A_{3}(n,d)$ | (14,8) 237→235 · (15,3) 434815→434719 · (16,5) 77217→77198 · (16,9) 451→449 |
| $A_{4}(n,d)$ | (6,3) 176→173 · (7,3) 596→587 · (8,3) 2340→2254 · (8,4) 596→587 · (9,3) 9344→9016 |
| $A_{4}(n,d)$ | (9,4) 2314→2254 · (10,3) 30427→30262 · (11,3) 109226→108516 · (11,4) 30427→30262 · (11,5) 6241→6225 |
| $A_{4}(n,d)$ | (12,3) 419430→416591 · (12,4) 109226→108516 · (12,5) 20852→20784 · (12,8) 240→235 |
| $A_{5}(n,d)$ | (7,3) 2291→2242 · (8,3) 9672→9596 · (8,4) 2291→2242 · (9,3) 44642→43598 · (9,4) 9672→9596 |
| $A_{5}(n,d)$ | (10,3) 217013→210100 · (10,4) 44642→43598 · (11,3) 1085053→1050500 · (11,4) 217013→210100 · (11,5) 44379→43598 |

* Lean 4.37.1 with Init alone passed `lake build --wfail` and seven fresh kernel replays with RC=0. The audit covers 67 bounds and 60 supporting theorems. Each bound uses only `propext`, `Classical.choice` and `Quot.sound`. Peak sampled group memory was 933,896 KiB.

* Independent C++17 at `-O3` and Python in `-I -B`, `-I -O -B` and `-I -B -W error` modes agreed byte for byte. All four rejected all 16 corruptions. The checks passed again after extraction.

* The strict `verify_apros_gate.py` check with duplicate detection returned zero failures and zero warnings on all four study documents. All 35 files passed SHA256 verification in place and after extraction.

* SHA256 of `SHA256SUMS` is `5bd15f53afe75707d4c8040cbf3aa3c278e123708940b6b064738930c9691f74`.
* SHA256 of [the archive](deliverable.tar.gz) is `356c9065cdc2b3e09bd0efd189b37b730e65f2f859caff00ef1bbe4f40eb89b9`.
