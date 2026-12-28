# 35 CSS capacity gains

The [sealed collection](deliverable/README.md) contains 16 shortened codes and 19 coupled cyclic codes. Each beats the best eligible combination of the 8,910 board entries, nine earlier results and every other new code. All listed upper bounds received full credit.

* **Largest gain** at weight eight is `[[230,62,11]]` against 46 logical qubits, with score `3751/115`. Seven scores exceed 32. These are fixed-budget improvements. No absolute board record is claimed.

* **Weight six** improves to `[[115,10,9]]`, `[[164,10,13]]` and `[[186,12,13]]`. The best score is `338/31`, below `64/5`.

* **Further cuts** on the 126- and 158-qubit parents produced no distance-eight chain. All 81,680 single and double cuts had distance at most four and six respectively.

The [findings](deliverable/FINDINGS.md) give every comparison. The [audit](deliverable/results/audit.txt) reconciles both distances in all 35 codes. Both independent Python oracles matched in all three modes. C++ exclusions and witnesses replayed. Lean 4.37.1 checked commutation, ranks, basis proofs, weights and witnesses. The build and fresh kernel replay returned zero. Lower bounds are computational.

All three documents passed the strict duplicate and prose checks with zero warnings. The manifest verified 108 files. Its SHA-256 digest is `12816a7f3e0de837ee61e31822da8474ed5045796a68ffaccbda0331bbefe484`.
