import sys, pathlib
P=pathlib.Path(sys.argv[1])
def sub(name,pairs):
    t=(P/name).read_text()
    for a,b in pairs:
        if t.count(a)!=1: sys.exit(f"{name}: {t.count(a)} x {a[:70]}")
        t=t.replace(a,b)
    (P/name).write_text(t)
sub('FINDINGS.md',[
("This package proves exact statements about moving mass at least cost, about systems at rest and systems that are driven, and about the price of a precise clock. All numbers are fractions, and the Lean 4 kernel checked every proof. File and line refer to `lean/EqTransport/`. `J` is","This package proves exact statements about moving mass at least cost, about systems at rest or driven, and about the price of a precise clock. All numbers are fractions, and the Lean 4 kernel checked every proof. File and line refer to `lean/EqTransport/`.\n\n`J` is"),
("taking the cheapest pair first costs 10, the best plan 2","taking the cheapest pair first costs 10, another plan 2"),
("| Any graph with a cycle has rates that cannot be balanced: [[always_balanced_iff_acyclic]]","| \"Any graph is like a tree here.\" Every graph with a cycle has rates that cannot be balanced: [[always_balanced_iff_acyclic]]"),
("loses at least the moving cost, approaches rest by `1/(1 + lam t)` per step, and stands still","loses at least the moving cost, shrinks the distance to rest by `1/(1 + lam t)`, and stands still"),
("\"It holds for walks in steps.\" There the product can be at most `9/5`","\"It holds for walks in steps.\" For one such walk the product is at most `9/5`, even with entropy production in place of `S`"),
("Balance makes the response between any terminals symmetric; it never yields negative power, balanced or not","At balance the response between any terminals is symmetric. Balanced or not, its power is never negative"),
])
sub('README.md',[("some cycle runs one way, and dissipation is positive","some cycle has a preferred direction, and dissipation is positive")])
sub('EQUILIBRIUM_TRANSPORT_DISSIPATION_REPORT.md',[
("Two examples show why the length of the rotation matters. With costs","With costs"),
("one swap saves 8 ([[reroute_greedy_claim]]). With costs","one swap saves 8 ([[reroute_greedy_claim]]).\n\nLonger rotations matter. With costs"),
("have no map ([[split_forced]]). With three sources","have no map ([[split_forced]]).\n\nWith three sources"),
("in the opposite direction ([[kolmogorov]]). The theorem holds without connectedness. Triangles","in the opposite direction ([[kolmogorov]]). The network need not be connected.\n\nTriangles"),
("when a current flows ([[entropy_gt_dissipation]]). In the driven ring","when a current flows ([[entropy_gt_dissipation]]). Entropy production vanishes exactly at balance ([[entropy_zero_iff]]).\n\nIn the driven ring"),
(" ([[entropy_ring_claim]]). Entropy production vanishes exactly at balance ([[entropy_zero_iff]]).\n"," ([[entropy_ring_claim]]).\n"),
("with at most one cycle per edge that carries current ([[cycle_decomposition]]). In a steady","with at most one cycle per edge that carries current ([[cycle_decomposition]]).\n\nIn a steady"),
("For quadratic energies a solution in fractions exists for every step size and start ([[prox_exists]]), and the energy lost equals `|y-x|^2/t` plus half the curvature along the step ([[prox_identity]]).","\n\nFor a convex quadratic energy with matrix `Q`, a solution in fractions exists for every step size and start ([[prox_exists]]). The energy lost equals `|d|^2/t + d Q d / 2`, where `d = y - x` ([[prox_identity]])."),
("plus an explicit margin ([[prox_descent]]). Two orbits","plus an explicit margin ([[prox_descent]]). The step stands still iff the slope at `x` is zero ([[prox_halts_iff]]).\n\nTwo orbits"),
(" after `k` steps ([[prox_rate]]). The step stands still iff the slope at `x` is zero ([[prox_halts_iff]])."," after `k` steps ([[prox_rate]])."),
("size for each step ([[no_periodic_orbit]]). Around","size for each step ([[no_periodic_orbit]]).\n\nAround"),
("it moves on forever ([[descent_without_rest]]). The step equation","it moves on forever ([[descent_without_rest]]).\n\nThe step equation"),
("lowers the energy if `t < 2/L`, where `L` bounds the curvature ([[euler_strict]]). For a quadratic","lowers the energy if `0 < t < 2/L` and the slope at `x` is not zero, where `L` bounds the curvature ([[euler_strict]]).\n\nFor a quadratic"),
("has mean 0 ([[dissipation_does_not_buy_precision]]). The bound also","has mean 0 ([[dissipation_does_not_buy_precision]]).\n\nThe bound also"),
("([[respond_current]]). Hold `x`","([[respond_current]]).\n\nHold `x`"),
("until no net current leaves them; a solution exists for driven networks too","until no net current leaves them. In a connected network a solution exists, driven or not"),
("never negative, balanced or not ([[transport_power]]). With every state","never negative, balanced or not ([[transport_power]]).\n\nWith every state"),
("With two terminals the matrix is always symmetric","With two terminals in a connected network the matrix is always symmetric"),
("both ways ([[driven_but_reciprocal]]). Hiding one state `k` adds the flux through it to each entry, `-(f_ba + f_bk f_ka / sum_j f_kj)`, where `f_ij = p_i w_ij` ([[hide_one]]).","both ways ([[driven_but_reciprocal]]).\n\nLet `f_ij = p_i w_ij`. If one state `k` is hidden and all others are terminals, the entry for `a` and `b` is `-(f_ba + f_bk f_ka / sum_j f_kj)`: the direct flux and the flux through `k` ([[hide_one]])."),
("cannot occur alone for the reason that the fault forces a second one; for example, a jump","cannot occur alone, because the fault forces a second one. For example, a jump"),
("| Other constants | {constants} audited, none depends on a further axiom |","| Constants of the project, theorems included | {constants} audited, none depends on another axiom |"),
("300 problems with unequal masses against","300 problems with masses 1 to 3 against"),
("with certificates that two unrelated programs check. The attributions","with certificates that two independent programs check.\n\nThe attributions"),
("the cycle criterion of Kolmogorov, the cycle analysis of Schnakenberg, the implicit step","the cycle criterion of Kolmogorov and the cycle analysis of Schnakenberg.\n\nAlso known: the implicit step"),
])
