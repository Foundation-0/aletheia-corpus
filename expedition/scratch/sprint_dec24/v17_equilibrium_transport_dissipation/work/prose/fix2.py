import sys, pathlib
P=pathlib.Path(sys.argv[1])
def sub(name,pairs):
    t=(P/name).read_text()
    for a,b in pairs:
        if t.count(a)!=1: sys.exit(f"{name}: {t.count(a)} x {a[:70]}")
        t=t.replace(a,b)
    (P/name).write_text(t)
sub('FINDINGS.md',[
("One source and two needy targets admit no map: [[split_forced]]","A map sends each source to one target; with one source and two targets that need mass there is none: [[split_forced]]"),
("| even ring: `S = 0`; driven ring: `S = 2/3` |","| ring of three states with weights `1/6, 1/3, 1/2`: `S = 0` ([[steady_even_claim]]); driven ring, rate 2 one way and 1 back: `S = 2/3` ([[steady_ring_claim]]) |"),
("diverges at `7/10`: [[explicit_wall_claim]]","diverges at `7/10`: [[explicit_below_claim]], [[explicit_wall_claim]], [[explicit_beyond_claim]]"),
("Every flow splits into gradient and circulation at right angles","On a connected graph every flow splits into gradient and circulation at right angles"),
("driven ring: 2 counting all edges, 6 counting one ([[precision_turns_claim]])","driven ring: 2 counting all edges, 6 counting one: [[precision_turns_claim]], [[precision_one_edge_claim]]"),
])
sub('EQUILIBRIUM_TRANSPORT_DISSIPATION_REPORT.md',[
("([[prox_iff]]). \n","([[prox_iff]]).\n"),
("entropy production, whose value is `ln 2`, between","entropy production, which is `ln 2` in ordinary notation, between"),
("Conversely, a graph on which all positive rates can be balanced has no cycle","Conversely, if every choice of positive rates on a graph can be balanced, the graph has no cycle"),
("([[gradient_iff_fundamental]]). A flow is","([[gradient_iff_fundamental]]).\n\nA flow is"),
("{swaps} of 2400 assignments","{swaps} of 2,400 assignments"),
])
