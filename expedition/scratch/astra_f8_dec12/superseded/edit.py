from pathlib import Path
root=Path("results/bec-matched-triangle-factors")
def sub(file,pairs):
    p=Path(file)
    t=p.read_text()
    for a,b in pairs:
        if a not in t: raise ValueError(a)
        t=t.replace(a,b)
    p.write_text(t)
sub(root/'COLOUR-POOLS.md',[
("put $`A=128(D+1)`$","let $`A\\ge16(D+1)`$ be an integer"),
("A/4","\\lfloor(A-10)/2\\rfloor"),("a\\ge A/2","a\\ge A-10"),("as-As/4","as-(A-10)s/2"),
("8A^2s","3A^2s"),("s/(8A)`$ other","s/(3A)`$ other"),
("the minimum degree is at least $`m-1-s/(8A)\\ge m/2`$.", "we have $`m-1>2s/(3A)`$. The minimum degree is therefore at least $`m-1-s/(3A)>(m-1)/2`$, hence at least $`m/2`$ by integrality."),
("A-33","A-9"),("A-34","A-10"),("32s","8s"),("8A^2}{A-10}<12A","3A^2}{A-10}\\le\\frac{48A}{11}"),
("at most 32 nonempty","at most eight nonempty"),("s/32\\rceil\\le s/16","s/8\\rceil\\le 5s/32"),
("excludes fewer than $`3As/4","excludes at most $`15As/22"),
("leaving more than $s$ eligible fillers since $`A\\ge256`$.","leaving at least $`(7A/22-9)s\\ge13s/11`$ eligible fillers since $`A\\ge32`$."),
("(A-10)s\\ge As/2","(A-10)s"),("+32m","+8m"),("32L","8L"),("=\\frac{L}{2(D+1)}.","\\le\\frac{3L}{4(D+1)}."),
("for fixed $D$.","for fixed $D$ by taking $`A=16(D+1)`$."),
])
sub(root/'CUTS.md',[
("All four possible insertions into surviving donors are paid for by the same 48-pair global loss bound.", "A double-wide correction puts four vertices into surviving donors, two per donor. The shared-narrow correction puts two into one donor. In either case every inserted vertex has at least $`s-1`$ red neighbours in a class removed with its triangle. The wide columns spend these edges at the centre and the narrow rows at the leaves. Thus even two double-wide corrections add at most eight red positions between survivors. This is at most $`4s`$, so the same 48-pair loss bound applies."),
("Among survivors at most twelve vertices were inserted into donors: four per near-universal hub and two per subsequent mixed triangle.", "At most two rotations insert four vertices each into surviving donors. The subsequent two triangles can insert up to eight more vertices, but as above those eight contribute at most eight new red positions between survivors. The total gain is at most $`8s+8\\le12s`$."),
])
sub(root/'CYCLE-FACTORS.md',[
("Use the same two-type coloring, taking $`\\beta=\\min(10^{-6},\\xi/1000)`$, and choose", "Use the same two-type coloring. If at least half the booking reserve comes from lengths at least eight, take $`\\beta=\\min(10^{-6},\\xi/24)`$. Otherwise take $`\\beta=\\min(10^{-6},\\xi/1000)`$. Choose"),
("The class volume is at least $`\\xi L/2`$ and is enough in each stage", "Here the last partly filled cycle on one side can cost as many as $`\\sigma s`$ classes. With this choice of cutoff, $`\\sigma s\\le(24/100)\\beta L`$, so even the smaller genuine core can absorb its padding in addition to $`8\\tau L`$ classes for paths. In the dominant case $`8(\\beta+\\tau)L+2\\sigma s<\\xi L/2`$ for sufficiently small $`\\tau`$. The class volume is at least $`\\xi L/2`$ and is enough in each stage")
])
sub(root/'README.md',[("- [Sources, priority", "- [Arbitrary quotients under a linear red colour bound](COLOUR-POOLS.md). The proof also allows bounded external degree in place of matching interfaces.\n- [Sources, priority")])
sub('README.md',[("The unrestricted conjecture remains open. Written self-audit only.", "A [linear bound on the number of red colours](results/bec-matched-triangle-factors/COLOUR-POOLS.md) allows arbitrary bounded-degree quotients. The unrestricted conjecture remains open. Written proofs.")])
sub('CONTENTS.md',[("The unrestricted conjecture remains open. [Proofs and audit](results/bec-matched-triangle-factors/). No independent review or Lean formalization.", "The [colour-pool theorem](results/bec-matched-triangle-factors/COLOUR-POOLS.md) covers every quotient of maximum degree $D$ when $`A\\ge16(D+1)`$, the red colour count is at most $`L/(4(A+1)(D+1))`$ and blue external degrees are at most $`\\lfloor(A-10)/2\\rfloor`$, for $`s\\ge32`$, $`L\\ge s+2`$ and $`D\\ge1`$. [Proofs and audit](results/bec-matched-triangle-factors/). Written partial results without Lean verification. Unrestricted BEC remains open.")])
sub('docs/lean-status.md',[("No independent review. Unrestricted BEC remains open.", "Those proofs have author self-audits. The [colour-pool extension](../results/bec-matched-triangle-factors/COLOUR-POOLS.md) has a written proof and finite checks. None has Lean verification. Unrestricted BEC remains open.")])
sub('docs/verification.md',[("## Bollobás–Eldridge–Catlin matched clusters (partial results)\n", "## Bollobás–Eldridge–Catlin matched clusters (partial results)\n\nFor the [linear colour bound](../results/bec-matched-triangle-factors/COLOUR-POOLS.md), run `python3 results/bec-matched-triangle-factors/check_pools.py`. This checks finite boundary cases of the remainder transfer and the Hall step. The general proof is written.\n")])
sub('HISTORY.md',[("## 12 December 2026 — Conway–99 crossing", "## 12 December 2026 — Colour classes and arbitrary cluster quotients\n\nThe [colour-pool argument](results/bec-matched-triangle-factors/COLOUR-POOLS.md) allows a linear number of red colours for every fixed quotient degree and also permits nonmatching interfaces. The [sparse-cut ledger](results/bec-matched-triangle-factors/CUTS.md) now charges the residual degree of each exchanged column. The [cycle proof](results/bec-matched-triangle-factors/CYCLE-FACTORS.md) reserves room on the smaller side for the last partly filled cycle.\n\n## 12 December 2026 — Conway–99 crossing")])
sub('.github/workflows/verify.yml',[("      - name: Verify the Oravcová", "      - name: Check colour-pool packing bounds and matching witnesses\n        run: python3 results/bec-matched-triangle-factors/check_pools.py\n      - name: Verify the Oravcová")])

