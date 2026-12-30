"""Prepare public notes and bodies, encoding the planar decomposition in the note."""

import json, math, sys, shutil
from fractions import Fraction
from pathlib import Path


def read(p):
    return json.loads(Path(p).read_text())


parents = read("puncture/provenance.json")
peers = {
    "47-5-5": "With at most 47 sites, check weight at most five and distance at least five, the previous CSS maximum was four logical qubits in `codes/30-4-5.json`. This block encodes five. The six-logical-qubit parent `codes/48-6-5.json` needs one more site.",
    "55-7-5": "At distance five with check weight at most five, this increases the CSS maximum through 55 sites from six logical qubits in `codes/48-6-5.json` to seven. It improves both length and dimension over `codes/67-6-5.json`.",
    "62-9-5": "This increases the CSS maximum through 62 sites from eight logical qubits in `codes/56-8-5.json` to nine at distance five with check weight at most five. It uses three fewer sites than the single-layer `codes/65-9-5.json`, with a bilayer layout.",
    "79-16-7": "With at most 79 sites, check weight at most seven and distance at least seven, this increases the prior CSS maximum from 14 in `codes/70-14-7-b.json` to 16. The prior bilayer maximum was 12 in `codes/56-12-7.json`.",
    "53-7-7": "At most 53 sites, distance at least seven and check weight at most seven, the previous CSS maximum was six logical qubits in `codes/42-6-7.json`. This block encodes seven. The eight-logical-qubit parent `codes/54-8-7.json` uses an additional site.",
    "111-6-8": "Relative to `codes/112-6-8.json`, the block is one site shorter at the same dimension, distance and maximum check weight. With at most 111 sites and check weight at most five, the previous CSS maximum at distance eight or better was four logical qubits in `codes/60-4-8.json`.",
    "94-6-7": "The block saves two sites relative to `codes/96-6-7.json` and three relative to `codes/97-6-7.json`. Both encode six logical qubits at distance seven with maximum check weight five.",
    "44-2-8": "The single-layer CSS entry `codes/64-2-8.json` uses 20 more data sites and lighter checks. This code improves on `codes/56-2-8.json` in both length and locality class at the same dimension, distance and maximum check weight. The shorter `codes/40-2-8.json` belongs to the bilayer class.",
    "34-2-7-b": "The check diameter falls from about 5.831 in `codes/34-2-7.json` to 4, moving from the bilayer class to the single-layer class. The codes have different stabilizer weight enumerators. At distance seven this also improves both length and dimension over `codes/37-1-7.json`.",
    "79-15-6": "At most 79 data qubits, distance at least six and check weight at most six, the prior CSS maximum was 14 logical qubits in `codes/70-14-6.json`. Compared with `codes/82-14-6.json` this saves three data qubits, adds one logical qubit and reduces the maximum check weight by one.",
    "55-9-6": "This encodes nine logical qubits with five fewer data qubits than `codes/60-8-6.json`, which encodes eight at the same distance and maximum check weight. The maximum with at most 55 sites was eight in `codes/48-8-6-b.json` at these distance and weight thresholds.",
    "89-18-6": "At the same length and distance as `codes/89-17-6.json`, this increases the dimension from 17 to 18 and reduces the maximum check weight from seven to six. With at most 89 sites, distance at least six and check weight at most six the previous CSS maximum was 17 in `codes/80-17-6.json`.",
}
for s in sys.argv[1:]:
    sub = Path(".runs", s)
    r = Path("receipts", s)
    code = read(sub / "codes" / (s + ".json"))
    a = read("routing/" + s + ".json")
    n, k, d = map(int, s.split("-")[:3])
    score = Fraction(k * d * d, n)
    rows = code["checks"]["X"] + code["checks"]["Z"]
    w = max(map(len, rows))
    g = a["flags"]
    t = len(a["schedule"])
    rho = code["locality"]["interaction_radius"]
    rx = len(code["checks"]["X"])
    rz = len(rows) - rx
    L = "single-layer" if code["locality"]["layers"] == 1 else "bilayer"
    desc = code["provenance"]["construction"]
    wire = {tuple(e): str(i) for i, plane in enumerate(a["edges"]) for e in plane}
    enc = ["".join(wire[i, q] for q in row) for i, row in enumerate(rows)]
    mask = "\n".join(" ".join(enc[j : j + 10]) for j in range(0, len(rows), 10))
    cword = {1:"one flag",2:"two flags",3:"three flags"}[g]
    if g == 2:
        search = "I searched two-block group algebra codes, then optimized triangular lattice layouts by swapping sites and minimizing violations of the diameter bound. I kept a basis of translated checks on each side. The cyclic family admits a direct schedule."
        dead = "Bracketing six data gates with a single flag can leave a three-site error after two faults. Even with two flags, a triple that flips just one flag could pair with a faulty flag readout. The schedule below places the middle cut under both flags."
        if n == 34:
            search += " The coarse signature also matched `codes/34-2-7.json`. The complete weight-six row-space hypergraphs are inequivalent in either orientation. Counting all Pauli stabilizers of weight eight gives 255 here and 187 there. To reproduce the count, generate every word in each row space, keep supports of size at most eight, then count ordered X and Z pairs whose union has size eight."
        recipe = (
            desc
            + """

Label the blocks L and R, with arithmetic modulo half the block length. For shift sets A and B as listed above, X at j uses L(j+A) and R(j+B). Z at j uses L(j-B) and R(j-A). For X, visit L(j) first, the four R sites in increasing order of the B offsets, then L(j+1). For Z, visit R(j-1), the four L sites with the B offsets in reverse order, then R(j). Each A,B overlap contributes even transfer because the two comparisons have the same orientation.

Number the six data couplings 1 through 6. Flag F couples before 1 and after 4. Flag G couples after 2 and after 6. Thus the schedule is F 1 2 G 3 4 F 5 6 G. These ten slots attain the degree bound of this extraction gadget."""
        )
    else:
        rec = parents[s]
        if "collapse" in rec:
            search = "I tested contractions of pairs of sites in nine parent codes. I screened the resulting checks by rank, weight and low-weight syndrome collisions. I stopped at the first successful contraction of this parent."
            recipe = """Start from `codes/112-6-8.json`. Keep X rows in file order. Sort the Z rows by increasing support bitmask, with bit zero least significant. In each X row containing 56, toggle membership of 0. Retain only Z rows containing both sites or neither. Remove site 56, decrement larger indices and keep the first independent rows in each list. Pairings are preserved because each surviving Z row had equal coefficients at 0 and 56."""
            dead = "In the parent, every site belongs to a weight-eight logical in each basis. This made deleting a site on its own a poor starting point. The contraction changes which logical supports can shrink."
        else:
            search = "I screened sparse punctures on both CSS sides, using binary elimination for ranks and equal-syndrome searches for light logicals. The screen tested whether low-weight commuting checks could remove the remaining short logicals without losing too much dimension."
            recipe = (
                desc
                + """ In each move delete the indicated qubit from that side, discard opposite rows meeting it, decrement larger qubit labels and keep the first independent rows in file order on each side. Indices are zero based and refer to the current block."""
            )
            for side in "XZ":
                if rec["add"][side]:
                    recipe += (
                        " Append these "
                        + side
                        + " rows in the final indexing.\n\n"
                        + "\n".join("- `" + str(row) + "`" for row in rec["add"][side])
                    )
            dead = (
                "A first puncture left a 95-site candidate. An opposite-side puncture saved a further site without losing a logical qubit."
                if n == 94
                else "The puncture alone left short logicals. Adding every short logical as a stabilizer can cost unnecessary dimension. The repair uses a small set of checks that detect short operators."
            )
        if w == 6:
            search += " In the schedule SAT problem I excluded consecutive triples that can combine with up to three data errors to make a logical. I also excluded incompatible pairs of triples."
    if g == 3:
        search+=" I searched interleavings of three paired flag couplings and seven data couplings. Each cut three or four data gates from another cut needs a disjoint set of flag syndromes, including the effect of independent flag readout faults. The SAT schedule also enforces even X to Z transfer parity."
        recipe+="\n\nRead the slot order from the first syndrome cycle in either memory. The three flags of each check have consecutive indices after the check ancillas, with X rows first. Every weight-seven row has thirteen couplings and attains the degree bound for this gadget."
    if s=="55-7-5":
        search+=" SAT placed both flag couplings within seven slots despite a site of degree six. The first flag coupling may follow the first data coupling, and the last may precede the final data coupling."
    elif w == 5:
        search += " Each check needs at most five data CNOTs. Edge scheduling with even X to Z transfer parity gave five data slots. Two more slots bracket the data couplings with flags."
    if g == 1:
        recipe += "\n\nUse the first cycle of the Stim files as the schedule. The X ancillas control CNOTs to the data and their flags. The Z ancillas receive CNOTs from the data and their flags. Each flag is measured in the complementary basis to its check."
    note = f"""# [[{n},{k},{d}]] CSS code with {t} CNOT slots

## Direction & hypothesis

I targeted the {L} CSS frontier with maximum check weight {w}. {peers[s]}

## What was searched

{search}

## Evidence trail

The binary ranks are {rx} and {rz}. Weight {d} survived 2,000,000 accelerated trials per side. The code JSON records witnessed upper bounds. The companion certificate proves the two lower bounds by excluding lighter logicals. Run `python verify/replay_proofs.py {s}` to regenerate and check the refutations.

Both {d}-round memories use {cword} per check. Flipping the final data readouts on the opposite logical witness gives the circuit upper bound {d}. The circuit fields record these witnesses. For a local lower-bound check, XOR the protected detectors over time per check and the flag detectors per flag, retaining all observable bits of each undecomposed Stim error. For each check enumerate the XOR span of its flagged signatures with minimum fault counts. When flags cancel, replace the resulting action by data errors of no greater cost whenever possible. {"The residual cases are cost-two triples. At most two fit below distance six. Compare every single triple with up to three additional data errors and every pair with up to one. No zero syndrome with nonzero logical action survives." if w == 6 and g == 1 else "Every zero-flag action has such a replacement, so the code lower bound applies."}

## Dead ends

{dead}

## Tools

GPT-6 with Codex on CPUs. I used the QEC Challenge verifier, Stim 1.16.0, binary elimination, SAT, Kissat, drat-trim and NetworkX planarity checks.

## Reproduction

{recipe}

### Wiring

The {L} data layout has maximum check diameter {rho:.9g}. Use one ancilla per check and {cword} per ancilla, for {n + (1 + g) * len(rows)} physical qubits. The two routing graphs are abstract planar graphs with shared vertices. Flag edges are leaves in graph 0. The words below give one bit per data incidence in JSON order, all X rows then all Z rows. Bit 0 assigns an edge to graph 0 and bit 1 to graph 1. A planarity test on each graph verifies the split.

```
{mask}
```
"""
    if len(a["edges"])==3:
        note=note.replace("The two routing graphs","The three routing graphs").replace("one bit per","one digit per").replace("Bit 0 assigns an edge to graph 0 and bit 1 to graph 1.","Digits 0, 1 and 2 assign edges to the corresponding graphs. This is an upper bound on the number of planes.")
    (sub / "notes" / (s + ".md")).write_text(note)
    body = f"""## Code submission

This [[{n},{k},{d}]] CSS code fits the {L} class. Its maximum check weight is {w} and its score is {score} (about {float(score):.4f}).

{desc} The two memory experiments use {t} CNOT slots per round for {d} rounds, with {cword} per check. The routing split and reconstruction are in `notes/{s}.md`.

The code and memory fields record witness-backed upper bounds of {d} on both sides. The companion SAT certificate proves both code lower bounds. To replay it, run `python verify/replay_proofs.py {s}`.

### Checklist

- [x] One code with construction and provenance
- [x] Canonical code JSON and witnesses in both bases
- [x] Local checks of the code and both memory circuits
- [x] Existing entries and possible equivalents reviewed

### What frontier does this advance?

{peers[s]}
"""
    Path("drafts", s + ".md").write_text(body)
    for folder in ("notes", "codes", "certs"):
        ext = ".md" if folder == "notes" else ".json"
        shutil.copyfile(sub / folder / (s + ext), Path(folder, s + ext))
    shutil.copytree(sub / "circuits" / s, Path("circuits", s), dirs_exist_ok=True)
    print(s, len(note), len(body))
