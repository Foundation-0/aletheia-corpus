# Four cyclic CSS lifts beyond the Gross score

**The strongest weight-6 result is [[288,48,11]].** It encodes four times as many logical qubits as the 288-qubit BB reference, at distance 11 versus 18. Its data score is 20.17 versus 13.50. Its check graph has thickness two, and six parallel CNOT layers suffice for ideal extraction. That compact circuit loses distance. A separate eight-layer circuit preserves distance 11 and costs 1,968 qubits.

**The main engineering constraint is the gap between data efficiency and noisy memory performance.** At 2% independent X and Z noise with perfect checks, the 288-qubit lift had 223 failing blocks in 100,000 trials versus 695 for Gross. With three rounds of noisy compact extraction at 0.2% per component, it had 231 failures in 5,000 trials versus 47 for Gross. The experiment supports a data-code improvement and shows a circuit-level disadvantage.

## Results and scope

P denotes the sparse 5 by 12 template and Q the dense 3 by 8 template. The number is the cyclic lift period. All four use known pair-partition constructions. The contribution is the specific period and shift assignments, distance proofs, layouts and extraction schedules. The search does not establish a new general construction theorem.

| Code | Exact [[n,k,d]] | k/n | kd²/n | w | Data degree | Girth X/Z | Thickness | Compact CX depth | Compact qubits | Compact circuit d |
|---|---|---:|---:|---:|---:|---|---|---:|---:|---|
| P14 | [[168,28,9]] | 16.67% | 13.50 | 6 | 5 | 6/6 | 2 | 6 | 308 | 6 to 8 |
| P17 | [[204,34,10]] | 16.67% | 16.67 | 6 | 5 | 6/6 | 2 | 6 | 374 | 6 to 8 |
| P24 | [[288,48,11]] | 16.67% | 20.17 | 6 | 5 | 6/6 | 2 | 6 | 528 | 8 to 9 |
| Q20 | [[160,44,10]] | 27.50% | 27.50 | 8 | 6 | 6/6 | 2 to 3 | 8 | 280 | 6 to 8 |
| BB72 | [[72,12,6]] | 16.67% | 6.00 | 6 | 6 | 6/6 | 2 | 7 | 144 | 5 to 6 |
| BB90 | [[90,8,10]] | 8.89% | 8.89 | 6 | 6 | 6/6 | 2 | 7 | 180 | 6 to 9 |
| BB108 | [[108,8,10]] | 7.41% | 7.41 | 6 | 6 | 6/6 | 2 | 7 | 216 | 6 to 9 |
| Gross | [[144,12,12]] | 8.33% | 12.00 | 6 | 6 | 6/6 | 2 | 7 | 288 | 8 to 12 |
| BB288 | [[288,12,18]] | 4.17% | 13.50 | 6 | 6 | 6/6 | 2 | 7 | 576 | 9 to 18 |
| Rotated S(d) | [[d²,1,d]] | 1/d² | 1 | 4 | 2 to 4 | 8/8 | 1 | 4 | 2d²−1 | d |

The combined Tanner graph has girth four in every row. Separate CSS girths measure a different graph. Each range is a proven inclusive interval for this implementation. Depth counts CNOT slots only. Compact qubits include one ancilla per measured row, including dependent rows. The [BB paper](https://arxiv.org/pdf/2308.07915) gives a tighter upper bound of 10 for its Gross circuit in Table 1. The table above uses only locally replayed bounds. The code implements the polynomials in Table 3 and CNOT ordering of Eq. (9), with monomial indices in the order in `codes.py`. Different term permutations can change hooks.

All candidates beat Gross on the stipulated data score. P14 ties the BB288 score. None attains data distance 12. None dominates Gross on all of n, k and d. At d = 10, P17 uses six data qubits per logical qubit, versus 11.25 for BB90. Four BB90 blocks provide only 32 logical qubits, so at least five are needed to store 34. A protected P17 block costs more qubits than five compact BB90 blocks. Those circuits also have different effective distances.

## Prior art and classification

I use **N2 within the audited catalogue** for a strict increase of the largest listed CSS k at fixed caps on n and w and a floor on d. This is a finite comparison, with worldwide priority unresolved. The [QEC Challenge, Unitary Foundation](https://github.com/unitaryfoundation/qldpc-challenge/tree/0ca43ef02667d2c2b3642d8f4990c5445e5c8a29) snapshot is dated 2026-12-27. Listed distances include contributor upper bounds. Treating each as achieved favors the prior entries. The slice in [comparison.csv](comparison.csv) retains 1,599 CSS entries with n at most 600, listed d at least 9 and maximum row weight at most 8. All shorter entries that could meet any of the four distance floors are included. No exact tuple match was found in this slice.

| Code | Class | Previous max k | One entry at this max | Previous minimum n for at least this k,d | One entry at this minimum |
|---|---|---:|---|---:|---|
| P14 | N2 in slice | 24 | [168,24,10](https://github.com/unitaryfoundation/qldpc-challenge/blob/0ca43ef02667d2c2b3642d8f4990c5445e5c8a29/codes/168-24-10.json) | 180 | [180,30,9](https://github.com/unitaryfoundation/qldpc-challenge/blob/0ca43ef02667d2c2b3642d8f4990c5445e5c8a29/codes/180-30-9.json) |
| P17 | N2 in slice | 28 | [196,28,10](https://github.com/unitaryfoundation/qldpc-challenge/blob/0ca43ef02667d2c2b3642d8f4990c5445e5c8a29/codes/196-28-10.json) | 228 | [228,38,10](https://github.com/unitaryfoundation/qldpc-challenge/blob/0ca43ef02667d2c2b3642d8f4990c5445e5c8a29/codes/228-38-10.json) |
| P24 | N2 in slice | 40 | [280,40,12](https://github.com/unitaryfoundation/qldpc-challenge/blob/0ca43ef02667d2c2b3642d8f4990c5445e5c8a29/codes/280-40-12.json) | 336 | [336,48,12](https://github.com/unitaryfoundation/qldpc-challenge/blob/0ca43ef02667d2c2b3642d8f4990c5445e5c8a29/codes/336-48-12.json) |
| Q20 | N2 in slice | 32 | [160,32,10](https://github.com/unitaryfoundation/qldpc-challenge/blob/0ca43ef02667d2c2b3642d8f4990c5445e5c8a29/codes/160-32-10-b.json) | 168 | [168,46,10](https://github.com/unitaryfoundation/qldpc-challenge/blob/0ca43ef02667d2c2b3642d8f4990c5445e5c8a29/codes/168-46-10.json) |

An unbounded integer knapsack over eligible smaller entries gives the same four k maxima. The comparison uses measured row weight, without imposing layout or schedule constraints on prior codes. It excludes non-CSS codes. The five BB and rotated controls are N0. No N1 claim is made. Published 8-weight codes can beat the P series when its weight cap is relaxed, for example [204,34,14](https://github.com/unitaryfoundation/qldpc-challenge/blob/0ca43ef02667d2c2b3642d8f4990c5445e5c8a29/codes/204-34-14.json).

The following comparisons apply to each of P14, P17, P24 and Q20.

* [Bravyi et al., Table 3](https://arxiv.org/pdf/2308.07915) lists no match. Its length-288 entry is the distance-18 reference above.
* [Wang and Mueller, Tables 1 to 5](https://arxiv.org/pdf/2408.10001) and [Voss et al., Tables I and II](https://arxiv.org/pdf/2406.19151) list none of the four triples. These are selected tables. Wang and Mueller include the distinctly different [[180,8,16]] point.
* [Lin and Pryadko, Tables I to III](https://arxiv.org/pdf/2306.16400) list no match. Their stated enumeration limits of 100 for abelian and 200 for nonabelian groups exclude P17 and P24 by length. The enumeration concerns 2BGA, a different search class.
* [Okada and Kasai](https://arxiv.org/pdf/2607.14091) and their [construction catalogue](https://kasai.ict.eng.isct.ac.jp/pair_partition_cpm_css_codes_20260714.html) supply the closest method. The [coset constructions](https://arxiv.org/abs/2606.17268) and [weight-8 BB search](https://arxiv.org/abs/2609.06572) provide further context. No claim is made concerning unpublished matrices, all parameter tables, or equivalence under alternative stabilizer generating sets.

## Construction and replay

P uses the base incidences and pairing inferred from [sanjog-p's period-29 example](https://github.com/unitaryfoundation/qldpc-challenge/blob/0ca43ef02667d2c2b3642d8f4990c5445e5c8a29/codes/348-58-11.json). Q uses the corresponding information from [Maskara's period-31 example in the Okada and Kasai catalogue](https://github.com/unitaryfoundation/qldpc-challenge/blob/0ca43ef02667d2c2b3642d8f4990c5445e5c8a29/codes/248-66-12.json). The code keeps which column pairs share an X/Z shift difference and solves for new voltages. It discards the old numerical shifts.

For period P, block column u and residue j identify qubit uP+j. A base edge at (i,u) with voltage v sends row (i,r) to qubit (u,r+v mod P). For each X/Z row pair and paired columns u,v impose

```text
X(i,u) - Z(j,u) = X(i,v) - Z(j,v) mod P.
```

Each coincidence then comes in pairs, proving CSS commutativity. A spanning forest fixes row and column origins. Integer unit pivots leave four free coefficients on the sparse base and six on the dense one. [bases.json](bases.json) stores the base incidence and edge pairings in row-major order, X before Z. The actual exponent arrays, row supports, gate times and edge layers are in [P14](certificates/P14.json), [P17](certificates/P17.json), [P24](certificates/P24.json) and [Q20](certificates/Q20.json).

| Lift | Coefficients in free-column order | Trials after normalization | No sector 4-cycle | Passing draws | X and Z ranks |
|---|---|---:|---:|---:|---|
| P14 | 1,12,7,7 | 18000 | 7737 | 8 | 70,70 |
| P17 | 9,7,4,4 | 18000 | 8901 | 2 | 85,85 |
| P24 | 15,1,7,13 | 98816 | 56763 | 2 | 120,120 |
| Q20 | 13,8,17,5,6,15 | 18000 | 156 | 2 | 58,58 |

The focused replay selects the first passing draw per period. It includes repeated and equivalent assignments in the counts. P24 visits the full coefficient grid, normalizing the first unit to 1 by multiplication when one exists. The other three use seed 1 of C++ MT19937, reducing each word modulo the period. The search rejects equal same-sector shift differences, then tests successively for short logicals. This is a replay of the productive searches. It does not claim an exhaustive survey of bases or lift periods.

[search.json](search.json) also records 4,320 exploratory draws across dihedral, dicyclic, generalized quaternion, semidirect, Heisenberg, sheared torus, coprime and trivariate groups and polynomial 2 by 2 lifted products. The group codes use commuting left and right actions. The rectangular block notation of the product is implemented by explicit Kronecker indices. The secondary screen checks ranks and commutation and locally reduces logical representatives for up to twelve high-k cases per cell. These witnesses give **upper bounds only**. No record claim uses them.

## Why the data distances are exact

Every matrix is reconstructed. The verifier checks supports, degree histograms, all row intersections and binary ranks with integers. For X errors take H = HZ and G = HX, and interchange X and Z for the other sector. On ker H, pairing with a basis of ker G modulo row H vanishes exactly on row G. The verifier constructs this basis, tests rank and orthogonality, and encodes the pairings of each column in an integer label.

[exact.cpp](exact.cpp) starts from one selected column and tracks the XOR syndrome and logical label. A zero syndrome with nonzero label succeeds. A dependent proper subset cannot occur in a minimum logical support. Either that subset is logical or it is removable. Thus a zero-label closed branch can stop. At every other node an odd check must contain at least one more selected column. Branches choose its first available neighbor in a fixed list and forbid only earlier siblings and already selected columns. A degree bound and a greedy packing of odd checks with disjoint neighborhoods give admissible lower bounds on remaining cost. The weighted version uses the ceiling of column degree divided by cost. There is no timeout or numerical tolerance.

Simultaneous translations act transitively inside each data block. After checking the generators, one can root at index zero within the first occupied block and exclude earlier blocks. For all discoveries a second pass reverses indices and tries **every root** without symmetry. These are two traversals of the same algorithm. Each positive witness is rechecked by direct syndrome and row-span reduction.

| Code | Excluded through weight | X calls, all roots | Z calls, all roots | Matching witness weight X/Z |
|---|---:|---:|---:|---|
| P14 | 8 | 128413 | 144326 | 9/9 |
| P17 | 9 | 416731 | 462069 | 10/10 |
| P24 | 10 | 1479236 | 1673092 | 11/11 |
| Q20 | 9 | 2175516 | 2194652 | 10/10 |

For example, P17 has X support `0 21 23 34 49 68 72 91 117 132` and Z support `0 4 17 21 78 95 123 149 174 190`. The BB cases use the same exact exclusion, including BB288. For the rotated controls, each of d disjoint rows is a nontrivial X and each of d disjoint columns a nontrivial Z. Since k = 1, every opposite logical must meet every such line. This proves the lower bound, and the lines attain it.

## Hardware and circuit distance

Thickness here means abstract graph thickness with independent embeddings. It gives no bound on wire length or shared-coordinate crossings. Each compact edge has a layer number. The rotation files order neighbors around vertices. [geometry.py](geometry.py) reconstructs face walks, verifies both directions of every edge, and checks V−E+F = 2 in each nontrivial component. The bipartite bound E ≤ 2V−4 excludes a single plane for every nonsurface code. For Q20 the compact Tanner minimum remains either two or three.

For X checks, prepare the control in the X basis and measure X. Z checks use a target prepared and measured in the Z basis. Times are zero-based. The code verifies per-slot disjointness and even parity of the number of common sites on which X precedes Z for every row pair. This cancels all unwanted X-ancilla to Z-ancilla CNOTs. A suffix on a check models a propagating Pauli. A two-output Pauli can include the current data site, which just moves the suffix boundary in that sector.

Circuit distance counts faulty locations giving a nontrivial logical with no detection in a memory with clean boundaries, arbitrary positive round count, perfect final syndrome and noiseless classical processing. One arbitrary Pauli after a CNOT costs one even if both outputs are hit. One-qubit Pauli faults, preparation or measurement flips also cost one. The upper bound d follows by applying a minimum logical at the input storage locations. A mixed Pauli logical has a nontrivial sector, so sector lower bounds apply.

The compact lower bound drops all timing and readout constraints and searches single data errors and suffixes modulo stabilizers. A solution of this relaxation alone gives no circuit upper bound. The verifier separately places faults in time, cancels residual readouts, and propagates them gate by gate. Each candidate has a checked one-round counterexample to full distance. For example P17 admits an eight-fault X event comprising three input errors, three hooks and two readout flips. The files record exact locations. The upper bounds therefore apply even if one appends clean rounds. For rotated patches the hook orientation confines each sector fault modulo a check to one transverse line, proving full distance.

| Protected circuit | Legs + probes per row | Total physical | Physical per k | CX layers | Exact circuit d |
|---|---:|---:|---:|---:|---:|
| P14 | 1 + 1 | 448 | 16.00 | 8 | 9 |
| P17 | 3 + 4 | 1394 | 41.00 | 8 | 10 |
| P24 | 3 + 4 | 1968 | 41.00 | 8 | 11 |
| Q20 | 4 + 8 | 1600 | 36.36 | 10 | 10 |

The protected circuits are specified in [protection.py](protection.py) and in each candidate's `protected.gates`, grouped by slot as ordered control and target pairs. They use fresh ordinary qubits. No pre-entangled state is supplied. For X prepare legs in |+⟩ and probes in |0⟩. Each probe receives two CNOTs from legs and is measured in Z. Each leg controls its assigned data CNOTs and is measured in X. XOR the leg outcomes. The Z gadget is the Hadamard dual.

For the split circuits the measured edge parities determine relative leg bits. Select the spanning-tree frame in the certificate, with leg zero as reference. A cycle inconsistency raises a flag. The parity measurements commute with their leg's data interactions, so conditioning on consistent outcomes projects the legs onto a cat state up to a known Pauli frame. Subtract the corresponding data flips and any later opposite-check readout flips. The remaining uniform leg bit acts on the full check. The compact orientation test still applies because the data order was preserved. P14 instead uses a single flag tapped after the first and before the last coupling, with a separately optimized data ordering.

The local proof exhausts every propagating Pauli component on the outputs of each leg gate, including simultaneous flips, together with probe and readout flips. Initial leg flips are pure frame changes modulo the stabilizer. Idle flips produce the same suffixes. The opposite component arriving on a leg from data cannot fan out to other data. For each fault count below w/2 the proof takes all XOR combinations and retains only zero-flag effects after frame correction. The largest residual weights modulo a check are 1,2 for the three-leg gadget and 1,2,3 for the four-leg gadget. At w/2 or more faults the bound is automatic by complementing with the check. Summing over gadgets and rounds proves that t undetected faults leave a representative of weight at most t.

For P14 two local faults can also give a contiguous triple, up to complement. The only possible weight-three masks after complementing to the smaller integer are 7, 14 and 28. Unit cost for singles and cost two for these triples on each row gives a relaxation covering every zero-flag event. Both weighted searches exclude cost ≤ 8. The upper witnesses at cost d complete the protected distance proofs. These are undetected-event distances, not guarantees for the particular decoder.

The expanded protected interaction graphs also admit two planes. For split gadgets put each leg's first data edge in one layer and its other data edge in the second. Assign the two ends of each probe to opposite layers. Each layer is a forest of data-centered stars with probe leaves attached to the legs. Contracting connected row gadgets recovers the nonplanar Tanner graph, so the minimum is two. P14 simply adds pendant flags. This argument permits different vertex placements between layers.

An optional [Stim check](stim_check.py) tests each noiseless measurement on halves of Bell pairs. It checks that reference and output stabilizers both agree with the corrected readouts, all cycle parities vanish and both sets of logical Bell correlations survive. Stim rejected no detectors, and every reference parity was even. This validates the ideal instrument separately from the fault-count proof.

## Decoder, noise and uncertainty

![Observed block failure probability under three noise settings](curves.svg)

The matched-seed run comprises 29,883,000 trials across 535 cells. [benchmark.csv](benchmark.csv) reports the counts, seed, block rates, Wilson bounds and OSD invocation counts for each cell. [comparisons.csv](comparisons.csv) gives the exact signed differences of observed block failure per physical qubit. [crossings.json](crossings.json) records sign changes, ties and points with separated pointwise intervals.

* **Capacity** uses independent X and Z bits of probability p on each data qubit and one perfect check readout. Each cell has 100,000 shots. There are 32 p values from 0.001 to 0.05.
* **Compact** and **protected** use three noisy rounds with a known initial syndrome and perfect final syndrome. There are 19 p values over the same range. Each compact cell has 5,000 shots, and each protected cell has 3,000 shots. The protected candidates are compared to the same compact Gross and surface controls.
* Each noisy round includes storage noise before the first gate on each data wire, independent binary X and Z noise after each CNOT on each output wire, and an independent probability p of a wrong preparation eigenstate or flipped measurement. There is no extra idling, leakage or correlated gate noise. Here p is a component probability. On a two-component data location the probability of any Pauli is 2p−p². The simulation uses independent wire errors, while the distance proof allows an arbitrary two-output Pauli at one faulty gate.
* Detector columns encode successive syndrome differences, any flag bits, and logical parity. Identical columns, including their logical coordinates, merge by the exact parity probability (1−(1−2p)^m)/2 for multiplicity m. For compact circuits the analytic and backward gate-propagation calculations are checked against each other. Common initial MT19937-64 streams per p, shot and sector match random seeds across codes. Different matrices consume different numbers of samples. The separate noise experiments use different seeds.
* [minsum.cpp](minsum.cpp) uses integer log likelihoods scaled by 256 and normalized min-sum with multiplier 0.8. It stops on a satisfied syndrome or after 20 iterations for capacity and 10 for noisy extraction. On failure OSD-0 fixes the hard decisions on reliable nonpivot columns and solves the residual syndrome using the least reliable independent columns. Elimination carries the logical label. A block fails if the predicted and true logical labels differ in either sector. The same decoder runs on every code, including surfaces. No matching decoder is used.
* Pointwise 95% Wilson score limits use z = 1.959963984540054. For failure fraction f and N trials, the limits are (f + z²/(2N) ± z sqrt(f(1−f)/N + z²/(4N²))) / (1 + z²/N). The CSV includes zero-count upper bounds. Wilson coverage is approximate. The intervals are neither simultaneous bands nor paired difference tests.

### Two comparison points

All rates and intervals below are percentages of blocks with any logical failure. A surface entry represents one logical qubit. The last column uses the protected candidate circuit.

| Code | Capacity at 2% with 95% interval | Compact at 0.2% with 95% interval | Protected at 0.2% with 95% interval |
|---|---:|---:|---:|
| P14 | 0.614 [0.567,0.664] | 5.68 [5.07,6.36] | 4.40 [3.72,5.19] |
| P17 | 0.472 [0.431,0.516] | 4.46 [3.92,5.07] | 36.10 [34.40,37.84] |
| P24 | 0.223 [0.196,0.254] | 4.62 [4.07,5.24] | 41.47 [39.72,43.24] |
| Q20 | 1.738 [1.659,1.821] | 31.58 [30.31,32.88] | 89.03 [87.86,90.10] |
| Gross | 0.695 [0.645,0.748] | 0.94 [0.708,1.248] | Same control |
| S9 | 0.038 [0.0277,0.0522] | 0.04 [0.011,0.146] | Same control |
| S10 | 0.041 [0.0302,0.0556] | 0.02 [0.0035,0.113] | Same control |
| S11 | 0.012 [0.0069,0.0210] | 0 [0,0.0768] | Same control |
| S12 | 0.022 [0.0145,0.0333] | 0.04 [0.011,0.146] | Same control |

At capacity p = 2%, the point estimate for at least one failure across 34 independent S10 patches is 1−(1−0.00041)^34 = 1.385%, compared with P17's 0.472%. The same plug-in comparison under compact p = 0.2% gives 0.678% versus 4.46%. The latter surface estimate comes from only one observed failure. In physical qubits the 34 S10 patches require 6,766 including checks, versus 374 compact or 1,394 protected for P17.

### Crossings and finite-size thresholds

Define the requested per-physical statistic as block failure probability divided by data count for capacity, and by all simultaneously allocated qubits for a noisy circuit. The following capacity comparison with Gross uses exactly that definition.

| Code | Observed transition from lower to higher | Sampled p with candidate Wilson upper below Gross lower |
|---|---|---|
| P14 | 2.2% to 2.3% | Every sampled point from 0.5% through 2.0% |
| P17 | 2.7% to 2.8% | Every sampled point from 0.5% through 2.6% |
| P24 | Observed tie at 3.6%, flanked by 3.4% and 3.8% | Every sampled point from 0.5% through 3.4% |
| Q20 | 1.3% to 1.4% | Every sampled point from 0.5% through 1.2% |

At 3.6%, P24 had 6,854 failures versus 3,427 for Gross, both over 100,000 shots. Their data counts are 288 and 144. The sample ratios are exactly equal. The true crossover is unknown. Finite Monte Carlo cannot deliver an exact population crossing. The refined grid was chosen after a pilot sweep. No capacity point showed separated intervals favoring a candidate over the matched single surface patch on this statistic.

The denominator rewards adding qubits when failures saturate. For example compact P17 crosses from higher to lower failure per physical qubit than Gross between 0.45% and 0.5%, but at 0.5% both blocks already fail in over 80% of trials. Such crossings offer little practical advantage.

For an additional finite-memory diagnostic set the block-equivalent per-logical rate to 1−(1−block)^(1/k). This transformation need not equal a marginal logical rate when logical failures are correlated. Compare it with 1−((1+(1−2p)^3)/2)^2, the probability of a nonidentity Pauli on a bare qubit after three independent two-component storage steps. This accounts for cancellations. The observed first sign changes are below.

| Schedule | P14 | P17 | P24 | Q20 | Gross | S9, S10, S11 | S12 |
|---|---|---|---|---|---|---|---|
| Compact | 0.30 to 0.35% | 0.30 to 0.35% | 0.30 to 0.35% | 0.20 to 0.25% | 0.30 to 0.35% | 0.45 to 0.50% | 0.50 to 0.60% |
| Protected | 0.30 to 0.35% | 0.175 to 0.20% | 0.20 to 0.25% | 0.10 to 0.125% | Same control | Same control | Same control |

These finite-round diagnostics do not estimate an asymptotic fault-tolerance threshold. The decoder can fail on a detectable error well below the undetected-event distance. The additional noisy probes and larger decoding problem are important practical costs.

## Reproduction

Run in this directory. Core replay uses Python 3.10 or later, GNU C++17 and the standard libraries. The recorded environment used Python 3.14.8 and GCC 16.2.1. Leave Python assertions enabled. Each compiler output is temporary.

```sh
python3 -I -B discover_qldpc.py
python3 -I -B verify_qldpc_codes.py
python3 -I -B prior_art.py
python3 -I -B bench_qldpc_decoder.py --jobs 8
python3 -I -B analyze.py
sha256sum -c SHA256SUMS
```

The compact certificate uses the row-aligned `X`, `Z`, `times` and `layers` arrays. Index all X rows before Z rows. For a row the j-th entry in each array describes the same incidence. The protected circuit instead has an explicit list of control-target pairs at every slot, and frame and cycle masks over its local probes. Its allocated data indices start at zero, followed by contiguous groups of legs then probes per check. [verification.json](verification.json) summarizes all replayed results.

Three optional checks are separate from core replay. With Stim 1.16.0 installed run `python3 -I -B stim_check.py`. With NetworkX 3.7 installed use `python3 -I -B verify_qldpc_codes.py --rebuild-rotations` to regenerate the planar embeddings. Other versions may produce different valid rotation orders. To re-extract the numerical table from a clean local checkout at the linked commit, pass its directory to `python3 -I -B prior_art.py`. The audit uses the reported distance field, never the confidence tag as proof. QEC Challenge numerical data and derived base incidences are attributed above. The source repository uses the [Apache License 2.0](LICENSE-APACHE.txt).
