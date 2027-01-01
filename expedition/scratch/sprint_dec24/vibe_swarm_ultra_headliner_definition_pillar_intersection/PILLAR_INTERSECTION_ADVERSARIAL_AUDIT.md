# What the intersection proves

**Verdict on the mathematics.** The four hypotheses give at most one admissible object, subject to the equality condition below. Each hypothesis can fail while all three others hold on a two-point space. The result does not supply existence, a particular notion of rank, or a functor between the seven subjects. In particular the number of optimal subvarieties can exceed one.

## Evidence for the common source

The issue records an announcement. The opening of `alpoge.md` and its fifth line identify a paraphrase and a Mason-Stothers analogy. The evidence for use of a common construction comes from the proof and import records.

I matched all 2,511 proof source files under `src` to the supplied archive of the revision pinned in `DEFINITION.md`, line 5. A separate scan stripped comments and followed local imports including each starting module. The last two columns indicate reachability of the two callers.

| Starting module in Theorems | Local modules | Prime estimate | Height scales |
| --- | ---: | --- | --- |
| Riemann | 542 | yes | no |
| Artin | 563 | yes | no |
| Abc | 597 | no | yes |
| AbcNumberField | 644 | no | yes |
| Vojta | 757 | no | yes |
| ZilberPink | 1,757 | yes | yes |

The intersection contains 490 modules, including 33 in the seed construction and none in the zeta or Witt vanishing branches. The exact name `AdelicModel.nonempty` outside comments occurs in the declaration and at two calls in `New/Zeta/CastelnuovoSeveri.lean` line 122 and `New/WittVanishing/DigitHeight/Scales.lean` line 82. This reproduces the import and spelling checks in `ROOT_ISOLATION.md`, lines 36 to 77. Its lines 7 to 14 report declaration traces for RH, Dirichlet GRH, ERH, integer `abc` and its explicit form. I did not rebuild the upstream development or extend those five traces. Reading downstream proofs gives finer information than imports alone.

### Checks on the arithmetic claims

* **Construction.** In `DEFINITION.md`, lines 62 to 150, modular conservation includes both image and inverse image. The cone sum need not cancel. Integral rays carry depth and valuation, and reduction needs the step sandwich. The exponential bound is on squared truncation distance. The height controls a kernel together with a local index. Lines 154 to 163 give the non-constructive passage from a non-tree functional through curvature and local volumes to existence. Lines 183 to 215 retain row slack, capacity error and changes of Lipschitz constants. The local library has narrower scope, as line 221 explains.
* **Height.** Map B in `ROOT_ISOLATION.md`, lines 92 to 101, separates scales, jet duality, the vanishing chain and the auxiliary differential. In `New/Vojta/Abc/SlopeOne.lean`, lines 109 to 119, the strict inequality \(r(h-\mathrm{rad})<3000h\) needs \(r=512(\ell+3)\), \(\ell\ge9\), the height threshold, discriminant bound and small interpolants. Lines 169 to 185 explain the interpolant instance and choice of scale. The fixed-field statement in `Theorems/AbcNumberField.lean`, lines 23 to 36, uses `Theorems/Bridge/AbcNumberField.lean`, lines 19 to 50, via the relative result. The field discriminant enters the constant. Lines 55 to 88 of the theorem file distinguish the explicit fixed-degree and all-degree errors.
* **Prime estimate.** Map A in `ROOT_ISOLATION.md`, lines 79 to 90, and `New/Zeta/CastelnuovoSeveri.lean`, lines 111 to 122, retain the error term for positive windows. Digit coincidence and the one-sided prime estimate precede the analytic argument for Dedekind zeta zeros. A small positive matrix cannot supply this argument.
* **Artin and Dedekind.** In `Theorems/Artin.lean`, lines 21 to 60 and 69 to 77, entireness for a non-trivial irreducible representation is distinct from entireness after multiplying by \((s-1)^r\) for a general representation with invariant dimension \(r\). The zero assertion for the regularised function assumes positive real part. The Dedekind quotient extends from real part greater than one, including for extensions that need not be Galois. The opening arguments of `New/Zeta/Artin/Holomorphy.lean` and `Dedekind.lean` use induced characters, control of possible poles and multiplicities. Merely locating zeros cannot compare their orders.
* **Vojta.** In `Theorems/Vojta.lean`, lines 25 to 71, the canonical, normal crossings and big divisor hypotheses and bounded degree precede the exceptional set. That proper closed set is uniform in the finite set of places. The constant may depend on the places and Weil functions. The step from truncated counting to proximity uses \(m_S+N_S^{(1)}\le h_D\). The discriminant contribution is the logarithm of the root discriminant. Lines 73 to 92 change the error when the degree is unbounded. The argument in `New/Vojta/Inequality/Scheme/Main.lean`, lines 16 to 48, uses short tangents, lifting, foliations, motion of roots, a rank-one polar part, place comparisons and the product formula. The numerical slope estimate alone supplies none of this geometry.
* **Zilber-Pink.** In `Theorems/ZilberPink.lean`, lines 8 to 15, 81 to 92 and 207 to 218, the effective bounds concern the number and defining weight of optimal subvarieties, with bound \(\operatorname{ack}(13,\delta+s+1)\) in the source notation. The height versions have extra data in lines 108 to 125 and 220 to 242. The pure argument in `New/Shimura/ZilberPink/Main.lean`, lines 10 to 42, compares a polylogarithmic count with large orbits and explicitly describes counting without o-minimality. In `New/Mixed/Quotient/Main.lean`, lines 6 to 31, descents replace large orbits in some fibres. The comparison with conventional Shimura data remains outside the proof. See also the upstream `README.md`, line 127.

The proposals in `PEELING_AND_FRONTIERS.md`, lines 90 to 94 and 127 to 153, have distinct tests. A distance table leaves multiplicativity and restriction monotonicity open. Improving a constant need not change the number of exponentials. Non-trivial indices and an improved comparison are required in the proposed new arithmetic setting. A transferable operator identity gives no general subtraction law in a non-cancellative cone. Lines 79 to 84 also rule out silently treating rank as probability or positivity as a complete semantic comparison.

### Checks on transfer

* **Flags.** `ROOT_ISOLATION.md`, line 109, labels the absolute shtuka analogy speculative. `SHTUKA_BEDROCK_INTEGRAL_SPECTRAL_THEORY.md`, lines 23 to 46, 106 to 112 and 207 to 211, separates a compactly supported flag problem, chosen lattice bounds and the full arithmetic structure. A scalar balance misses the ordered, integral column conditions. `THE_2026_KEYSTONE_MAGNUM_OPUS.md`, lines 154 to 170 and 350 to 358, gives finite path tests and an explicit scope limit. The differential calculation in `NS_MOTIVES_BARE_OPERATOR_BRIDGE.md`, lines 95 to 103, uses stability under the square of the operator and an invertible Wronskian. No global correspondence follows from these finite tests.
* **Flow.** The catalogue in `CONTENTS.md`, lines 9068 to 9086 and 9642 to 9680, separates forced particle reachability from robust unforced breakdown. In the separate certificate study, `RESULTS.md`, lines 3 to 34 and 51 to 72, describes 48 parameters, cell and exterior bounds, Schur elimination, a comparison with the free real dimension and 54 final ball inequalities. The parameter count cannot replace that dimension. The computation audit in `README.md`, lines 17 to 27 and 100 to 113, leaves the implication from a successful run to `CellSystemCondition` as a written comparison. The certificate formalisation guide in `lean/README.md`, lines 55 to 109, distinguishes the weak profile from smoothness and a fixed-parameter contraction plus box argument from a joint Schauder-Tychonoff argument.
* **Arithmetic of the certificate.** `Audit/Common/Assumptions.lean`, lines 8 to 19, separates existence of an arithmetic structure from the behaviour of a particular run. `BUCKMASTER_NS_CERTIFICATE_DEEP_TOMOGRAPHY.md`, lines 177 to 191, 221 to 246 and 294 to 306, discusses signed radix arithmetic, exact congruence and the remaining interface obligations. An exact replacement computation cannot retroactively verify a run. The independent implementation's `STATUS.md`, lines 3 to 31 and 243 to 281, records 328 of 866 conditions, with zero of 64 at stage 13 and zero of 33 at stage 14. There is no final verdict in that snapshot. A failed enclosure does not identify the cause of failure.
* **Realisation.** In `NS_MOTIVES_BARE_OPERATOR_BRIDGE.md`, lines 28 to 42, a new linear readout descends exactly when it kills the common invariant kernel. In `ARITHMETIC_MOTIVES_TENSOR_OBSTRUCTION_MONOGRAPH.md`, lines 163 to 191 and 333 to 340, Lefschetz isomorphisms and signed primitive positivity enter as assumptions. The kernel of complementary testing on the image and the missing ambient dimension are separate defects. Even perfect testing of the powers of \(h\) can miss the primitive direction \(e\). This gives no geometric cycle or proof of the Standard Conjectures.

## Formal proof review

I checked the declarations of `PillarIntersectionMaster.lean` in source order. Direct elaboration succeeded with versions 4.34.1 and 4.37.1 without diagnostics. In a separate in-memory check on each version all fourteen theorem dependency reports were empty. The source contains no proof holes, added assumptions at file scope or native evaluation shortcuts. Only this module was elaborated.

| Lines | Check |
| --- | --- |
| 1 to 17 | Only the basic library is imported. The observation type and aggregation are arbitrary. The rank field returns a natural number. No positivity, additivity or faithfulness of aggregation is implicit. |
| 19 to 30 | Detection is cofinal for each distinct pair. Both comparisons require activity at the same scale. The eventual gap is pair dependent. Uniqueness means subsingleton, allowing the empty type. |
| 32 to 39 | Beyond the cutoff, a positive rank would compose the two comparisons by transitivity and violate the gap. Thus every such rank vanishes. |
| 41 to 47 | Detection applied at that very cutoff contradicts extinction. No choice of a common cutoff for all pairs is needed. |
| 49 to 61 | Stability of equality converts the double negation to equality. Decidable equality suffices. Stability holds even for two distinct Boolean values, so it does not assume uniqueness. |
| 63 to 82 | The two Boolean points are distinct. The table sets diagonal rank to zero. The second local contribution vanishes. Detection takes the input cutoff itself, and separation can start at zero. |
| 84 to 94 | With no active rank the two guarded bounds hold. Evaluating detection at the distinct Boolean points refutes it. |
| 96 to 124 | The second witness has an active pair at scale zero. At positive scales rank and budget both vanish. The cutoff one separates every distinct pair and refutes detection. |
| 126 to 148 | Each further deletion proves all three surviving hypotheses, the negation of the omitted one and failure of uniqueness. The two middle failures use an active pair at zero. The fourth uses the proposed cutoff itself to contradict a strict gap. |
| 150 to 157 | Substitution through the intertwining and readout equations forces equality of energies. This excludes any change without needing an injective map. |
| 159 to 173 | The reverse bound is evaluated at the forward image. Undoing there would give the very comparison excluded by the witness. Only the image needs the left inverse identity. |

For comparison by ordinary order, the four off-diagonal tuples in rank, floor, total, budget order are \((0,1,0,0)\), \((1,1,0,0)\), \((1,1,1,0)\) and \((1,1,1,1)\). The first table disables the guarded comparisons. A stronger test starts with the fourth tuple at zero and repeats \((0,1,1,0)\) thereafter. Both comparisons are then exercised, yet cofinal detection fails. Alternating the fourth and first constant tuples gives cofinal activity and cofinal gaps with no overlap. This rules out replacing eventual separation by cofinal separation. It does not claim the strongest possible minimality. A single simultaneous active gap per distinct pair would suffice.

There is also a test of consistency. On a one-point space take rank one and all three values equal to one at every scale. Both guarded inequalities apply. On two points the relation containing just \((0,1)\) and \((1,2)\) permits a constant active comparison with floor zero, total one and budget two, despite the gap. This shows where transitivity matters.

## Independent exact experiments

`verify_pillar_intersection_independent.py` reads no input files. It was written from the mathematical interface before inspection of the companion implementation. It records the set of failed hypotheses for each stream. For one arbitrary initial cell and a repeating pair of cells over the binary alphabet of four entries, detection depends on at least one active recurring cell. Separation requires both recurring cells to have a gap. The two inequalities must also hold in the initial cell.

| Isolated failure | Number of streams | Independent count |
| --- | ---: | --- |
| Detection | 48 | 12 possible initial cells and 4 inactive separated loops |
| Lower comparison | 70 | 14 initial cells and \(3^2-2^2\) loops |
| Upper comparison | 70 | The same count with the other comparison omitted |
| Separation | 960 | 12 initial cells and \(12^2-8^2\) loops |

None of the 4,096 streams with a distinct pair satisfies all four tests. Of 512 relations on three labels, exactly 171 pass transitivity. These are finite checks of the quantifiers. The formal proof handles arbitrary natural scales.

The rational tests use a slope boundary \(6144/(6144-3000)=256/131\), two evaluations of a linear section, a primitive plane and a constrained quadratic form. The boundary tests a weak inequality and does not claim equality in the strict source estimate. The constrained form has negative pivot \(-3\). On the graph \(3t=2a+b\) its excess over \(2(a^2+b^2)/3\) is \(5(a+b)^2/3\). The tests also check removal of a truncated count, loss of a double pole for a rank-one residue and three optimal subsets in a finite closure system.

For the frozen derivative iteration \(x\mapsto15/128+x^2/2\), the closed ball of radius \(1/4\) maps inside radius \(19/128\) with Lipschitz bound \(1/4\). The roots \(1/8\) and \(15/8\) show why the conclusion is local. This is a separate rational example. No orbit data enter the calculation.

**NO_FORCED_LINK.** With two input states and three target states the verifier tests 3,888 combinations of strict loss, encoding, target motion and energy readout, then 1,944 candidate reversals after imposing motion and recovery. It finds no conserved lift or energy non-increasing left inverse. The map \(x\mapsto x/2\) on the rationals has inverse \(x\mapsto 2x\). For the periodic shear example the inverse multipliers \(2^{k^2}\) are unbounded. See `NS_MOTIVES_BARE_OPERATOR_BRIDGE.md`, lines 105 to 113. This argument concerns the specified physical energy under the stated boundary and regularity assumptions. It gives neither pairwise contraction of all flows nor a prohibition on reversible hidden variables.

Each verifier ran alone in an otherwise empty directory under isolation with bytecode disabled, again with optimisation and again with warnings promoted to errors. Each produced identical output across its three runs, zero bytes of error output and no additional files. Twelve deliberate changes to the independent tests were rejected under optimisation. They changed guards, recurrence, relation counting, arithmetic constants, rank, optimality, contraction or transfer. These experiments do not verify external computations or the mathematical interpretation of an incidence label.
