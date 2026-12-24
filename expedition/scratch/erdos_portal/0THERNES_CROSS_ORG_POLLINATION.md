# 0thernes non-Erdős cross-org pollination audit

Scout snapshot completed on 2026-12-18. Harvested from `0thernes_cross_org_pollination.log` and the surviving pinned evidence cache.

## Executive summary

The audit covers **29 public source repositories** (15 priority and 14 supplemental), **20 target repositories**, and **82 distinct pinned deep-read files** (50 source, 32 target). The source portfolio index contains 187 public repositories.

| Target organization | Verified inbound | Transfer IDs |
| --- | --- | --- |
| Moissanite-Labs | 4 | I01, I02, I03, I10 |
| Foundation-0 | 6 | I04, I05, I06, I07, I11, I12 |
| aska-physical | 2 | I08, I09 |
| Proven-Commons | 0 | None admitted |
| Total | 12 |  |

**5 ranked SOP-23 return-PR candidates**, **9 additional held findings**, and **17 rejected vocabulary analogies**. Verified inbound status means a typed operator mapping at pinned source and target files, with the recorded independent check or analytic witness and its scope limits. The transfer gates below describe prospective work.

### Top three inbound transfers

- **I03 — QR reconstruction failure as an exact certificate negative control** → Moissanite-Labs/siliquant. Keep the exact good witness and reject the bad frame/reconstruction separately. Add complex support only under an explicit Gaussian rational contract.
- **I05 — Graph stabilizer Pauli support as a quantum MacWilliams oracle** → Foundation-0/gfq-codes. Require source direct graph enumeration, target subgroup and nullspace enumerators, and MacWilliams equality to agree. Mutate one asymmetric adjacency entry to break symplectic self-duality.
- **I08 — Tree leaf Schur reduction as an independent truss relaxation oracle** → aska-physical/fibral-rigidity. Positive fixture 5/3; require abstention or explicit nullspace handling when D_c=0 and preserve existing compatible-floppy classification. Compare a scalar leaf elimination with full rational solve.

### Top three outbound candidates

- **O01 — 0thernes/quantum_geometric_tensor** — Repair Householder QR strides and complex conjugation. Reproduced algorithmic correctness bug.
- **O02 — 0thernes/xenophora** — Integrate the Stuart–Landau phase exactly in the split CGLE step. Exact analytic counterexample to advertised nonlinear integration.
- **O03 — 0thernes/libirrep** — Make Racah factorial initialization concurrency-safe; state series capacity. Static C data-race proof plus reproduced range ambiguity.

## Scope and provenance

Inputs were the prior collaborator sweep and the all-org open-PR index. The scout selected the fifteen priority repositories and screened fifteen nearby repositories, including Eshkol's metadata screen. Fourteen of those supplemental repos have full audit inventory entries. Eshkol's initial branch page omitted the default master branch.

Source default branches, non-default branch trees, open PR file lists, root licenses and contribution files were inspected. The scout rechecked 29/29 source heads and 14/14 selected target branch or PR references with no movement. The harvest validated all 82 included Git blob SHA-1 identities and SHA-256 content hashes using the saved cache. GitHub URLs below retain the pinned commits.

The source and target indexes were candidate-directed. The exclusions in the brief are [REDACTED_SECRET:private_org_ref] and siliconcordat (including Moissanite-Labs/siliconcordat).

Log SHA-256 `636d7b147071c3723685e55e54860bfe4d2ea15026bc80c34afae1185882eccb`. Logged check outputs item_109 and item_129 match the structured check cache. Extra QR executions are preserved under I03 in JSON and summarized under O01.

## Verified inbound exact-operator transfers

### Moissanite-Labs (4)

#### I01 — Order-16 XOR autocorrelation versus cyclic autocorrelation (P0)

**Pinned source files**

- [0thernes/barker-hadamard-frontier/examples/hadamard16.py](https://github.com/0thernes/barker-hadamard-frontier/blob/1769864985b1bc937e16a57ec9dd3f344b525be8/examples/hadamard16.py) at `1769864985b1bc937e16a57ec9dd3f344b525be8` (main) — matrix and check_shifts
- [0thernes/barker-hadamard-frontier/src/barker_frontier/core.py](https://github.com/0thernes/barker-hadamard-frontier/blob/1769864985b1bc937e16a57ec9dd3f344b525be8/src/barker_frontier/core.py) at `1769864985b1bc937e16a57ec9dd3f344b525be8` (main) — periodic_autocorrelation

**Pinned target files**

- [Moissanite-Labs/siliquant/studies/hadamard-dc-separation-pcwsc/exact_oracle.py](https://github.com/Moissanite-Labs/siliquant/blob/4300e377e084c31dd42a11c80b004da2d708dc1b/studies/hadamard-dc-separation-pcwsc/exact_oracle.py) at `4300e377e084c31dd42a11c80b004da2d708dc1b` (PR #178) — sylvester_matrix and scaled orthogonality

**Stage A — exact mathematical object.** For a∈{±1}^16 indexed by F2^4, R_xor(k)=Σ_j a_j a_(j xor k), and Walsh W=Ha satisfies (W_k)^2 = Walsh(R_xor)_k. Thus all |W_k|=4 iff R_xor(k)=0 for k≠0. Cyclic indices Z/16Z use a different translation operator.

**Stage B — proposed target use.** Add exact flat-spectrum six-minus sign masks and cyclic-shift negative controls to the Hadamard/DC-separation oracle. Use the same bit indexing as the target Sylvester matrix; derive support-specific crest controls independently of model replay.

**Recorded verification**

```json
{
  "supports": 8008,
  "xor_flat": 448,
  "cyclic_flat": 0
}
```

**Acceptance gate.** Recount all C(16,6)=8008 supports and require 448 XOR-perfect and zero cyclic-perfect. Mutation swapping XOR to modular addition must fail.

**Scope and limits.** No assertion about quantized model quality or Ryser; counts apply only to this finite support class.

#### I02 — Seven-product matrix multiplication tensor and rank barrier (P0)

**Pinned source files**

- [0thernes/coded-pir-mlwe-complexity-lab/lean/TriadFrontier/StrassenWinograd.lean](https://github.com/0thernes/coded-pir-mlwe-complexity-lab/blob/87187302007b08e10eb0d7a519b0932cde95ed36/lean/TriadFrontier/StrassenWinograd.lean) at `87187302007b08e10eb0d7a519b0932cde95ed36` (main) — strassenU, V, W, checkStrassenExact and rank theorem statements

**Pinned target files**

- [Moissanite-Labs/silistack/certs/arithmetic/winograd-strassen-fast-conv-matmul/proofs/strassen.py](https://github.com/Moissanite-Labs/silistack/blob/40eb9ef1a1b227d52cf408700904a47f4a16bc72/certs/arithmetic/winograd-strassen-fast-conv-matmul/proofs/strassen.py) at `40eb9ef1a1b227d52cf408700904a47f4a16bc72` (main) — LEFT, RIGHT, OUTPUT and expand

**Stage A — exact mathematical object.** T∈Z^(4×4×4) with T_abc=1 iff a,b,c are compatible matrix-unit products. T=Σ_(s=1)^7 U_s⊗V_s⊗W_s. Source states rank_F(T)=7 for every SimpleField F, including characteristic two, with a separate lower-bound proof.

**Stage B — proposed target use.** The target already stores exactly the same U,V,W (output transpose convention). Add characteristic-two coefficient-reduction control and source lower-bound provenance to the active consolidated certificate, rather than duplicating archived cert repos.

**Recorded verification**

```json
{
  "tensor_coefficients": 64,
  "same_integer_tensor": true,
  "characteristic_2_reduction": true
}
```

**Acceptance gate.** All 64 integer coefficients agree with direct matrix-unit multiplication. For stronger rank claim obtain independent Lean verification of source lower bound and match its field axioms.

**Scope and limits.** Upper identity directly checked. Lower bound is a source theorem claim, not independently kernel replayed. Does not imply hardware speed or lower bound for arbitrary block sizes.

#### I03 — QR reconstruction failure as an exact certificate negative control (P0)

**Pinned source files**

- [0thernes/quantum_geometric_tensor/src/quantum_geometric/core/matrix_qr.c](https://github.com/0thernes/quantum_geometric_tensor/blob/770994aa8ddd858e6bb16eebb25250a7b9f67c96/src/quantum_geometric/core/matrix_qr.c) at `770994aa8ddd858e6bb16eebb25250a7b9f67c96` (master) — compute_qr_decomposition

**Pinned target files**

- [Moissanite-Labs/siliquant/siliquant/lowrank_spectral_guards.py](https://github.com/Moissanite-Labs/siliquant/blob/21a68db623b75809cb69eb047698da04bb4db8fb/siliquant/lowrank_spectral_guards.py) at `21a68db623b75809cb69eb047698da04bb4db8fb` (PR #203) — verify_two_qr, _check_frame

**Stage A — exact mathematical object.** For B in Q^(m×n), a QR witness must satisfy Q^T Q=I, R upper trapezoidal, QR=B. For complex input replace transpose by adjoint. Householder H=I−2vv* for v*v=1. The source routine confuses submatrix strides and right-product conjugation.

**Stage B — proposed target use.** Add a real rational reconstruction control to #203 before accepting spectral moments. B=[[3,0],[4,1]], A=I, Q=[[-3/5,4/5],[-4/5,-3/5]], R=[[-5,-4/5],[0,-3/5]]. Its exact Gram characteristic polynomial is x²−26x+9. The source CPU routine returned true but QR[1,0]≈−1.316717 instead of 4 and Q^TQ[0,0]≈0.42935. Feed the exact binary rationalized output as a negative witness.

**Recorded verification**

```json
{
  "positive_gram_polynomial": [
    "1",
    "-26",
    "9"
  ],
  "bad_frame_rejected": "Q must have orthonormal columns",
  "source_Q": [
    [
      -0.5999999046325684,
      -0.7999999523162842
    ],
    [
      0.26334357261657715,
      1.0755417346954346
    ]
  ],
  "source_R": [
    [
      -4.999999046325684,
      -0.7999999523162842
    ],
    [
      4.76837158203125e-07,
      -0.6000000238418579
    ]
  ],
  "QR_10": -1.3167170990806198,
  "gram_00": 0.42934972279755357
}
```

**Acceptance gate.** Keep the exact good witness and reject the bad frame/reconstruction separately. Add complex support only under an explicit Gaussian rational contract.

**Scope and limits.** Reproduced on CPU with source C file and genuine pinned headers. No model weights, GPU or proof build. Target guard is currently real rational, so complex case is outbound only.

#### I10 — Uniform fixed-point scalar recurrence drift bound (P1)

**Pinned source files**

- [0thernes/god-formal-palomar/GodFormal/FixedPointDynamics.lean](https://github.com/0thernes/god-formal-palomar/blob/4dbca728590cef7427f5907deb0d049b303e4ddc/GodFormal/FixedPointDynamics.lean) at `4dbca728590cef7427f5907deb0d049b303e4ddc` (main) — fpSsmStep, fp_ssm_multistep_drift_bound, fp_ssm_all_time_error_barrier

**Pinned target files**

- [Moissanite-Labs/silistack/certs/architecture/ssm-scan/python/scan.py](https://github.com/Moissanite-Labs/silistack/blob/40eb9ef1a1b227d52cf408700904a47f4a16bc72/certs/architecture/ssm-scan/python/scan.py) at `40eb9ef1a1b227d52cf408700904a47f4a16bc72` (main) — _apply and _compose
- [Moissanite-Labs/silistack/certs/architecture/ssm-scan/python/drift.py](https://github.com/Moissanite-Labs/silistack/blob/40eb9ef1a1b227d52cf408700904a47f4a16bc72/certs/architecture/ssm-scan/python/drift.py) at `40eb9ef1a1b227d52cf408700904a47f4a16bc72` (main) — sequential and tree rounding illustration

**Stage A — exact mathematical object.** For S>0, a∈Z with 0≤a≤S−δ, δ>0, h_{k+1}=floor((a h_k+floor(S/2))/S)+u_k. Exact rational reference z_{k+1}=(a/S)z_k+u_k. The source integer envelope yields |z_k−h_k|≤floor(S/2)/δ uniformly.

**Stage B — proposed target use.** Add a fixed-point specialization of the target scalar affine _apply and a reference path next to its existing floating drift demo. This turns a qualitative divergence observation into an independently checked all-time error bound for one rounding per multiplication.

**Recorded verification**

```json
{
  "prefixes": 34020,
  "max_absolute_error": "1713907/1048576",
  "radix_multiplier_pairs": [
    [
      3,
      2
    ],
    [
      8,
      4
    ],
    [
      16,
      13
    ],
    [
      16,
      15
    ]
  ]
}
```

**Acceptance gate.** Reproduce 34,020 prefixes at four radix/multiplier pairs, then mutate a=S (no strict contraction) and signed negative rounding convention.

**Scope and limits.** Fixed-point floor rounding with constant nonnegative multiplier only. The target binary32/BF16 sequential/tree path uses different rounding; no direct claim for those paths or vector SSMs.

### Foundation-0 (6)

#### I05 — Graph stabilizer Pauli support as a quantum MacWilliams oracle (P0)

**Pinned source files**

- [0thernes/quantum-phasespace-rigidity/lean/QPRigidity/AMEGraph.lean](https://github.com/0thernes/quantum-phasespace-rigidity/blob/c12d112bce9e049ae0ddebcb70cd364241a62f61/lean/QPRigidity/AMEGraph.lean) at `c12d112bce9e049ae0ddebcb70cd364241a62f61` (main) — GraphAdj and pauliWeight
- [0thernes/quantum-phasespace-rigidity/src/qp_rigidity/oracle.py](https://github.com/0thernes/quantum-phasespace-rigidity/blob/c12d112bce9e049ae0ddebcb70cd364241a62f61/src/qp_rigidity/oracle.py) at `c12d112bce9e049ae0ddebcb70cd364241a62f61` (main) — exact_rains_shadow_qubit

**Pinned target files**

- [Foundation-0/gfq-codes/studies/qudit-quantum-macwilliams/verify_qudit_macwilliams.py](https://github.com/Foundation-0/gfq-codes/blob/25e49b895b7f52af6e36a9b35b82792df2f527dc/studies/qudit-quantum-macwilliams/verify_qudit_macwilliams.py) at `25e49b895b7f52af6e36a9b35b82792df2f527dc` (PR #27) — code_data, weight and macwilliams_holds

**Stage A — exact mathematical object.** For symmetric Γ∈F_p^(n×n) with zero diagonal, L_Γ={(α,Γα):α∈F_p^n}⊂F_p^(2n) is isotropic and dimension n, hence self-dual under the standard symplectic form. Pauli support counts coordinate pairs where either entry is nonzero.

**Stage B — proposed target use.** Use graph generator rows [I|Γ] as independent graph-state fixtures in #27. Five-cycle Γ over F2/F3 gives self-dual enumerators with minimum nonzero weight 3. The source qubit Rains oracle independently yields the binary enumerator.

**Recorded verification**

```json
{
  "cycle5": [
    {
      "p": 2,
      "weight_enumerator": [
        1,
        0,
        0,
        10,
        15,
        6
      ]
    },
    {
      "p": 3,
      "weight_enumerator": [
        1,
        0,
        0,
        20,
        90,
        132
      ]
    }
  ]
}
```

**Acceptance gate.** Require source direct graph enumeration, target subgroup and nullspace enumerators, and MacWilliams equality to agree. Mutate one asymmetric adjacency entry to break symplectic self-duality.

**Scope and limits.** Prime fields only in this check. Composite Z/dZ source descent needs module-specific arguments; field rank logic cannot be applied directly to it.

#### I06 — Exact positive metric and exceptional-point obstruction for a PT dimer (P0)

**Pinned source files**

- [0thernes/monodromia/lean/MonodromiaProofs/PTSymmetryMetric.lean](https://github.com/0thernes/monodromia/blob/3e6613856feeb110a47be52310568c071db9fd58/lean/MonodromiaProofs/PTSymmetryMetric.lean) at `3e6613856feeb110a47be52310568c071db9fd58` (main) — metric intertwining, positive criterion and EP singularity

**Pinned target files**

- [Foundation-0/continuum/studies/hermitian-descartes-abstain/verify_abstain.py](https://github.com/Foundation-0/continuum/blob/e855d0c0e1c049f5c24319eaebde497f9945edc1/studies/hermitian-descartes-abstain/verify_abstain.py) at `e855d0c0e1c049f5c24319eaebde497f9945edc1` (main) — product, determinant, verdict, broken PT trap

**Stage A — exact mathematical object.** H=[[iγ,κ],[κ,−iγ]] in M₂(Q[i]), H†η=ηH for η=[[κ,−iγ],[iγ,κ]]. For κ>0, det η=κ²−γ² and η is positive definite iff |γ|<κ; at equality singular. A scalar real shift preserves intertwining.

**Stage B — proposed target use.** Continuum already contains H+I at γ=2,κ=1 as a broken-PT ABSTAIN control. Add explicit metric determinant/intertwining checks as an independent gate for the unbroken case, boundary and broken case. The existing Hermitian sign checker remains the check on η.

**Recorded verification**

```json
{
  "metric_rows": [
    {
      "gamma": 1,
      "kappa": 2,
      "metric_determinant": "3",
      "metric_verdict": "PD"
    },
    {
      "gamma": 1,
      "kappa": 1,
      "metric_determinant": "0",
      "metric_verdict": "ABSTAIN"
    },
    {
      "gamma": 2,
      "kappa": 1,
      "metric_determinant": "-3",
      "metric_verdict": "indefinite"
    }
  ]
}
```

**Acceptance gate.** Require exact products, positive metric for (1,2), singular metric for (1,1), indefinite metric for (2,1). For spectral reality use the metric theorem only when η>0.

**Scope and limits.** Finite 2×2 dimer. No general non-Hermitian positivity or continuum physical claim.

#### I04 — Characteristic-two Cauchy minor certificate for small-field code controls (P1)

**Pinned source files**

- [0thernes/planaria/src/core/cauchy.js](https://github.com/0thernes/planaria/blob/8a294282b8b2f26a214af1366838df6d912a2e38/src/core/cauchy.js) at `8a294282b8b2f26a214af1366838df6d912a2e38` (main) — cauchyEntry and invertMatrixGF256
- [0thernes/planaria/lean/PlanariaProofs/GF256.lean](https://github.com/0thernes/planaria/blob/8a294282b8b2f26a214af1366838df6d912a2e38/lean/PlanariaProofs/GF256.lean) at `8a294282b8b2f26a214af1366838df6d912a2e38` (main) — universal characteristic-2 2×2 Cauchy theorem

**Pinned target files**

- [Foundation-0/gfq-codes/studies/expedition-gfq-distance-audit113/gfq_distance_oracle.py](https://github.com/Foundation-0/gfq-codes/blob/b58d382eace31fd16bc9c70b74e4603ca433e597/studies/expedition-gfq-distance-audit113/gfq_distance_oracle.py) at `b58d382eace31fd16bc9c70b74e4603ca433e597` (main) — GaloisField add, mul, inv

**Stage A — exact mathematical object.** For any char-2 field F, disjoint distinct x1,x2 and y1,y2 give C_ij=(x_i+y_j)^−1; numerator of determinant is (x1+x2)(y1+y2), divided by product of all four denominators, hence nonzero.

**Stage B — proposed target use.** Use target GF(8) (Conway polynomial x³+x+1) to exhaust all disjoint 2×2 coordinate pairs. Add independent Cauchy MDS generator microfixtures to distance-oracle field/rref controls.

**Recorded verification**

```json
{
  "GF8_disjoint_2x2_coordinate_pairs": 420,
  "singular": 0
}
```

**Acceptance gate.** 420 pairs checked with the target actual field arithmetic; add repeated/colliding coordinate mutants. Extend to k×k only with full determinant proof or finite exhaustive witnesses.

**Scope and limits.** GF(256) and GF(8) are different fields; no byte table transplant. Source license reserves commercial use. Transfer of classical mathematical identity only.

#### I07 — Two exact binary Golay presentations as shell-enumerator cross-check (P1)

**Pinned source files**

- [0thernes/octonionica/scripts/verify_exact.py](https://github.com/0thernes/octonionica/blob/ca1c8d892a558f8e5d9386edf75f6e8098655285/scripts/verify_exact.py) at `ca1c8d892a558f8e5d9386edf75f6e8098655285` (main) — Pillar IV quadratic nonresidue construction, 4096 codewords
- [0thernes/octonionica/lean/OctonionicaProofs/E8GolayMoonshine.lean](https://github.com/0thernes/octonionica/blob/ca1c8d892a558f8e5d9386edf75f6e8098655285/lean/OctonionicaProofs/E8GolayMoonshine.lean) at `ca1c8d892a558f8e5d9386edf75f6e8098655285` (main) — golay_exact_weight_enumerator and shell count

**Pinned target files**

- [Foundation-0/continuum/studies/leech-unconditional-pi-defect/LeechUnconditionalPiDefect/GolayLeechShell.lean](https://github.com/Foundation-0/continuum/blob/e855d0c0e1c049f5c24319eaebde497f9945edc1/studies/leech-unconditional-pi-defect/LeechUnconditionalPiDefect/GolayLeechShell.lean) at `e855d0c0e1c049f5c24319eaebde497f9945edc1` (main) — parityRow, golayRow, octadList_length

**Stage A — exact mathematical object.** A binary linear [24,12] code generated by 12 systematic rows has homogeneous enumerator W(X,Y)=Σ_{u∈F₂^12} X^(24−wt(uG))Y^wt(uG). Source and target use different parity presentations.

**Stage B — proposed target use.** Independently enumerate both row spaces and compare weight histogram and resulting Leech three-shape cardinality. The quadratic-nonresidue generator is an independent regression fixture for target shell counts and octad handling.

**Recorded verification**

```json
{
  "source_target_hist": {
    "0": 1,
    "8": 759,
    "12": 2576,
    "16": 759,
    "24": 1
  },
  "shell_count": 196560,
  "coordinate_equivalence_checked": false
}
```

**Acceptance gate.** Require rank 12, histogram 1,759,2576,759,1 at weights 0,8,12,16,24, and 196560 shell vectors via combinatorial count. For coordinate-specific shell moments prove explicit coordinate equivalence first.

**Scope and limits.** Existing octonionica PR #1 already exports source Golay rows and shell theta series. No duplicate return PR recommended. Weight histogram equality alone does not establish coordinate equivalence.

#### I11 — Doubled-spin Racah recurrence and exact signed-square oracle (P1)

**Pinned source files**

- [0thernes/libirrep/src/clebsch_gordan.c](https://github.com/0thernes/libirrep/blob/6c6acab7960bd747d32bc841c9d1f61a0051f1b7/src/clebsch_gordan.c) at `6c6acab7960bd747d32bc841c9d1f61a0051f1b7` (master) — wigner_3j_racah_small_, wigner_3j_series_, public CG formula

**Pinned target files**

- [Foundation-0/physics0/certs/quantum/quantum-angular-clebsch-gordan/src/racah.py](https://github.com/Foundation-0/physics0/blob/a83b24953312f65c6359ff72f0113ddac48e6427/certs/quantum/quantum-angular-clebsch-gordan/src/racah.py) at `a83b24953312f65c6359ff72f0113ddac48e6427` (main) — obstruction, expansion, cg and threej

**Stage A — exact mathematical object.** CG coefficients C^{JM}_{j₁m₁,j₂m₂} = (−1)^(j₁−j₂+M)√(2J+1) times the Wigner 3j symbol. Doubled integer arguments encode half-integers. Schulten–Gordon recurrence is a three-term exact identity over algebraic-real coefficients, with Racah signed-square Q oracle.

**Stage B — proposed target use.** Use pinned source C recurrence as independent numerical differential implementation of the existing exact physics0 CG oracle, especially around doubled-spin cutoff 30/32. Transfer recurrence identity and cross-check fixtures; retain exact signed squares as truth reference.

**Recorded verification**

```json
{
  "seed": 276,
  "admissible_cases": 2493,
  "max_absolute_error": 1.4432899320127035e-15,
  "boundary_2j_512": {
    "expected": "1",
    "actual": 0.0
  }
}
```

**Acceptance gate.** A deterministic seed-276 corpus of 2493 admissible cases at sampled doubled j₁,j₂≤100 agreed within 1.45e−15 absolute error. Add exact forbidden/zero fixtures plus large-series capacity boundary explicitly, and separate floating tolerance from exact claims.

**Scope and limits.** Numerical C evaluations are differential evidence only. No proof of full supported-range machine precision. The 2j=512 capacity witness is beyond stated j=200 regression range; use it for contract clarification.

#### I12 — Signed Laplacian conjugacy as a bipartite rigidity control (P1)

**Pinned source files**

- [0thernes/apollonian-sandpile-markov/lean/ApollonianSandpileMarkov/SandpileTropical.lean](https://github.com/0thernes/apollonian-sandpile-markov/blob/0661b87477fba2e4c776034299fd27a6c215fda9/lean/ApollonianSandpileMarkov/SandpileTropical.lean) at `0661b87477fba2e4c776034299fd27a6c215fda9` (main) — toppleList_laplacian_identity

**Pinned target files**

- [Foundation-0/incentre-lattices/studies/signless-laplacian-rigidity/verify_signless_laplacian_rigidity.py](https://github.com/Foundation-0/incentre-lattices/blob/afce671a319cb92378481e71b5d878dcc79ff25c/studies/signless-laplacian-rigidity/verify_signless_laplacian_rigidity.py) at `afce671a319cb92378481e71b5d878dcc79ff25c` (PR #119) — signless_laplacian and mat_rank_fraction

**Stage A — exact mathematical object.** For an undirected simple sink-free graph with adjacency A and degree D, toppling translation is s↦s−(D−A)u. If graph is bipartite, diagonal sign S with entries ±1 on parts satisfies S(D−A)S=D+A. Congruence preserves rank and inertia, and S bijectively maps the integer kernels.

**Stage B — proposed target use.** Add source toppling Laplacian as an independent signed-conjugate construction to #119. On path P4 and cycle C4 the target signless matrix is exactly SLS. The triangle gives L rank 2 but Q rank 3.

**Recorded verification**

```json
{
  "witnesses": [
    {
      "edges": [
        [
          0,
          1
        ],
        [
          1,
          2
        ],
        [
          2,
          3
        ]
      ],
      "conjugation": true,
      "rank_L": 3,
      "rank_Q": 3
    },
    {
      "edges": [
        [
          0,
          1
        ],
        [
          1,
          2
        ],
        [
          2,
          3
        ],
        [
          3,
          0
        ]
      ],
      "conjugation": true,
      "rank_L": 3,
      "rank_Q": 3
    },
    {
      "edges": [
        [
          0,
          1
        ],
        [
          1,
          2
        ],
        [
          2,
          0
        ]
      ],
      "conjugation": false,
      "rank_L": 2,
      "rank_Q": 3
    }
  ]
}
```

**Acceptance gate.** Check bipartite coloring precondition, conjugacy, and null vector mapping; triangle must reject conjugacy. Handle sinks with matched diagonal additions before applying identity.

**Scope and limits.** Toppling stability and nonnegative odometer constraints do not survive signed conjugation in general; no sandpile dynamics imported into rigidity.

### aska-physical (2)

#### I08 — Tree leaf Schur reduction as an independent truss relaxation oracle (P0)

**Pinned source files**

- [0thernes/ultrametrica/lean/UltrametricaProofs/BulkOperatorPositivity.lean](https://github.com/0thernes/ultrametrica/blob/d8ebe5eed90a44065829f2a8517d29f6776ae982/lean/UltrametricaProofs/BulkOperatorPositivity.lean) at `d8ebe5eed90a44065829f2a8517d29f6776ae982` (main) — tree_schur_pivot_stays_positive, tree_schur_elim_exact

**Pinned target files**

- [aska-physical/fibral-rigidity/studies/non-affine-schur-relaxation/schur_relaxation.py](https://github.com/aska-physical/fibral-rigidity/blob/76a79281b74a1d22f2c51446703721a3f3b605a8/studies/non-affine-schur-relaxation/schur_relaxation.py) at `76a79281b74a1d22f2c51446703721a3f3b605a8` (PR #16) — blocks, classify, solve_compatible, certify

**Stage A — exact mathematical object.** For real symmetric 2×2 [[D_p,−w],[−w,D_c]], D_c>0, elimination yields S=D_p−w²/D_c. If D_c>w>0 and D_p≥w then S>0. The forced equation has cleared RHS D_c b_p+w b_c.

**Stage B — proposed target use.** Specialize target block elimination K_ee,K_eu,K_uu to a scalar internal DOF and edge weight. Exact target variational and Schur forms agree on B_e=(1,1,0,0)^T, B_u=(−1,0,1,1)^T, unit weights and volume. Use cleared numerator as small fast pivot control for tree-like subsystems.

**Recorded verification**

```json
{
  "Dp": 2,
  "Dc": 3,
  "w": 1,
  "effective": "5/3",
  "checks": {
    "c_a_equals_c_b": true,
    "drop_psd": true,
    "eff_psd": true,
    "equilibrium": true,
    "softening": true
  }
}
```

**Acceptance gate.** Positive fixture 5/3; require abstention or explicit nullspace handling when D_c=0 and preserve existing compatible-floppy classification. Compare a scalar leaf elimination with full rational solve.

**Scope and limits.** Mathematical identity independently implemented; source license is Cosmogonic noncommercial. No code or derivative copying assumed. General periodic blocks and prestress may be indefinite/non-tree.

#### I09 — Jacobi endpoint variance and SSH Bloch spectral controls (P1)

**Pinned source files**

- [0thernes/spectral-eclipse-frontier/lean/SpectralEclipse/SpeedLimitAndDuality.lean](https://github.com/0thernes/spectral-eclipse-frontier/blob/e6f6cab6e35f1a70935e5eba49c0c39da763841c/lean/SpectralEclipse/SpeedLimitAndDuality.lean) at `e6f6cab6e35f1a70935e5eba49c0c39da763841c` (main) — jacobi_energy_variance_eq_b0_sq
- [0thernes/spectral-eclipse-frontier/lean/SpectralEclipse/Defs.lean](https://github.com/0thernes/spectral-eclipse-frontier/blob/e6f6cab6e35f1a70935e5eba49c0c39da763841c/lean/SpectralEclipse/Defs.lean) at `e6f6cab6e35f1a70935e5eba49c0c39da763841c` (main) — jacobiMatrix
- [0thernes/moonlab/src/algorithms/quantum_geometry/qgt.c](https://github.com/0thernes/moonlab/blob/cd3b2347e3739327548708073d7e4ac710cc6a6c/src/algorithms/quantum_geometry/qgt.c) at `cd3b2347e3739327548708073d7e4ac710cc6a6c` (master) — ssh_bloch

**Pinned target files**

- [aska-physical/optifab/studies/topological-photonics-transfer-gap/verify_topological_photonics_transfer_gap.py](https://github.com/aska-physical/optifab/blob/acf3545bb8592092589d819d9fe0c3053a197b82/studies/topological-photonics-transfer-gap/verify_topological_photonics_transfer_gap.py) at `acf3545bb8592092589d819d9fe0c3053a197b82` (PR #42) — chain, ssh and dispersion checks

**Stage A — exact mathematical object.** For symmetric real tridiagonal J with site a₀ and first hopping b₀, Var_{e₀}(J)=e₀^T J² e₀−a₀²=b₀². Target open SSH chain is a₀=0, alternating hoppings a,b. Periodic Bloch H(k)=(a+b cos k)σ_x+b sin k σ_y, H²=(a²+b²+2ab cos k)I.

**Stage B — proposed target use.** Add endpoint moment certificate to #42 as finite-chain control separate from the bulk gap. For 8-site a=1,b=2, moments m₁=0,m₂=1,m₄=5. Moonlab uses precisely the same periodic Hamiltonian, providing independent parameter and sign convention.

**Recorded verification**

```json
{
  "H00": 0,
  "second_moment": 1,
  "fourth_moment": 5,
  "bulk_samples": [
    "9",
    "1",
    "13/5",
    "9",
    "1",
    "13/5",
    "4",
    "0",
    "4/5",
    "100/9",
    "16/9",
    "164/45"
  ],
  "hopping_pairs": [
    [
      1,
      2
    ],
    [
      2,
      1
    ],
    [
      1,
      1
    ],
    [
      1,
      "7/3"
    ]
  ],
  "unit_circle_points": [
    [
      1,
      0
    ],
    [
      -1,
      0
    ],
    [
      "-3/5",
      "4/5"
    ]
  ]
}
```

**Acceptance gate.** Require endpoint variance identity and fourth moment for target chain; evaluate 12 exact bulk evaluations (four hopping pairs at three rational unit-circle points each) for bulk dispersion. Alter mass term or first bond and require corresponding moment change.

**Scope and limits.** Finite SSH chain is a Jacobi specialization; no transfer of PST, early state exclusion, infinite zero mode, optical fabrication yield or quantum speed-limit timing without extra assumptions.

### Proven-Commons (0)

The quick check covered codec, mcproof and proving-grounds. The CRC and theorem-parser comparisons are recorded in R04 and R14. No typed matching transfer met the admission gate.

## Rejected Analogies

| ID | Vocabulary association | Pinned source | Pinned target | Reason / counterexample |
| --- | --- | --- | --- | --- |
| R01 | Cyclic Hadamard = Sylvester/FWHT | [0thernes/barker-hadamard-frontier/examples/hadamard16.py](https://github.com/0thernes/barker-hadamard-frontier/blob/1769864985b1bc937e16a57ec9dd3f344b525be8/examples/hadamard16.py) at `1769864985b1bc937e16a57ec9dd3f344b525be8` (main) | [Moissanite-Labs/siliquant/studies/hadamard-dc-separation-pcwsc/exact_oracle.py](https://github.com/Moissanite-Labs/siliquant/blob/4300e377e084c31dd42a11c80b004da2d708dc1b/studies/hadamard-dc-separation-pcwsc/exact_oracle.py) at `4300e377e084c31dd42a11c80b004da2d708dc1b` (PR #178) | Z/16Z versus F₂⁴ translation. The same six-minus support census yields 0 vs 448; equality of matrix dimensions is insufficient. |
| R02 | Butson spectral non-tiling = binary quantization Hadamard or optical crystal tiling | [0thernes/fuglede-spectral-tiling-frontier/lean/FugledeAtlas/Witnesses/SpectralNonTiles.lean](https://github.com/0thernes/fuglede-spectral-tiling-frontier/blob/36078ecb4c2707ea04b0736091eb09300eaf5b74/lean/FugledeAtlas/Witnesses/SpectralNonTiles.lean) at `36078ecb4c2707ea04b0736091eb09300eaf5b74` (main)<br>[0thernes/chiral-group-tiling-frontier/lean/ChiralTiling/FourierDiode.lean](https://github.com/0thernes/chiral-group-tiling-frontier/blob/673ed1c3e0fb8a0ab08aa2f8a093529b58b7b464/lean/ChiralTiling/FourierDiode.lean) at `673ed1c3e0fb8a0ab08aa2f8a093529b58b7b464` (main) | [Moissanite-Labs/siliquant/studies/hadamard-dc-separation-pcwsc/exact_oracle.py](https://github.com/Moissanite-Labs/siliquant/blob/4300e377e084c31dd42a11c80b004da2d708dc1b/studies/hadamard-dc-separation-pcwsc/exact_oracle.py) at `4300e377e084c31dd42a11c80b004da2d708dc1b` (PR #178) | BH(6,3) lives in cyclotomic Z[ζ₃], six rows in an 81-element group and 6∤81. No real signed 2^m Walsh map or physical tiling realization follows. Nonabelian Fourier sums are representation-valued. |
| R03 | All graph Laplacians can be interchanged | [0thernes/apollonian-sandpile-markov/lean/ApollonianSandpileMarkov/SandpileTropical.lean](https://github.com/0thernes/apollonian-sandpile-markov/blob/0661b87477fba2e4c776034299fd27a6c215fda9/lean/ApollonianSandpileMarkov/SandpileTropical.lean) at `0661b87477fba2e4c776034299fd27a6c215fda9` (main) | [Foundation-0/incentre-lattices/studies/signless-laplacian-rigidity/verify_signless_laplacian_rigidity.py](https://github.com/Foundation-0/incentre-lattices/blob/afce671a319cb92378481e71b5d878dcc79ff25c/studies/signless-laplacian-rigidity/verify_signless_laplacian_rigidity.py) at `afce671a319cb92378481e71b5d878dcc79ff25c` (PR #119) | Triangle has rank(D−A)=2 but rank(D+A)=3; reject without bipartite sign conjugacy and matched diagonal. |
| R04 | Galois or erasure codec = CRC-32 | [0thernes/planaria/src/core/cauchy.js](https://github.com/0thernes/planaria/blob/8a294282b8b2f26a214af1366838df6d912a2e38/src/core/cauchy.js) at `8a294282b8b2f26a214af1366838df6d912a2e38` (main)<br>[0thernes/autophage/src/galois_math.c](https://github.com/0thernes/autophage/blob/0cc9a0cadfea9d178a9ce0f8e882e7162c5fb45b/src/galois_math.c) at `0cc9a0cadfea9d178a9ce0f8e882e7162c5fb45b` (main) | [Proven-Commons/codec/Codec/Crc32.lean](https://github.com/Proven-Commons/codec/blob/860b895c1a6449506d99f4b8b6c9dd8a9c5117e6/Codec/Crc32.lean) at `860b895c1a6449506d99f4b8b6c9dd8a9c5117e6` (main) | CRC shift-register remainder over F₂ with reflected degree-32 polynomial differs from GF(256) Cauchy/RS inverse and bit-matrix rank. CRC detection is not RS correction. |
| R05 | Spectral eclipse = SSH edge mode or photonic gap | [0thernes/spectral-eclipse-frontier/python/spectral_eclipse/core.py](https://github.com/0thernes/spectral-eclipse-frontier/blob/e6f6cab6e35f1a70935e5eba49c0c39da763841c/python/spectral_eclipse/core.py) at `e6f6cab6e35f1a70935e5eba49c0c39da763841c` (main) | [aska-physical/optifab/studies/topological-photonics-transfer-gap/verify_topological_photonics_transfer_gap.py](https://github.com/aska-physical/optifab/blob/acf3545bb8592092589d819d9fe0c3053a197b82/studies/topological-photonics-transfer-gap/verify_topological_photonics_transfer_gap.py) at `acf3545bb8592092589d819d9fe0c3053a197b82` (PR #42) | Time-dependent endpoint return zero uses spectral weights and phase; SSH bulk gap and finite boundary residual are different propositions. Only endpoint variance/moment and Bloch mapping promoted. |
| R06 | Path-integral Monte Carlo = exact quantum bootstrap | [0thernes/PIMC/PIMC.java](https://github.com/0thernes/PIMC/blob/39222e8695a0cc42fedc538fd233838b34526da8/PIMC.java) at `39222e8695a0cc42fedc538fd233838b34526da8` (main) | [Foundation-0/continuum/quantum_bootstrap/python/qbootstrap_exact.py](https://github.com/Foundation-0/continuum/blob/7e4b7caa6fc77ca8b541c033b3a28fbb403626e9/quantum_bootstrap/python/qbootstrap_exact.py) at `7e4b7caa6fc77ca8b541c033b3a28fbb403626e9` (PR #63) | Stochastic path/Metropolis sampling is not a Hankel PSD exclusion certificate. No exact model or energy-bound conversion established. |
| R07 | Complex FFT = exact finite-field NTT | [0thernes/spin_based_neural_network/src/neural_operator/fft.c](https://github.com/0thernes/spin_based_neural_network/blob/9e8f2d0cd5ee6eab5e297ad626e1f60aed6b0fef/src/neural_operator/fft.c) at `9e8f2d0cd5ee6eab5e297ad626e1f60aed6b0fef` (main) | [Foundation-0/silic0n/certs/machine-arithmetic/fourier-dft-cooley-tukey-parseval/primefield.py](https://github.com/Foundation-0/silic0n/blob/e9de1cfff2e8e9919bd32380cfc9bb106ed16e13/certs/machine-arithmetic/fourier-dft-cooley-tukey-parseval/primefield.py) at `e9de1cfff2e8e9919bd32380cfc9bb106ed16e13` (main) | Butterfly DAG is structurally similar but C double complex roots and F_p roots with exact modular inverse have distinct numerical and algebraic contracts. No new source exact field kernel. |
| R08 | Posit / q4-log = lattice E8 or 4-bit NVFP4 | [0thernes/ftl-substrate/src/posit16.c](https://github.com/0thernes/ftl-substrate/blob/f3b9811fe8ba9589af2b972b4a159553a151e171/src/posit16.c) at `f3b9811fe8ba9589af2b972b4a159553a151e171` (main)<br>[0thernes/gpt2-basic/scripts/quantize_gpt2_basic.py](https://github.com/0thernes/gpt2-basic/blob/f1d51a48c37309714bf63f3ebae524814fa5c40b/scripts/quantize_gpt2_basic.py) at `f1d51a48c37309714bf63f3ebae524814fa5c40b` (main) | [Moissanite-Labs/hone/studies/shifted-e8p-readout/rotation.py](https://github.com/Moissanite-Labs/hone/blob/886257a04d6ecee94fb049ed296d5e20577c5dd5/studies/shifted-e8p-readout/rotation.py) at `886257a04d6ecee94fb049ed296d5e20577c5dd5` (PR #24) | Posit regime/exponent and row-scaled log codebook differ from geometric E8 shaping. No isometry or matching decoded alphabet. |
| R09 | Neuralese spectral entropy = squared-energy guard | [0thernes/neuralese/src/adversary/geometry.js](https://github.com/0thernes/neuralese/blob/2527d67355524c873be7acfa0b5560af0076f144/src/adversary/geometry.js) at `2527d67355524c873be7acfa0b5560af0076f144` (main) | [Moissanite-Labs/siliquant/siliquant/lowrank_spectral_guards.py](https://github.com/Moissanite-Labs/siliquant/blob/21a68db623b75809cb69eb047698da04bb4db8fb/siliquant/lowrank_spectral_guards.py) at `21a68db623b75809cb69eb047698da04bb4db8fb` (PR #203) | Neuralese normalizes σ_i by Σσ, target squared energy normalizes σ_i² by Σσ². For σ=(3,1) top share is 3/4 versus 9/10. PR #8 already edits adversary/geometry.js and linalg.js. |
| R10 | Class-relative Yang–Mills no-go = continuum quantum mechanical spectral bracket | [0thernes/round-square/RoundSquare.lean](https://github.com/0thernes/round-square/blob/591aa9a7e8551819a356b5f6274b0232c1411a1c/RoundSquare.lean) at `591aa9a7e8551819a356b5f6274b0232c1411a1c` (main) | [Foundation-0/continuum/studies/yangmills_massgap_tunneling_bootstrap/python/ym_massgap_exact.py](https://github.com/Foundation-0/continuum/blob/8d4e291e8f957c1f0146bb4715ee78288b4e7ab1/studies/yangmills_massgap_tunneling_bootstrap/python/ym_massgap_exact.py) at `8d4e291e8f957c1f0146bb4715ee78288b4e7ab1` (PR #65) | Formal arena and ClayPair hypotheses do not instantiate two-mode Hamiltonian x²y² or establish an exact mass gap for 4D Yang–Mills. |
| R11 | Black-hole shadow ray fate = Kerr superradiance caustic threshold | [0thernes/black-hole-simulation-lab/tests/geodesic_tests.cpp](https://github.com/0thernes/black-hole-simulation-lab/blob/5e49e2ceaf0d0c354fed486cea0c0062c5f03e9f/tests/geodesic_tests.cpp) at `5e49e2ceaf0d0c354fed486cea0c0062c5f03e9f` (main) | [Foundation-0/fractals/studies/kerr-superradiance-caustic/verify.py](https://github.com/Foundation-0/fractals/blob/e884cf35d9338bdbc856e576bc8192a76dca58d2/studies/kerr-superradiance-caustic/verify.py) at `e884cf35d9338bdbc856e576bc8192a76dca58d2` (PR #68) | Schwarzschild null ray turning equation and leading-order Kerr superradiance threshold polynomial address different observables. Physics0 already has photon-extremum identity; proprietary source and PR #9 overlap geodesic tests. |
| R12 | Descartes circle curvature = Hermitian Descartes sign test or electrostatic determinant | [0thernes/apollonian-sandpile-markov/lean/ApollonianSandpileMarkov/ApollonianReciprocity.lean](https://github.com/0thernes/apollonian-sandpile-markov/blob/0661b87477fba2e4c776034299fd27a6c215fda9/lean/ApollonianSandpileMarkov/ApollonianReciprocity.lean) at `0661b87477fba2e4c776034299fd27a6c215fda9` (main) | [Foundation-0/continuum/studies/hermitian-descartes-abstain/verify_abstain.py](https://github.com/Foundation-0/continuum/blob/e855d0c0e1c049f5c24319eaebde497f9945edc1/studies/hermitian-descartes-abstain/verify_abstain.py) at `e855d0c0e1c049f5c24319eaebde497f9945edc1` (main)<br>[Foundation-0/point-charges/studies/atiyah-sutcliffe-h3/verify_atiyah_sutcliffe_h3.py](https://github.com/Foundation-0/point-charges/blob/13ad276f9d10da3597fd643a24971285c1c74495/studies/atiyah-sutcliffe-h3/verify_atiyah_sutcliffe_h3.py) at `13ad276f9d10da3597fd643a24971285c1c74495` (PR #43) | Lorentzian Vieta reflection on curvature quadruples, Descartes sign variations of characteristic coefficients, and projective spinor determinants are different objects. |
| R13 | Contextuality SDP triangle cuts = CSS distance Farkas certificates | [0thernes/pauli-contextuality-lab/tracks/spectral-bounds/scripts/c3_exact_optima_check.py](https://github.com/0thernes/pauli-contextuality-lab/blob/5c4a55e41181b88e347a823091602fa394859690/tracks/spectral-bounds/scripts/c3_exact_optima_check.py) at `5c4a55e41181b88e347a823091602fa394859690` (main) | [Foundation-0/gfq-codes/projects/qedist-gfq-farkas/verify_qedist_gfq_farkas.py](https://github.com/Foundation-0/gfq-codes/blob/1fbc201dbad5b7eb612349325cb5df15776638c9/projects/qedist-gfq-farkas/verify_qedist_gfq_farkas.py) at `1fbc201dbad5b7eb612349325cb5df15776638c9` (PR #25) | Integer PSD slack certificate on 64 Pauli signs with frustrated triangles vs nonnegative linear multipliers on CSS satisfied-check rows. No explicit constraint reduction supplied. |
| R14 | Generic exact verification = Proven-Commons theorem-parser policy | [0thernes/rosette-wire/src/math/algebra/smith/normal/smith-normal-form/src/smith.lisp](https://github.com/0thernes/rosette-wire/blob/bb34bbe7536f2ea9829dc302c6a578e9fdd877a0/src/math/algebra/smith/normal/smith-normal-form/src/smith.lisp) at `bb34bbe7536f2ea9829dc302c6a578e9fdd877a0` (main)<br>[0thernes/god-formal-palomar/GodFormal/FixedPointDynamics.lean](https://github.com/0thernes/god-formal-palomar/blob/4dbca728590cef7427f5907deb0d049b303e4ddc/GodFormal/FixedPointDynamics.lean) at `4dbca728590cef7427f5907deb0d049b303e4ddc` (main) | [Proven-Commons/proving-grounds/lean/CheckAst.lean](https://github.com/Proven-Commons/proving-grounds/blob/c0e472f2ff96796cf8bc3c82b8e696451a95ca3d/lean/CheckAst.lean) at `c0e472f2ff96796cf8bc3c82b8e696451a95ca3d` (main)<br>[Proven-Commons/mcproof/src/mcproof/lean_harness.py](https://github.com/Proven-Commons/mcproof/blob/3a43cf0a615127f834a8970bb21b218db8348da1/src/mcproof/lean_harness.py) at `3a43cf0a615127f834a8970bb21b218db8348da1` (PR #19) | SNF unimodularity and scalar drift are semantic certificates; syntax allowlists and sandbox checks have different input/output contracts. No concrete shared checker invariant identified. |
| R15 | PINN residual or Turing instability = exact continuum fluid/elastic oracle | [0thernes/PINN/src/loss_functions.c](https://github.com/0thernes/PINN/blob/8ec293633e4716f7c93d04a34b573afb4032e9d4/src/loss_functions.c) at `8ec293633e4716f7c93d04a34b573afb4032e9d4` (main)<br>[0thernes/cellular-engine-omega/lean/OmegaCellularProofs/TuringFeinbergCRNT.lean](https://github.com/0thernes/cellular-engine-omega/blob/bf7391d104bb217eb8835018e9f218b29376f2fe/lean/OmegaCellularProofs/TuringFeinbergCRNT.lean) at `bf7391d104bb217eb8835018e9f218b29376f2fe` (main) | [Foundation-0/gravity/studies/symplectic-virial-jeans-schur-certs/python/verify_symplectic_jeans.py](https://github.com/Foundation-0/gravity/blob/9ce59dd2784c584d0e842de581e75bb23472d332/studies/symplectic-virial-jeans-schur-certs/python/verify_symplectic_jeans.py) at `9ce59dd2784c584d0e842de581e75bb23472d332` (PR #37) | Loss scalar, linear reaction-diffusion J−k²D and Jeans gravitational matrix use distinct state variables and coefficients. Equal-diffusion trace/determinant condition alone cannot certify Jeans modes. |
| R16 | Piezo-optical CGI or generic geometry = exact refraction / mesh rigidity | [0thernes/xenophora/src/shaders/pde.glsl.js](https://github.com/0thernes/xenophora/blob/7b9532381dd66ace7c15b5e987c11797ec9fb8ea/src/shaders/pde.glsl.js) at `7b9532381dd66ace7c15b5e987c11797ec9fb8ea` (main) | [Foundation-0/bayt-al-hikma/studies/ibn-sahl-anaclastic-optics/oracle.py](https://github.com/Foundation-0/bayt-al-hikma/blob/2d62ecbf7b16bf1b21410b02ddb012820e095aea/studies/ibn-sahl-anaclastic-optics/oracle.py) at `2d62ecbf7b16bf1b21410b02ddb012820e095aea` (PR #33)<br>[aska-physical/fibral-rigidity/studies/double-bridge-bloch-homogenization/zone.py](https://github.com/aska-physical/fibral-rigidity/blob/ca2e2795abb4215347c4cff1f798ac366fbc4cf5/studies/double-bridge-bloch-homogenization/zone.py) at `ca2e2795abb4215347c4cff1f798ac366fbc4cf5` (PR #12) | Shader fields and rendering names do not establish material stiffness, Snell-law rational hyperboloid or Bloch enclosure equivalence. |
| R17 | SVD discarded squared norm = quantized LLM quality | [0thernes/moonlab/src/algorithms/tensor_network/svd_compress.c](https://github.com/0thernes/moonlab/blob/cd3b2347e3739327548708073d7e4ac710cc6a6c/src/algorithms/tensor_network/svd_compress.c) at `cd3b2347e3739327548708073d7e4ac710cc6a6c` (master) | [Moissanite-Labs/siliquant/siliquant/lowrank_spectral_guards.py](https://github.com/Moissanite-Labs/siliquant/blob/21a68db623b75809cb69eb047698da04bb4db8fb/siliquant/lowrank_spectral_guards.py) at `21a68db623b75809cb69eb047698da04bb4db8fb` (PR #203) | Frobenius truncation controls a linear matrix approximation. It supplies no specific output token, quantization policy or latency claim without an explicit downstream bound. |

## Ranked outbound SOP-23 return-PR shortlist

All five are scout-only candidates. The relevant default branches, open PRs, issue lists, licensing and contribution policies are recorded below. Proposed verification gates remain prospective.

### O01 — #1 — 0thernes/quantum_geometric_tensor — Repair Householder QR strides and complex conjugation

**Classification.** Reproduced algorithmic correctness bug

**Pinned default.** `master` at `770994aa8ddd858e6bb16eebb25250a7b9f67c96`

- [0thernes/quantum_geometric_tensor/src/quantum_geometric/core/matrix_qr.c](https://github.com/0thernes/quantum_geometric_tensor/blob/770994aa8ddd858e6bb16eebb25250a7b9f67c96/src/quantum_geometric/core/matrix_qr.c) at `770994aa8ddd858e6bb16eebb25250a7b9f67c96` (master) — compute_householder_vector, apply_householder, compute_qr_decomposition and compute_hessenberg_form
- [0thernes/quantum_geometric_tensor/include/quantum_geometric/core/matrix_qr.h](https://github.com/0thernes/quantum_geometric_tensor/blob/770994aa8ddd858e6bb16eebb25250a7b9f67c96/include/quantum_geometric/core/matrix_qr.h) at `770994aa8ddd858e6bb16eebb25250a7b9f67c96` (master) — QR and Hessenberg API contracts

**Witness.** Pinned source compiled with gcc -std=c11 -O2 -fPIC -shared and actual repository headers. For A=[[3,0],[4,1]], routine returns true, QR[1,0]≈−1.316717 rather than 4. For A=(3i,4)^T, it returns true and R[1,0]≈2.4i. Exact explanation for latter: v=(-5+3i,4)/√50, the implemented reflector leaves second entry 12i/5. Rank-deficient diag(1,0) returns false; contract on rank-deficient input needs explicit definition.

**Additional CPU witness runs preserved in log item_95 and item_107**

| Input (row-major) | Shape | Returned | Recorded failure |
| --- | --- | --- | --- |
| [3,0,4,1] | 2×2 | true | QR[1,0] ≈ −1.316717099 vs 4. Gram[0,0] ≈ 0.429349723 vs 1. Target PR #203 rejected the frame. |
| [3i,4] | 2×1 | true | R[1,0] ≈ 2.400000095i instead of 0. QR ≈ (5.904+4.680i,1.120−3.072i). |
| [1,2,3,4] | 2×2 | true | QR ≈ (0.99999957,0.79999935,−4.16942043,−6.47559678). |
| [1,1,1,0,0,1] | 3×2 | true | QR ≈ (0.99999976,0.21132472,−1.39384698,−0.76595910,−0.57735032,1). |
| [1,0,0,0] | 2×2 | false | Rank-deficient input; contract clarification. |
| [3,4,4,−3] | 2×2 | true | Recorded Q and R in JSON; Q is not orthogonal. |
| [3,1,4,2] | 2×2 | true | Recorded Q and R in JSON; Q is not orthogonal. |

The pinned C implementation uses reduced submatrix dimensions as physical strides, starts right-accumulation at the wrong row/column offset, and uses an unsuitable real-sign reflector for general complex pivots. The same helper and stride convention appear in Hessenberg reduction. Its unsigned loop bound n−2 also needs a small-n guard. The complex and real failures are reproduced; Hessenberg and small-n concerns are static review findings.

**Proposed patch.** Use complex phase x₀/|x₀| (or 1 at zero) for reflector. Apply to R with original leading dimension n. Accumulate Q on trailing columns of all rows with correct v and v* products. Treat a zero tail as an identity reflector. Apply same stride/conjugation fix to Hessenberg and handle n<3 before unsigned n−2. Remove unused workspace allocation after correctness review.

**Verification gate.** CPU-only C tests for real 2×2, complex 2×1, tall 3×2, rank-deficient and near-zero cases. Verify ||QR−A||, ||Q*Q−I||, strict lower R residual; for Hessenberg verify similarity and band residual. Run sanitizers and project test subset on a CPU build. No GPU/Lake prerequisite for the counterexample.

**Contribution route.** MIT; no root CONTRIBUTING.md at master. GitHub repo is a fork, so confirm its maintained public default branch and normal PR target before later submission. No open issues/PRs or non-default branches observed.

**License.** [MIT](https://github.com/0thernes/quantum_geometric_tensor/blob/770994aa8ddd858e6bb16eebb25250a7b9f67c96/LICENSE)

**CONTRIBUTING.md.** Absent at pinned default branch.

**Open PRs and non-default branches.** 0 open PRs, 0 additional branches in scout snapshot.

**Open issues.** None observed.

**Recorded check**

```json
{
  "positive_gram_polynomial": [
    "1",
    "-26",
    "9"
  ],
  "bad_frame_rejected": "Q must have orthonormal columns",
  "source_Q": [
    [
      -0.5999999046325684,
      -0.7999999523162842
    ],
    [
      0.26334357261657715,
      1.0755417346954346
    ]
  ],
  "source_R": [
    [
      -4.999999046325684,
      -0.7999999523162842
    ],
    [
      4.76837158203125e-07,
      -0.6000000238418579
    ]
  ],
  "QR_10": -1.3167170990806198,
  "gram_00": 0.42934972279755357
}
```

### O02 — #2 — 0thernes/xenophora — Integrate the Stuart–Landau phase exactly in the split CGLE step

**Classification.** Exact analytic counterexample to advertised nonlinear integration

**Pinned default.** `main` at `7b9532381dd66ace7c15b5e987c11797ec9fb8ea`

- [0thernes/xenophora/src/shaders/pde.glsl.js](https://github.com/0thernes/xenophora/blob/7b9532381dd66ace7c15b5e987c11797ec9fb8ea/src/shaders/pde.glsl.js) at `7b9532381dd66ace7c15b5e987c11797ec9fb8ea` (main) — PDE_STEP_FS: dPhi, rNext and mat2 rotation
- [0thernes/xenophora/tests/shaders.test.mjs](https://github.com/0thernes/xenophora/blob/7b9532381dd66ace7c15b5e987c11797ec9fb8ea/tests/shaders.test.mjs) at `7b9532381dd66ace7c15b5e987c11797ec9fb8ea` (main) — operator-split CGLE radial-factor test

**Witness.** For spatially uniform A with |A|²=1, no injection, c₂=1 and Δt=1/50, radial solution is constant. ODE phase is −1/50 while shader uses −7/250 (1.4 multiplier); phase error −1/125. Exact ODE integral for initial ρ=|A|² is Δφ=−(c₂/2)log(1+ρ(e^(2Δt)−1)).

**Proposed patch.** Use analytic phase formula alongside existing radial update for positive r² and stable near-zero branch. Preserve the split diffusion/injection sequence. If 1.4 was an intentional visual enhancement, document it and distinguish it from the exact PDE step before changing visual semantics.

**Verification gate.** Extend zero-dependency tests with analytic uniform oscillator, ρ=0, ρ=1, c₂=0, composition over two steps, and small Δt. Verify shader semantics separately on supported renderer when authorized; scout uses only scalar derivation, no GPU.

**Contribution route.** MIT; CONTRIBUTING.md invites PDE integrator work, zero runtime dependencies and npm test. Three open enhancement issues concern new specimen, MIDI and WebGPU; no phase fix in observed issues, no branches/PRs.

**License.** [MIT](https://github.com/0thernes/xenophora/blob/7b9532381dd66ace7c15b5e987c11797ec9fb8ea/LICENSE)

**CONTRIBUTING.md.** [Pinned contribution instructions](https://github.com/0thernes/xenophora/blob/7b9532381dd66ace7c15b5e987c11797ec9fb8ea/CONTRIBUTING.md)

**Open PRs and non-default branches.** 0 open PRs, 0 additional branches in scout snapshot.

**Open issues.** [#3 [Specimen]: VII · Hyperbolic Coxeter Honeycomb & Dual-Mode Quasicrystal Cavern](https://github.com/0thernes/xenophora/issues/3), [#2 [Feature]: Microphone / MIDI spectral coupling into CGLE dispersion & 4D Clifford rotation](https://github.com/0thernes/xenophora/issues/2), [#1 [Feature]: Optional WebGPU compute backend for true 3D volumetric 128^3 CGLE PDE](https://github.com/0thernes/xenophora/issues/1)

**Recorded check**

```json
{
  "r_squared": 1,
  "c2": 1,
  "dt": "1/50",
  "exact_phase": "-1/50",
  "shader_phase": "-7/250",
  "error": "-1/125"
}
```

### O03 — #3 — 0thernes/libirrep — Make Racah factorial initialization concurrency-safe; state series capacity

**Classification.** Static C data-race proof plus reproduced range ambiguity

**Pinned default.** `master` at `6c6acab7960bd747d32bc841c9d1f61a0051f1b7`

- [0thernes/libirrep/src/clebsch_gordan.c](https://github.com/0thernes/libirrep/blob/6c6acab7960bd747d32bc841c9d1f61a0051f1b7/src/clebsch_gordan.c) at `6c6acab7960bd747d32bc841c9d1f61a0051f1b7` (master) — init_small_factorial_, small_factorial_, small_factorial_init_, IRREP_3J_MAX_SERIES
- [0thernes/libirrep/include/irrep/clebsch_gordan.h](https://github.com/0thernes/libirrep/blob/6c6acab7960bd747d32bc841c9d1f61a0051f1b7/include/irrep/clebsch_gordan.h) at `6c6acab7960bd747d32bc841c9d1f61a0051f1b7` (master) — numerical range and selection-rule zero convention
- [0thernes/libirrep/tests/test_clebsch_gordan.c](https://github.com/0thernes/libirrep/blob/6c6acab7960bd747d32bc841c9d1f61a0051f1b7/tests/test_clebsch_gordan.c) at `6c6acab7960bd747d32bc841c9d1f61a0051f1b7` (master) — small/large spin numeric regressions

**Witness.** Concurrent first calls to the small-j Racah code access the same non-atomic initialization flag and write/read the same static double table without synchronization. No happens-before relation exists. Independently, CG(0,0;256,0|256,0) in doubled notation (0,0,512,0,512,0) is exactly +1 but returns 0.0 when series length is 513. The latter exceeds advertised j=200 regression coverage, so it is a capacity-contract control rather than a documented-range failure.

**Proposed patch.** Use compile-time const factorial data or C11 once initialization compatible with project portability. Preserve numerical convention. Make the 512 capacity explicit or allocate a bounded checked dynamic recurrence workspace if maintainers want extended supported range. Prefer separate small patch for race and separate range/API discussion.

**Verification gate.** Add concurrent first-call test (TSan where supported) and existing ASan/UBSan/lint. Confirm common spin cases against signed-square Racah reference. Test N=512/513 and distinguish invalid selection rules from resource limits in documentation.

**Contribution route.** MIT; CONTRIBUTING.md requires C11, libc/libm, positive and negative API tests, make asan ubsan and lint. No open issues, branches or PRs. Fork target/maintainer review needed. Race diagnosis is code-level, not TSan-reproduced.

**License.** [MIT](https://github.com/0thernes/libirrep/blob/6c6acab7960bd747d32bc841c9d1f61a0051f1b7/LICENSE)

**CONTRIBUTING.md.** [Pinned contribution instructions](https://github.com/0thernes/libirrep/blob/6c6acab7960bd747d32bc841c9d1f61a0051f1b7/CONTRIBUTING.md)

**Open PRs and non-default branches.** 0 open PRs, 0 additional branches in scout snapshot.

**Open issues.** None observed.

**Recorded check**

```json
{
  "seed": 276,
  "admissible_cases": 2493,
  "max_absolute_error": 1.4432899320127035e-15,
  "boundary_2j_512": {
    "expected": "1",
    "actual": 0.0
  }
}
```

### O04 — #4 — 0thernes/barker-hadamard-frontier — Replace redundant circulant Gram loop with exact autocorrelation scan

**Classification.** Provable redundant-work elimination

**Pinned default.** `main` at `1769864985b1bc937e16a57ec9dd3f344b525be8`

- [0thernes/barker-hadamard-frontier/src/barker_frontier/core.py](https://github.com/0thernes/barker-hadamard-frontier/blob/1769864985b1bc937e16a57ec9dd3f344b525be8/src/barker_frontier/core.py) at `1769864985b1bc937e16a57ec9dd3f344b525be8` (main) — is_int_circulant_hadamard and periodic_autocorrelation
- [0thernes/barker-hadamard-frontier/lean/BarkerFrontier/Spec.lean](https://github.com/0thernes/barker-hadamard-frontier/blob/1769864985b1bc937e16a57ec9dd3f344b525be8/lean/BarkerFrontier/Spec.lean) at `1769864985b1bc937e16a57ec9dd3f344b525be8` (main) — IsIntCirculantHadamard definitions
- [0thernes/barker-hadamard-frontier/tests/test_all.py](https://github.com/0thernes/barker-hadamard-frontier/blob/1769864985b1bc937e16a57ec9dd3f344b525be8/tests/test_all.py) at `1769864985b1bc937e16a57ec9dd3f344b525be8` (main) — empty sequence, bool rejection, property and differential cases

**Witness.** C(a)_{ri}=a[(i−r) mod n]; (C^TC)_{ij}=Σ_r a[(i−r) mod n]a[(j−r) mod n]=R_(j−i mod n)(a). Unit signs give diagonal n. Current implementation loops n² entries and sums n terms; checking n−1 distinct nontrivial correlations costs O(n²), preserves exact semantics and rejection of bool. Exhaustive 1023 sign words of lengths 0..9 matched.

**Proposed patch.** Retain is_pm_one and source empty-sequence convention. Check periodic_autocorrelation at shifts 1..n−1 (symmetry permits floor(n/2) later). Implement independent exhaustive parity and performance control without weakening theorem statements.

**Verification gate.** Differential against original Gram on lengths 0..12 and existing order-16 suite; non-±1/bool inputs; existing Rust/C/pytest/Hypothesis mutation suite and just verify before submission. Scout ran only finite Python check, no Lake.

**Contribution route.** Apache-2.0 code, CC-BY-4.0 docs. CONTRIBUTING.md welcomes computational improvements subject to differential and kernel policy. No open issues/PRs/extra branches. Present this as an optimization.

**License.** [Apache-2.0](https://github.com/0thernes/barker-hadamard-frontier/blob/1769864985b1bc937e16a57ec9dd3f344b525be8/LICENSE)

**CONTRIBUTING.md.** [Pinned contribution instructions](https://github.com/0thernes/barker-hadamard-frontier/blob/1769864985b1bc937e16a57ec9dd3f344b525be8/CONTRIBUTING.md)

**Open PRs and non-default branches.** 0 open PRs, 0 additional branches in scout snapshot.

**Open issues.** None observed.

**Recorded check**

```json
{
  "sign_words": 1023,
  "mismatch": 0,
  "invalid_word_original_rejects": true
}
```

### O05 — #5 — 0thernes/gpt2-basic — Choose log-q4 code by actual integer decoded error

**Classification.** Exact discrete objective improvement, not a claimed production quality defect

**Pinned default.** `main` at `f1d51a48c37309714bf63f3ebae524814fa5c40b`

- [0thernes/gpt2-basic/scripts/quantize_gpt2_basic.py](https://github.com/0thernes/gpt2-basic/blob/f1d51a48c37309714bf63f3ebae524814fa5c40b/scripts/quantize_gpt2_basic.py) at `f1d51a48c37309714bf63f3ebae524814fa5c40b` (main) — nearest_log_q4_code and quantize_rows_q4

**Witness.** Synthetic row [5,2], scale=5 and element 2. Existing normalized floor objective picks code 4 (1536/4096), restores 1; code 5 (2048/4096) restores 2 exactly. Independent AST-only invocation of the actual function reproduced this. This occurs because floor quantization of normalized target and floor decoding are two different operations.

**Proposed patch.** If objective is minimize original integer storage reconstruction error, score each actual integer-decoded candidate, tie-break by lowest magnitude code and retain sign-zero canonicalization. Consider keeping historical codec selection as a versioned legacy mode if artifact reproducibility demands it. No file-format change required for candidate levels.

**Verification gate.** Synthetic rows across positive/negative and min/max scales; exhaustive decoded-error oracle incl. ties, zero and clamp; host/DOS parity and existing release verification gates later. Do not touch model files in scout; no production quality metrics claimed.

**Contribution route.** MIT; CONTRIBUTING.md asks for small verifiable changes, unit tests, format/workspace gates, and reproducible release artifacts if affected. No open issues/PRs/extra branches. Fork target review; discuss intended objective before patch.

**License.** [MIT](https://github.com/0thernes/gpt2-basic/blob/f1d51a48c37309714bf63f3ebae524814fa5c40b/LICENSE)

**CONTRIBUTING.md.** [Pinned contribution instructions](https://github.com/0thernes/gpt2-basic/blob/f1d51a48c37309714bf63f3ebae524814fa5c40b/CONTRIBUTING.md)

**Open PRs and non-default branches.** 0 open PRs, 0 additional branches in scout snapshot.

**Open issues.** None observed.

**Recorded check**

```json
{
  "synthetic_row": [
    5,
    2
  ],
  "scale": 5,
  "value": 2,
  "actual_code": 4,
  "actual_decode": 1,
  "alternative_code": 5,
  "alternative_decode": 2
}
```

## Held outbound findings and duplicate routes

The following nine entries preserve the scout’s defect observations, issue-first routing, possible defects requiring further contract checks, and overlapping active work. Neither they nor duplicate PRs enter the five-candidate count.

### H01 — 0thernes/spectral-eclipse-frontier

**Classification.** STATIC_DEFECT_ISSUE_FIRST

**Pinned source.** [0thernes/spectral-eclipse-frontier/python/spectral_eclipse/core.py](https://github.com/0thernes/spectral-eclipse-frontier/blob/e6f6cab6e35f1a70935e5eba49c0c39da763841c/python/spectral_eclipse/core.py) at `e6f6cab6e35f1a70935e5eba49c0c39da763841c` (main)

**Finding.** persymmetric_weights checks increasing differences but accepts [0,+inf]; log_inv is all −inf and subtracting max yields NaN. Add finiteness check before diff and normalization plus finite-result guard. Static IEEE-754 diagnosis; NumPy unavailable in base environment, so no runtime reproduction.

**Route.** CONTRIBUTING.md specifies single-maintainer direct main and external structured issues. Hold issue-first, do not count as a return PR. Existing invalid-input test lacks infinity. Apache-2.0.

**Verification gate.** Reject nonfinite input [0,+inf] before differences. Require finite normalized weights on ordinary spectra and explicit error on NaN/infinity. NumPy runtime reproduction remains pending.

**License.** [Apache-2.0](https://github.com/0thernes/spectral-eclipse-frontier/blob/e6f6cab6e35f1a70935e5eba49c0c39da763841c/LICENSE)

**Contribution policy.** [Pinned CONTRIBUTING.md](https://github.com/0thernes/spectral-eclipse-frontier/blob/e6f6cab6e35f1a70935e5eba49c0c39da763841c/CONTRIBUTING.md)

### H02 — 0thernes/fuglede-spectral-tiling-frontier

**Classification.** EXISTING_PR_OVERLAP

**Pinned source.** [0thernes/fuglede-spectral-tiling-frontier/lean/FugledeAtlas/Witnesses/SpectralNonTiles.lean](https://github.com/0thernes/fuglede-spectral-tiling-frontier/blob/36078ecb4c2707ea04b0736091eb09300eaf5b74/lean/FugledeAtlas/Witnesses/SpectralNonTiles.lean) at `36078ecb4c2707ea04b0736091eb09300eaf5b74` (main)

**Finding.** Exact M=144 reduced cyclotomic spectrum verification already in open #1, including tests/test_fuglede_frontier_suite.py.

**Route.** Duplicate blocked; verify existing PR.

**Existing PR files.** [tests/test_fuglede_frontier_suite.py](https://github.com/0thernes/fuglede-spectral-tiling-frontier/blob/eb7f6ad0243673ea92fa06f5709b779ecbbd5cf8/tests/test_fuglede_frontier_suite.py) at `eb7f6ad0243673ea92fa06f5709b779ecbbd5cf8` ([PR](https://github.com/0thernes/fuglede-spectral-tiling-frontier/pull/1))

**License.** [Apache-2.0](https://github.com/0thernes/fuglede-spectral-tiling-frontier/blob/36078ecb4c2707ea04b0736091eb09300eaf5b74/LICENSE)

**Contribution policy.** [Pinned CONTRIBUTING.md](https://github.com/0thernes/fuglede-spectral-tiling-frontier/blob/36078ecb4c2707ea04b0736091eb09300eaf5b74/CONTRIBUTING.md)

### H03 — 0thernes/octonionica

**Classification.** EXISTING_PR_OVERLAP

**Pinned source.** [0thernes/octonionica/scripts/verify_exact.py](https://github.com/0thernes/octonionica/blob/ca1c8d892a558f8e5d9386edf75f6e8098655285/scripts/verify_exact.py) at `ca1c8d892a558f8e5d9386edf75f6e8098655285` (main)

**Finding.** Open #1 adds test/LatticeShells.lean and test/lattice_shells.py, exports actual Golay rows and minimal-shell coordinates, and compares theta series through q^60.

**Route.** Duplicate blocked; inward Golay fixture still useful.

**Existing PR files.** [test/LatticeShells.lean](https://github.com/0thernes/octonionica/blob/1f514c3771ff2c6b0637c3d92fdb75089de6f426/test/LatticeShells.lean) at `1f514c3771ff2c6b0637c3d92fdb75089de6f426` ([PR](https://github.com/0thernes/octonionica/pull/1)); [test/lattice_shells.py](https://github.com/0thernes/octonionica/blob/1f514c3771ff2c6b0637c3d92fdb75089de6f426/test/lattice_shells.py) at `1f514c3771ff2c6b0637c3d92fdb75089de6f426` ([PR](https://github.com/0thernes/octonionica/pull/1))

**License.** [Apache-2.0](https://github.com/0thernes/octonionica/blob/ca1c8d892a558f8e5d9386edf75f6e8098655285/LICENSE)

**Contribution policy.** [Pinned CONTRIBUTING.md](https://github.com/0thernes/octonionica/blob/ca1c8d892a558f8e5d9386edf75f6e8098655285/CONTRIBUTING.md)

### H04 — 0thernes/black-hole-simulation-lab

**Classification.** EXISTING_PR_OVERLAP_RESTRICTIVE_TERMS

**Pinned source.** [0thernes/black-hole-simulation-lab/tests/geodesic_tests.cpp](https://github.com/0thernes/black-hole-simulation-lab/blob/5e49e2ceaf0d0c354fed486cea0c0062c5f03e9f/tests/geodesic_tests.cpp) at `5e49e2ceaf0d0c354fed486cea0c0062c5f03e9f` (main)

**Finding.** Schwarzschild photon sphere and ray checks overlap PR #9, which modifies tests/geodesic_tests.cpp.

**Route.** All-rights-reserved license and contribution assignment terms. Hold any new contribution pending terms/authorization.

**Existing PR files.** [tests/geodesic_tests.cpp](https://github.com/0thernes/black-hole-simulation-lab/blob/9114db2f0876ea5acbe539acac77570e76da2d1c/tests/geodesic_tests.cpp) at `9114db2f0876ea5acbe539acac77570e76da2d1c` ([PR](https://github.com/0thernes/black-hole-simulation-lab/pull/9))

**License.** [Proprietary all rights reserved; contribution assignment](https://github.com/0thernes/black-hole-simulation-lab/blob/5e49e2ceaf0d0c354fed486cea0c0062c5f03e9f/LICENSE)

**Contribution policy.** [Pinned CONTRIBUTING.md](https://github.com/0thernes/black-hole-simulation-lab/blob/5e49e2ceaf0d0c354fed486cea0c0062c5f03e9f/CONTRIBUTING.md)

### H05 — 0thernes/PINN

**Classification.** STATIC_DEFECT_LICENSE_ABSENT

**Pinned source.** [0thernes/PINN/src/loss_functions.c](https://github.com/0thernes/PINN/blob/8ec293633e4716f7c93d04a34b573afb4032e9d4/src/loss_functions.c) at `8ec293633e4716f7c93d04a34b573afb4032e9d4` (main)

**Finding.** Local loss variable is read during its own initializer via adaptive_normalization(&loss,1) in multiple residual functions.

**Route.** No LICENSE or CONTRIBUTING.md in root; hold implementation and external contribution.

**Verification gate.** Compute an initialized raw residual, pass its address to normalization only after assignment, and verify finite loss or a defined zero-normalization response for the three residual functions.

**License.** No detected root LICENSE

**Contribution policy.** Root CONTRIBUTING.md absent.

### H06 — 0thernes/PIMC

**Classification.** STATIC_DEFECTS_LICENSE_ABSENT

**Pinned source.** [0thernes/PIMC/PIMC.java](https://github.com/0thernes/PIMC/blob/39222e8695a0cc42fedc538fd233838b34526da8/PIMC.java) at `39222e8695a0cc42fedc538fd233838b34526da8` (main)

**Finding.** For accepted proposal j=0, assignment x[j]=xt occurs after x[N]=x[0]; endpoint copy stays stale until later update. M=N/5 initialized before N is configured, and initialize() calls V(i,s) rather than V(s,i).

**Route.** No LICENSE or CONTRIBUTING.md; hold external patch and no sampling claims.

**Verification gate.** Test accepted j=0 updates with x[N]=x[0] immediately afterward, confirm M after configuring N, and exercise V(s,i) with distinct potential selectors and site indices.

**License.** No detected root LICENSE

**Contribution policy.** Root CONTRIBUTING.md absent.

### H07 — 0thernes/neuralese

**Classification.** EXISTING_PR_OVERLAP_LICENSE_ABSENT

**Pinned source.** [0thernes/neuralese/src/adversary/geometry.js](https://github.com/0thernes/neuralese/blob/2527d67355524c873be7acfa0b5560af0076f144/src/adversary/geometry.js) at `2527d67355524c873be7acfa0b5560af0076f144` (main)

**Finding.** Open #8 touches src/adversary/geometry.js and src/linalg.js among 206 files.

**Route.** No license on live main; active competing change, no new PR candidate.

**Existing PR files.** [src/adversary/geometry.js](https://github.com/0thernes/neuralese/blob/39a9559adda6eaab37054e306bd3b2c1f40e8771/src/adversary/geometry.js) at `39a9559adda6eaab37054e306bd3b2c1f40e8771` ([PR](https://github.com/0thernes/neuralese/pull/8)); [src/linalg.js](https://github.com/0thernes/neuralese/blob/39a9559adda6eaab37054e306bd3b2c1f40e8771/src/linalg.js) at `39a9559adda6eaab37054e306bd3b2c1f40e8771` ([PR](https://github.com/0thernes/neuralese/pull/8))

**License.** No detected root LICENSE

**Contribution policy.** Root CONTRIBUTING.md absent.

### H08 — 0thernes/planaria

**Classification.** NO_UNADDRESSED_DEFECT_ESTABLISHED

**Pinned source.** [0thernes/planaria/src/core/cauchy.js](https://github.com/0thernes/planaria/blob/8a294282b8b2f26a214af1366838df6d912a2e38/src/core/cauchy.js) at `8a294282b8b2f26a214af1366838df6d912a2e38` (main)

**Finding.** Cauchy and RS verification reviewed. No specific unaddressed coding defect established.

**Route.** Noncommercial source-available license; standalone mathematical checks only.

**License.** [Cosmogonic noncommercial (source-available)](https://github.com/0thernes/planaria/blob/8a294282b8b2f26a214af1366838df6d912a2e38/LICENSE)

**Contribution policy.** Root CONTRIBUTING.md absent.

### H09 — 0thernes/tensorcore

**Classification.** POTENTIAL_DEFECT_CONTRACT_PENDING

**Pinned source.** [0thernes/tensorcore/bindings/pytorch/tensorcore_torch/sparse_24.py](https://github.com/0thernes/tensorcore/blob/553823c7c56807f70ef3f628e491ba307df43b7d/bindings/pytorch/tensorcore_torch/sparse_24.py) at `553823c7c56807f70ef3f628e491ba307df43b7d` (master)

**Finding.** The sparse_gemm beta≠0 path allocates torch.empty output when out=None, then reads that into the native buffer. Contract/branch overlap needs additional review.

**Route.** MIT but two non-default branches and device-backed normal entry point. Hold until focused native API contract/CPU regression is validated.

**Verification gate.** Clarify whether beta≠0 requires caller-provided out. Confirm native semantics and branch overlap, then test caller-supplied output and the omitted-output contract without device-backed benchmark claims.

**License.** [MIT](https://github.com/0thernes/tensorcore/blob/553823c7c56807f70ef3f628e491ba307df43b7d/LICENSE)

**Contribution policy.** [Pinned CONTRIBUTING.md](https://github.com/0thernes/tensorcore/blob/553823c7c56807f70ef3f628e491ba307df43b7d/CONTRIBUTING.md)

## Source repository inventory and SOP-9 screen

| Repository / scope | Pinned default HEAD | License | CONTRIBUTING | Additional branches | Open PRs | Disposition |
| --- | --- | --- | --- | --- | --- | --- |
| [0thernes/tensorcore](https://github.com/0thernes/tensorcore) (primary_15) | master `553823c7c56807f70ef3f628e491ba307df43b7d` | [MIT](https://github.com/0thernes/tensorcore/blob/553823c7c56807f70ef3f628e491ba307df43b7d/LICENSE) | [Present](https://github.com/0thernes/tensorcore/blob/553823c7c56807f70ef3f628e491ba307df43b7d/CONTRIBUTING.md) | 2 | 0 | 2:4 magnitude pruning and C ABI; branch overlap and hardware-dependent throughput hold. |
| [0thernes/libirrep](https://github.com/0thernes/libirrep) (primary_15) | master `6c6acab7960bd747d32bc841c9d1f61a0051f1b7` | [MIT](https://github.com/0thernes/libirrep/blob/6c6acab7960bd747d32bc841c9d1f61a0051f1b7/LICENSE) | [Present](https://github.com/0thernes/libirrep/blob/6c6acab7960bd747d32bc841c9d1f61a0051f1b7/CONTRIBUTING.md) | 0 | 0 | I11 and O03; numerical cross-check and thread-safe factorial table. |
| [0thernes/quantum_geometric_tensor](https://github.com/0thernes/quantum_geometric_tensor) (primary_15) | master `770994aa8ddd858e6bb16eebb25250a7b9f67c96` | [MIT](https://github.com/0thernes/quantum_geometric_tensor/blob/770994aa8ddd858e6bb16eebb25250a7b9f67c96/LICENSE) | Absent | 0 | 0 | I03/O01: reproduced broken QR on real and complex inputs. |
| [0thernes/spin_based_neural_network](https://github.com/0thernes/spin_based_neural_network) (primary_15) | main `9e8f2d0cd5ee6eab5e297ad626e1f60aed6b0fef` | [MIT](https://github.com/0thernes/spin_based_neural_network/blob/9e8f2d0cd5ee6eab5e297ad626e1f60aed6b0fef/LICENSE) | [Present](https://github.com/0thernes/spin_based_neural_network/blob/9e8f2d0cd5ee6eab5e297ad626e1f60aed6b0fef/CONTRIBUTING.md) | 0 | 0 | Complex FFT structural screen; R07 domain mismatch with exact prime-field NTT. |
| [0thernes/PINN](https://github.com/0thernes/PINN) (primary_15) | main `8ec293633e4716f7c93d04a34b573afb4032e9d4` | No detected root LICENSE | Absent | 0 | 0 | Uninitialized loss passed to normalization; license absent, held. |
| [0thernes/PIMC](https://github.com/0thernes/PIMC) (primary_15) | main `39222e8695a0cc42fedc538fd233838b34526da8` | No detected root LICENSE | Absent | 0 | 0 | Sampling and ring invariant; license absent, R06. |
| [0thernes/moonlab](https://github.com/0thernes/moonlab) (primary_15) | master `cd3b2347e3739327548708073d7e4ac710cc6a6c` | [MIT](https://github.com/0thernes/moonlab/blob/cd3b2347e3739327548708073d7e4ac710cc6a6c/LICENSE) | [Present](https://github.com/0thernes/moonlab/blob/cd3b2347e3739327548708073d7e4ac710cc6a6c/CONTRIBUTING.md) | 13 | 0 | I09 bulk Hamiltonian corroboration; SVD compression also screened. |
| [0thernes/black-hole-simulation-lab](https://github.com/0thernes/black-hole-simulation-lab) (primary_15) | main `5e49e2ceaf0d0c354fed486cea0c0062c5f03e9f` | [Proprietary all rights reserved; contribution assignment](https://github.com/0thernes/black-hole-simulation-lab/blob/5e49e2ceaf0d0c354fed486cea0c0062c5f03e9f/LICENSE) | [Present](https://github.com/0thernes/black-hole-simulation-lab/blob/5e49e2ceaf0d0c354fed486cea0c0062c5f03e9f/CONTRIBUTING.md) | 4 | 3 | Known Schwarzschild operator overlap with physics0; direct code reuse and outbound held owing to proprietary terms; R11. |
| [0thernes/ftl-substrate](https://github.com/0thernes/ftl-substrate) (primary_15) | main `f3b9811fe8ba9589af2b972b4a159553a151e171` | [PolyForm Noncommercial 1.0.0](https://github.com/0thernes/ftl-substrate/blob/f3b9811fe8ba9589af2b972b4a159553a151e171/LICENSE) | Absent | 2 | 1 | Noncommercial posit format differs from low-bit lattice quantizer, R08. |
| [0thernes/planaria](https://github.com/0thernes/planaria) (primary_15) | main `8a294282b8b2f26a214af1366838df6d912a2e38` | [Cosmogonic noncommercial (source-available)](https://github.com/0thernes/planaria/blob/8a294282b8b2f26a214af1366838df6d912a2e38/LICENSE) | Absent | 0 | 0 | I04 mathematical specialization; source-available noncommercial license. |
| [0thernes/barker-hadamard-frontier](https://github.com/0thernes/barker-hadamard-frontier) (primary_15) | main `1769864985b1bc937e16a57ec9dd3f344b525be8` | [Apache-2.0](https://github.com/0thernes/barker-hadamard-frontier/blob/1769864985b1bc937e16a57ec9dd3f344b525be8/LICENSE) | [Present](https://github.com/0thernes/barker-hadamard-frontier/blob/1769864985b1bc937e16a57ec9dd3f344b525be8/CONTRIBUTING.md) | 0 | 0 | I01/O04 exact XOR/cyclic distinction; Python core separately examined. |
| [0thernes/fuglede-spectral-tiling-frontier](https://github.com/0thernes/fuglede-spectral-tiling-frontier) (primary_15) | main `36078ecb4c2707ea04b0736091eb09300eaf5b74` | [Apache-2.0](https://github.com/0thernes/fuglede-spectral-tiling-frontier/blob/36078ecb4c2707ea04b0736091eb09300eaf5b74/LICENSE) | [Present](https://github.com/0thernes/fuglede-spectral-tiling-frontier/blob/36078ecb4c2707ea04b0736091eb09300eaf5b74/CONTRIBUTING.md) | 0 | 1 | R02; existing PR #1 covers M=144 cyclotomic certificate. |
| [0thernes/spectral-eclipse-frontier](https://github.com/0thernes/spectral-eclipse-frontier) (primary_15) | main `e6f6cab6e35f1a70935e5eba49c0c39da763841c` | [Apache-2.0](https://github.com/0thernes/spectral-eclipse-frontier/blob/e6f6cab6e35f1a70935e5eba49c0c39da763841c/LICENSE) | [Present](https://github.com/0thernes/spectral-eclipse-frontier/blob/e6f6cab6e35f1a70935e5eba49c0c39da763841c/CONTRIBUTING.md) | 0 | 0 | I09 exact variance theorem in Lean; issue-first nonfinite input finding H01. |
| [0thernes/apollonian-sandpile-markov](https://github.com/0thernes/apollonian-sandpile-markov) (primary_15) | main `0661b87477fba2e4c776034299fd27a6c215fda9` | [Apache-2.0](https://github.com/0thernes/apollonian-sandpile-markov/blob/0661b87477fba2e4c776034299fd27a6c215fda9/LICENSE) | [Present](https://github.com/0thernes/apollonian-sandpile-markov/blob/0661b87477fba2e4c776034299fd27a6c215fda9/CONTRIBUTING.md) | 0 | 0 | I12 sign-conjugate Laplacians restricted to bipartite graphs. |
| [0thernes/coded-pir-mlwe-complexity-lab](https://github.com/0thernes/coded-pir-mlwe-complexity-lab) (primary_15) | main `87187302007b08e10eb0d7a519b0932cde95ed36` | [Apache-2.0](https://github.com/0thernes/coded-pir-mlwe-complexity-lab/blob/87187302007b08e10eb0d7a519b0932cde95ed36/LICENSE) | [Present](https://github.com/0thernes/coded-pir-mlwe-complexity-lab/blob/87187302007b08e10eb0d7a519b0932cde95ed36/CONTRIBUTING.md) | 0 | 0 | I02 exact 7-product tensor; lower-bound proof not replayed. |
| [0thernes/autophage](https://github.com/0thernes/autophage) (supplemental) | main `0cc9a0cadfea9d178a9ce0f8e882e7162c5fb45b` | [Apache-2.0 text (API NOASSERTION)](https://github.com/0thernes/autophage/blob/0cc9a0cadfea9d178a9ce0f8e882e7162c5fb45b/LICENSE) | [Present](https://github.com/0thernes/autophage/blob/0cc9a0cadfea9d178a9ce0f8e882e7162c5fb45b/CONTRIBUTING.md) | 0 | 0 | Exact 8-bit linear operations; no protocol-field map to Proven-Commons, R04. |
| [0thernes/cellular-engine-omega](https://github.com/0thernes/cellular-engine-omega) (supplemental) | main `bf7391d104bb217eb8835018e9f218b29376f2fe` | [Apache-2.0 text, CC-BY-4.0 prose (API NOASSERTION)](https://github.com/0thernes/cellular-engine-omega/blob/bf7391d104bb217eb8835018e9f218b29376f2fe/LICENSE) | [Present](https://github.com/0thernes/cellular-engine-omega/blob/bf7391d104bb217eb8835018e9f218b29376f2fe/CONTRIBUTING.md) | 0 | 0 | Exact 2×2 reaction-diffusion criteria, no kinetic-species mapping to target, R15. |
| [0thernes/chiral-group-tiling-frontier](https://github.com/0thernes/chiral-group-tiling-frontier) (supplemental) | main `673ed1c3e0fb8a0ab08aa2f8a093529b58b7b464` | [Apache-2.0](https://github.com/0thernes/chiral-group-tiling-frontier/blob/673ed1c3e0fb8a0ab08aa2f8a093529b58b7b464/LICENSE) | [Present](https://github.com/0thernes/chiral-group-tiling-frontier/blob/673ed1c3e0fb8a0ab08aa2f8a093529b58b7b464/CONTRIBUTING.md) | 0 | 0 | Nonabelian representation-valued Fourier sum, R02/R07. |
| [0thernes/god-formal-palomar](https://github.com/0thernes/god-formal-palomar) (supplemental) | main `4dbca728590cef7427f5907deb0d049b303e4ddc` | [Apache-2.0](https://github.com/0thernes/god-formal-palomar/blob/4dbca728590cef7427f5907deb0d049b303e4ddc/LICENSE) | Absent | 0 | 0 | I10 exact bounded scalar fixed-point drift. |
| [0thernes/gpt2-basic](https://github.com/0thernes/gpt2-basic) (supplemental) | main `f1d51a48c37309714bf63f3ebae524814fa5c40b` | [MIT](https://github.com/0thernes/gpt2-basic/blob/f1d51a48c37309714bf63f3ebae524814fa5c40b/LICENSE) | [Present](https://github.com/0thernes/gpt2-basic/blob/f1d51a48c37309714bf63f3ebae524814fa5c40b/CONTRIBUTING.md) | 0 | 0 | O05 verified toy decoded-error improvement; no model artifacts. |
| [0thernes/monodromia](https://github.com/0thernes/monodromia) (supplemental) | main `3e6613856feeb110a47be52310568c071db9fd58` | [Apache-2.0](https://github.com/0thernes/monodromia/blob/3e6613856feeb110a47be52310568c071db9fd58/LICENSE) | [Present](https://github.com/0thernes/monodromia/blob/3e6613856feeb110a47be52310568c071db9fd58/CONTRIBUTING.md) | 0 | 0 | I06 metric gate for the exact continuum dimer. |
| [0thernes/neuralese](https://github.com/0thernes/neuralese) (supplemental) | main `2527d67355524c873be7acfa0b5560af0076f144` | No detected root LICENSE | Absent | 8 | 3 | R09 singular-value mass versus squared energy; active #8 changes this file, license absent. |
| [0thernes/octonionica](https://github.com/0thernes/octonionica) (supplemental) | main `ca1c8d892a558f8e5d9386edf75f6e8098655285` | [Apache-2.0](https://github.com/0thernes/octonionica/blob/ca1c8d892a558f8e5d9386edf75f6e8098655285/LICENSE) | [Present](https://github.com/0thernes/octonionica/blob/ca1c8d892a558f8e5d9386edf75f6e8098655285/CONTRIBUTING.md) | 0 | 1 | I07 independent presentation; PR #1 already explores shell theta-series differential tests. |
| [0thernes/pauli-contextuality-lab](https://github.com/0thernes/pauli-contextuality-lab) (supplemental) | main `5c4a55e41181b88e347a823091602fa394859690` | [Apache-2.0](https://github.com/0thernes/pauli-contextuality-lab/blob/5c4a55e41181b88e347a823091602fa394859690/LICENSE) | [Present](https://github.com/0thernes/pauli-contextuality-lab/blob/5c4a55e41181b88e347a823091602fa394859690/CONTRIBUTING.md) | 0 | 0 | Contextuality triangle-cut PSD certificate; exact but target LP variables differ, R13. |
| [0thernes/quantum-phasespace-rigidity](https://github.com/0thernes/quantum-phasespace-rigidity) (supplemental) | main `c12d112bce9e049ae0ddebcb70cd364241a62f61` | [Apache-2.0](https://github.com/0thernes/quantum-phasespace-rigidity/blob/c12d112bce9e049ae0ddebcb70cd364241a62f61/LICENSE) | [Present](https://github.com/0thernes/quantum-phasespace-rigidity/blob/c12d112bce9e049ae0ddebcb70cd364241a62f61/CONTRIBUTING.md) | 0 | 0 | I05 graph stabilizer enumerator. |
| [0thernes/rosette-wire](https://github.com/0thernes/rosette-wire) (supplemental) | main `bb34bbe7536f2ea9829dc302c6a578e9fdd877a0` | [Apache-2.0](https://github.com/0thernes/rosette-wire/blob/bb34bbe7536f2ea9829dc302c6a578e9fdd877a0/LICENSE) | [Present](https://github.com/0thernes/rosette-wire/blob/bb34bbe7536f2ea9829dc302c6a578e9fdd877a0/CONTRIBUTING.md) | 1 | 0 | Exact integer homology/SNF; generic proof-code overlap alone does not identify a new target, R14. |
| [0thernes/round-square](https://github.com/0thernes/round-square) (supplemental) | main `591aa9a7e8551819a356b5f6274b0232c1411a1c` | [MIT](https://github.com/0thernes/round-square/blob/591aa9a7e8551819a356b5f6274b0232c1411a1c/LICENSE) | Absent | 0 | 0 | R10 formal arena/class-relative obstruction is distinct from finite-dimensional YM energy brackets. |
| [0thernes/ultrametrica](https://github.com/0thernes/ultrametrica) (supplemental) | main `d8ebe5eed90a44065829f2a8517d29f6776ae982` | [Cosmogonic noncommercial (source-available)](https://github.com/0thernes/ultrametrica/blob/d8ebe5eed90a44065829f2a8517d29f6776ae982/LICENSE) | Absent | 0 | 0 | I08 scalar Schur restriction; mathematical transfer only. |
| [0thernes/xenophora](https://github.com/0thernes/xenophora) (supplemental) | main `7b9532381dd66ace7c15b5e987c11797ec9fb8ea` | [MIT](https://github.com/0thernes/xenophora/blob/7b9532381dd66ace7c15b5e987c11797ec9fb8ea/LICENSE) | [Present](https://github.com/0thernes/xenophora/blob/7b9532381dd66ace7c15b5e987c11797ec9fb8ea/CONTRIBUTING.md) | 0 | 0 | O02 exact phase correction; optical geometry vocabulary held. |

### Non-default branches and open PR overlap

#### 0thernes/tensorcore

- Branch `diloco-state-serialization` at `bf3420e1de31978cd0239b9e86a689ea34932bcf` — 131 changed/added, 36 removed paths vs default. Changed deep-read paths: bindings/pytorch/tensorcore_torch/sparse_24.py.
- Branch `feature/tc-cuda-p0` at `3e6afaee22eeb01fc084de8cbdb2ea3ece5e92e6` — 0 changed/added, 0 removed paths vs default. Changed deep-read paths: none.

#### 0thernes/moonlab

- Branch `astra/v123-release` at `d07f21288cd6235e06281563c85bbd9b2d74c12c` — 119 changed/added, 62 removed paths vs default. Changed deep-read paths: none.
- Branch `codex/v121-portability-fix` at `5221a46a34bdf22f98f21ade8333e5307ac776cd` — 52 changed/added, 30 removed paths vs default. Changed deep-read paths: none.
- Branch `dynamic-qubits` at `c6041c57bb183b6d8ca106c653cde7b920d254cc` — 362 changed/added, 1113 removed paths vs default. Changed deep-read paths: src/algorithms/tensor_network/svd_compress.c.
- Branch `feat/v121-hidden-portability-5221a46` at `5221a46a34bdf22f98f21ade8333e5307ac776cd` — 52 changed/added, 30 removed paths vs default. Changed deep-read paths: none.
- Branch `feat/v121-portability-b74bce7` at `b74bce7868822429407f8714db558b4efd2232da` — 52 changed/added, 30 removed paths vs default. Changed deep-read paths: none.
- Branch `fix/browser-parity-entry` at `1884933a7b87afdccc4de8bd07ecb1b42d016ca4` — 217 changed/added, 66 removed paths vs default. Changed deep-read paths: none.
- Branch `fix/macho-weak-import` at `deb63b5b5f866d916156b563c7ac135939991f60` — 359 changed/added, 349 removed paths vs default. Changed deep-read paths: src/algorithms/quantum_geometry/qgt.c, src/algorithms/tensor_network/svd_compress.c.
- Branch `qgtl-vendor-local-moonlab-e578884` at `969a9c1395b431013829075167be2f28975fc6cb` — 576 changed/added, 359 removed paths vs default. Changed deep-read paths: src/algorithms/quantum_geometry/qgt.c, src/algorithms/tensor_network/svd_compress.c.
- Branch `release-evidence/v1.2.1` at `cce8b48a4a74296dd62c927d882db3c8feeb8fd2` — 70 changed/added, 1421 removed paths vs default. Changed deep-read paths: none.
- Branch `repair/v1.2.0-npm` at `e400d0d325b53600cf3fcd93a76a52aae862c2c8` — 223 changed/added, 87 removed paths vs default. Changed deep-read paths: src/algorithms/quantum_geometry/qgt.c.
- Branch `repair/v1.2.0` at `362360a6ff7c366dd10dbcb3b59cec4f8362fa0d` — 287 changed/added, 87 removed paths vs default. Changed deep-read paths: src/algorithms/quantum_geometry/qgt.c.
- Branch `ulg` at `b33a3c38cb2a0ec0195788ff085b817e4a2d6d14` — 169 changed/added, 66 removed paths vs default. Changed deep-read paths: none.
- Branch `wasm-solvers` at `07bdcf151f3f692925d69bd51da45b09538981fe` — 304 changed/added, 929 removed paths vs default. Changed deep-read paths: src/algorithms/tensor_network/svd_compress.c.

#### 0thernes/black-hole-simulation-lab

- Branch `cursor/research-archive-and-starfield-b952` at `9114db2f0876ea5acbe539acac77570e76da2d1c` — 47 changed/added, 13 removed paths vs default. Changed deep-read paths: tests/geodesic_tests.cpp.
- Branch `dependabot/github_actions/actions/setup-python-7` at `f2cd0fab271ba490c54c82eddadcc16c9fde0c30` — 8 changed/added, 32 removed paths vs default. Changed deep-read paths: none.
- Branch `dependabot/pip/lxml-gte-6.1.3` at `89c8598982388ebe27a7b27d479edda267da0da4` — 9 changed/added, 25 removed paths vs default. Changed deep-read paths: none.
- Branch `gh-pages` at `92e03109f94ebc78dd9c3e59ae499f4af9a57cc1` — 6 changed/added, 226 removed paths vs default. Changed deep-read paths: none.
- [PR #9 — Archive the research feed, add the star field, and stage the CUDA port](https://github.com/0thernes/black-hole-simulation-lab/pull/9) at `9114db2f0876ea5acbe539acac77570e76da2d1c` (40 changed files). Base `050455db866d32eb115d0cd1a39f9b90a76fdd6f`.
- [PR #8 — deps: update lxml requirement from >=5.0 to >=6.1.3](https://github.com/0thernes/black-hole-simulation-lab/pull/8) at `89c8598982388ebe27a7b27d479edda267da0da4` (1 changed files). Base `ba7e5c94d102c9c111d5cabb1a6c8915357c5ac7`.
- [PR #6 — ci: bump actions/setup-python from 5 to 7](https://github.com/0thernes/black-hole-simulation-lab/pull/6) at `f2cd0fab271ba490c54c82eddadcc16c9fde0c30` (1 changed files). Base `d5b7a0bfb10854efd8c6b339a245833b35ab4128`.

#### 0thernes/ftl-substrate

- Branch `cursor/exec-layer-c951` at `a6590ca68c07f1a810aee85b18146b4eddb689de` — 14 changed/added, 75 removed paths vs default. Changed deep-read paths: none.
- Branch `cursor/ftl-substrate-v0-c951` at `8558c4c67ca09d2c1921f450c72b8e19d1b06070` — 16 changed/added, 76 removed paths vs default. Changed deep-read paths: none.
- [PR #2 — Microcode traces under the interpreter, short of a host JIT](https://github.com/0thernes/ftl-substrate/pull/2) at `a6590ca68c07f1a810aee85b18146b4eddb689de` (8 changed files). Base `8558c4c67ca09d2c1921f450c72b8e19d1b06070`.

#### 0thernes/fuglede-spectral-tiling-frontier

- [PR #1 — Cross-check the M=144 masks by real cyclotomic reduction](https://github.com/0thernes/fuglede-spectral-tiling-frontier/pull/1) at `eb7f6ad0243673ea92fa06f5709b779ecbbd5cf8` (3 changed files). Base `36078ecb4c2707ea04b0736091eb09300eaf5b74`.

#### 0thernes/neuralese

- Branch `cursor/adversary-lab-1ffa` at `2b98cdf8b70f5a045fcb3903519fc112d428f2fb` — 28 changed/added, 59 removed paths vs default. Changed deep-read paths: none.
- Branch `cursor/deep-walkthrough-a3c6` at `d19747bf074be8c4d247815130183089a7193052` — 23 changed/added, 19 removed paths vs default. Changed deep-read paths: none.
- Branch `cursor/forge-nest-cpu-35bd` at `3f2925510e9dc0661e64cc76e7f684dedac3230e` — 28 changed/added, 41 removed paths vs default. Changed deep-read paths: none.
- Branch `cursor/never-subtract-features-54d2` at `39a9559adda6eaab37054e306bd3b2c1f40e8771` — 204 changed/added, 6 removed paths vs default. Changed deep-read paths: src/adversary/geometry.js.
- Branch `cursor/weight-machine-64b7` at `35e0cdb4d99d5cd573f1896f73170f78b08e2236` — 11 changed/added, 0 removed paths vs default. Changed deep-read paths: none.
- Branch `dependabot/npm_and_yarn/npm_and_yarn-02577e4bd3` at `27b11b0f41c336ff1624a69db149c952bd0af670` — 1 changed/added, 0 removed paths vs default. Changed deep-read paths: none.
- Branch `gh-pages` at `fd532fdf123453d947609fffe99bb3bc3001386e` — 480 changed/added, 450 removed paths vs default. Changed deep-read paths: none.
- Branch `stage-v13` at `95076f06f60302329da7a404586a18df1861ac1b` — 178 changed/added, 393 removed paths vs default. Changed deep-read paths: none.
- [PR #9 — Bump glob from 13.0.6 to 14.0.9 in the npm_and_yarn group across 1 directory](https://github.com/0thernes/neuralese/pull/9) at `27b11b0f41c336ff1624a69db149c952bd0af670` (1 changed files). Base `2527d67355524c873be7acfa0b5560af0076f144`.
- [PR #8 — Fix shell, worker, and path bugs without adding features](https://github.com/0thernes/neuralese/pull/8) at `39a9559adda6eaab37054e306bd3b2c1f40e8771` (206 changed files). Base `2527d67355524c873be7acfa0b5560af0076f144`.
- [PR #6 — fix: add bounds check on read in harness.c (CWE-125)](https://github.com/0thernes/neuralese/pull/6) at `09c15632507882c8f403b3310c8bf2ad7879ab13` (1 changed files). Base `e223f28dbdb1da518af4fa41a8e810ebd1a8ff18`.

#### 0thernes/octonionica

- [PR #1 — Cross-check the E8 and Leech shells against the Pillar IV series through q^60](https://github.com/0thernes/octonionica/pull/1) at `1f514c3771ff2c6b0637c3d92fdb75089de6f426` (3 changed files). Base `ca1c8d892a558f8e5d9386edf75f6e8098655285`.

#### 0thernes/rosette-wire

- Branch `eshkol/dialect-rational-float-ad` at `0d46699b0c43ca3027121f57b437e26f6e3c4fb3` — 8 changed/added, 0 removed paths vs default. Changed deep-read paths: none.

## Target repository inventory

| Org / repo | Pinned default HEAD | Selected open PR heads | Deep reads |
| --- | --- | --- | --- |
| Foundation-0/bayt-al-hikma | main `b6e008cddf75fcbd802c14f9efe248894749c5d3` | [#33](https://github.com/Foundation-0/bayt-al-hikma/pull/33) `2d62ecbf7b16bf1b21410b02ddb012820e095aea` (16 file records) | 1 |
| Foundation-0/continuum | main `e855d0c0e1c049f5c24319eaebde497f9945edc1` | [#63](https://github.com/Foundation-0/continuum/pull/63) `7e4b7caa6fc77ca8b541c033b3a28fbb403626e9` (25 file records)<br>[#64](https://github.com/Foundation-0/continuum/pull/64) `8574951aacbaa83bc63b31b35ff597f0a2b185c6` (19 file records)<br>[#65](https://github.com/Foundation-0/continuum/pull/65) `8d4e291e8f957c1f0146bb4715ee78288b4e7ab1` (16 file records)<br>[#81](https://github.com/Foundation-0/continuum/pull/81) `163f49a3a03760262a4f0d60c913092f4ead534d` (18 file records)<br>[#83](https://github.com/Foundation-0/continuum/pull/83) `964c1d8a6bc9a412b6e7e3f805a37fdc2ab88789` (6 file records)<br>[#84](https://github.com/Foundation-0/continuum/pull/84) `1cc1db390e4a3828cbfbd5b7190f072d0de9ce7f` (6 file records) | 4 |
| Foundation-0/fractals | main `2d2836d2f902908e34cf9d825072ef0d4e71e827` | [#68](https://github.com/Foundation-0/fractals/pull/68) `e884cf35d9338bdbc856e576bc8192a76dca58d2` (6 file records)<br>[#70](https://github.com/Foundation-0/fractals/pull/70) `e7eaf31359dcd8346e200e31f17125f48347fa9b` (8 file records) | 1 |
| Foundation-0/gfq-codes | main `b58d382eace31fd16bc9c70b74e4603ca433e597` | [#24](https://github.com/Foundation-0/gfq-codes/pull/24) `687f19998cfcad71eb8ce05b63b157376e6db4ad` (6 file records)<br>[#25](https://github.com/Foundation-0/gfq-codes/pull/25) `1fbc201dbad5b7eb612349325cb5df15776638c9` (9 file records)<br>[#26](https://github.com/Foundation-0/gfq-codes/pull/26) `77674de6c914fafd1a5f7daf97df30f9e0d9e925` (9 file records)<br>[#27](https://github.com/Foundation-0/gfq-codes/pull/27) `25e49b895b7f52af6e36a9b35b82792df2f527dc` (9 file records) | 3 |
| Foundation-0/gravity | main `6ace5ee42eac3b6f01abc14925dc0c436f31acd9` | [#37](https://github.com/Foundation-0/gravity/pull/37) `9ce59dd2784c584d0e842de581e75bb23472d332` (10 file records)<br>[#38](https://github.com/Foundation-0/gravity/pull/38) `e57d4576fd9e96500b50020dd9867539f598ba76` (17 file records)<br>[#40](https://github.com/Foundation-0/gravity/pull/40) `6765c9408389480d88c02a975056e284a072191e` (6 file records) | 1 |
| Foundation-0/incentre-lattices | main `b5fe513609e2eef19bd6ff2c6b4a5e5a20cda98b` | [#106](https://github.com/Foundation-0/incentre-lattices/pull/106) `3675c28169109d184bf538853cbc730c5ab82a89` (11 file records)<br>[#119](https://github.com/Foundation-0/incentre-lattices/pull/119) `afce671a319cb92378481e71b5d878dcc79ff25c` (13 file records)<br>[#124](https://github.com/Foundation-0/incentre-lattices/pull/124) `94a520cbeef2fce99d9c5d9ebf02d44427455c1c` (15 file records)<br>[#126](https://github.com/Foundation-0/incentre-lattices/pull/126) `e1bccdbb5ac18c2868f28a0e0e35f995a9aad956` (16 file records) | 1 |
| Foundation-0/physics0 | main `a83b24953312f65c6359ff72f0113ddac48e6427` | [#24](https://github.com/Foundation-0/physics0/pull/24) `56fe98241ec80919fba2bb7e9b4a9905b1e95d2f` (6 file records) | 2 |
| Foundation-0/point-charges | main `98e7f8cd79bf1d1775b824d687b8e8c0edbfc1ae` | [#43](https://github.com/Foundation-0/point-charges/pull/43) `13ad276f9d10da3597fd643a24971285c1c74495` (11 file records)<br>[#46](https://github.com/Foundation-0/point-charges/pull/46) `35a7560699121a8c6de2e754f062568be01da498` (1 file records) | 1 |
| Foundation-0/silic0n | main `e9de1cfff2e8e9919bd32380cfc9bb106ed16e13` | None selected | 1 |
| Moissanite-Labs/hone | main `33048ee0166341e3f8a39d70113ed7f98fd3aed3` | [#24](https://github.com/Moissanite-Labs/hone/pull/24) `886257a04d6ecee94fb049ed296d5e20577c5dd5` (29 file records)<br>[#19](https://github.com/Moissanite-Labs/hone/pull/19) `273a08fbd7ee130d8f031c4bac32843bce6b6a47` (12 file records)<br>[#12](https://github.com/Moissanite-Labs/hone/pull/12) `4bca65df329f941f61e67576d861c5489511d0b4` (35 file records) | 3 |
| Moissanite-Labs/silikernels | main `6f6548e693b351d5d13af09ad6fe9bc549fc5603` | [#28](https://github.com/Moissanite-Labs/silikernels/pull/28) `145b6c1088bb9098d5926cf32a841490cae038e0` (21 file records)<br>[#27](https://github.com/Moissanite-Labs/silikernels/pull/27) `0d0bc2e49be8b2c9fe4a928f718fdda5a1290efc` (100 file records / first-page limit)<br>[#38](https://github.com/Moissanite-Labs/silikernels/pull/38) `4dbf20ae7f4a07103de03d42cc9eec5e699dc072` (28 file records) | 1 |
| Moissanite-Labs/siliquant | main `016bb3bc4645019b4ada8e19ed3ce3a0ec8b88ef` | [#178](https://github.com/Moissanite-Labs/siliquant/pull/178) `4300e377e084c31dd42a11c80b004da2d708dc1b` (21 file records)<br>[#191](https://github.com/Moissanite-Labs/siliquant/pull/191) `7e84480c84afa79d1bf1aa1251680dfc171dac66` (10 file records)<br>[#195](https://github.com/Moissanite-Labs/siliquant/pull/195) `88c8652684c4e9c5dde92bea1672491493417375` (1 file records)<br>[#203](https://github.com/Moissanite-Labs/siliquant/pull/203) `21a68db623b75809cb69eb047698da04bb4db8fb` (2 file records) | 2 |
| Moissanite-Labs/silistack | main `40eb9ef1a1b227d52cf408700904a47f4a16bc72` | None selected | 3 |
| Moissanite-Labs/transverse-interp | main `6460996fef30d520dd834c1c56245be8919387e3` | [#26](https://github.com/Moissanite-Labs/transverse-interp/pull/26) `f060c199c8f06f8dad9c0124ec88341650b241b5` (14 file records)<br>[#31](https://github.com/Moissanite-Labs/transverse-interp/pull/31) `5736ef6d409d548926aca8b8508e65970f1e3679` (36 file records)<br>[#32](https://github.com/Moissanite-Labs/transverse-interp/pull/32) `862dfab44437b48b4c3b84e27672d0cbc9c97605` (2 file records) | 1 |
| Proven-Commons/codec | main `860b895c1a6449506d99f4b8b6c9dd8a9c5117e6` | None selected | 1 |
| Proven-Commons/mcproof | main `575286f07bb85c1920df344d04dbb199961477dc` | [#19](https://github.com/Proven-Commons/mcproof/pull/19) `3a43cf0a615127f834a8970bb21b218db8348da1` (5 file records)<br>[#21](https://github.com/Proven-Commons/mcproof/pull/21) `d4b8f24b435126435e7c1e48567a50d62362f0e9` (2 file records) | 1 |
| Proven-Commons/proving-grounds | main `c0e472f2ff96796cf8bc3c82b8e696451a95ca3d` | None selected | 1 |
| aska-physical/fibral-rigidity | main `95908460d17eac0d81bc9c0b877593303971fe70` | [#11](https://github.com/aska-physical/fibral-rigidity/pull/11) `e8dfa68ece7d1047a5ca6e0b68f7f3547fe505ce` (24 file records)<br>[#12](https://github.com/aska-physical/fibral-rigidity/pull/12) `ca2e2795abb4215347c4cff1f798ac366fbc4cf5` (16 file records)<br>[#16](https://github.com/aska-physical/fibral-rigidity/pull/16) `76a79281b74a1d22f2c51446703721a3f3b605a8` (7 file records) | 2 |
| aska-physical/optifab | main `b37bbdf08a37410ccdd55a9893ff83791b58c6a7` | [#30](https://github.com/aska-physical/optifab/pull/30) `6192cf72afd12e837c22dc948dc0858350e6d1c4` (5 file records)<br>[#31](https://github.com/aska-physical/optifab/pull/31) `c54ce67007a5488c81d46c325ac29c6116485256` (19 file records)<br>[#34](https://github.com/aska-physical/optifab/pull/34) `47a1928bc5b38e63e58275a58a72845be2c89692` (18 file records)<br>[#36](https://github.com/aska-physical/optifab/pull/36) `56a73ee7b73e4aa9589e49d191cf5629669ee4f4` (10 file records)<br>[#42](https://github.com/aska-physical/optifab/pull/42) `acf3545bb8592092589d819d9fe0c3053a197b82` (15 file records) | 2 |
| aska-physical/works | main `d316642c36b8075b1dbce475cac8aba0425541b0` | None selected | 0 |

## Deep-read evidence index

Each entry represents a distinct pinned code, theorem, test, or specification file whose relevant section was inspected. Git blob hashes and local SHA-256 digests are in the companion JSON.

| Pinned file | Relevant section |
| --- | --- |
| [0thernes/PIMC/PIMC.java](https://github.com/0thernes/PIMC/blob/39222e8695a0cc42fedc538fd233838b34526da8/PIMC.java) at `39222e8695a0cc42fedc538fd233838b34526da8` (main) | initialize, V, walk, changePath |
| [0thernes/PINN/src/loss_functions.c](https://github.com/0thernes/PINN/blob/8ec293633e4716f7c93d04a34b573afb4032e9d4/src/loss_functions.c) at `8ec293633e4716f7c93d04a34b573afb4032e9d4` (main) | Schrödinger, heat and wave loss initializers |
| [0thernes/apollonian-sandpile-markov/lean/ApollonianSandpileMarkov/ApollonianReciprocity.lean](https://github.com/0thernes/apollonian-sandpile-markov/blob/0661b87477fba2e4c776034299fd27a6c215fda9/lean/ApollonianSandpileMarkov/ApollonianReciprocity.lean) at `0661b87477fba2e4c776034299fd27a6c215fda9` (main) | descartesQ and Vieta reflections; descartesQ, refl1…4 |
| [0thernes/apollonian-sandpile-markov/lean/ApollonianSandpileMarkov/SandpileTropical.lean](https://github.com/0thernes/apollonian-sandpile-markov/blob/0661b87477fba2e4c776034299fd27a6c215fda9/lean/ApollonianSandpileMarkov/SandpileTropical.lean) at `0661b87477fba2e4c776034299fd27a6c215fda9` (main) | SandpileGraph, topple, toppleList_laplacian_identity |
| [0thernes/autophage/src/galois_math.c](https://github.com/0thernes/autophage/blob/0cc9a0cadfea9d178a9ce0f8e882e7162c5fb45b/src/galois_math.c) at `0cc9a0cadfea9d178a9ce0f8e882e7162c5fb45b` (main) | gf2_mat_rank and gf2_mat_invert |
| [0thernes/barker-hadamard-frontier/examples/hadamard16.py](https://github.com/0thernes/barker-hadamard-frontier/blob/1769864985b1bc937e16a57ec9dd3f344b525be8/examples/hadamard16.py) at `1769864985b1bc937e16a57ec9dd3f344b525be8` (main) | ROWS, peak and check_shifts; matrix and check_shifts |
| [0thernes/barker-hadamard-frontier/lean/BarkerFrontier/Spec.lean](https://github.com/0thernes/barker-hadamard-frontier/blob/1769864985b1bc937e16a57ec9dd3f344b525be8/lean/BarkerFrontier/Spec.lean) at `1769864985b1bc937e16a57ec9dd3f344b525be8` (main) | IsBarkerSequence and IsIntCirculantHadamard; IsIntCirculantHadamard definitions |
| [0thernes/barker-hadamard-frontier/src/barker_frontier/core.py](https://github.com/0thernes/barker-hadamard-frontier/blob/1769864985b1bc937e16a57ec9dd3f344b525be8/src/barker_frontier/core.py) at `1769864985b1bc937e16a57ec9dd3f344b525be8` (main) | periodic_autocorrelation and is_int_circulant_hadamard; is_int_circulant_hadamard and periodic_autocorrelation |
| [0thernes/barker-hadamard-frontier/tests/test_all.py](https://github.com/0thernes/barker-hadamard-frontier/blob/1769864985b1bc937e16a57ec9dd3f344b525be8/tests/test_all.py) at `1769864985b1bc937e16a57ec9dd3f344b525be8` (main) | empty sequence contract and differential/metamorphic tests; empty sequence, bool rejection, property and differential cases |
| [0thernes/black-hole-simulation-lab/tests/geodesic_tests.cpp](https://github.com/0thernes/black-hole-simulation-lab/blob/5e49e2ceaf0d0c354fed486cea0c0062c5f03e9f/tests/geodesic_tests.cpp) at `5e49e2ceaf0d0c354fed486cea0c0062c5f03e9f` (main) | critical impact parameter, turning point and deflection controls |
| [0thernes/cellular-engine-omega/lean/OmegaCellularProofs/TuringFeinbergCRNT.lean](https://github.com/0thernes/cellular-engine-omega/blob/bf7391d104bb217eb8835018e9f218b29376f2fe/lean/OmegaCellularProofs/TuringFeinbergCRNT.lean) at `bf7391d104bb217eb8835018e9f218b29376f2fe` (main) | O12 equal-diffusion trace/determinant and O15 finite witness |
| [0thernes/chiral-group-tiling-frontier/lean/ChiralTiling/FourierDiode.lean](https://github.com/0thernes/chiral-group-tiling-frontier/blob/673ed1c3e0fb8a0ab08aa2f8a093529b58b7b464/lean/ChiralTiling/FourierDiode.lean) at `673ed1c3e0fb8a0ab08aa2f8a093529b58b7b464` (main) | fourierSum and nonabelian_fourier_annihilation |
| [0thernes/coded-pir-mlwe-complexity-lab/lean/TriadFrontier/StrassenWinograd.lean](https://github.com/0thernes/coded-pir-mlwe-complexity-lab/blob/87187302007b08e10eb0d7a519b0932cde95ed36/lean/TriadFrontier/StrassenWinograd.lean) at `87187302007b08e10eb0d7a519b0932cde95ed36` (main) | strassenU/V/W and checkStrassenExact, lower-bound statement; strassenU, V, W, checkStrassenExact and rank theorem statements |
| [0thernes/ftl-substrate/src/posit16.c](https://github.com/0thernes/ftl-substrate/blob/f3b9811fe8ba9589af2b972b4a159553a151e171/src/posit16.c) at `f3b9811fe8ba9589af2b972b4a159553a151e171` (main) | decode, encode_u128 and dyadic exponent |
| [0thernes/fuglede-spectral-tiling-frontier/lean/FugledeAtlas/Witnesses/SpectralNonTiles.lean](https://github.com/0thernes/fuglede-spectral-tiling-frontier/blob/36078ecb4c2707ea04b0736091eb09300eaf5b74/lean/FugledeAtlas/Witnesses/SpectralNonTiles.lean) at `36078ecb4c2707ea04b0736091eb09300eaf5b74` (main) | BH(6,3), BH(6,4), BH(7,6), weak tiling and Farkas witness |
| [0thernes/god-formal-palomar/GodFormal/FixedPointDynamics.lean](https://github.com/0thernes/god-formal-palomar/blob/4dbca728590cef7427f5907deb0d049b303e4ddc/GodFormal/FixedPointDynamics.lean) at `4dbca728590cef7427f5907deb0d049b303e4ddc` (main) | fpSsmStep, fp_round_bracket, fp_ssm_all_time_error_barrier; fpSsmStep, fp_ssm_multistep_drift_bound, fp_ssm_all_time_error_barrier |
| [0thernes/gpt2-basic/scripts/quantize_gpt2_basic.py](https://github.com/0thernes/gpt2-basic/blob/f1d51a48c37309714bf63f3ebae524814fa5c40b/scripts/quantize_gpt2_basic.py) at `f1d51a48c37309714bf63f3ebae524814fa5c40b` (main) | nearest_log_q4_code, quantize_rows_q4 and pack_nibbles; nearest_log_q4_code and quantize_rows_q4 |
| [0thernes/libirrep/include/irrep/clebsch_gordan.h](https://github.com/0thernes/libirrep/blob/6c6acab7960bd747d32bc841c9d1f61a0051f1b7/include/irrep/clebsch_gordan.h) at `6c6acab7960bd747d32bc841c9d1f61a0051f1b7` (master) | public doubled-spin and documented numerical range; numerical range and selection-rule zero convention |
| [0thernes/libirrep/include/irrep/types.h](https://github.com/0thernes/libirrep/blob/6c6acab7960bd747d32bc841c9d1f61a0051f1b7/include/irrep/types.h) at `6c6acab7960bd747d32bc841c9d1f61a0051f1b7` (master) | generic l/spin limits |
| [0thernes/libirrep/src/clebsch_gordan.c](https://github.com/0thernes/libirrep/blob/6c6acab7960bd747d32bc841c9d1f61a0051f1b7/src/clebsch_gordan.c) at `6c6acab7960bd747d32bc841c9d1f61a0051f1b7` (master) | Racah, Schulten–Gordon, initialization and public CG entry; wigner_3j_racah_small_, wigner_3j_series_, public CG formula; init_small_factorial_, small_factorial_, small_factorial_init_, IRREP_3J_MAX_SERIES |
| [0thernes/libirrep/tests/test_clebsch_gordan.c](https://github.com/0thernes/libirrep/blob/6c6acab7960bd747d32bc841c9d1f61a0051f1b7/tests/test_clebsch_gordan.c) at `6c6acab7960bd747d32bc841c9d1f61a0051f1b7` (master) | small and large spin test coverage; small/large spin numeric regressions |
| [0thernes/monodromia/lean/MonodromiaProofs/ExceptionalPoints.lean](https://github.com/0thernes/monodromia/blob/3e6613856feeb110a47be52310568c071db9fd58/lean/MonodromiaProofs/ExceptionalPoints.lean) at `3e6613856feeb110a47be52310568c071db9fd58` (main) | nilpotent EP and right/left eigenvector statements |
| [0thernes/monodromia/lean/MonodromiaProofs/PTSymmetryMetric.lean](https://github.com/0thernes/monodromia/blob/3e6613856feeb110a47be52310568c071db9fd58/lean/MonodromiaProofs/PTSymmetryMetric.lean) at `3e6613856feeb110a47be52310568c071db9fd58` (main) | metric intertwining, positive definiteness and EP null vector; metric intertwining, positive criterion and EP singularity |
| [0thernes/moonlab/src/algorithms/quantum_geometry/qgt.c](https://github.com/0thernes/moonlab/blob/cd3b2347e3739327548708073d7e4ac710cc6a6c/src/algorithms/quantum_geometry/qgt.c) at `cd3b2347e3739327548708073d7e4ac710cc6a6c` (master) | ssh_bloch and qgt_model_ssh |
| [0thernes/moonlab/src/algorithms/tensor_network/svd_compress.c](https://github.com/0thernes/moonlab/blob/cd3b2347e3739327548708073d7e4ac710cc6a6c/src/algorithms/tensor_network/svd_compress.c) at `cd3b2347e3739327548708073d7e4ac710cc6a6c` (master) | truncation-rank error definitions; determine_truncation_rank |
| [0thernes/neuralese/src/adversary/geometry.js](https://github.com/0thernes/neuralese/blob/2527d67355524c873be7acfa0b5560af0076f144/src/adversary/geometry.js) at `2527d67355524c873be7acfa0b5560af0076f144` (main) | flattenKeyCache, svdvals, spectrumFeatures |
| [0thernes/octonionica/lean/OctonionicaProofs/E8GolayMoonshine.lean](https://github.com/0thernes/octonionica/blob/ca1c8d892a558f8e5d9386edf75f6e8098655285/lean/OctonionicaProofs/E8GolayMoonshine.lean) at `ca1c8d892a558f8e5d9386edf75f6e8098655285` (main) | Golay weight enumerator and shell theorem statements; golay_exact_weight_enumerator and shell count |
| [0thernes/octonionica/scripts/verify_exact.py](https://github.com/0thernes/octonionica/blob/ca1c8d892a558f8e5d9386edf75f6e8098655285/scripts/verify_exact.py) at `ca1c8d892a558f8e5d9386edf75f6e8098655285` (main) | Pillar IV binary Golay generator and Leech shell count; Pillar IV quadratic nonresidue construction, 4096 codewords |
| [0thernes/pauli-contextuality-lab/tracks/spectral-bounds/scripts/c3_exact_optima_check.py](https://github.com/0thernes/pauli-contextuality-lab/blob/5c4a55e41181b88e347a823091602fa394859690/tracks/spectral-bounds/scripts/c3_exact_optima_check.py) at `5c4a55e41181b88e347a823091602fa394859690` (main) | verify_integer_certificate |
| [0thernes/planaria/lean/PlanariaProofs/GF256.lean](https://github.com/0thernes/planaria/blob/8a294282b8b2f26a214af1366838df6d912a2e38/lean/PlanariaProofs/GF256.lean) at `8a294282b8b2f26a214af1366838df6d912a2e38` (main) | field specification and characteristic-two Cauchy theorem declaration; universal characteristic-2 2×2 Cauchy theorem |
| [0thernes/planaria/src/core/cauchy.js](https://github.com/0thernes/planaria/blob/8a294282b8b2f26a214af1366838df6d912a2e38/src/core/cauchy.js) at `8a294282b8b2f26a214af1366838df6d912a2e38` (main) | cauchyEntry, encode, inversion, decode; cauchyEntry and invertMatrixGF256 |
| [0thernes/planaria/src/core/gf256.js](https://github.com/0thernes/planaria/blob/8a294282b8b2f26a214af1366838df6d912a2e38/src/core/gf256.js) at `8a294282b8b2f26a214af1366838df6d912a2e38` (main) | GF(256) arithmetic and polynomial operations |
| [0thernes/planaria/src/core/rs.js](https://github.com/0thernes/planaria/blob/8a294282b8b2f26a214af1366838df6d912a2e38/src/core/rs.js) at `8a294282b8b2f26a214af1366838df6d912a2e38` (main) | syndromes, Berlekamp–Massey, Chien, Forney |
| [0thernes/quantum-phasespace-rigidity/lean/QPRigidity/AMEGraph.lean](https://github.com/0thernes/quantum-phasespace-rigidity/blob/c12d112bce9e049ae0ddebcb70cd364241a62f61/lean/QPRigidity/AMEGraph.lean) at `c12d112bce9e049ae0ddebcb70cd364241a62f61` (main) | GraphAdj, pauliWeight, IsKUniformGraph; GraphAdj and pauliWeight |
| [0thernes/quantum-phasespace-rigidity/src/qp_rigidity/oracle.py](https://github.com/0thernes/quantum-phasespace-rigidity/blob/c12d112bce9e049ae0ddebcb70cd364241a62f61/src/qp_rigidity/oracle.py) at `c12d112bce9e049ae0ddebcb70cd364241a62f61` (main) | exact_rains_shadow_qubit and Krawtchouk |
| [0thernes/quantum_geometric_tensor/CMakeLists.txt](https://github.com/0thernes/quantum_geometric_tensor/blob/770994aa8ddd858e6bb16eebb25250a7b9f67c96/CMakeLists.txt) at `770994aa8ddd858e6bb16eebb25250a7b9f67c96` (master) | core source glob and tests |
| [0thernes/quantum_geometric_tensor/include/quantum_geometric/core/matrix_qr.h](https://github.com/0thernes/quantum_geometric_tensor/blob/770994aa8ddd858e6bb16eebb25250a7b9f67c96/include/quantum_geometric/core/matrix_qr.h) at `770994aa8ddd858e6bb16eebb25250a7b9f67c96` (master) | public QR reconstruction contract; QR and Hessenberg API contracts |
| [0thernes/quantum_geometric_tensor/src/quantum_geometric/core/matrix_qr.c](https://github.com/0thernes/quantum_geometric_tensor/blob/770994aa8ddd858e6bb16eebb25250a7b9f67c96/src/quantum_geometric/core/matrix_qr.c) at `770994aa8ddd858e6bb16eebb25250a7b9f67c96` (master) | compute_householder_vector, apply_householder, QR and Hessenberg; compute_qr_decomposition; compute_householder_vector, apply_householder, compute_qr_decomposition and compute_hessenberg_form |
| [0thernes/rosette-wire/src/math/algebra/smith/normal/smith-normal-form/src/smith.lisp](https://github.com/0thernes/rosette-wire/blob/bb34bbe7536f2ea9829dc302c6a578e9fdd877a0/src/math/algebra/smith/normal/smith-normal-form/src/smith.lisp) at `bb34bbe7536f2ea9829dc302c6a578e9fdd877a0` (main) | smith-normal-form, unimodular transform, divisibility chain |
| [0thernes/round-square/RoundSquare.lean](https://github.com/0thernes/round-square/blob/591aa9a7e8551819a356b5f6274b0232c1411a1c/RoundSquare.lean) at `591aa9a7e8551819a356b5f6274b0232c1411a1c` (main) | formulation classes, Gap/ClayPair and foundational no-go scope |
| [0thernes/spectral-eclipse-frontier/lean/SpectralEclipse/Defs.lean](https://github.com/0thernes/spectral-eclipse-frontier/blob/e6f6cab6e35f1a70935e5eba49c0c39da763841c/lean/SpectralEclipse/Defs.lean) at `e6f6cab6e35f1a70935e5eba49c0c39da763841c` (main) | jacobiMatrix and return amplitude |
| [0thernes/spectral-eclipse-frontier/lean/SpectralEclipse/SpeedLimitAndDuality.lean](https://github.com/0thernes/spectral-eclipse-frontier/blob/e6f6cab6e35f1a70935e5eba49c0c39da763841c/lean/SpectralEclipse/SpeedLimitAndDuality.lean) at `e6f6cab6e35f1a70935e5eba49c0c39da763841c` (main) | jacobi_energy_variance_eq_b0_sq statement |
| [0thernes/spectral-eclipse-frontier/python/spectral_eclipse/core.py](https://github.com/0thernes/spectral-eclipse-frontier/blob/e6f6cab6e35f1a70935e5eba49c0c39da763841c/python/spectral_eclipse/core.py) at `e6f6cab6e35f1a70935e5eba49c0c39da763841c` (main) | persymmetric_weights, reconstructed chain, amplitudes and detection |
| [0thernes/spectral-eclipse-frontier/tests/test_all.py](https://github.com/0thernes/spectral-eclipse-frontier/blob/e6f6cab6e35f1a70935e5eba49c0c39da763841c/tests/test_all.py) at `e6f6cab6e35f1a70935e5eba49c0c39da763841c` (main) | invalid spectrum and cancellation regressions |
| [0thernes/spin_based_neural_network/src/neural_operator/fft.c](https://github.com/0thernes/spin_based_neural_network/blob/9e8f2d0cd5ee6eab5e297ad626e1f60aed6b0fef/src/neural_operator/fft.c) at `9e8f2d0cd5ee6eab5e297ad626e1f60aed6b0fef` (main) | fft_complex_inplace, real and complex inverse, 2D wrappers |
| [0thernes/tensorcore/bindings/pytorch/tensorcore_torch/sparse_24.py](https://github.com/0thernes/tensorcore/blob/553823c7c56807f70ef3f628e491ba307df43b7d/bindings/pytorch/tensorcore_torch/sparse_24.py) at `553823c7c56807f70ef3f628e491ba307df43b7d` (master) | prune_2_4, sparse_gemm, sparse_linear |
| [0thernes/ultrametrica/lean/UltrametricaProofs/BulkOperatorPositivity.lean](https://github.com/0thernes/ultrametrica/blob/d8ebe5eed90a44065829f2a8517d29f6776ae982/lean/UltrametricaProofs/BulkOperatorPositivity.lean) at `d8ebe5eed90a44065829f2a8517d29f6776ae982` (main) | tree_schur_pivot_stays_positive and tree_schur_elim_exact; tree_schur_pivot_stays_positive, tree_schur_elim_exact |
| [0thernes/ultrametrica/lean/UltrametricaProofs/VladimirovOperator.lean](https://github.com/0thernes/ultrametrica/blob/d8ebe5eed90a44065829f2a8517d29f6776ae982/lean/UltrametricaProofs/VladimirovOperator.lean) at `d8ebe5eed90a44065829f2a8517d29f6776ae982` (main) | finite p-adic metric and wavelet operators |
| [0thernes/xenophora/src/shaders/pde.glsl.js](https://github.com/0thernes/xenophora/blob/7b9532381dd66ace7c15b5e987c11797ec9fb8ea/src/shaders/pde.glsl.js) at `7b9532381dd66ace7c15b5e987c11797ec9fb8ea` (main) | PDE_STEP_FS nonlinear radial integration and phase rotation; PDE_STEP_FS: dPhi, rNext and mat2 rotation |
| [0thernes/xenophora/tests/shaders.test.mjs](https://github.com/0thernes/xenophora/blob/7b9532381dd66ace7c15b5e987c11797ec9fb8ea/tests/shaders.test.mjs) at `7b9532381dd66ace7c15b5e987c11797ec9fb8ea` (main) | textual radial factor check, missing phase test; operator-split CGLE radial-factor test |
| [Foundation-0/bayt-al-hikma/studies/ibn-sahl-anaclastic-optics/oracle.py](https://github.com/Foundation-0/bayt-al-hikma/blob/2d62ecbf7b16bf1b21410b02ddb012820e095aea/studies/ibn-sahl-anaclastic-optics/oracle.py) at `2d62ecbf7b16bf1b21410b02ddb012820e095aea` (PR #33) | trace and fixed |
| [Foundation-0/continuum/quantum_bootstrap/python/qbootstrap_exact.py](https://github.com/Foundation-0/continuum/blob/7e4b7caa6fc77ca8b541c033b3a28fbb403626e9/quantum_bootstrap/python/qbootstrap_exact.py) at `7e4b7caa6fc77ca8b541c033b3a28fbb403626e9` (PR #63) | exact moment matrix and PSD feasibility |
| [Foundation-0/continuum/studies/yangmills_massgap_tunneling_bootstrap/python/ym_massgap_exact.py](https://github.com/Foundation-0/continuum/blob/8d4e291e8f957c1f0146bb4715ee78288b4e7ab1/studies/yangmills_massgap_tunneling_bootstrap/python/ym_massgap_exact.py) at `8d4e291e8f957c1f0146bb4715ee78288b4e7ab1` (PR #65) | finite rational energy-bracket study |
| [Foundation-0/continuum/studies/hermitian-descartes-abstain/verify_abstain.py](https://github.com/Foundation-0/continuum/blob/e855d0c0e1c049f5c24319eaebde497f9945edc1/studies/hermitian-descartes-abstain/verify_abstain.py) at `e855d0c0e1c049f5c24319eaebde497f9945edc1` (main) | product, determinant, verdict, broken PT trap |
| [Foundation-0/continuum/studies/leech-unconditional-pi-defect/LeechUnconditionalPiDefect/GolayLeechShell.lean](https://github.com/Foundation-0/continuum/blob/e855d0c0e1c049f5c24319eaebde497f9945edc1/studies/leech-unconditional-pi-defect/LeechUnconditionalPiDefect/GolayLeechShell.lean) at `e855d0c0e1c049f5c24319eaebde497f9945edc1` (main) | parityRow, golayRow, octadList_length |
| [Foundation-0/fractals/studies/kerr-superradiance-caustic/verify.py](https://github.com/Foundation-0/fractals/blob/e884cf35d9338bdbc856e576bc8192a76dca58d2/studies/kerr-superradiance-caustic/verify.py) at `e884cf35d9338bdbc856e576bc8192a76dca58d2` (PR #68) | leading-order threshold discriminants and Sturm counts |
| [Foundation-0/gfq-codes/projects/qedist-gfq-farkas/verify_qedist_gfq_farkas.py](https://github.com/Foundation-0/gfq-codes/blob/1fbc201dbad5b7eb612349325cb5df15776638c9/projects/qedist-gfq-farkas/verify_qedist_gfq_farkas.py) at `1fbc201dbad5b7eb612349325cb5df15776638c9` (PR #25) | lp_dual, root_rows and verify_tree |
| [Foundation-0/gfq-codes/studies/qudit-quantum-macwilliams/verify_qudit_macwilliams.py](https://github.com/Foundation-0/gfq-codes/blob/25e49b895b7f52af6e36a9b35b82792df2f527dc/studies/qudit-quantum-macwilliams/verify_qudit_macwilliams.py) at `25e49b895b7f52af6e36a9b35b82792df2f527dc` (PR #27) | code_data, weight and macwilliams_holds |
| [Foundation-0/gfq-codes/studies/expedition-gfq-distance-audit113/gfq_distance_oracle.py](https://github.com/Foundation-0/gfq-codes/blob/b58d382eace31fd16bc9c70b74e4603ca433e597/studies/expedition-gfq-distance-audit113/gfq_distance_oracle.py) at `b58d382eace31fd16bc9c70b74e4603ca433e597` (main) | GaloisField add, mul, inv |
| [Foundation-0/gravity/studies/symplectic-virial-jeans-schur-certs/python/verify_symplectic_jeans.py](https://github.com/Foundation-0/gravity/blob/9ce59dd2784c584d0e842de581e75bb23472d332/studies/symplectic-virial-jeans-schur-certs/python/verify_symplectic_jeans.py) at `9ce59dd2784c584d0e842de581e75bb23472d332` (PR #37) | jeans and symplectic maps |
| [Foundation-0/incentre-lattices/studies/signless-laplacian-rigidity/verify_signless_laplacian_rigidity.py](https://github.com/Foundation-0/incentre-lattices/blob/afce671a319cb92378481e71b5d878dcc79ff25c/studies/signless-laplacian-rigidity/verify_signless_laplacian_rigidity.py) at `afce671a319cb92378481e71b5d878dcc79ff25c` (PR #119) | signless_laplacian and mat_rank_fraction |
| [Foundation-0/physics0/certs/mechanics-relativity/general-relativity-schwarzschild-geodesic/identities.py](https://github.com/Foundation-0/physics0/blob/a83b24953312f65c6359ff72f0113ddac48e6427/certs/mechanics-relativity/general-relativity-schwarzschild-geodesic/identities.py) at `a83b24953312f65c6359ff72f0113ddac48e6427` (main) | photon maximum and capture sign |
| [Foundation-0/physics0/certs/quantum/quantum-angular-clebsch-gordan/src/racah.py](https://github.com/Foundation-0/physics0/blob/a83b24953312f65c6359ff72f0113ddac48e6427/certs/quantum/quantum-angular-clebsch-gordan/src/racah.py) at `a83b24953312f65c6359ff72f0113ddac48e6427` (main) | obstruction, expansion, cg and threej |
| [Foundation-0/point-charges/studies/atiyah-sutcliffe-h3/verify_atiyah_sutcliffe_h3.py](https://github.com/Foundation-0/point-charges/blob/13ad276f9d10da3597fd643a24971285c1c74495/studies/atiyah-sutcliffe-h3/verify_atiyah_sutcliffe_h3.py) at `13ad276f9d10da3597fd643a24971285c1c74495` (PR #43) | raw, det and invariant |
| [Foundation-0/silic0n/certs/machine-arithmetic/fourier-dft-cooley-tukey-parseval/primefield.py](https://github.com/Foundation-0/silic0n/blob/e9de1cfff2e8e9919bd32380cfc9bb106ed16e13/certs/machine-arithmetic/fourier-dft-cooley-tukey-parseval/primefield.py) at `e9de1cfff2e8e9919bd32380cfc9bb106ed16e13` (main) | direct and radix2 |
| [Moissanite-Labs/hone/studies/tikhonov-whitened-spectral-dmo-certs/python/verify_tikhonov_dmo.py](https://github.com/Moissanite-Labs/hone/blob/273a08fbd7ee130d8f031c4bac32843bce6b6a47/studies/tikhonov-whitened-spectral-dmo-certs/python/verify_tikhonov_dmo.py) at `273a08fbd7ee130d8f031c4bac32843bce6b6a47` (PR #19) | exact matrix and leading-minor guard |
| [Moissanite-Labs/hone/studies/gt_expander_state/exact_q_gt.py](https://github.com/Moissanite-Labs/hone/blob/4bca65df329f941f61e67576d861c5489511d0b4/studies/gt_expander_state/exact_q_gt.py) at `4bca65df329f941f61e67576d861c5489511d0b4` (PR #12) | permutation action and Gram invariants |
| [Moissanite-Labs/hone/studies/shifted-e8p-readout/rotation.py](https://github.com/Moissanite-Labs/hone/blob/886257a04d6ecee94fb049ed296d5e20577c5dd5/studies/shifted-e8p-readout/rotation.py) at `886257a04d6ecee94fb049ed296d5e20577c5dd5` (PR #24) | transform and measure |
| [Moissanite-Labs/silikernels/monarch_veriroute_phi2/verify_exact_q.py](https://github.com/Moissanite-Labs/silikernels/blob/145b6c1088bb9098d5926cf32a841490cae038e0/monarch_veriroute_phi2/verify_exact_q.py) at `145b6c1088bb9098d5926cf32a841490cae038e0` (PR #28) | walsh_gram and rotations |
| [Moissanite-Labs/siliquant/siliquant/lowrank_spectral_guards.py](https://github.com/Moissanite-Labs/siliquant/blob/21a68db623b75809cb69eb047698da04bb4db8fb/siliquant/lowrank_spectral_guards.py) at `21a68db623b75809cb69eb047698da04bb4db8fb` (PR #203) | verify_two_qr, _check_frame |
| [Moissanite-Labs/siliquant/studies/hadamard-dc-separation-pcwsc/exact_oracle.py](https://github.com/Moissanite-Labs/siliquant/blob/4300e377e084c31dd42a11c80b004da2d708dc1b/studies/hadamard-dc-separation-pcwsc/exact_oracle.py) at `4300e377e084c31dd42a11c80b004da2d708dc1b` (PR #178) | sylvester_matrix and scaled orthogonality |
| [Moissanite-Labs/silistack/certs/architecture/ssm-scan/python/drift.py](https://github.com/Moissanite-Labs/silistack/blob/40eb9ef1a1b227d52cf408700904a47f4a16bc72/certs/architecture/ssm-scan/python/drift.py) at `40eb9ef1a1b227d52cf408700904a47f4a16bc72` (main) | sequential and tree rounding illustration |
| [Moissanite-Labs/silistack/certs/architecture/ssm-scan/python/scan.py](https://github.com/Moissanite-Labs/silistack/blob/40eb9ef1a1b227d52cf408700904a47f4a16bc72/certs/architecture/ssm-scan/python/scan.py) at `40eb9ef1a1b227d52cf408700904a47f4a16bc72` (main) | _apply and _compose |
| [Moissanite-Labs/silistack/certs/arithmetic/winograd-strassen-fast-conv-matmul/proofs/strassen.py](https://github.com/Moissanite-Labs/silistack/blob/40eb9ef1a1b227d52cf408700904a47f4a16bc72/certs/arithmetic/winograd-strassen-fast-conv-matmul/proofs/strassen.py) at `40eb9ef1a1b227d52cf408700904a47f4a16bc72` (main) | LEFT, RIGHT, OUTPUT and expand |
| [Moissanite-Labs/transverse-interp/schur-spectral-consolidation/verify_consolidation.py](https://github.com/Moissanite-Labs/transverse-interp/blob/f060c199c8f06f8dad9c0124ec88341650b241b5/schur-spectral-consolidation/verify_consolidation.py) at `f060c199c8f06f8dad9c0124ec88341650b241b5` (PR #26) | exact Schur block and energy |
| [Proven-Commons/codec/Codec/Crc32.lean](https://github.com/Proven-Commons/codec/blob/860b895c1a6449506d99f4b8b6c9dd8a9c5117e6/Codec/Crc32.lean) at `860b895c1a6449506d99f4b8b6c9dd8a9c5117e6` (main) | step, update and frame/unframe |
| [Proven-Commons/mcproof/src/mcproof/lean_harness.py](https://github.com/Proven-Commons/mcproof/blob/3a43cf0a615127f834a8970bb21b218db8348da1/src/mcproof/lean_harness.py) at `3a43cf0a615127f834a8970bb21b218db8348da1` (PR #19) | confinement and axiom lint |
| [Proven-Commons/proving-grounds/lean/CheckAst.lean](https://github.com/Proven-Commons/proving-grounds/blob/c0e472f2ff96796cf8bc3c82b8e696451a95ca3d/lean/CheckAst.lean) at `c0e472f2ff96796cf8bc3c82b8e696451a95ca3d` (main) | parser only, allowed and banned syntax |
| [aska-physical/fibral-rigidity/studies/non-affine-schur-relaxation/schur_relaxation.py](https://github.com/aska-physical/fibral-rigidity/blob/76a79281b74a1d22f2c51446703721a3f3b605a8/studies/non-affine-schur-relaxation/schur_relaxation.py) at `76a79281b74a1d22f2c51446703721a3f3b605a8` (PR #16) | blocks, classify, solve_compatible, certify |
| [aska-physical/fibral-rigidity/studies/double-bridge-bloch-homogenization/zone.py](https://github.com/aska-physical/fibral-rigidity/blob/ca2e2795abb4215347c4cff1f798ac366fbc4cf5/studies/double-bridge-bloch-homogenization/zone.py) at `ca2e2795abb4215347c4cff1f798ac366fbc4cf5` (PR #12) | Bloch symbol and box inertia |
| [aska-physical/optifab/studies/nedo-caelis-precond/caelis_nedo_precond.py](https://github.com/aska-physical/optifab/blob/6192cf72afd12e837c22dc948dc0858350e6d1c4/studies/nedo-caelis-precond/caelis_nedo_precond.py) at `6192cf72afd12e837c22dc948dc0858350e6d1c4` (PR #30) | SO(3) frame and one-hop SPD claim |
| [aska-physical/optifab/studies/topological-photonics-transfer-gap/verify_topological_photonics_transfer_gap.py](https://github.com/aska-physical/optifab/blob/acf3545bb8592092589d819d9fe0c3053a197b82/studies/topological-photonics-transfer-gap/verify_topological_photonics_transfer_gap.py) at `acf3545bb8592092589d819d9fe0c3053a197b82` (PR #42) | chain, ssh and dispersion checks |

## Limits and hygiene

- Verified means exact operator mapping at pinned files plus explicit finite/analytic check, not implementation, full theorem replay, or novelty claim. CG numerical comparison is a differential test of a typed algebraic-real recurrence. All source theorem kernel status is as represented in source only.
- Non-default branches and PR head trees compared by path/blob SHA; complete per-source PR file list obtained. Semantic reads limited to implicated source/candidate paths. No claim of complete semantic review of every file or historic branch; Eshkol not counted because 100-branch first page lacks default master.
- Target repository and PR coverage is candidate-directed, seeded by cached all-four-org index. Only live public repos queried for source blobs. SiliKernels #27 file metadata first page only, no claim covering all target PR files.
- Most code licenses permissive; Planaria and Ultrametrica transfers are independently expressed classical mathematics only; PINN/PIMC/Neuralese lack root license; black-hole-lab proprietary. Fork submission route needs upstream intent confirmation when filing.
- No GPU/weights/Lake. Local independent exact checks used Python -B and two small pinned C CPU translation units. NumPy unavailable, spectral nonfinite issue held static. No full upstream test suite run.
- Deep file count is distinct pinned code/proof/test/spec files whose relevant function, theorem, interface or header section was actually inspected, not total fetched blobs or total lines; excludes contribution/license/README metadata.
- Recovered the scout snapshot from its completed log events and local pinned cache. All 82 included blob hashes match the cached Git tree or PR file metadata. No fresh network calls were needed during harvest. Snapshot freshness is bounded by the scout rechecks.

**HYGIENE=PASS · PYCACHE=0 · THIRD_PARTY_PRS=0 · GPU_RUNS=0 · LAKE_BUILDS=0 · WEIGHTS_FETCHED=0 · GITHUB_MUTATIONS=0**

Machine-readable companion: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/0THERNES_CROSS_ORG_POLLINATION.json`.
