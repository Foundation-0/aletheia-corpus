# Door 3 | Finite crossing, exact prices and isolated graph updates

**Mixed result.** The strongest standalone results are an exact change of rational span at a computable rounding radius and a sharp quantized routing bound that survives orthogonal value transport. Two crossed bit equalities separate the complexity notions. The LP tests found no objective improvement. Local updates protected every trajectory, with ties from masking and exactly inverted dense mixing.

All four verifiers passed **12/12 isolated Python runs**. The proofs below use elementary finite arguments. No GLN theorem, axiom, proof replay, GPU measurement or trained checkpoint enters a proof. The two proposed notes are self-contained candidates for circulation. Priority, peer review and publication readiness have not been established.

## Law 5 | Bare operator → structural match → unchanged check → decision

Each row applies the same check before and after translation. PASS applies only to the stated match.

| Strike and bare operator | Exact target match or missing hypothesis | Unchanged check | Decision |
|---|---|---|---|
| 3A. Integer points in a real span's closed coordinatewise tube, followed by rational span | Prescribed Boolean parity networks on four indices | Compute membership and distance with the same two spans at both sides of the radius. The first jump is exactly \(1/b\) | **PASS** |
| 3A. Adjacent flattening of crossing | A fixed bilinear score map or tensor network whose chosen bond cut separates 01 from 23 | Permute columns to identity, check rank and maximum coefficient error. Singular grid optimum \(\lceil D/m\rceil/D\) | **PASS** |
| 3A. Nonnegative stochastic factorization | A mixer with \(r\) intermediate states, stochastic decoder rows and frozen orthogonal value frames | Preserve every diagonal block and bound every off-diagonal block. A singular causal mixer has error 1 | **PASS** |
| 3A. Seed claim to deployed SiliQuant or HoloSphere | General weight quantization omits the fixed denominator or rank cap. Logit rank need not bound the mixer rank | Identity uses 0 and 1. Causal uniform attention has full rank even with zero logits | **PARTIAL** for the explicit submodels. **LAW5_NO_FORCED_BRIDGE** for a blanket bitwidth floor |
| 3B. Six bounded Boolean network bonds versus binary residual dimension | Note 41 uses \(q=\dim P(\ker A)\). Its output need preserve only the SAT bit | Compare the same model sets. Crossing has exact-set \(q=0\), a thin rectangle has \(q=4k\). Both have decision minimum 0 | **LAW5_NO_FORCED_BRIDGE** |
| 3B. Linear contraction of a multiplication tensor | Trace on the output and transpose indexing on the second input | Each rank-one term remains rank at most one and the slice equals crossing | **PASS** for the \(n^2\) rank bound. **PARTIAL** for approximation, which loses a factor \(n\) |
| 3C. Nonnegative additive supporting prices | Finite linear production rules, triangle replacements and bundle caps | Verify every primal and dual inequality and equal objectives. A ladder supports price 2 against budget \(3/2\) | **PASS** for the finite relaxation |
| 3C. Modular envelope, symmetric-difference inequality and saturated total | Nested finite linear faces with short and full coordinate lists | All 16 subset values match the cap even when priorities reverse. Removing saturation fails on two sites | **PASS** under the hypotheses. **LAW5_NO_FORCED_BRIDGE** from extremality alone |
| 3C. Tariff as a stronger optimization certificate | Polymatroid support LP and the stored quotient potential LP | Reuse the same feasible sets and objective. All six objective ratios are 1, cover gap remains \(4/3\) | **LAW5_NO_FORCED_BRIDGE** for a sharper general bound |
| 3D. Pointwise support, product dimension and filtered multiplication | Finite supported slots, tensor basis and group algebra | Disjoint update interchange 1,296/1,296, filtered support products 4,096/4,096 | **PASS** for these three laws |
| 3D. Leg modification as a graph instruction | Degree bound, address typing, fuel and readout are added design choices | Swapping legal labels keeps fuel valid but gives 87/512 correct final labels | **PARTIAL** as architecture. **LAW5_NO_FORCED_BRIDGE** from a shtuka to a graph solver |
| 3D. One-way outgoing isolation | Old update and old readout independent of new state at every step | Zero changed old states in 2,048 paired steps. Shared normalization breaks this with the identity mixer | **PASS** for a closed old subsystem |

## Source audit and exact Seed text

The [Round 1B transfer claims](../../NEON_ROUND1B_GLN_WHYPEEL_REPORT.md) and [excavation report](../../PORTALS_GLN_PNP_0808_EXCAVATION_REPORT.md) supplied hypotheses. Two primary-source distinctions determine the results.

* The 37,779-line [challenge snapshot](../../raw/mit_gln_challenge.lean) supplies the support, tensor and shtuka interfaces. It does **not** contain the Seed definitions, Shellsort, tariff or Cube proofs. Its SHA-256 is `7192667d9446d5714487fb3907e57df3184e74b949f0810ab0477fc7f0b54e1d`. The cached [Defs.lean](sources/Defs.lean) and [Main.lean](sources/Main.lean) were compared byte-for-byte with [PlanarCrossing at 9924a353](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/Foundations/PlanarCrossing). Git blobs are `a47fd2c35189496e7cca073688e66c3c499b854c` and `4b8d13d224624c96d6b08bb8e5a13c084957d01e`.
* The [pnp-lab tree](../../raw/pnp_lab_tree.json) at `b48afa99671103623c243debd7667b1bc340633b` identifies [Note 41](sources/LockLab-Note-41.pdf) and [Note 40](sources/LockLab-Note-40.pdf). The retrieved PDF blobs match the tree. See Note 41 pp. 2–3 and 5–6 and Note 40 theorem 2. The former contains no definition of `IsThin`. The latter already proves the projected-model dimension formula used below.

Verbatim from [Defs.lean, lines 7–39](sources/Defs.lean) and [Main.lean, lines 17–20](sources/Main.lean) in namespace `GaussianFoundations.Seed`.

```lean
def ofInt (K : Type*) [IntCast K] (Z : ι → ℤ) : ι → K := fun i => Z i

@[simp] lemma ofInt_apply (K : Type*) [IntCast K] (Z : ι → ℤ) (i : ι) : ofInt K Z i = Z i := rfl

def Near (ε : ℝ) (𝓕 : Finset (ι → ℤ)) (v : ι → ℝ) : Prop :=
  ∃ u ∈ Submodule.span ℝ (ofInt ℝ '' (𝓕 : Set (ι → ℤ))), ∀ i, |v i - u i| ≤ ε

def nearSpan (K : Type*) [Field K] (ε : ℝ) (𝓕 : Finset (ι → ℤ)) : Submodule K (ι → K) :=
  Submodule.span K (ofInt K '' {Z | Near ε 𝓕 (ofInt ℝ Z)})

def Rounds (ε : ℝ) (𝓕 : Finset (ι → ℤ)) (v : ι → ℝ) : Prop :=
  ∀ μ : ℝ, ∃ Z : ι → ℤ, Near ε 𝓕 (μ • v - ofInt ℝ Z)

def crossing (N : ℕ) (x : Fin 4 → Fin N) : ℤ := if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0

def IsSquare {N : ℕ} (ab bc cd da ac bd : ℕ) (F : (Fin 4 → Fin N) → ℤ) : Prop :=
  ∃ (A : Fin N → Fin da → Fin ab → Fin ac → Bool) (B : Fin N → Fin ab → Fin bc → Fin bd → Bool)
    (C : Fin N → Fin bc → Fin cd → Fin ac → Bool) (D : Fin N → Fin cd → Fin da → Fin bd → Bool),
    ∀ x, F x = ∑ i, ∑ j, ∑ k, ∑ l, ∑ p, ∑ q,
      if A (x 0) l i p ∧ B (x 1) i j q ∧ C (x 2) j k p ∧ D (x 3) k l q then 1 else 0

def IsThin (δ : ℝ) (k : ℕ) (F : (Fin 4 → Fin (2 ^ k)) → ℤ) : Prop :=
  ∃ (θ : ℝ) (ab bc cd da ac bd : ℕ), 0 ≤ θ ∧ θ ≤ 1 ∧ IsSquare ab bc cd da ac bd F ∧
    (ab : ℝ) ≤ 2 ^ ((θ + δ) * k) ∧ (cd : ℝ) ≤ 2 ^ ((θ + δ) * k) ∧
    (bc : ℝ) ≤ 2 ^ ((1 - θ + δ) * k) ∧ (da : ℝ) ≤ 2 ^ ((1 - θ + δ) * k) ∧
    (ac : ℝ) ≤ 2 ^ (δ * k) ∧ (bd : ℝ) ≤ 2 ^ (δ * k)

def CrossingBuilt : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ C : ℝ, ∀ᶠ k : ℕ in Filter.atTop, ∃ 𝓕 : Finset ((Fin 4 → Fin (2 ^ k)) → ℤ),
    (𝓕.card : ℝ) ≤ 2 ^ (δ * k) ∧ (∀ F ∈ 𝓕, IsThin δ k F) ∧
    ofInt ℚ (crossing (2 ^ k)) ∈ nearSpan ℚ (2 ^ (-(C * k))) 𝓕

def Claim : Prop := ¬ CrossingBuilt

theorem claim : Claim :=
  Round.claim_of
    (Round.roundClaim treesClaim (Cut.cutClaim labelledPlaneGraphStatement_holds Division.divisionClaim Draw.contract) Draw.draw)
    (Circ.machineClaim Draw.draw) sortClaim packClaim universalClaim (Narrow.narrow surfaceClaim Division.piecesClaim)
```

Negating the displayed quantifiers gives **some** positive \(\delta\), **some** real \(C\) and arbitrarily large \(k\) with no admissible family. It supplies no numerical pair here and no specified finite \(k\). The witness vectors in Near are real combinations. The generators admitted to nearSpan are integer vectors of unrestricted magnitude. The final combination is rational with unrestricted coefficients. Rounds has a further universal scalar quantifier. These distinctions rule out identifying \(\varepsilon\) with a weight bitwidth.

## 3A | Two standalone theorem candidates

Use \(n=2^k,\ m=n^2\), and \(x=(a,b'), y=(c,d)\) packed as \(k\)-bit halves. The order \(01\mid23\) gives \(T_{xy}=[x=y]=I_m\). Reversing the output order gives a swap. The \(12\mid30\) cut is also a permutation, whereas \(02\mid13\) gives an outer product. The crossing's ordinary four-way CP rank is \(m\) by the first flattening and the \(m\) elementary tensors in its definition. Reordering physical legs can remove the claimed bond obstruction.

Write \(d_\varepsilon(T,\mathcal F)\) for the minimum **entrywise** maximum error to the rational nearSpan. For bilinear forms the same error is the supremum on pairs of unit \(\ell_1\) balls, by the triangle inequality and signed basis inputs. This is a worst-case coefficient test. It does not measure perplexity or an average token error.

### Candidate 1. Three exact regimes of a Boolean network dictionary

Let \(m=4^k,\ k\ge1\), and \(b\) a power of two from 2 through \(m\). With XOR as addition on binary indices, put \(\chi_s(z)=(-1)^{\langle s,z\rangle}\). Retain the \(m-m/b\) Boolean atoms
\[
 F_s(x,y)=\frac{1+\chi_s(x\oplus y)}2,\qquad s\bmod b\ne1.
\]
Let \(X\) be all rational profiles \(u(x\oplus y)\). Let \(B\subset X\) impose, in every aligned block of \(b\) consecutive indices, \(\sum_{z\text{ in block}}\chi_1(z)u(z)=0\).

**Theorem.** For nonnegative radii the rational nearSpan is exactly
\[
 \begin{cases}
 B & 0\le\varepsilon<1/b,\\
 X & 1/b\le\varepsilon<1/2,\\
 \mathbb Q^{m\times m} & \varepsilon\ge1/2 .
 \end{cases}
\quad
d_\varepsilon(I_m,\mathcal F)=
\begin{cases}
1/b& \varepsilon<1/b,\\
0&\varepsilon\ge1/b .
\end{cases}
\]
The middle regime is empty for \(b=2\). For a permutation outside the XOR translations, the distance is exactly \(1/2\) at every radius below \(1/2\).

**Proof.** The constant atom is present. Subtracting it from twice each retained atom recovers its character. Orthogonality gives \(m-m/b\) independent characters. All have zero signed sum within each block since the low bits of \(s\) differ from 1. The \(m/b\) disjoint equations have independent rows, proving the span identity over both fields.

Below \(1/2\), two integer entries in the same XOR class lie less than one apart, hence agree. Below \(1/b\), each signed integer block sum has magnitude less than one, hence vanishes. These constraints persist in the rational span. Conversely the original atoms always enter. For each unit profile \(e_a\), subtract \(\chi_1(a)\chi_1(z)/b\) on the block of \(a\), zero elsewhere. The corrected profile belongs to \(B\) with error \(1/b\). Thus all unit profiles enter at equality. At \(1/2\) every matrix unit is within \(1/2\) of the constant half matrix.

The signed block sum of \(e_0\) in the first block is 1. The normalized signed sum has dual norm 1 and forces distance at least \(1/b\). The correction attains it. A permutation constant on XOR classes must be one translation. Any other permutation has both 0 and 1 in some class, forcing error at least \(1/2\), attained by the constant half. This proves all endpoints. For a concrete distinction between the two spans, \(2I_4\) has real-span distance \(1/2\) when \(b=4\) yet is in nearSpan at \(1/4\).

**Network and budget audit.** Three bonds \(ab,bc,cd\) each carry one running parity bit, while \(da,ac,bd\) have dimension 1. The first three factors set successive prefix parities. The fourth checks the last bit. Exactly one internal assignment contributes for an accepting input. This realizes IsSquare, and IsThin with \(\theta=1/2,\delta=0\) when \(k\ge2\), or \(\delta=1/2\) when \(k=1\). The constant alone admits all dimensions 1. The large dictionary generally **exceeds** \(n^\delta\) in the small-\(\delta\) regime. Its exact transition applies to the specified family. The asymptotic network problem requires the additional size budget.

**Exact LP in [verify_seed_tensor_barrier.py](verify_seed_tensor_barrier.py).** For each \(z\), let \(L_z,H_z\) be the minimum and maximum of \(\chi_1(z)T_{i,i\oplus z}\) over \(i\). At trial error \(d\), the signed variable lies in \([H_z-d,L_z+d]\). In the first regime the sum of these intervals must contain zero in every block. The optimal value is the maximum of
\[
 (H_z-L_z)/2,\qquad \sum_{z\in B_j} H_z/b,\qquad -\sum_{z\in B_j} L_z/b .
\]
In the middle regime retain only the first bounds. A feasible point is constructed by filling interval slack from the lower endpoints. The inequalities certify optimality independently of the primal point. Every crossing fit below threshold is expanded back into Boolean atoms.

A separate small-instance oracle for arbitrary nonempty integer dictionaries at radius below \(1/2\) reduces real coefficients modulo integer generator shifts into \([-1/2,1/2]\). This bounds each integer coordinate by \(\varepsilon+\sum_j|F_j(i)|/2\). It enumerates the resulting box, computes exact distances, then row-reduces **all** admitted points together with the original atoms. The distance dual maximizes the target pairing over annihilating vectors of \(\ell_1\) norm at most 1. A nonzero optimum can use an extreme point. On its fixed sign support, nullity greater than one allows a norm-preserving perturbation in both directions, contradicting extremality. This justifies enumerating one-dimensional dependencies of size at most rank plus one. Ten checks include a non-Boolean \((1,2)\) generator. Large instances use the proven interval reduction. There is no enumeration of every possible large dictionary.

| \(n\) | \(b\) | # atoms | \(\varepsilon=n^{-3}\) | Crossing distance | Mean over 16 permutation controls | Controls farther away | Distance at \(1/b\) |
|---:|---:|---:|---:|---:|---:|---:|---:|
|2|4|3|1/8|1/4|31/64|15|0|
|2|2|2|1/8|1/2|1/2|0|0|
|4|16|15|1/64|1/16|1/2|16|0|
|4|8|14|1/64|1/8|1/2|16|0|
|8|64|63|1/512|1/64|1/2|16|0|
|8|32|62|1/512|1/32|1/2|16|0|

The same permutations are reused for both \(b\)'s at a size, generated with seed \(30129+k\). Controls match dimension, entry histogram, sparsity, row and column sums and rank on the tested cut. They need not match other cuts. The dictionary favors XOR, so the observed direction is **easier crossing**. The controls diagnose structure, with no claim of statistical significance.

**Next tests.** In Lean, implement profiles on finite binary vectors, prove the character sum by flipping one bit, then prove the integer block lemma and both closed endpoints. On GPU, use an integer XOR gather and segmented min/max and sum kernel on \(k=4,5\), with exactly the same rational threshold comparisons by cross multiplication. Compare complete outputs with the CPU oracle on translations, nontranslations and boundary radii \(1/b\pm1/(2bm)\). Reject a single mismatched entry or endpoint. These are proposed runs.

### Candidate 2. Sharp grid floors for signed bottlenecks and stochastic routing

**Signed case.** Let \(A\) be an \(m\times m\) real matrix of rank at most \(r<m\), \(d=\max_{ij}|A_{ij}-[i=j]|\). For \(d<1\),
\[
 (m-r)(1-d)^2\le r(m-1)d^2 .
\]
In particular \(d\ge1/m\). For the entire singular class with output entries in \(D^{-1}\mathbb Z\), \(D\ge1\) integral,
\[
 \boxed{\min d=\lceil D/m\rceil/D.}
\]
This optimum is attainable by two integer factors of inner dimension \(m-1\), all codes in \([-D,D]\), and one **global** output scale \(1/D\).

**Proof.** Divide each row by its positive diagonal entry. The new matrix \(B\) has trace \(m\) and off-diagonal magnitude at most \(d/(1-d)\). With \(P\) the orthogonal projector on its column space, \(m^2=\langle P,B\rangle_F^2\le r\|B\|_F^2\). Substitution gives the inequality. Setting \(r=m-1\) gives \(1/m\), also immediate by strict diagonal dominance. For context see [Alon's perturbed-identity rank argument](https://web.stanford.edu/class/cs114/readings/JL-Alon.pdf). The grid rounds the lower bound upward. Choose nonnegative integers \(v_j\) summing to \(D\) differing by at most one. Set \(M=DI-\mathbf1v^\top\). Then \(M\mathbf1=0\), and \(M\) acts as \(D I\) on \(\ker v^\top\). Its rank is \(m-1\), and its error after division by \(D\) attains the bound. Take \(U=M[:,1:]\) using zero-based indexing and \(V\) with rows \(e_j-e_0\) for \(j>0\). Because column zero is the negative sum of the others, \(UV=M\). Taking \(D=m\) also proves sharpness over the rationals.

| \(m\) | Singular, rational | Singular, INT4 | Singular, INT8 | Rank at most \(m/2\), INT4 lower bound | Rank at most \(m/2\), INT8 lower bound |
|---:|---:|---:|---:|---:|---:|
|4|1/4|2/7|32/127|3/7|47/127|
|16|1/16|1/7|8/127|2/7|27/127|
|64|1/64|1/7|2/127|1/7|15/127|

Here INT4 and INT8 mean symmetric codes with \(D=7,127\). The last two columns only round the rank inequality to the next feasible grid value. Their attainability is open in this test. With two separately dequantized factors of denominators \(D_1,D_2\) the lower bound uses \(D_1D_2\) if the product is unrounded. The construction need not fit those factor caps. Learned scales, per-group scales and nonlinear postprocessing require checking the output lattice anew. Full rank identity needs only 0 and 1. A tensor-network cut with severed bond dimensions \(d_e\) has rank at most \(\prod_e d_e\) by expanding those indices. A single MPO bond of size \(r\) incurs this barrier only when it implements the specified cut. A score product \(QK^\top\) satisfies the same test before softmax.

**Stochastic case with unequal grids.** Suppose \(A=UV\) with nonnegative row-stochastic factors of sizes \(m\times r\) and \(r\times m\). Each decoder row \(V_j\) has integer counts summing to \(D_j>0\), divided by \(D_j\). Any row-stochastic encoder class containing all deterministic routings is allowed. Define
\[
 p_*=\max\left(\{0\}\cup\left\{p\in(0,1]:
 \sum_{j=1}^r \left\lfloor\frac{D_j}{\lceil pD_j\rceil}\right\rfloor\ge m\right\}\right).
\]
The **exact** minimum entrywise error is \(1-p_*\). With common \(D\) it equals \(1-\lfloor D/\lceil m/r\rceil\rfloor/D\). With unrestricted stochastic decoders it equals \(1-1/\lceil m/r\rceil\).

**Proof.** The error on row \(i\) is \(1-A_{ii}\), since all off-diagonals sum to that amount. Every diagonal at least \(p>0\) requires each output \(i\) to have some decoder row with \(V_{ji}\ge p\), by convexity. Each row can cover at most the displayed number of indices. Conversely assign indices up to those capacities, give each assigned position \(\lceil pD_j\rceil\) counts, fill any leftover counts, and route each input to its assigned row. If no positive level fits, every decoder misses at least one diagonal. The nonzero optimum is among the finitely many levels \(a/D_j\). The common-grid and continuous formulas follow by balancing group sizes. At \(r=m/2\) the verified optima are \(4/7\) and \(64/127\), versus \(1/2\) continuously. All pairs \(D_1,D_2\in\{1,2,3,4\}\) at \(m=4,r=2\) were cross-checked against exhaustive decoder enumeration.

**Orthogonal transport corollary.** For fixed frames \(R_i\) of common dimension with \(R_i^\top R_i=I\), replace each scalar entry by the block \(A_{ij}R_i^\top R_j\). The entrywise error to block identity is still exactly \(1-\min_i A_{ii}\). The diagonal blocks attain the scalar error and every entry of a relative frame has absolute value at most 1. Under causal triangularity an additional restriction applies. Any singular stochastic triangular mixer has a zero diagonal, hence error exactly 1. The unrestricted construction above need not be causal. Checks with four rational unit quaternion frames give \(4/7\) for an INT4 router, \(3/4\) for causal uniform rows and 1 for a singular causal control.

This corollary matches the **frozen value path** in [HoloSphere's CovariantSU2Attention](../../../../../publish/holosphere-v4-monarch2-e2e/holosphere/models/blocks.py) lines 64–74 and 180–193 before output projection. That implementation uses causal scaled dot-product attention. Positive diagonal probabilities give full token rank for finite permitted scores, even when all logits are zero. The [SiliQuant rounding harness](../../../../../publish/siliquant/harness/tq.py) lines 1–14 searches scales and uses scalar and lattice decoders. It does not impose our grid on the mixer. These source checks limit the scope of a deployment claim.

**Next tests.** In Lean, first formalize the counting equivalence using a finite assignment into labeled decoder slots and the explicit signed \(UV\) construction. On GPU, pack INT4/8 factors at \(m=64,256,1024\), accumulate in int32 and check \(D I-UV\) before scaling. For routing, sweep \(r=m/4,m/2,m-1\), alternate grid sizes 7 and 127, and check minimum diagonal counts and zero mass outside the causal triangle when required. Test the rational frames with integer numerators before benchmarking an actual attention path. A lower error under the exact hypotheses falsifies the claimed floor. A path outside the hypotheses is a model mismatch.

### Finite budget check on the original Seed families

There is also a uniform exclusion on the three requested sizes. Set \(\delta=1/8,C=3\). For \(n=2,4,8\) the cardinality cap and each diagonal bond cap are strictly below 2. Empty families or zero bonds are harmless. For a nonzero singleton \(F\), the adjacent ranks are bounded by \(bc\cdot da\) and \(ab\cdot cd\), respectively, by conditioning on cut indices. One is at most \(r=\lfloor n^{5/8}\rfloor^2\). Either target flattening is a permutation.

At \(n=4,8\) each entry is at most \(M=\lfloor n^{5/4}\rfloor^2\), by pairing \(ab\) with \(bc\) and \(cd\) with \(da\). For any admitted integer vector \(Z\) and any coordinates \(i,j\),
\[
 |F_i Z_j-F_j Z_i|\le 2M n^{-3}<1.
\]
The integer minors vanish. Thus nearSpan is exactly the rational line through \(F\) and the rank inequality applies. At \(n=2\) the stronger duplicate-row argument below applies. The best distance over the entire admissible class is **\(1/2\)** at \(n=2\), lies in **\((309/1000,1/2]\)** at 4 and **\((237/1000,1/2]\)** at 8. The upper bound is attained by the constant dictionary as a candidate. The exact minimum over every network remains open for the latter two sizes. The fixed-family LP distances above are exact. The singleton proof stops once the cardinality cap allows two generators. In particular, the small bounds do not certify an asymptotic exponent.

**Budget check against an invalid shortcut.** IsThin by itself need not imply small rank on one fixed preselected cut. The tensor \([a=b'][c=d]\) uses only bonds \(ab=cd=n\) and is rank one across 01 but full rank across 12. Rotating it interchanges those ranks. The singleton argument chooses its cut after seeing the atom. A mixed family may force incompatible choices.

## 3B | A minimal separation and a trace contraction

[verify_cut_separation.py](verify_cut_separation.py) tests the actual Note 41 object
\[
 R(u)=[Au=b]\land H(Pu),\qquad q(R)=\dim_{\mathbb F_2}P(\ker A).
\]
A consistent affine system, an explicit projection and an explicitly evaluable residual circuit are required. Decision-only outputs may discard all model information. Given a verdict, fix one bit to zero and choose a constant predicate. The per-instance optimum is always zero. A **uniform** polynomial-time construction for every 3-CNF with \(q=O(\log N)\) would decide SAT by enumerating the projected image. The converse uses a decider to emit the constant output. A hard example for model preservation cannot decide this uniform question.

**Stronger reuse test.** With a fixed affine output \(L(u)=Bu+c\), agreement on all restrictions is exact projected-set equality, since complete assignments are allowed. For a nonempty target set \(S\), let \(D\) be the direction space of its affine hull and \(K=\{v:S+v=S\}\). Note 40 theorem 2 gives \(q_{\min}=\dim D-\dim K\). Indeed, \(B(\ker A)\) contains \(D\) and \(B(\ker A\cap\ker P)\subseteq K\). Passing to the quotient gives the lower bound. Using the affine hull and testing accepted cosets modulo \(K\) attains it with unrestricted predicate size. The empty case uses constant false. This is related to [deterministic linear sketches](https://drops.dagstuhl.de/storage/00lipics/lipics-vol102-ccc2018/LIPIcs.CCC.2018.8/LIPIcs.CCC.2018.8.pdf). Independent affine-container, kernel and truth-table enumeration agrees for all 256 three-bit sets. The numbers of distinct restriction signatures for 0 through 3 fixed bits are exactly 2, 28, 166 and 256, as in Note 41.

**Separation in both directions.** Treat each \(n\)-valued index as \(k\) bits.

* Crossing is the affine system \(a=c,\ b'=d\). Use these equations and \(P=0,H=1\). Even preserving every assignment costs \(q=0\), despite adjacent ranks \(n^2\).
* The rectangle \(\bigwedge_{i=1}^k[(a_i\lor b'_i)\land(c_i\lor d_i)]\), with both clauses imposed at each \(i\), has a rank-one 01 cut. Choose \(ab=cd=n\), other bonds 1 and \(\theta=1\). The first and third factors select an index and the others check the corresponding ORs. This is a single thin Boolean atom, already admissible at zero slack. Its \(9^k\) accepted strings have odd cardinality, so no nonzero translation preserves them. The all-ones string and every single-bit deletion lie in the set, giving full affine dimension. Thus exact-set \(q=4k\), the ambient maximum. The clauses may be padded by repeating a literal if needed.

**Smallest nontrivial alphabet.** Take \(k=1,\delta=1/4\). The family contains at most one atom. Both diagonal dimensions are at most 1. One opposite pair is bounded by \(2^{3/4}<2\) and the other by \(2^{5/4}<3\). Consequently one adjacent flattening has form \(uv^\top\), with four entries per factor drawn from \(\{0,1,2\}\) by counting the independent edge assignments. Two rows coincide. For \(\varepsilon<1/2\) every admitted integer matrix retains this row equality, as does its rational span. A permutation has no equal rows, so distance is at least \(1/2\). The constant atom attains it, and at \(1/2\) every unit enters. For the second cut one may order the output as 03, swapping the two output bits. The checker covers a superset of \(2\cdot3^8=13{,}122\) oriented factor pairs. At \(k=0\) crossing is scalar 1 and is a single atom. Minimality here refers to the alphabet. There is no assertion about smallest circuits or every conceivable reduction.

**Fast multiplication.** For matrix units take the first input \(E_{ab'}\), second input \(E_{dc}\), and output coefficient \((i,j)\). The multiplication tensor entry is \([b'=d][a=i][c=j]\). Summing \(i=j\) gives crossing exactly. Contracting a sum of \(r\) simple tensors gives a matrix of rank at most \(r\), hence exact and border rank are at least \(m\) by closure of matrix rank bounds. See [matrix multiplication and tensor rank](https://www.cs.columbia.edu/~josh/algebraic-techniques-in-tcs/2021/notes/Lecture9.pdf) for the tensor model. An entrywise error \(\eta\) becomes at most \(n\eta\), so rank below \(m\) forces \(\eta\ge1/(nm)\). The slice says nothing stronger about the multiplication exponent. The contraction need not preserve the six Boolean bonds, the size budget or integer-near generators. No P versus NP conclusion follows.

## 3C | Exact supporting prices and saturation

[verify_tariff_modular_lp.py](verify_tariff_modular_lp.py) implements a rational simplex with a feasible slack basis, Bland-style pivots, and lexicographic refinements confined to zero reduced costs for all earlier objectives. A separate pass checks nonnegativity, every original primal and dual inequality, and objective equality over fractions. This is a bounded finite test with nonnegative right-hand sides.

### What the ladder certifies

[FunctionalExistence.lean](sources/FunctionalExistence.lean) lines 122–136 specify a zero-cost unit, closure under composition and addition of budgets, upward closure and totality. Affordability in the source allows powers and a build relation. [PriceMain.lean](sources/PriceMain.lean) lines 28–71 derive two rows of prices conditionally on Seed. The following finite model keeps the displayed metric conditions and uses a smaller, explicitly declared build relation.

A stock is a nonnegative vector of wire counts. Addition joins stocks. Given offered stocks \(a_i\) at costs \(b_i\), a price \(p\ge0\) with \(a_i\cdot p\le b_i\) charges \(p\cdot t\) for target \(t\). For every fractional cover \(\sum_i y_i a_i\ge t\), \(y_i\ge0\), the charge is bounded by \(\sum_i b_i y_i\). Zero-cost replacement rules may use signed net outputs. Triangle inequalities allow replacing a two-edge path by its endpoints. Singleton purchases at sufficiently high prices ensure totality, and are redundant when all price coordinates are already bounded. Scaling a price obstruction by any positive multiplicity preserves the strict gap. This is finite linear separation.

Let the two rows have vertices \(a_i,b_i\) for \(0\le i\le n\). Maximize \(d(a_0,b_n)+d(a_n,b_0)\) over nonnegative symmetric distances with zero diagonal, all triangles, and
\[
 d(a_0,b_0)+d(a_n,b_n)\le1,\quad
 d(a_0,a_i)+d(a_i,a_n)+d(b_0,b_j)+d(b_j,b_n)\le1,
\]
with each horizontal step at most \(1/n\). The optimum is 2. The triangle inequality bounds the crossed sum by the straight sum plus twice the shorter of the two row lengths. Those endpoint lengths sum to at most 1. The Manhattan metric on two rows separated by \(1/2\) with horizontal spacing \(1/(2n)\) attains 2. This proves a strict rejection of \(1+\gamma=3/2\) in this finite model. The verifier also telescopes all mixed differences to the crossed-minus-straight gap.

The source coefficient is \(\gamma^3\log(2)/72\) for a **later** swap-array statement. Here \(\gamma=1/2\) is a chosen test margin. Keeping \(\log(2)\) symbolic yields \(\log(2)/576\) and multiplying by \((6/(\gamma n))^2\) gives \(\gamma\log(2)/(2n^2)\). We do not identify this witness with GLN's existential margin, assume all array build rules, or multiply an unrelated LP objective by this number.

### What actually forces modularity

[SwapDisplacement.lean](sources/SwapDisplacement.lean) lines 158–176 use a cardinality cap, a symmetric-difference inequality and existence of a saturated total. [VolumesMain.lean](sources/VolumesMain.lean) lines 107–140 select an extreme point in short coordinates, fix them, and select one in full coordinates. The final complement argument uses the inequalities. No general submodular-to-modular conversion is stated there. The mean-domination property in [ConvexDuality.lean](sources/ConvexDuality.lean) lines 145–150 has a finite implementation by sequential coordinate maximization. If an average dominates the first maximum, all terms must attain it. Repeat on the resulting face for each remaining coordinate.

**Finite stability lemma.** Let \(c(S)=\sum_{i\in S}c_i\), \(f(S)\le c(S)\), and \(f(A\triangle B)\le f(A)+f(B)\). Put \(e=c(E)-f(E)\). Then
\[
 0\le c(S)-f(S)\le e,\qquad
 |f(A)+f(B)-f(A\cup B)-f(A\cap B)|\le e.
\]
Indeed the nonnegative deficits \(g=c-f\) are superadditive on disjoint sets. They are increasing by decomposing a superset into disjoint parts, so \(0\le g\le e\). Write the modular defect as \([g(A\cup B)-g(A)]-[g(B)-g(A\cap B)]\), a difference of two numbers in \([0,e]\). This gives exact modularity when \(e=0\). Only disjoint subadditivity is needed for this proof. The coefficient 1 is sharp for the two-site rank function \(\min(1,|S|)\). It has complement excess 1 and total deficit 1, even if the feasible set consists of this one extreme point.

The four-site LP starts with all subset caps and symmetric-difference inequalities, then maximizes the total to expose the saturated face. Extra short coordinates \(s,s'\) and full coordinates \(t,t'\) obey \(s+s'\le1,\ s+t+t'\le2\). They are auxiliary tests of face order. Lexicographic short then full yields \((1,0,1,0)\), reversed order \((0,1,2,0)\). All 16 subset values agree in both cases. Of the 38 feasible normalized three-site integer tables below unit caps, just one saturates the total. The maximal defect-to-deficit ratio is 1.

### Comparisons with exact baselines

For \(w=(5,3,3,1)\), maximize \(w\cdot p\) over \(p\ge0,\ p(S)\le f(S)\). With decreasing weights and prefixes \(S_i\), the chain dual has prices \(w_i-w_{i+1}\) on the prefixes, ending at \(w_5=0\). The greedy marginal vector is feasible by diminishing returns and tight on those prefixes. Hence both objectives equal the Lovász extension. This explains why a stronger price on the same feasible set is impossible. See [Bach, Proposition 4.1](https://www.di.ens.fr/~fbach/2200000039-Bach-Vol6-MAL-039.pdf).

| Instance | Exact optimum | Ratio to greedy/Lovász | Nonzero dual entries, LP vs chain | LP pivots |
|---|---:|---:|---:|---:|
| Uniform rank 2 on four elements | 8 | 1 | 3 vs 3 | 5 |
| Modular weights \(1/2,1,3/2,2\) | 12 | 1 | 4 vs 3 | 4 |
| Coverage by four pairs \(\{i,i+1\}\) | 17 | 1 | 3 vs 3 | 4 |

The LP materializes 15 nonempty subset constraints versus four prefix value queries. There is no speed advantage established. Pivot counts and queries are distinct units. The modular case gave a larger dual support.

* **Triangle vertex cover.** Fractional optimum \(3/2\) and integer optimum 2, ratio \(4/3\) before and after tie-breaking. Half on each vertex and half on each edge certify the fractional optimum.
* **Intersection of two partition matroids.** Weights \(2,3,2\) on a three-edge path. Center-first greedy obtains 3, while the LP and integer optimum select the two ends for 4. The \(4/3\) improvement is over naive greedy. The edge constraints already explain the gain without the tariff.
* **Triangle Max-Cut.** Maximum cut 2 and full-set value 0. A nonnegative additive minorant has total at most zero. This invalidates using monotone total pricing to solve that objective.

The local [quotient-lp-bounds specification](../../../../../repos/quotient-lp-bounds/verify_independent.py) lines 65–78 maximizes \(\mu\cdot h\) with goal zero, \(h\ge0\), \(h_u-h_v\le w_{uv}\) and optional caps. Its dual is nonnegative edge flow plus cap payments covering the demands on non-goals. This LP has a different feasible set from a polymatroid. The script eliminates goals, checks each supplied pair and independently solves the LP with coordinate tie-breaks. [The input extract](sources/quotient_instances.json) keeps all LP fields from [certificate.json](../../../../../repos/quotient-lp-bounds/certificate.json) and omits only the separate self-loop deficit tests. Original SHA-256 `5c049d7cf5d5285824356db8938b5ab78391c20c7bfb83888480e18ec7d4ecf7`.

| Instance | Recomputed primal = stored dual | Ratio | Support new vs stored | Pivots |
|---|---:|---:|---:|---:|
| Soko transmutation | 155 | 1 | 38 vs 38 | 64 |
| Hardin strip | 717/2 | 1 | 47 vs 47 | 67 |
| Cyclic switch | 80 | 1 | 30 vs 30 | 55 |

The potential vectors also coincide exactly. No shorter certificate, tighter objective or integrality-gap improvement was demonstrated.

## 3D | Disjoint paths with typed local updates

[verify_leg_mod_graph_layer.py](verify_leg_mod_graph_layer.py) separates the following interface laws from the added design.

1. In the [challenge](../../raw/mit_gln_challenge.lean) lines 10568–10588, On is invariance under permutations fixing a countable support pointwise, and tensor rank multiplies on complementary supports. World adds conditions at 10655–10664. The finite model names sites and uses vector spaces on finite state sets. For two independent six-state slots the joint basis consists of 36 distinct tensor units. Products of basis states give this identification. The simulation stores factors, without materializing a growing tensor.
2. At lines 28665–28683, ShtukaOf.algebra includes identity at bound zero and composition with additive bounds. The group algebra \(\mathbb Q[S_3]\), filtered by word length in the adjacent transpositions, has these two properties by concatenation. The checker covers all \(64^2\) pairs of supports. Lines 13673–13692 and 14047–14061 of Maass.Legs concern cover points, periods and primes. The separate [LatticeModification.lean](sources/LatticeModification.lean) lines 90–103 composes inclusions and increases two lengths. None of these interfaces specifies our discrete graph, address rules, probabilities or fuel. The finite tests do not instantiate World or ShtukaOf.
3. The scheduling primitive uses the simultaneous max/min [Shellsort pass](sources/Shellsort.lean) lines 27–49 with descending gaps \(2^a3^b<N\). The verifier checks the prior \(2h,3h\) ordering and sorts all 510 binary inputs of lengths 1 through 8. It sorts the same timestamp keys for every arm. This is a functional check, with no GPU throughput claim.

**Layer.** Each lane is a path of length eight, maximum undirected degree two. A slot at site \((i,t)\) contains a nonnegative six-entry rational vector of mass one and slack \(8-t\). A legal leg goes to the vacant site \((i,t+1)\) and has an \(S_3\) label \(g\). The operator permutes basis states \(e_h\mapsto e_{gh}\), consumes one slack and moves the slot. The implementation checks the source, destination, label, occupancy, mass and resource invariant. Negative tests reject a cross-lane edge, a skipped site, an out-of-range label and an exhausted source. Slack is a path budget, distinct from the filtration degree.

**Zero-interference proof.** For supported maps on disjoint slots the lifted linear maps are \(A\otimes I\) and \(I\otimes B\), and either composition equals \(A\otimes B\). Their site moves must also have disjoint read and write sets. The bank result is then the disjoint union of the two standalone results. Induction gives arbitrary interleavings preserving each lane's event order. The check covers all \(6^4=1{,}296\) choices of initial group elements and update labels. On one lane the generators do not commute. Nonnegative slack alone cannot certify routing.

**Comparison protocol.** There is no training. For 256 fixed evaluation seeds 29031–29286, each arm gets identical ordered pairs of independent uniform group labels for eight steps. A separate oracle tracks the images of the three points without the multiplication table. A paired intervention increments each lane-1 label index modulo six, leaving lane 0 unchanged. The scrambled control exchanges labels between lanes on odd zero-based rounds while preserving degree, work in group moves and the per-round multiset. All mixers act after the same two local permutations. Thus the task measures interference given a correct symbolic primitive. Learning the primitive is outside this benchmark.

The [scaled dot-product attention](https://papers.neurips.cc/paper/7181-attention-is-all-you-need.pdf) control sets \(Q=K=0,\ V=I\) on two tokens, with identity output projection. The residual plus uniform mean, divided by two to keep mass one, gives \(M=(3I+S)/4\) where \(S\) exchanges tokens. This is one specified untrained sublayer. A pure mean control drops the residual. Self-only masking retains the residual. The inverse control explicitly applies \(M^{-1}=(3I-S)/2\) after mixing. It has extra work and shows dense mixing is reversible here. One-way isolation instead maps \((x,y)\) to \((x,(x+3y)/4)\).

| Arm | Both lanes exact at every step /256 | Exact final vectors /512 | Unique correct final argmax /512 | Changed old vectors under paired intervention /2048 | Top-1 errors over all steps /4096 |
|---|---:|---:|---:|---:|---:|
| Typed disjoint | 256 | 512 | 512 | 0 | 0 |
| Masked self | 256 | 512 | 512 | 0 | 0 |
| Scrambled legal legs | 0 | 87 | 87 | 1557 | 2993 |
| One-way isolation | 0 | 256 | 320 | 0 | 741 |
| Dense residual | 0 | 0 | 490 | 2046 | 42 |
| Dense plus exact inverse | 256 | 512 | 512 | 0 | 0 |
| Mean only | 0 | 0 | 0 | 2004 | 3958 |

Ties count as failures. Dense residual mixing frequently changes the state without changing the answer. A strong universal advantage over Transformers is unsupported.

**Local architecture comparison.** The [PI ledger](../../../../../cartography/PI_IDEAS_LEDGER.md) line 5011 places the relevant embedded deterministic graph study at **LPI-401** within the requested range. Its [solver](../../../lpi401_hybrid_det_graph_layer/deliverable/graph.py) uses alias classes, modular potentials, consistency checks and shortest paths. The present layer assumes correct typed records and offers no parser or contradiction-detecting fallback. The scrambled arm shows why a separate correctness certificate matters.

The [SpinorFlow capacity guide](../../../portals_dec27_eve/PEER_SPINORFLOW_GUIDED_CAPACITY_EXPANSION_RAW.md) lines 52–72 specifies zero outgoing coupling into old channels and readout at expansion. With column states this is the upper-right zero block \(W_o[\mathrm{old},\mathrm{new}]=0\). If every old update and readout has only old inputs, equality is preserved by induction for as long as that condition holds. The new lane can still be contaminated. A shared normalization also bypasses a single zero block. With the identity mixer, joint \(\ell_1\) normalization sends old value 1 to \(1/2\) or \(1/3\) for new values 1 or 2.

**Sharp one-way retention check.** If at each step a fraction \(\beta\) of the new lane is replaced by an arbitrary probability vector, the correct mass is at least \((1-\beta)^t\). Each correct permutation transports all prior correct mass and the replacement adds nonnegative mass. Strict top-1 success for all inputs is guaranteed exactly while this lower bound exceeds \(1/2\). For sharpness keep the other lane on a distinct fixed symbol after the first step, then use identity legs. All lost mass accumulates on one wrong symbol. At \(\beta=1/4\), the correct masses are \(9/16\) and \(27/64\) at steps two and three. The protected old lane remains exact.

## Reproduction and receipts

Python 3.14.8, standard library only. Every script passed with no stderr, no bare assertions or floating-point literals in the parsed source, and no bytecode artifacts. The three flags in order were `-I -B`, `-I -O -B`, `-I -B -W error`. The [per-run table](receipts/r4.tsv) records all 12 exit codes, sizes and SHA-256 values. The [source hashes](receipts/source.sha256) pin the supplied snapshots and the [run hashes](receipts/r4.sha256) cover each script, transcript and the table. Execute from this directory.

```bash
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
set -euo pipefail
sha256sum -c receipts/source.sha256
sha256sum -c receipts/r4.sha256
for f in verify_*.py; do
    base="receipts/${f%.py}"
    python3 -I -B "$f" | cmp - "$base.mode1.txt"
    python3 -I -O -B "$f" | cmp - "$base.mode2.txt"
    python3 -I -B -W error "$f" | cmp - "$base.mode3.txt"
done
```

The three outputs per script are byte-identical. Each full transcript appears once below.


### [verify_seed_tensor_barrier.py](verify_seed_tensor_barrier.py) | PASS 3/3

* Script SHA-256 `fec0428f8da5c074417ee7ff8496cfe4b08e0a2b62af45f34d4a3b9bcad8928f`
* Each stdout SHA-256 `8cfe09378a7e90660dd33990564ee4a3d4af8b869a4dea539bcfe25a7d423412` (1492 bytes)

```text
3A exact XOR nearSpan LP; seed=30129, 16 permutation controls per size
transport errors INT4_router=4/7 causal_uniform=3/4 causal_singular=1
tiny integer-box LP=10/10; heterogeneous grid pairs checked=16
all Seed families delta=1/8 C=3 n=2 cut_rank<=1 distance>499/1000 best_family_upper=1/2
k=1 n=2 b=4 atoms=3 eps=1/8 dist=1/4 threshold=1/4 dist_at=0 null_mean=31/64 strict_wins=15/16
k=1 n=2 b=2 atoms=2 eps=1/8 dist=1/2 threshold=1/2 dist_at=0 null_mean=1/2 strict_wins=0/16
m=4 J_only=1/2 singular_Q=1/4 INT4=2/7 INT8=32/127 half_rank_floors=3/7,47/127
r=2 stochastic INT4=4/7 INT8=64/127 mixed=4/7
all Seed families delta=1/8 C=3 n=4 cut_rank<=4 distance>309/1000 best_family_upper=1/2
k=2 n=4 b=16 atoms=15 eps=1/64 dist=1/16 threshold=1/16 dist_at=0 null_mean=1/2 strict_wins=16/16
k=2 n=4 b=8 atoms=14 eps=1/64 dist=1/8 threshold=1/8 dist_at=0 null_mean=1/2 strict_wins=16/16
m=16 J_only=1/2 singular_Q=1/16 INT4=1/7 INT8=8/127 half_rank_floors=2/7,27/127
r=8 stochastic INT4=4/7 INT8=64/127 mixed=4/7
all Seed families delta=1/8 C=3 n=8 cut_rank<=9 distance>237/1000 best_family_upper=1/2
k=3 n=8 b=64 atoms=63 eps=1/512 dist=1/64 threshold=1/64 dist_at=0 null_mean=1/2 strict_wins=16/16
k=3 n=8 b=32 atoms=62 eps=1/512 dist=1/32 threshold=1/32 dist_at=0 null_mean=1/2 strict_wins=16/16
m=64 J_only=1/2 singular_Q=1/64 INT4=1/7 INT8=2/127 half_rank_floors=1/7,15/127
r=32 stochastic INT4=4/7 INT8=64/127 mixed=4/7
PASS 3A; doubled target Near distance=1/2, nearSpan(1/4) distance=0
```

### [verify_cut_separation.py](verify_cut_separation.py) | PASS 3/3

* Script SHA-256 `fbb1170af9f750e9d1164e0d0e73ce0dad6e6a9cd370b64f3968b4c44a14d030`
* Each stdout SHA-256 `8c75aa657d1f6b3f35bbbb50fdc40036d346123e228bf60d616fc1aed504b44b` (590 bytes)

```text
3B Note40 exact sets=256 Note41 (contexts,signatures,pairs)=[(1, 2, 64770), (7, 28, 37308), (19, 166, 1326), (27, 256, 0)]
minimal k=1 delta=1/4 singleton covers=13122 nearSpan distance>=1/2 for eps<1/2, J attains, J at eps=1/2 admits crossing
n=2 crossing q_all=0 cuts=4,4,02|13=1 rectangle q_all=4 cut01=1 trace_rank=4 q_decision=0,0
n=4 crossing q_all=0 cuts=16,16,02|13=1 rectangle q_all=8 cut01=1 trace_rank=16 q_decision=0,0
n=8 crossing q_all=0 cuts=64,64,02|13=1 rectangle q_all=12 cut01=1 trace_rank=64 q_decision=0,0
PASS separation and FMM trace; LAW5_NO_FORCED_BRIDGE to Note41
```

### [verify_tariff_modular_lp.py](verify_tariff_modular_lp.py) | PASS 3/3

* Script SHA-256 `b4937cb552ed2d60749aeb04ccbdea4fa8f6c699770e99ce377381ea1bf7a51c`
* Each stdout SHA-256 `92c7cc2251f3c7db7aa23b7835b25df4ba977d486ffeeb1e8b1728c11540d870` (1177 bytes)

```text
ladder n=1 straight=1 crossed=2 budget=3/2 gap=1 pivots=7 symbolic_coeff=1/576*log(2)
ladder n=2 straight=1 crossed=2 budget=3/2 gap=1 pivots=25 symbolic_coeff=1/576*log(2)
ladder n=4 straight=1 crossed=2 budget=3/2 gap=1 pivots=126 symbolic_coeff=1/576*log(2)
cube total=4 modular=16/16 short_then_full=1010 reversed=0120 pivots=[30, 1, 0, 1, 0]
cube3 feasible_tables=38 saturated=1 worst_defect/deficit=1 U12 complement_excess=1
uniform LP=Lovasz=8 ratio=1 support(LP/chain)=3/3 rows/calls=15/4 pivots=5
weighted_modular LP=Lovasz=12 ratio=1 support(LP/chain)=4/3 rows/calls=15/4 pivots=4
coverage LP=Lovasz=17 ratio=1 support(LP/chain)=3/3 rows/calls=15/4 pivots=4
triangle_cover LP=3/2 IP=2 IP/LP=4/3 after_ties=4/3
path_matching LP=IP=4 naive_greedy=3 LP/naive=4/3
triangle_cut nonnegative_additive_total<=0 max_cut=2 (different objectives)
soko_iii14_transmutation_repair obj=155 ratio=1 support(new/stored)=38/38 pivots=64
hardin_strip_w4_antidiag_edit_bound obj=717/2 ratio=1 support(new/stored)=47/47 pivots=67
multi_agent_cyclic_switch_partition obj=80 ratio=1 support(new/stored)=30/30 pivots=55
PASS 3C finite duality; no stronger polymatroid or quotient objective
```

### [verify_leg_mod_graph_layer.py](verify_leg_mod_graph_layer.py) | PASS 3/3

* Script SHA-256 `b1262f7c5259a884db8d4920cf106a475ada069d4296d989508c08d90830d0e8`
* Each stdout SHA-256 `6eef1407b2e1224d8881f8c77e8339abf254db15d8d331fb15d378e02c7c57da` (541 bytes)

```text
filtered algebra identity_degree=0 support_products=4096/4096
3D Pratt binary=510/510 tensor_rank=36 interchange=1296/1296 invalid=4/4
heldout seeds=29031..29286 depth=8 paths/256 final_exact/512 unique_top1/512 old_changed/2048 all_step_top1_errors/4096
local 256 512 512 0 0
masked 256 512 512 0 0
scrambled 0 87 87 1557 2993
one_way 0 256 320 0 741
residual 0 0 490 2046 42
inverse 256 512 512 0 0
mean 0 0 0 2004 3958
identity mixer + joint L1 old readout=1/2 vs 1/3
PASS 3D one_way worst new retention t=2:9/16 t=3:27/64 t=8:6561/65536
```

# VERDICT: DOOR3_MIXED_TRANSFERS_CERTIFIED
