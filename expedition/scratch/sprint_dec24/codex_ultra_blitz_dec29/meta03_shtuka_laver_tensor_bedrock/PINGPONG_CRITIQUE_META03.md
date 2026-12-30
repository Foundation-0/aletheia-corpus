# Ping-Pong Critique: Shtuka-Laver Tensor Bedrock

Adversarial review of `META03_SHTUKA_LAVER_TENSOR_BEDROCK_REPORT.md`, `ShtukaTensorBedrock.lean`, `verify_meta03_exact.py`, `run_r4.py`. Written before PR packaging.

---

## 1. Verification Audit

### 1.1 Axiom 6: Generic uniqueness recognition principle

**Claim.** `Window.GenericUniqueness` (forall x y, Good x -> Good y -> Same x y) serves as a recognition principle: once a solution exists, every successful competitor has the same generic value.

**Audit: SOUND, with a flagged hidden premise.**

The Lean definition is exactly as stated. The report is honest about the critical gap: **existence of a solution is a separate premise, not bundled into `GenericUniqueness`**. Without a chosen `x_*` satisfying `Good(x_*)`, the empty feasible set satisfies uniqueness vacuously. The `Split.nonvacuous` theorem constructs explicit witnesses that height and shortness are separately necessary (a low-but-not-short element and a short-but-not-low element both exist), which discharges this concern for the concrete model but not for the abstract framework.

**Hidden premise:** `GenericUniqueness` + existence of one good element implies all good elements agree generically. But `GenericUniqueness` alone says nothing when no good element exists. Any downstream application must supply existence independently.

**Scope boundary:** `Same` is equality of cuts at all levels. Distinct raw representatives may agree generically. The principle identifies generic classes, not raw representatives.

### 1.2 Exact test-removal criterion and global gluing obstruction

**Claim (hitting, eq 1).** A retained test set C isolates x_* iff C intersects every rival's failure set B(y).

**Audit: SOUND.** Both directions are proved in `Window.hitting`. The forward direction (isolation implies hitting) uses classical contradiction; the reverse (hitting implies isolation) is direct. The `finite_core` theorem bounds the certificate size by the number of raw rivals. The verifier checks 392 thinning cases exhaustively over 3-state survivor systems.

**Hidden premise:** `finite_core` assumes a *finite list* of rivals. With infinitely many rivals, no finite certificate need exist; compactness of the rival space plus openness of failure conditions would suffice, but compactness is additional structure not present in the abstract `Window` type.

**Claim (gluing, eq 3).** For a connected graph with bijective edge transitions, a compatible raw family exists iff the intersection of fixed-point sets of non-tree-edge holonomies is nonempty.

**Audit: SOUND as a finite combinatorial statement.** The proof (choose spanning tree, transport from root, substitute) is correct. The verifier checks all 8 cycle-sign parity cases on a 3-vertex graph: even parity yields exactly 2 raw sections, odd parity yields 0.

**Scope boundary:** The criterion is necessary and sufficient *only* for bijective transitions on a connected graph. It says nothing about non-bijective maps, disconnected graphs, or the case where individual loops have fixed points but no common fixed point exists (the report correctly notes this). A geometric application must first construct actual restriction/descent maps; the abstract criterion does not supply them.

### 1.3 Conditional tensor-rank lower bound R >= k*max(a,b)

**Claim (eq 5, matrix ball refinement).** If perturbations of matrix rank <= k are low and generically distinct from base, and the slice kernel avoids the punctured rank-k ball, then the observing bilinear map T satisfies R(T) >= k*max(a,b).

**Audit: SOUND, but heavily conditional.**

The proof applies the observable perturbation theorem (eq 4) to two subspaces: matrices supported on the first k rows (dimension kb) and first k columns (dimension ka). Each gives a slice-map injectivity, hence the bound. The Lean formalization (`Tensor.rank_obstruction` + `Tensor.slice_lower`) is a correct induction on CP decomposition length using pivot elimination.

**Critical scope boundary:** This is a bound on the *observing bilinear map relative to a specific filtration and perturbation family*, not on an arbitrary external tensor. The report states this explicitly: "An arbitrary external tensor can be zero without changing any test." The bound says nothing about tensors that lack the required low-perturbation structure. It is a *conditional* lower bound masquerading as a potential unconditional one; the condition (existence of a generically faithful low-perturbation family) is the entire content.

**Field dependence (sharp failure):** The report's example with T(X,y) = ((a-d)y_1, (b+c)y_2) shows the bound is field-sensitive: over Q the kernel {d=a, c=-b} has determinant a^2+b^2, anisotropic over Q but isotropic over Q(sqrt(-1)). The verifier confirms 0, 8, 0 invisible low inputs over F_3, F_5, F_7 respectively. This is correct and well-tested.

### 1.4 Two binary algebras, identical filtered trace data, ranks 2 vs 3

**Claim.** A_delta = F_2[t]/(t^2+t+delta) for delta in {0,1} have identical regular trace pairings and identical filtered data, yet multiplication rank 2 (delta=0, split) vs 3 (delta=1, field).

**Audit: SOUND.** The verifier enumerates all 27^2 = 729 ordered pairs of nonzero simple binary tensors and confirms: the multiplication table for delta=0 is a sum of two simple tensors, for delta=1 it is not but is a sum of three. The regular trace Tr(L_x) = b (coefficient of t) is identical in both algebras because the trace of left-multiplication on a 2-dimensional algebra only has 2 degrees of freedom and cannot see the constant-term contribution of t^2.

**Hidden premise:** "Identical trace data" means the *regular* trace (trace of the left-multiplication operator). For 2-dimensional algebras in characteristic 2, this is a 2-dimensional space of functionals and is provably insufficient to distinguish split from non-split algebras. The claim is correctly scoped to this specific trace notion.

### 1.5 Exact divisor-tower rank binom(K+1,2)

**Claim.** For the tower z_j^q - z_j = (x^q-x)z_{j-1} with V = L(dP) of dimension K = i+2, the multiplication V x V -> L(2dP) has ordinary and border rank exactly D = binom(K+1,2).

**Audit: SOUND.** The lower bound uses distinctness of pole orders of unordered basis products (base-q digit uniqueness of sums w_a + w_b). The upper bound uses the identity (u_j+u_k)(v_j+v_k) - u_j v_j - u_k v_k = u_j v_k + u_k v_j, recovering mixed coefficients in every characteristic. The verifier checks pole profiles for q in {2,3,4,5,8,16}, i in range(5), residue systems up to 4096 monomials, homogeneous pole sums through degree q, and affine product ranks for q in {2,3,5} through level 2.

**Scope boundary:** The distinctness argument relies on the specific weight structure w_j = q^{i-j}(1+...+q^j) and base-q digit uniqueness. For q=2, two identical powers carry to a single bit; the report handles this separately. The evaluation quotient loses exactly K-1 dimensions at q=2 (where X_j^2 = X_j on the grid) and 0 for q > 2. The rank is exact *for this specific tower*; it does not generalize to arbitrary function field extensions.

### 1.6 Laver-table linearization bound R >= 2^{m+1}-m-1, sharp at width 2

**Claim.** The free bilinear linearization mu_m of the width-m Laver table on k^(A_m) (N = 2^m) satisfies R(mu_m) >= 2N - m - 1 = 2^{m+1} - m - 1, with equality at m=2 (rank 5). Border rank >= N + ceil(N/8) for m >= 2.

**Audit: SOUND.** The proof has three pillars, all verified:

1. **Triangularity:** Slice matrices R_q are triangular by the submask property (every output is a submask of the row mask z). R_F = I. Linear independence follows from the column z = N-1 returning b_q.
2. **Diagonal kernel:** The map v -> diag(R_v) has kernel U of dimension N-m-1. The m+1 distinct diagonal tests (dyadic periods on cuts) have independent indicators (strictly nested supports).
3. **Substitution:** In any length-r decomposition, solve on U to kill dim U second-forms; remaining terms represent I + R_u, unit triangular of rank N. Hence r >= N + dim U.

The verifier confirms bounds [2, 5, 12, 27, 58] for m = 1..5, matching 2^{m+1}-m-1 exactly. At m=2, the 5-term upper bound is exhibited and verified coefficient-by-coefficient. The border rank bound uses the three-slice commutator technique: [A,B] has rank H = N/4, giving ceil((2N+H)/2) = N + ceil(N/8).

**Scope boundary:** The bound applies to the *free linearization* (one basis vector per table element). It does not apply to the Laver table as a nonlinear operation on sums of basis elements, which need not satisfy distributivity. The report is explicit about this category change.

**Hidden premise:** The submask property (every output of row z is a submask of z) is proved by induction on dyadic width using the period bound P(z) <= 2^{popcount(z)}. This relies on the specific recursive structure of Laver tables; it is not a generic property of shelves.

### 1.7 42 pure-Init Lean 4.37.1 theorems

**Claim.** `ShtukaTensorBedrock.lean` imports only `Init`, contains 42 theorem declarations, compiles under Lean 4.37.1 with zero diagnostics, zero sorry/admit/axiom/native_decide/unsafe.

**Audit: SOUND.** `run_r4.py`'s `lean_audit` enforces the import list is exactly `["Init"]` and rejects `sorry|admit|axiom|native_decide|unsafe|implemented_by|extern`. `BUILD.txt` records exit 0, no diagnostics, 42 theorems, max child RSS 375,544 KiB. The file compiles standalone.

**Scope boundary:** The report is explicit that the Lean file formalizes an *abstraction*. It does not formalize ultrafilter limits, Liouville integration, global shtuka existence, tower geometry, the infinite arithmetic interpretation, or the two general Laver rank proofs (ordinary and border). Those remain as mathematical prose in the report, supported by finite Python checks but not by Lean kernel replay. The 42 theorems cover the abstract `Window`/`Tensor`/`Split`/`Evaluation` namespaces only.

---

## 2. Surgical Round-2 Amplification Targets

### 2.1 Pushing the Laver bound to sharpness at m=3, and the Strassen connection

**Current state.** At m=3: N=8, lower bound R >= 12. The upper bound is unknown; the m=2 case achieves 5 = 2N-m-1 via an explicit 5-term decomposition. The question is whether R(mu_3) = 12 exactly.

**Attack plan A: computational upper bound search.**
The lower bound proof is constructive in reverse: it says any decomposition needs at least N + dim U terms, where dim U = N-m-1 = 4 at m=3. The substitution step solves a linear system on U to kill dim U forms, leaving N terms representing I + R_u. If one can find a *single* vector u such that I + R_u itself decomposes into exactly N rank-one terms (rather than the generic N + something), the bound is sharp. At m=2 this works because I + R_u for the right u has a 4-term decomposition (the identity plus three rank-one updates). At m=3, I + R_u is an 8x8 unit-triangular matrix; the question is whether its bilinear complexity as a slice of mu_3 is exactly 8. This is a finite computation: enumerate u in the 4-dimensional kernel U, compute the slice tensor, and run a bounded CP decomposition search. **Target: determine R(mu_3) in {12, 13, ..., 16} by exhaustive search over the kernel.**

**Attack plan B: connection to Strassen / fast matrix multiplication.**
The border rank bound uses the three-slice exterior flattening of Landsberg-Ottaviani: for left-multiplication operators I, A, B on a space, the matrix (v-Au, w-Bu, Aw-Bv) has rank 2n + rank[A,B], and each simple term contributes at most 2, giving border rank >= ceil((2n + rank[A,B])/2). For 2x2 matrix multiplication with A = L_{E12}, B = L_{E21}, the commutator is L_{diag(1,-1)} of rank 4, giving border rank >= 6 (the true value is 7).

The Laver border bound applies the same technique with A, B specific left-multiplication operators on the free Laver space. A direct connection to Strassen would require one of:

1. **Embedding:** Realize the width-m Laver tensor mu_m as a *restriction* (in the tensor restriction preorder) of the matrix multiplication tensor <n,n,n> for some n. If mu_m <= <n,n,n>, then R(mu_m) <= R(<n,n,n>), and lower bounds on mu_m transfer to lower bounds on matrix multiplication. The triangular structure of Laver slices suggests mu_m might restrict from <N,N,N> or a related tensor, but the submask property imposes sparsity constraints that matrix multiplication does not have.

2. **Reverse embedding:** Realize a matrix multiplication tensor as a restriction of mu_m^{\otimes s} for some s. The report proves R(mu_m^{\otimes s}) >= 2N^s - (m+1)^s. If <2,2,2> restricts from mu_2^{\otimes s}, this would give a new lower bound on R(mu_2^{\otimes s}) from the known R(<2,2,2>) = 7. The tensor power bound 2N^s - (m+1)^s at m=2, s=2 gives 2*16 - 9 = 23, while R(<2,2,2>^{\otimes 2}) <= 49. The gap is large; a restriction would need to be very efficient to close it.

3. **Shared lower-bound technique:** Both bounds use the substitution method (ordinary rank) and the commutator flattening (border rank). A unified framework treating both Laver tables and matrix multiplication as instances of "algebras with triangular slice structure and computable commutator ranks" would let improvements in one domain transfer to the other. The key invariant is the pair (dim of diagonal kernel, rank of commutator [A,B]) for a well-chosen triple (I, A, B) of left-multiplication operators.

**Recommendation:** Attack plan A (computational, m=3) is the higher-probability near-term target. Attack plan B.3 (unified triangular-slice framework) is the higher-value long-term target. Plan B.1/B.2 (direct restrictions) are speculative; the sparsity mismatch makes them unlikely without a structural insight about how Laver triangularity interacts with matrix multiplication's rank-1 slice structure.

### 2.2 The invariant distinguishing the rank-2 vs rank-3 trace twins

**The invariant.** A_0 = F_2[t]/(t^2+t) and A_1 = F_2[t]/(t^2+t+1) have identical regular trace pairings. The distinguishing invariant is the **Artin-Schreier class** of the constant term: whether delta is in the image of the Artin-Schreier map wp(x) = x^2 + x on F_2.

- For delta=0: wp(0) = 0, wp(1) = 0, so 0 is in the image. The polynomial t^2+t = t(t+1) splits. A_0 =~ F_2 x F_2.
- For delta=1: wp(x) = x^2+x is always 0 on F_2, so 1 is not in the image. The polynomial is irreducible. A_1 =~ F_4.

Equivalently: the invariant is the class of delta in F_2 / wp(F_2), which is a group of order 2. This is the characteristic-2 analogue of the discriminant modulo squares. It is also the **Arf invariant** of the quadratic form q(x,y) = x^2 + xy + delta*y^2 associated to the algebra.

**Why the regular trace misses it.** The regular trace Tr(L_x) for x = a+bt is the trace of the 2x2 matrix L_x = [[a, delta*b], [b, a+b]], which equals b (the (2,2) entry minus the (1,1) entry gives a+b-a = b, and the (1,2)/(2,1) entries contribute delta*b + b but the trace only sums diagonals: a + (a+b) = b in characteristic 2). The delta-dependence appears only in the off-diagonal entry (1,2), which the trace does not see. The full trace *pairing* Tr(L_{xy}) = af+bc+bf is also delta-independent because the delta*bf term in the constant coefficient of xy contributes delta*bf to the (1,1) entry of L_{xy}, but the trace sums a+(a+af+bc+bf) = af+bc+bf in characteristic 2, cancelling delta.

**Does it refine the arithmetic tensor complexity lower bound?**

The arithmetic bound (eq 6) uses integral lift data: common lifts modulo p^a, Smith normal form invariants, and per-term charge budgets. The Artin-Schreier invariant IS detectable by this machinery at p=2:

- The two algebras have different *integral* quadratic forms: t^2+t has discriminant 1, t^2+t+1 has discriminant -3. These differ as integral quadratic forms, not just mod 2.
- At depth a >= 2 modulo 2^a, the common-lift space L_{ijpa} distinguishes them: the number of lifts of a mod-2 solution to mod-4, mod-8, etc. depends on whether the discriminant is a square in Z_2.
- Specifically, t^2+t+1 = 0 has no solution in Z_2 (since x^2+x+1 is always odd for integer x), while t^2+t = 0 has solutions x=0, x=-1 in Z_2. The Hensel lifting behavior at p=2 depth >= 2 separates them.

So the Artin-Schreier invariant **does refine** the arithmetic bound in the following sense: the filtered trace data (which sees only mod-2, depth-1 information) cannot distinguish the twins, but the integral lift data at depth >= 2 can. The arithmetic bound's depth parameter `a` in the common-lift space L_{ijpa} is exactly the dial that turns from "blind to the invariant" (a=1) to "sensitive to the invariant" (a>=2). This suggests a sharper version of eq 6 where the depth profile of common lifts, not just their existence at depth 1, enters the per-term charge budget.

**Concrete round-2 target:** Prove that the arithmetic bound (eq 6) with depth parameter a >= 2 separates A_0 from A_1, by computing the common-lift dimensions L_{ijpa} for the multiplication tables of both algebras at p=2, depths a=1,2,3, and showing the charged-term budgets differ. This would demonstrate that the integral refinement captures strictly more tensor-rank information than the filtered trace data, quantifying exactly what the depth parameter buys.

---

## Summary Table

| # | Claim | Verdict | Key scope boundary |
|---|-------|---------|-------------------|
| 1.1 | Generic uniqueness recognition | Sound | Existence is a separate premise; vacuous without it |
| 1.2 | Test-removal + gluing obstruction | Sound | Finite rivals only; compactness needed for infinite case; bijective transitions only |
| 1.3 | R >= k*max(a,b) | Sound | Conditional on low-perturbation family; not a bound on arbitrary tensors |
| 1.4 | Trace twins, ranks 2 vs 3 | Sound | "Identical trace" means regular trace only; 2-dim characteristic-2 limitation |
| 1.5 | Tower rank binom(K+1,2) | Sound | Specific to this tower's pole structure; q=2 carry handled separately |
| 1.6 | Laver R >= 2^{m+1}-m-1 | Sound | Free linearization only; not the nonlinear shelf operation |
| 1.7 | 42 pure-Init theorems | Sound | Abstraction layer only; geometry and general Laver proofs not formalized |