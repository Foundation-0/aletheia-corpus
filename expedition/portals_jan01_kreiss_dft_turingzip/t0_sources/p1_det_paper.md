# Deterministic exact integer determinant in the bit time of matrix multiplication

**Theorem.** Let A be any n by n integer matrix with entry bit length at most B >= 1. For every bit-effective square integer matrix multiplication exponent a > 2 (meaning deterministic O~(m^a D) bit operations for multiplying two m-by-m matrices of D-bit integers, uniformly in m and D; realized deterministically for every a > omega by fixed-size rational bilinear seeds and fast integer multiplication), there is a deterministic algorithm returning its signed integer determinant (including zero) in O~(n^a (B+1)) bit operations. As usual the O~ hides logarithms in n+B; any fixed exponent slack needed to invoke an available square multiplication algorithm is allowed. This matches the known Las Vegas bit exponent and removes the randomization from this exact determinant problem. It does not assert the same rate for full Smith form, full inverse, or characteristic polynomial of an arbitrary input A.

The key is to specialize the nested projected Hankel compression of Villard, arXiv:2611.07786v1 (5 November 2026), to an actual integer matrix cyclic modulo 2. Replace his formal homotopy truncation by literal changing 2-adic precisions, **recover the exact short integer moments before every projection-size halving**, and use a deterministic short unimodular lift to force the required residue matrix. This retains the favorable dimension-degree tradeoff without the extra coefficient-height factor of a symbolic homotopy. We explicitly credit Villard's Algorithm 1.1 and its nested projection, Hankel solve and recurrent-sequence extension (Algorithms 4.1, 4.3, 4.5); neither those identities nor the older Coppersmith/Kaltofen/Wiedemann compression are new here. The claim is an actual integer **bit** bound, not another ring-operation bound.

## 1. Short deterministic cyclic residue preconditioning (including singular A)

Set b0 = B + ceil(log_2(n+2)) + O(1). Birmpilis--Labahn--Storjohann, *Deterministic reduction of integer nonsingular linear system solving to matrix multiplication*, ISSAC 2019, Definition 11 and Theorems 18,21 (author PDF https://cs.uwaterloo.ca/~glabahn/Papers/issac-paper.pdf), give deterministic reduced 2-massager preprocessing for nonsingular A in O~(n^a b0) bits. The output comprises a permutation P_1, a positive diagonal S=diag(2^{e_i}) with e_i>=0, and an integer unit upper triangular M_1 with off-diagonal entries in column i reduced modulo 2^{e_i} (specifically |(M_1)_{ki}| < 2^{e_i}, and 0 when e_i = 0), such that

    U = A P_1 M_1 S^{-1}                                  (1)

is an integer matrix invertible modulo 2. In particular sum e_i <= log_2 |det A| <= n b0. The integral U has short height: each entry of column i is a sum of at most n terms (each entry of A times a reduced coefficient or the unit diagonal coefficient) divided by 2^{e_i}, hence |U_{ji}| <= n max|A_{kl}|.

Use a rigorous capped-promise construction: run the deterministic promised-nonsingular algorithm with its theoretical uniform bit/space bound, guarding illegal operations. If it fails to return a valid tuple within that bound, return zero. Check the literal P_1,S,M_1 format, including reduced column bounds (|(M_1)_{ki}| < 2^{e_i}, and 0 when e_i = 0) and exponent sum; compute A P_1 M_1 exactly, verify columnwise integer divisibility and U invertible over F_2. The product uses signed b0-bit column digit splitting of M_1 (total O(n) short digit columns since sum e_i <= n b0), one padded short integer MM, and exact reconstruction of total O(n² b0) bits; all checks are within O~(n^a b0). For valid nonsingular input the BLS theorem guarantees a passing output. For singular input no tuple can pass, since all three right transforms in (1) are invertible over Q and the checked U is nonsingular. This proves deterministic singularity handling without assuming that BLS behaves correctly outside its nonsingular promise.

Compute T=(U mod2)^{-1} over F_2 using deterministic fast field elimination. Compute a PLU factorization of this **inverse residue matrix itself**, with permutation, unit lower triangular and unit upper triangular factors. Such a factorization and inversion require O~(n^a) field operations by standard fast triangular factorization/inversion (e.g. Bunch--Hopcroft 1974), including deterministic pivot choice. Lift the three factors as literal integer matrices with entries 0 or 1, forming their product P_2. The lift is unimodular, det P_2 equals the known permutation sign, and P_2 mod2=T. Its entries are O(n), and

    B_2 = U P_2,      B_2 mod2 = I_n.                        (2)

Use two short integer products by the lifted triangular factors after permutation, not the potentially large integer inverse of a lift of U. The entries of B_2 have bit height O(b0). This is the only cyclicity preconditioner; no random prime, integer factorization, or unknown largest Smith invariant is used.

Pad B_2 by an identity direct summand to size N, the next power of two, n <= N < 2n (the case n=1 is immediate, empty determinant is 1). Denote the padded matrix by B_3. Let M be the N-cycle permutation matrix acting by M e_i=e_{i+1} (indices modulo N), and set

    L = B_3 M,        L mod2 = M.                           (3)

This short literal integer matrix is not a formal t-series and need not be similar to A. Its determinant gives the desired one:
    det A = det(P_1) * det(P_2) * 2^(sum e_i)
            * (-1)^(N-1) * det L.                         (4)

All signs follow from the checked unimodular factors and the cycle M. Fix a common integer b = O(B+log(N+2)), b>=2, with max(2, ||L||_infty) <= 2^b, where ||.||_infty is maximum absolute row sum. The actual exact L and b are available at this point (one may instead use a known upper bound). We now show that the entire characteristic polynomial of this specially preconditioned L costs O~(N^a b), which suffices for (4).

## 2. Nested monic recurrence over finite 2-adic residue rings

This is the literal-integer specialization of Villard Sections 2--4. For N=md, both powers of two, set

    X_m = [e_d, e_{2d}, ..., e_{md}],
    Y_m = [e_1, e_{d+1}, ..., e_{(m-1)d+1}],
    H_k = X_m^T L^k Y_m    (m by m, integer).

At this level define the N by N block Hankel operator H=(H_{i+j})_{0<=i,j<d}. Since L mod2=M, for 0<=k<=2d-2 the only nonzero H_k mod2 is H_{d-1}=I_m. Indeed a nonzero entry requires k+1=0 mod d, then equality of the selected block indices modulo m. Thus H mod2 is the block reversal J, with J²=I. For every precision s>=1, H is invertible over R_s=Z/(2^s).

Let D_d=I_m and solve, over R_s,

    H (D_0,...,D_{d-1})^T = -(H_d,...,H_{2d-1})^T.         (5)

Here the transpose of the tuple means vertical block stacking, not transposition of the individual matrices. To check the underlying recurrence without a genericity assumption, let K=[Y_m,L Y_m,...,L^{d-1}Y_m], and O be the vertical stack of X_m^T L^i for i<d, reduced in R_s. Then H=O K. Since det H is a unit in the commutative R_s, det O and det K are units, and both matrices are invertible. Equation (5) is equivalent to

    sum_{j=0}^d L^j Y_m D_j = 0     over R_s.

Multiplying by X_m^T L^k yields the same right-coefficient recurrence for every k>=0:

    H_{k+d} + sum_{j<d} H_{k+j} D_j = 0.                  (6)

In particular the unknown moments beyond those defining (5) are uniquely determined in R_s. All arguments hold in this residue ring, not just in a field; no dividing by a nonunit is used.

At the final level m=1, d=N, K is an actual cyclic basis over R_s. The representation of L on its columns is the scalar monic companion whose polynomial is D(lambda)=lambda^N+sum_{j<N}D_j lambda^j. Thus D is exactly det(lambda I-L) modulo 2^s. No assumption that a matrix with an arbitrary residue is cyclic has been made; (3) forces the specific invertible Hankel reversal at *every* level.

## 3. Actual structured bit algorithms at one level

We have the first 2d literal integer block moments. Choose s=4 d b+4. Each coefficient of each moment H_k for k<4d has absolute value <= ||L||_infty^k <= 2^{kb}; hence all such actual moments are strictly inside the signed interval (-2^{s-1},2^{s-1}). Only those moments, not the possibly much larger rational generating polynomial at any real place, will be reconstructed.

**Hankel solve.** Implement (5) by the divide-and-conquer lifting of Villard Algorithm 4.1, now with actual integer residues and base 2 (Dixon lifting). For any N by m block RHS R modulo 2^u, if u=1 solve by reversal J R. Otherwise v=ceil(u/2); solve x modulo 2^v by the same recursion; take the literal nonnegative representative of (R-Hx) mod 2^u, whose entries are divisible by 2^v, divide by 2^v exactly, and solve that RHS for y modulo 2^{u-v}. Return x+2^v y modulo 2^u. This solves the congruence by substitution and uniqueness.

Do not form the N by N dense Hankel matrix at long precision. Its product by d vertically stacked m by m blocks is a polynomial middle product: for h(lambda)=sum_{k=0}^{2d-2} H_k lambda^k and x_tilde(lambda)=sum_{j=0}^{d-1} x_j lambda^{d-1-j}, block i of Hx is coefficient d-1+i of h x_tilde. This is exactly the multiplication order in Villard Lemma 4.2. A length-O(d) m by m polynomial matrix product over Z/(2^u) costs O~(m^a d (u+log(N+2))) bits: choose nonnegative residue coefficients, pack each scalar polynomial at a radix power-of-two with digit length 2u+ceil(log_2(C m d+2))+O(1). In the exact product, coefficients are sums of at most C m d nonnegative products <2^{2u}, so the packed ordinary integer matrix multiplication has no coefficient carry between polynomial degrees. Unpack the desired coefficients and reduce modulo 2^u. The packed entries have O(d(u+log N)) bits. Fast bit-effective integer MM, exact extraction and output copying give the claimed cost. Polynomial additions, subtraction and middle windows cost no more. There is no unit-cost long integer or hidden rational arithmetic in this compiler.

In the lifting recursion, each depth has subproblem precisions summing to at most s, and at most s nodes. Thus its total work at that depth is O~(m^a d s), absorbing log N even at the low precision leaves. There are O(log(s+1)) depths. To avoid repeatedly rereading full-height moments, prepare and share the truncated H_k banks for the at most two distinct precision sizes of each depth (balanced ceiling/floor splitting). Reading the original O(m² d s)-bit bank once per such size, then reducing/copying, costs O~(m² d s) across the recursion. The current RHS, residue product, exact short division and return at node precision u cost O(m² d u) bits plus logarithms; their depth sums obey the same mass bound. Hence (5) costs

    O~(m^a d s) = O~(m^a d² b).                            (7)

**Exact moment extension.** In R_s[[lambda]], reverse the computed monic coefficients:

    Q(lambda)=I_m+D_{d-1}lambda+...+D_0 lambda^d,
    G(lambda)=sum_{k>=0} H_k lambda^k,
    P(lambda)=(sum_{k<d} H_k lambda^k) Q(lambda) mod lambda^d.

By (6), G Q=P (with matrix coefficients multiplied in their written order). The unit constant coefficient Q(0)=I_m permits right inverse by Newton, starting R=I_m with R <- R(2I_m-Q R), truncating in lambda at each doubled length. Indeed I-Q R_new=(I-Q R)^2, valid even with noncommuting matrix coefficients. Thus recover G mod lambda^{4d} as P R using only length-O(d) polynomial matrix products at precision s. Their cost is O~(m^a d s); the O(log d) Newton steps are absorbed. Return the **centered signed integer representatives** of all the coefficient matrices through k=4d-1. They are precisely the actual integer H_k by the height bound above. No approximation or sign assumption on their entries is involved.

**Transition.** At m/2, d doubles; X_{m/2} selects the even columns of old X_m and Y_{m/2} the odd columns of old Y_m (indices starting at 1). Therefore simply take the even rows and odd columns of each extended exact H_k. These are the first 2(2d) exact moments at the next level, where lifting can start afresh at the *larger* precision. The high digits needed next have not been lost: every input bank before the transition has been recovered as actual integers from a sufficiently large residue, not carried as an old low-precision modular bank. Merely evaluating Villard's formal t homotopy modulo a single short base with carries would not establish this result. Our changing precision is justified instead by the literal growth bound for powers of a short integer L.

## 4. Assembly and complexity

Begin m=N,d=1, X=Y=I_N, with H_0=I_N,H_1=L, both exact integers. For m>=2 repeatedly apply Section 3. At the final level m=1 use only (5) at s=4 N b+4, with the exact input moments through k=2N-1. Section 2 proves that D=det(lambda I-L) modulo 2^s. The absolute values of all actual characteristic coefficients are bounded by binom(N,j) ||L||_infty^j <= 2^{N(b+1)} (principal-minor sum and Hadamard row-norm bound), hence each is recovered as its exact signed integer representative. In particular det L=(-1)^N D_0. Equation (4) returns the signed exact det A; the output 2-power multiplication is a short bit shift of at most n b0 bits.

The successive costs (7), including the final scalar block, sum to

    sum_{d in {1,2,4,...,N}} O~((N/d)^a d² b)
      = O~(N^a b sum_d d^{2-a})
      = O~(n^a (B+1)).

For every fixed a>2 the geometric series is bounded; even at a=2 it would introduce only a logarithm. At a level both the input/output moment bank and the coefficient arrays (including all long ring precision) use O(m² d s)=O(N² b) bits, as does the chosen polynomial packed bank up to logs. Recursion memory can be bounded by soft factors of this; all materialization and copying are already charged. The preprocessing in Section 1 fits the same rate. This is a true bit-operation algorithm, with signed integer outputs, not floating-point accuracy, heuristic cyclicity, or a field operation count.

## 5. Scope and prior

- Villard, *On computing the determinant over a ring*, arXiv:2611.07786v1, 5 Nov 2026, direct https://arxiv.org/pdf/2611.07786 (especially Lemmas 2.1--2.2, 3.1--3.2, Algorithms 1.1, 4.1, 4.3, 4.5, Theorem 5.1). His theorem is O(n^a) divisions-free ring operations with a formal homotopy and bivariate polynomial coefficients. It does not state the uniform actual integer bit rate here. We use almost his entire compression architecture unchanged, but literal short integer cyclic residue plus precision-by-height replaces the formal homotopy. For integer inputs the distinction matters: formal homotopy coefficients of increasing degrees may themselves have increasing integer bit lengths. We do not claim a new division-free ring SLP.
- The nested recurrence and scalar companion extraction are classical block Wiedemann/realization identities; see Coppersmith, Math. Comp. 1994, Kaltofen--Villard, Comput. Complexity 2005 (also credited by Villard); Dixon, Numer. Math. 1982, for p-adic system lifting. The short unimodular F_2 lift uses ordinary PLU and known deterministic fast triangular factorization (Bunch--Hopcroft, Math. Comp. 1974).
- BLS ISSAC 2019, Definition 11, Theorems 18,21, is the deterministic 2-massager primitive, not a random oddification. No new massager theorem is claimed.
- Reuter, *Computing the Determinant via the Generalized Euclidean Algorithm*, arXiv:2608.21932v1, 22 Aug 2026, Section 1.1, explicitly asks for deterministic exact integer determinant at the randomized matrix-multiplication bit rate, and gives a weaker deterministic rectangular-exponent bound. Li, Dec 2026 primary https://hexagonmath.org/pdf/2612.07964v1, gives the cubic bit determinant endpoint (including signed result). This algorithm is distinct from the repository's deterministic subcubic Smith/Hermite solver ([deterministic-subcubic-integer-smith-and-hermite](../deterministic-subcubic-integer-smith-and-hermite/README.md)), which runs in O~(n^(a+1/2)(B+1)) bits; the determinant algorithm here does not imply that full Smith rate.
