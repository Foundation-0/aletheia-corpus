VERDICT: FAIL | P0:1 | P1:8 | P2:3

**The numerical certificates survive independent exact recomputation. The bundle fails as a self-contained proof and as a zero-shared-code verification package.** I also found a concrete improvement to its claimed length-25 stopping point.

## Method and execution limits

I audited all 18 files in the snapshot, including all seven certificates and four receipts. I ran the complete orchestrator under Python 3.14.8, independently recomputed the mathematical certificates, exercised malformed inputs in memory, and checked the cited literature.

The snapshot remained read-only throughout. Its files have mode `0444` and directories `0555`. I intercepted receipt-writing operations in memory for comparison. I used Python audit hooks for additional filesystem checks. `strace` was unavailable.

| Test | Result |
|---|---|
| SHA256 inventory | 17/17 digests match |
| Three interpreter modes | Identical stdout, empty stderr |
| Regenerated script receipts | Byte-identical, 3/3 |
| Quantum original Gram matrices | 112/112 verified |
| Classical PSD matrices | 38/38 verified |
| Classical dual slacks | 228/228 verified |
| Shipped mutation executions | 120/120 intentional rejections |
| Empty/null orchestrator inputs | 22/22 rejected |
| Bare Python assertions | 0 |
| Floating-point literals in shipped Python | 0 |

### Scope correction

`README.md:3-5` and `MANUSCRIPT.md:3-5` correctly identify **distance-two** quantum codes. The four detection certificates explicitly encode `d=2`. The symbol D denotes a fourth-moment constant.

For the distance-four question literally posed, the general quantum Singleton bound gives \(K\le 2^{n-6}\), including impure and nonadditive codes. See [Entropic proofs of Singleton bounds for quantum error-correcting codes, Theorem 1](https://arxiv.org/pdf/2010.07902).

| \(n\) | Distance-four Singleton upper bound | Bundle's distance-two ceiling |
|---:|---:|---:|
| 19 | 8,192 | 121,735 |
| 21 | 32,768 | 490,504 |
| 23 | 131,072 | 1,973,810 |
| 25 | 524,288 | 7,934,894 |

Thus all four requested distance-four inequalities are true and substantially weaker than Singleton. The substantive audit below concerns the distance-two claims actually made by the bundle.

## P0

### 1. The central quantum implication is missing from the self-contained proof

**Locations:** `MANUSCRIPT.md:9-25,78`, `verify_quantum_d4_and_a18_6.py:186-294,363-415`, `independent_oracle.py:230-350`.

The manuscript supplies scalar formulas and a brief fourth-moment estimate. It never establishes the central implication that every detecting projector necessarily satisfies \(G\le0\).

The checkers evaluate the proposed scalar inequalities. Neither checker derives this implication from the projector equations. For example, the fourth-moment checks at `verify_quantum_d4_and_a18_6.py:186-200` and `independent_oracle.py:230-243` check numerical constants and an affine inequality at two endpoints. They do not establish the underlying operator inequalities.

There is also a normalization omission at `MANUSCRIPT.md:21`. The displayed fourth-moment argument requires a unit Hilbert–Schmidt norm for its weight-two operator. The manuscript introduces \(H=W_2\) without specifying that normalization.

**Mathematical assessment:** I reconstructed the missing argument independently and found a viable derivation. I therefore distinguish this publication-blocking proof omission from a counterexample to the numerical upper bounds.

The following are the essential missing steps.

#### A. Detection and shadow identities

Let \(V=\widetilde W\) be the spin flip and \(S=\tau(WV)\). The Pauli expansion gives

\[
\sum_i a_i=4h,\qquad
\sum_i ia_i=3nh-ha_1,\qquad
S=\sum_i(-1)^ia_i\ge0.
\]

The second equality follows by summing the weight-one detection identities. No purity assumption is needed.

The MacWilliams involution and the relevant shadow signs agree with the supplied matrices.

#### B. The missing reduced-projector argument

At a selected qubit, diagonalize its detected one-qubit state, with Bloch length \(r\). Write the corresponding identity and longitudinal Pauli coefficients of \(W\) as \(X,Y\).

Detection gives orthogonal reduced Schmidt-support projectors \(\Pi_+,\Pi_-\), with

\[
X=h[(1+r)\Pi_++(1-r)\Pi_-],
\]

\[
Y=h[(1+r)\Pi_+-(1-r)\Pi_-].
\]

In particular,

\[
Z=h(1-r^2)I-X+rY\succeq0.
\]

Applying the weight-one shadow inequality to \(Z\), separating its constant component, and using the even and odd Gram inequalities yields the required shell estimate

\[
gS+\sum_{i=1}^n\psi_i a_i\le b.
\]

The proof must include the single-site energy estimates

\[
\sum_{i>0}\|X_i\|_2^2=h(1+r^2)-1,
\qquad
\sum_{i>0}\|Y_i\|_2^2=h+(h-1)r^2,
\]

and the summation over sites, where \(\sum_jr_j^2=a_1\).

These steps explain the otherwise unexplained weight-one adjustment in the verifier. They also address the general impure case.

#### C. Locality constants

Normalize \(H=W_2/\sqrt{a_2}\). Write \(m_e\) for squared Frobenius masses of its edge coefficient matrices, \(d_i\) for incident masses, \(z=\sum_e m_e^2\), and \(s_2=\sum_i d_i^2\).

Then

\[
\sum_e m_e=1,\quad s_2\ge4/n,\quad s_2\ge2z.
\]

The path and disjoint-edge estimates give

\[
\|\operatorname{proj}_4 H^2\|_2^2
\le6(1-s_2+z)\le6-12/n.
\]

For the cubic estimate, splitting each edge matrix into its largest singular direction and the remaining squared mass gives, by Cauchy–Schwarz,

\[
|\tau(H^3)|^2
\le 2(4-3s_2+2z)+\frac94z
\le8-\frac{23}{2n}.
\]

The repeated-edge contribution to the weight-two part of \(H^2\) has squared norm at most \(4z/3\). Together with the path contribution and its cross term this yields

\[
\|H^2\|_2^2
\le1+8(1-z)+\frac43z
 +(1-z)+\frac{32}3z+6(1-z)
=16-3z.
\]

The homogeneous version for the original \(W_2\) includes the factor \(a_2^2\).

#### D. The operator-to-gap step

Put \(x=\sqrt{a_2}\), \(y=\tau(WH^2)\), and define

\[
d_i=n-i-\mathbf1_{i\text{ even}}-h\mathbf1_{i=1}.
\]

The detection identities give

\[
cx^2+\sum_{i\ne0,2}d_i a_i=t-S/2.
\]

Consequently \(x^2\ge A\), and the cubic and quartic tangent estimates give \(y\ge I-sB_e\), where \(B_e\) is the even residual expenditure.

For \(R=\sum_{i\ne0,2}d_iW_i\), the necessary operator identity is

\[
(cW_2+R)P=tP-\tfrac12VP.
\]

Taking its real trace pairing against \(WH\), applying the even/odd decomposition, and using Young's inequality gives the residual estimate

\[
\begin{aligned}
2x(cy-t)\le{}&
2(p+r)hy-p(x^2+y^2)\\
&+2(p-r)hD\sqrt S
+B_e/p+B_o/r\\
&+\ell gS+hy/(\ell g).
\end{aligned}
\]

Here \(B_o\) is the odd expenditure, with the respective rate multipliers incorporated when bounding the residual norms. Equivalently, in the verifier's shell-budget units, the two expenditure terms are \(\rho B_e/p+\sigma B_o/r\).

Using \(x\ge u\), \(y^2\ge2Ly-L^2\), the sign conditions, and

\[
B_e+B_o+gS\le b
\]

then gives exactly

\[
MI-2tu+p(A-L^2)-\mu b
-\frac{D^2((p-r)h)^2}{(\mu-\ell)g}\le0.
\]

This is the missing contradiction theorem.

**Repair:** Include a complete derivation of these lemmas, with consistent definitions of normalized operators, shell expenditures, parity projections and all inequality directions. The current manuscript leaves too much of the substantive proof to its reader.

### Independent numerical result

My separate exact calculation reconstructed all original Gram entries, moment constants, refinement multipliers, walk steps and gap floors.

| \(n\) | First excluded | Original blocks | Walk | \(\lfloor10^9G(K_{\rm excl})\rfloor\) | \(\lfloor10^9G(K_{\rm ceil})\rfloor\) |
|---:|---:|---:|---:|---:|---:|
| 19 | 121736 | 25 | 2 | 10468718 | -17959373 |
| 21 | 490505 | 27 | 7 | 1849697 | -6990064 |
| 23 | 1973811 | 29 | 23 | 611144 | -2095868 |
| 25 | 7934895 | 31 | 80 | 714923 | -102429 |

The subspace argument at `MANUSCRIPT.md:29` is correct for every larger integer dimension. It requires neither integrality of \(\log_2K\) nor stabilizer structure.

## P1

### 1. The independent oracle fails the zero-shared-logic requirement

**Locations:** `README.md:40`, `MANUSCRIPT.md:53`, `independent_oracle.py:4-12,230-350`, `verify_quantum_d4_and_a18_6.py:186-294`.

The oracle has separate imports and genuinely different Krawtchouk and PSD implementations.

However, the central quantum shell construction is effectively duplicated. After normalizing whitespace, `require`/`need` and `Fr`/`Q`, 40 lines match in order between the primary's 50-line shell function and the oracle's 49-line shell function.

Both use the same interpolation, weight-one expenditure, balance reconstruction, tangent formulas and locality proof shortcuts. Even several error messages coincide.

A shared mathematical mistake in these steps can survive both implementations.

**Repair:** Derive the oracle directly from reduced-projector identities and parity-decomposed moment equations. Independently generate the dual identity through coefficient matching or symbolic elimination.

### 2. The length-25 method-limit claim is demonstrably false

**Locations:** `README.md:60`, `MANUSCRIPT.md:25,78`, `certificates/quantum_d4_refinements.json:126-168`, `verify_quantum_d4_and_a18_6.py:385-415`.

At \(n=25,\ K=7934894\), replace only the tangent parameter

\[
L=\frac{115453}{200000}
\quad\longrightarrow\quad
\frac{29}{50}.
\]

Recompute the prescribed refinement multipliers. The result is

\[
u=\frac{105304574739}{10^{12}},\qquad
\mu=\frac{500000}{172467},\qquad
\sigma=\frac29.
\]

The exact gap becomes

\[
G=
\frac{
13354913380953092023467813806769964610484775475984051
}{
311470917225958092380070027373458202845000000000000000000
}>0.
\]

Its scaled floor is **42876**.

I verified this using the primary compressed route, primary full construction, oracle route, and my separate calculation. All 31 resulting Gram matrices pass.

The same mathematical method therefore reaches **\(K\le7934893\)**, subject to the operator proof described above.

**Repair:** Restrict the stopping statement to the supplied fixed multiplier family. Permit independent refinement tangents and regenerate the improved certificate.

### 3. Classical theorem binding and certificate validation are incomplete

**Locations:** `verify_quantum_d4_and_a18_6.py:806-821,857-868`, `independent_oracle.py:544-565,575-584,611-657`.

The primary accepts a broad family of parameters without explicitly binding each filename to its intended tuple. The oracle accepts either length for either certificate and fails to enforce the complete canonical matrix inventory.

Concrete in-memory tests succeeded with the following alterations:

- Both verifiers accepted an arbitrary replacement for the empty `statement.witness`.
- The oracle accepted removal of all 18 zero matrices from the length-18 certificate.
- It accepted renaming `P.0.0` to `P.0.00`.
- It accepted an out-of-range `O.18` cut of weight zero in the length-17 certificate.

These examples expose noncanonical acceptance. They do not invalidate the supplied classical dual.

**Repair:** Bind each certificate to its exact parameter tuple, level, identifier, witness policy, block set and independently enumerated orbit inventory. Validate every cut index before coefficient evaluation.

### 4. Receipt validation permits materially false receipts after local resealing

**Locations:** `run_r4.py:198-228,231-265,361-374`, `PRIMARY_VERIFICATION.json:26-109`, `ORACLE_VERIFICATION.json:26-89`, `MUTATION_REPORT.json:3-376`, `R4_RECEIPT.json:44-58`.

The orchestrator compares stdout digests and selected fields. It does not independently reconstruct and compare the complete receipt contents.

I supplied an in-memory view containing all of these alterations simultaneously:

- Both verification `results` tables replaced with `null`.
- Empty mutation records.
- `oracle_semantic_kills` changed to zero.
- Empty interpreter-mode list.
- Scanner file count changed to zero.
- An integer claim replaced by equal-valued JSON floating-point `340.0`.

After updating the corresponding local hashes in memory, the full orchestrator, including real subprocess reruns, printed `PASS run_r4 check`.

Ordinary unilateral corruption is caught by the unchanged checksum inventory. The problem is the missing semantic comparison even when all local hash records are internally consistent.

Moreover, standalone verifier checks never inspect their corresponding receipts.

**Repair:** Generate complete expected receipts in memory during checking and require canonical byte equality. Reject non-integer JSON numbers throughout. Compare the actual mode list and complete scanner result. Publish an externally anchored digest if authenticated provenance is claimed.

### 5. Unexpected `ValueError` exceptions count as semantic kills

**Locations:** `mutate_records.py:10-16,403-415`, `independent_oracle.py:631-639`.

The harness catches every `ValueError`, including exceptions originating in ordinary library operations.

Concrete counterexample: rename the cut `T.6.10.12.0.6` to `T.6.10.12.0.7`.

The oracle produces

```text
list.remove(x): x not in list
```

The harness classifies it as `killed`.

I separately injected `RuntimeError`, `TypeError`, `KeyError` and `ZeroDivisionError`. Those correctly counted as crashes.

Importantly, traceback inspection confirmed that **all 120 shipped rejections** originated in the explicit `need` or `require` functions. I found no actual crash-as-kill among the existing 60 mutants.

**Repair:** Raise a dedicated `CertificateRejected` exception from intentional validation failures. Catch only that exception as a semantic kill.

### 6. The mutation suite can pass with zero oracle kills

**Locations:** `mutate_records.py:438-452,455-470`, `run_r4.py:213-222`.

The success predicate requires complete primary kills but omits the equivalent oracle requirement.

I exercised the summary and rendering functions with 60 primary kills, 60 oracle survivors, successful baselines and zero crashes. The result was

```text
SUMMARY mutants=60 primary_kills=60 oracle_kills=0 crashes=0 survivors=0
PASS mutations
```

The displayed survivor count covers only the primary.

**Repair:** Require exactly 60 distinct registered mutants, two successful baselines, 60 primary kills, 60 oracle kills, zero survivors on either route, and zero crashes. Validate the same conditions in the orchestrator.

### 7. Read-only purity is conditional

**Locations:** `mutate_records.py:28-32,474-500`, `verify_quantum_d4_and_a18_6.py:917-948`, `independent_oracle.py:729-760`, `run_r4.py:387-396`.

The documented `-I -B --check` commands behave correctly on this snapshot.

Two other invocation paths violate an unconditional read-only claim.

1. Without `-B`, the mutation script imports local verifier modules. An audit hook observed two attempts to create `__pycache__` during those imports.
2. All three component scripts accept conflicting `--check --write` flags and proceed to write. I intercepted a receipt-writing call from each component.

The orchestrator correctly rejects conflicting flags. Its no-argument invocation exits with a usage error.

**Repair:** Set `sys.dont_write_bytecode = True` before local imports and use mutually exclusive mode parsing consistently. Make the orchestrator default to checking if default execution is part of the intended contract.

### 8. Quantum literature attribution is incorrect and incomplete

**Locations:** `README.md:48-52`, `MANUSCRIPT.md:59-70`.

The Xiang URL is wrong. [arXiv:2612.03867](https://arxiv.org/abs/2612.03867) resolves to an unrelated language-model research paper. The intended source is [aiXiv:2612.03867](https://aixiv.online/abs/2612.03867), also available as [Xiang's Hexagon manuscript](https://hexagonmath.org/pdf/2612.01318v1).

I evaluated Xiang's cubic exactly at the four reported prior ceilings and their successors. All four sign transitions agree with the manuscript. The numerical improvements of 267, 908 and 3137 are arithmetically correct.

There is a separate lower-bound problem. Equation (40) of [Rigby, Olivier and Jarvis](https://arxiv.org/pdf/1907.04537) reproduces the [Smolin–Smith–Wehner construction](https://arxiv.org/pdf/quant-ph/0701065). Its dimensions are

| \(n\) | Cited construction | Manuscript |
|---:|---:|---:|
| 19 | 106762 | 106762 |
| 21 | 431910 | 431911 |
| 23 | 1744436 | 1744436 |
| 25 | 7036530 | 7036531 |

The additional dimension claimed at lengths 21 and 25 needs a separate construction or citation.

I could not independently locate the claimed external general bound of 120669 at length 19. It requires a traceable source. I cannot conclude that the bound itself is false.

The cautious description of [Grassl's tables](https://www.codetables.de/main.html) is reasonable. The statements concerning [Brouwer's table](https://aeb.win.tue.nl/codes/binary-1.html), the [published odd-cardinality argument](https://aeb.win.tue.nl/codes/lpdetail.html), and the [four-point bound of 673](https://arxiv.org/abs/1005.4959) check out.

**Repair:** Correct the repository name, supply exact construction references for every lower bound and the length-19 external ceiling, and retain the provisional priority qualification.

## P2

### 1. The classical proof needs explicit normalization and symmetry definitions

**Locations:** `MANUSCRIPT.md:33-47`, `verify_quantum_d4_and_a18_6.py:573-790,824-848`, `independent_oracle.py:575-671`.

The classical mathematical result passes my independent audit.

I verified PSD using exact characteristic-polynomial coefficients obtained from Newton identities, independently of both LDL implementations. I rebuilt the signed-pair coefficients through the generating polynomial

\[
(z-1)^k(1+x+y+xyz)^{n-2k}.
\]

The coefficient of \(x^{i-k}y^{j-k}z^t\) agrees with the two implemented block formulas.

I also reconstructed orbit multiplicities, balanced distance caps, spectral constraints, parity cuts and the full contracted dual.

| Quantity | Length 17 | Length 18 |
|---|---:|---:|
| PSD blocks | 18 | 20 |
| Total PSD rank | 159/180 | 20/200 |
| Dual slacks | 101 | 127 |
| Zero slacks | 2 | 124 |
| Minimum slack | 0 | 0 |
| LP optimum | \(32768/77\) | \(2048/3\) |

The exact length-17 exclusion margin is

\[
341-\frac{1135625667094032221994708}
{3333333330793616206433}
=
\frac{1040998706590904398945}
{3333333330793616206433}>0.
\]

The odd parity cut is valid since every character sum over a 341-word code is odd. Every larger code contains a 341-word subcode.

Splitting any length-18 code into two coordinate fibers therefore gives

\[
\boxed{A(18,6)\le2A(17,6)\le680}.
\]

This excludes 681 and all larger sizes. The separate length-18 certificate establishes only 682.

**Repair:** Explicitly define the normalized orbit variables, positive and complementary matrices, balanced cap recursion and signed-pair coefficient normalization in the manuscript. The cited [Schrijver construction](https://homepages.cwi.nl/~lex/files/codes.pdf) supports the underlying approach.

### 2. Several descriptions overstate what the executable tests establish

**Locations:** `MANUSCRIPT.md:11,15,23,31,55`, `README.md:42`, `verify_quantum_d4_and_a18_6.py:491-531`, `mutate_records.py:137-143,181-225,254-265`.

Specific discrepancies include:

- The primary uses lower-triangular similarity transformations for its reduction battery. Only the oracle uses rational Givens rotations.
- The manuscript reuses \(a_i\) for enumerator masses, dual prices and implicitly the residual coefficients. These are distinct quantities.
- Several mutations change recorded outputs, headers or cached values. Examples include m16, m17, m26, m31, m35, m42 and m44.
- None of the mutations modifies verifier assertions. There are also no mutations of the actual Krawtchouk recurrence or binomial-sum implementation.

The projector restriction lemma itself is mathematically correct. Finite projector batteries remain regression tests.

**Repair:** Separate semantic feasibility mutations from metadata, consistency and parser mutations. Report category totals and use distinct mathematical notation.

### 3. Inventory coverage is complete, while hygiene assurance is narrow

**Locations:** `SHA256SUMS.txt:1-17`, `R4_RECEIPT.json:25-65`, `run_r4.py:71-81,88-137,268-294`.

All inventory entries match their actual bytes. The seven certificates, four receipts, four scripts, two prose documents and checksum file account for all 18 files.

I found no actual host-path, credential or internal-identifier leak in the snapshot.

The hygiene scanner is a literal denylist containing two home-directory patterns and seven identifier patterns. Its 15 reported tests consist of ten dirty and five clean examples. It does not provide comprehensive secret detection.

**Repair:** Describe its limited pattern coverage accurately, distinguish dirty-sample refusals from clean controls, and add explicit inventory handling for symlinks and nonregular files if hostile future snapshots are expected.

---

**Disposition:** Accept the classical bound as mathematically verified. Accept the quantum scalar arithmetic and the larger-dimension reduction. Require the missing quantum derivation, corrected stopping claim, genuine oracle independence, stricter verification controls and repaired citations before accepting the bundle as a self-contained, independently verified publication artifact.
