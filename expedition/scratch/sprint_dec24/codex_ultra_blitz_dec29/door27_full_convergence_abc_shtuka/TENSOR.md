# Tensor evidence, exact restrictions and the limits of transfer

The three intervals concern **ordinary bilinear rank** over both ℚ and ℝ. Lower endpoints apply to every decomposition. Upper endpoints come from lists of products. The endpoints still differ. Door 27 also derives an exact ladder price, counterexamples at two interfaces, and a necessary condition for equality in the split lower bound.

## Source keys and inventory

Paths are relative to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/`. Let `D` abbreviate `shtuka_legs_door/`, `E` its `door18_tensor_complexity_fmm/` directory and `R` its `door25_octonion_fano_record_hunt/` directory. Let `G` abbreviate `astra_round2_oracle/sources/GaussianModel/Foundations/CostComplexityMeasures/`. Scratch evidence carries content hashes where no Git commit is recorded.

| Artifact | Exact source and scope |
|---|---|
| Four-port task | `G/Ladders/Defs.lean:10–15,19–53,61,72–73`, blob `5491577517c931e36b5649c4ed1e4f8190e7d17f`. `G/SupportingFunctionalsPrice/Main.lean:68–115`, blob `8cfae23c45f902705084e040ee7c4bf6c66fdc6d`, has `swapArrayLowerBound_of_claim`. Blob IDs come from `astra_round2_oracle/verified-blobs.tsv`. |
| Candidate and uniqueness | `D/raw_shtuka_src/Motives_Statement_RepresentationHasShtuka.lean:11–13,21–28,30–54`, especially `Spanned`, `AtPrimes`, `ShtukaOf.low`, `.short`, `.unique`, `.algebra`. The numbered axioms appear in `D/PI_UPLOADED_SHTUKA_EXPOSITION_TRANSCRIPT.md:23–32`. |
| Tariff and arithmetic | `D/door8_tariff_and_saturation/SharpTariffAndSaturation.lean:449–452` (`tariff`), `D/door13_sharp_abc_hall_cone/SharpEffectiveABCHallAndCone.lean:628–691,705–720` (`hall_step`, `hall_of_natAt`, `hall_both`, `hall_threshold`, `hall_minimum`, `tariff_obstruction`). See also `DOOR13_SHARP_ABC_HALL_CONE_REPORT.md:137–167` there. |
| Three-forms | `D/door14_split_g2_shtuka_tomography/SplitG2TorusShtukaTomography.lean:376–383,596,645–654,679–682,821–829,926`. See `phi`, `Hitchin_Fano`, `Split.phi`, `Split.Hitchin_split` and the two `G2_subset_SO` statements. The related [math0 pull 452](https://github.com/Foundation-0/math0/pull/452) at `f4a9f02220b59db868bdf82332ba1e76694cd784` contains `studies/shtuka-g2-tariff-abc/ShtukaG2/Tomography.lean`. The mapping is in `D/MATH0_645THM_PR_SHIPPED_RECEIPT.md:5–38`. The Door 18/25 bounds are separate scratch work. |
| Door 18 | `E/DOOR18_TENSOR_COMPLEXITY_X_FMM_REPORT.md:25–41,47–78,84–125`, SHA-256 `74c3363b015f65518459f6f7030188cda27a0bcc89cbc38126877edf69a95aae`. `E/schemes.json:1`, SHA-256 `2c8497076bb6179f4bc237d2362ea42152c317290add8556a841e8af90bd1472`. Keys F21, F24, F29, O26, O29, Z22, M222, M223, M233, M333. Tables and conventions at `E/verify_door18_tensor_fmm.py:12–13,41–105,109–116,154–179`. |
| Door 25 | `R/DOOR25_OCTONION_FANO_RECORD_HUNT_REPORT.md:11–26,57–122,171–192`, SHA-256 `a1f8b2683ef457c8edc99daa7cb52851ae78efe529aa7897e4b438e44728c69d`. `R/schemes_door25.json`, SHA-256 `30a83c0805c450c73cd021c774f50593a3a8f6e6c422bf38318d027f566acf3b`. Z21 at 322, Z21lift 393, F20 468, F20projection 555, F21T 648, F22T 722, F23T 790, O24 864, O24source 971, O28lift 1084, H8 1182, S21 1232, O28T 1325, O28spin 1421. See `R/verify_door25_tensor_records.py:125–140,165–199,217–244,265–359`. |
| Compact list provenance | Door 18 line 41 and Door 25 lines 32, 73–79, 183–188 attribute O26 and O24source to Chen [L3](https://github.com/bochencs/opb-p7-tensor-rank/blob/bdd2fd10197b6bd26310b799ffcdd67f421cdded/submission/decomp.json) and [L4](https://github.com/bochencs/opb-p7-tensor-rank-l4/blob/ac3d722cd420d3e909f460ceb7ae23178cfe00d7/submission/decomp.json) respectively. These are local provenance receipts. Door 27 replays the stored rational coefficients offline. The local O24 matches an existing product count. |

The new `check_tensor()` reads no sibling code or data. Its embedded terms are `[d,u,v,w]`. It checks every coefficient of \(T_{ijk}=\sum_s u_{si}v_{sj}w_{sk}/d_s\) against independently generated target tables. The 10 older and 14 later lists require 3,826 and 5,875 entries respectively, counting each stored list once. It also verifies the coordinate change separately. The historical searches, timing, addition schedules, cyclic-minimum enumeration and six-subset survey were outside this replay.

## What maps to what

**A. Explicit identifications.** In compact coordinates write \((a,u)(b,v)=(ab-u\cdot v,av+bu+u\times v)\) using the signed blades in Door 14. Then
\[
 \phi_{\rm compact}(u,v,w)=\langle\operatorname{Im}((0,u)(0,v)),w\rangle.
\]
The dot pairing identifies the seven output coordinates with their duals. Restriction and projection take every compact algorithm to a Fano algorithm without increasing length. This is a one-way reduction from computing the cross product to computing compact multiplication. The projections have kernels.

In split-unit coordinates the invertible map
\[
 P(a,i,j,k,h,p,q,r)=(a+h,a-h,i-p,-i-p,j-q,-j-q,-k-r,k-r)
\]
has \(P^tP=2I\). Write the Zorn input as \((a,b,u_1,v_1,u_2,v_2,u_3,v_3)\), grouping vectors for display. Then
\[
 (a,b,u,v)(c,d,x,y)=(ac+u\cdot y,bd+v\cdot x,ax+du-v\times y,cv+by+u\times x).
\]
The map \(P\) intertwines these products on all basis pairs. The inverse introduces halves. For \(J(x,y,z,h,u,v,w)=(h,-h,2x,-u,y,-2v,z,-2w)\), the split form is exactly \(\tfrac12\operatorname{tr}((Jx_1 Jx_2)Jx_3)\), with Zorn trace the sum of the first two coordinates. Both trilinear identities pass all 343 entries. The split-unit algebra has zero divisors \((1+e_4)(1-e_4)=0\), whereas the compact norm identity below implies invertibility of every nonzero left slice over ℝ. This distinguishes their rational and real multiplication tensors even allowing independent invertible maps in the three slots, since these preserve the existence of nonzero pairs mapping to zero.

**B. A sharp obstruction at the source algebra.** For all three operations, using imaginary basis indices 1 through 7,
\[
 (e_1 e_2)e_4=-e_7,\qquad e_1(e_2 e_4)=e_7.
\]
A faithful additive product-preserving map into the associative endomorphism algebra `Spanned ρ` would send the nonzero associator \(-2e_7\) to zero. A representation of a symmetry group on a vector space is still possible. The linear map \(x\mapsto L_x\) into endomorphisms is useful below, but it fails \(L_{xy}=L_x L_y\) on the displayed witness.

**C. The tempting chain of lower bounds breaks twice.** The source's low-lattice and bounded-vector conditions enter uniqueness via an implication about generic agreement at admissible truncations. They contain no scalar product-count variable. The SWAP theorem quantifies over probe heights, tensor powers, spare registers and families. Door 8 changes the coefficient at the projected pseudometric step. Door 13's `tariff_obstruction` blocks the proposed numerical replacement in the arithmetic certificate family. The Hall conclusion bounds a gap between powers under an ABC input. The next calculation exposes an additional loss of information even in one exact ladder. These obstructions concern specified maps and allow different reductions with extra hypotheses.

## Exact ladder calculation and the smallest collision

Take a nonzero integral table \(T:\mathbb Q^u\times\mathbb Q^v\to\mathbb Q^w\). Assume the output and second-input unfoldings have ranks \(w,v\). Regard it as the four-port array \(A=u,B=v,A'=w,B'=1\). Use one exact `Ladder` with \(\rho=\rho'\ge0\), unit baseline weight and \(b\ge\max(wv,\|T\|_\infty,1)\). The minimum cost in `Net` is
\[
 \boxed{\log w+\rho\log v}.
\]
Indeed \(OU\) factors through a space of dimension \(pq\), so \(pq\ge w\). Expand each of \(O,U\) in two-party products. Their composition is a sum of \(ss'\) such products. Thus its unfolding across \((A,A')\mid(B,B')\) has rank at most \(ss'\), giving \(ss'\ge v\). Conversely take \(U=T=\sum_{j=1}^v T(-,e_j)\otimes e_j^*\), \(O=I\). This has \((p,q,s,s')=(w,1,v,1)\). All coefficients and the product budget fit.

What changed from CP rank? In the above normal form with \(O=I\), require each first-party matrix to have rank one. Over ℚ without height caps, the least \(s\) in this restricted model is exactly ordinary CP rank. Factor each matrix as \(w_t u_t^t\) to obtain the CP triple, or reverse the construction. The unrestricted ladder permits higher matrix ranks. Door 27 checks this factorization on F20, Z21 and O24.

Two concise two-dimensional tables already collide. Coordinatewise multiplication \(\Delta_2\) has rank 2 by the two summands and output unfolding. The dual-number table \((a,b)(c,d)=(ac,ad+bc)\) has rank 3. Its three monomials suffice. With two products all three pairs of factor vectors must be independent by conciseness. The left-slice determinant would be a nonzero multiple of a product of independent linear forms. In fact it is \(a^2\). Both ladder minima equal \((1+\rho)\log 2\). Dimension one has only rank one among nonzero tables.

The collision persists **at every positive tensor power**. Put \(n=2^k\). The two tables become \(\Delta_n\) and multiplication in \(A=\mathbb Q[t_1,\ldots,t_k]/(t_1^2,\ldots,t_k^2)\). In the squarefree basis multiplication unions disjoint subsets and vanishes otherwise, as the one-bit table shows. The ideal \(M=(t_1,\ldots,t_k)\) has dimension \(n-1\) and \(M^{k+1}=0\). Restrict the first forms of any algorithm to \(M\). They span \(M^*\), since evaluation on the right unit detects every left input. Pick \(n-1\) independent restrictions. Their common kernel in \(A\) is a line disjoint from \(M\) except at zero. A nonzero generator is a unit by the finite geometric series, so its left slice has rank \(n\). Thus at least \(n-1+n\) products are needed, versus exactly \(n\) for \(\Delta_n\). Both exact ladder costs are still \((1+\rho)\log n\). A spare identity of size \(m\) on each side multiplies the output unfolding rank by \(m^2\), leaves the party cut unchanged and adds exactly \(2\log m\) at sufficient budget by carrying both registers unchanged. This makes no assertion of an asymptotic exponent gap.

The same test on \(\Delta_7\) and Fano gives \((pq,ss')=(7,7)\) at their optima, versus CP ranks 7 and at least 15. In dimension eight the two octonion products and \(\Delta_8\) share the minimizing pair \((8,8)\) despite the lower bounds below. The pair is simultaneously attainable even if a zero cost weight allows other minimizers. Separately, the M222 coefficient \(A_{00} B_{00}\to C_{11}\) receives \((1,0,0,0,0,-1,0)\). This directly falsifies monotone support accounting for signed sums. Ordinary rank subadditivity survives by concatenation.

## Probe heights and the precise failure of exact membership

Write the finite family as integer columns with rational span dimension \(r\), entry bound \(B\ge1\). For an integral target,
\[
 H\ge r! B^r \quad\Longrightarrow\quad
 \bigl(\operatorname{Near}(H,F,T)\iff T\in\operatorname{span}_{\mathbb Q}F\bigr).
\]
Membership implies the annihilator test by linearity. Otherwise select a basis of columns and append the target. A nonvanishing \((r+1)\)-minor exists. Expand along the target column. Its signed cofactors, zero elsewhere, annihilate every family member and pair nontrivially with the target. The permutation expansion bounds each cofactor by \(r!B^r\). This includes \(r=0\). At \(r=2,B=1\), rows \((1,1),(1,-1),(1,0)\) and target \(e_3\) give the primitive annihilator \((1,1,-2)\) up to sign. Height two is necessary.

For `Net` the entry bound is \(pqss'b^4\le b^5\). Consequently a fixed upper bound on the family rank, uniform in the probe exponent and power, lets one choose that exponent large enough for exact span eventually. The actual `Shot` predicate does not supply such a rank bound. Exact span alone would still allow different family members to pay for different cuts.

**Finite SWAP test.** Number the Boolean SWAP's 16 entries in row-major order starting at zero. Take the singleton \(f_j=N^j\), integer \(N\ge2\). The binary digit weights factor it into four vectors, so both relevant ranks are one versus four for SWAP. Any nonzero integer annihilator of height below \(N\) has a highest term of magnitude at least \(N^j\) against lower terms of total magnitude at most \((N-1)\sum_{i<j}N^i=N^j-1\), a contradiction. At height \(N\) the probe \((N,-1,0,\ldots)\) separates SWAP. This is a sharp finite threshold. The member height grows to \(N^{15}\).

**A legal asymptotic example for a different target.** Take the four-bit-port delta at all zeros, raised to power \(k\). Fix three ports at zero and vary the first input over \(k+1\le2^k\) coordinates, giving coordinate arrays \(e_0,\ldots,e_k\). Write \(B=2^k\) and take \(f_j=B e_j+e_{j+1}\) for \(0\le j<k\). Every member has a ladder with \(p=q=s=s'=1\), cost zero and budget \(b=B\), using the vector of two coefficients on the varying port and deltas elsewhere. Set the spare dimension to one. The family size \(k\) fits every positive exponential slack eventually. An annihilator satisfies \(\ell_{j+1}=-B\ell_j\). To separate the target \(e_0\) requires exactly height \(B^k=2^{k^2}\), attained at \(\ell_0=1\). This exceeds \(\exp(Ck)\) eventually for every fixed \(C\). Thus even permissible asymptotic witnesses can pass all required probes without themselves spanning their target. A different singleton family computes this delta exactly. This example addresses an inference about *the supplied witnesses*, leaving the SWAP theorem intact.

## Why the three lower endpoints hold

| Table | Door 18 stored upper | Door 25 rational interval | Door 25 ternary upper in this basis |
|---|---:|---:|---:|
| Split in Zorn basis | 22 | **[17,21]** | 21 |
| Compact imaginary cross product | 21 | **[15,20]** | 21 |
| Compact multiplication | 26 | **[18,24]** | 28 |

**Real pencil argument** (`E/DOOR18_TENSOR_COMPLEXITY_X_FMM_REPORT.md:121–123`, `R/DOOR25_OCTONION_FANO_RECORD_HUNT_REPORT.md:120–122`). Write \(L_x y=T(x,y)\). Compact multiplication has \(L_x^t L_x=(x^tx)I\). The cross product has skew \(L_x\) and \(L_x^2=xx^t-(x^tx)I\), with \(L_x x=0\). Thus for nonzero real \(x\), the first is invertible and the second has left and right kernel exactly the input line. In dimension \(n=8,7\) respectively, choose \(n-2\) independent first forms and annihilate them. Such a choice exists by these slice identities. Take an orthonormal basis \(x,y\) of the remaining plane. Discard terms vanishing on it. The remaining \(m\) terms give \(U D(s,t)V^t\) with both outer factors of rank \(n\), by trivial common left and right kernels. The diagonal is invertible at \((1,i)\) since its entries are nonzero real linear forms. At \(z=x+iy\), the compact equation gives \(L_z^t L_z=0\) and the cross equation gives \(L_z^2=zz^t\). Sylvester's inequality gives rank at most four in each case, and also \(2n-m\le4\). Adding the killed terms yields 18 and 15. Rational algorithms extend to real ones. The pencil argument uses real coefficients before complex evaluation.

**Split proof** (`R/DOOR25_OCTONION_FANO_RECORD_HUNT_REPORT.md:83–118`). Work over ℂ. Set \(q=\operatorname{diag}(1,1,1,1,-1,-1,-1,-1)\) in split units. Conjugation negates imaginary coordinates. Put \(L_x^\#=L_{\bar x}\). The polynomial identities
\[
 L_x^\#L_x=L_x L_x^\#=q(x)I
\]
and the preceding compact and cross identities are certified coefficientwise by testing all basis vectors and pair sums. Quadratic polarization recovers all coefficients.

On any nondegenerate triple choose a complex orthonormal basis \(x_0,x_1,x_2\). Normalize by left composition with \(A^{-1}\), \(A=L_{x_0}\), obtaining slices \(I,B,C\). Polarization gives \(L_{x_i}^\# A=I,-B,-C\) in order and \(B^2=C^2=-I, BC=-CB\). The exterior flattening and its doubled inverse are
\[
 K=\begin{pmatrix}0&C&-B\\-C&0&I\\B&-I&0\end{pmatrix},\qquad
 R=\begin{pmatrix}BC&C&-B\\-C&BC&-I\\B&I&BC\end{pmatrix}.
\]
The formal algebra has basis \(1,B,C,BC\) by reduction and the independent images of these words under left regular quaternion multiplication. Door 27 checks there that \(RK=KR=2I\) and checks all three trace coefficients. Thus \(K\) has rank 24 on the given eight-dimensional module. Each simple term contributes a skew three-by-three matrix tensored with a rank-at-most-one map, of rank at most two. The triple costs at least 12.

If exactly 12 terms survive, \(K^{-1}K_s\) sum to identity and their images must be a direct sum of 12 two-planes by dimension. Thus they are projections of trace two. For a term \((a,b,c)\) write \(f(x)=b^tL_x^\#c\). Taking the block trace gives
\[
 2=b^t(a(x_0)I-a(x_1)B-a(x_2)C) A^{-1}c
  =\sum_{i=0}^2 a(x_i)f(x_i).
\]
If 12 terms suffice on a nondegenerate four-space, use an orthonormal frame and \(H=(af^t+fa^t)/2\) there. For every nonisotropic normal \(u\), restricting to its orthogonal triple gives \(\operatorname{tr}((I-uu^t/(u^tu))H)=2\). Taking the four basis vectors and six pair sums gives ten independent equations, checked by exact elimination. They force \(H=(2/3)I_4\), contradicting rank at most two. Four directions therefore cost at least 13.

The first forms span the dual since evaluating on the unit detects each input. Choose a basis among them. Its dual-norm Gram is nonsingular and symmetric. Choose a nonzero diagonal pivot, or if all diagonals vanish choose a nonzero off-diagonal and its two-index principal block. Each pivot is invertible, and the Schur determinant identity keeps both the chosen principal submatrix and the remaining Schur complement nonsingular. First reaching at least four indices gives four or five. The common annihilator is a nondegenerate orthogonal complement. The two prices give \(\min(4+13,5+12)=17\). This proves an ordinary rank bound over ℂ and hence over ℝ and ℚ. The argument makes no border-rank inference.

## Additional necessary condition for equality

**At length 13 on a nondegenerate four-space, at least four first forms must be isotropic for the dual form.** This deduction uses the equality case of the preceding proof. It can help attack the remaining length-17 split case.

In orthonormal coordinates, for each term \(i\) define
\[
 h_i(u)=(\operatorname{tr}H_i-2)u^tu-u^t H_i u,
 \qquad H_i=(a_i f_i^t+f_i a_i^t)/2.
\]
If \(a_j\) is nonisotropic, restriction to \(a_j^\perp\) kills term \(j\), and exactly 12 must survive. Their trace equations say \(h_i(a_j)=0\) for \(i\ne j\). But \(h_j(a_j)=-2a_j^t a_j\ne0\) by substitution. Therefore evaluation on the nonisotropic normals gives independent functionals on the ten-dimensional space of quadrics. At most ten can occur. If ten occurred, take any of the three remaining terms. Its quadratic would vanish on all ten normals, hence identically. This forces \(H_i=(\operatorname{tr}H_i-2)I_4=(2/3)I_4\), impossible. Thus there are at most nine nonisotropic terms. The verifier checks the diagonal identity on a determining grid for polynomials cubic in \(a\) and affine in \(f\). Its check at a basis of \(f\) is sufficient because after canceling the constant term the residual is linear in \(f\).

For any hypothetical length-17 algorithm, **every** restriction killing four terms with independent first forms of nondegenerate span must therefore leave at least four isotropic projected first forms among the 13 survivors. This statement need not help a pivot path that jumps to five. A precise next target is to exclude length 17 by proving that every candidate either has a four-term restriction violating this count or fails one of the rank-two projector equations on a surviving triple. A search restricted to particular coefficient heights would yield only a bounded-height result. A suitable home would be a separate tensor-certificate study adjacent to math0 pull 452, with both the signed three-form conventions and the field of coefficients recorded.
