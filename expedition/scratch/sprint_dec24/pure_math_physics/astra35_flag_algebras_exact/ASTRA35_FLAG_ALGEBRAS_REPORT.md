# ASTRA-35 | Exact flag certificates for small tournaments

**Research record · 30 December 2026**

## Main result

Let \(G_3\) be the seven-vertex pivot tournament of [Sikora and Kuc, extended version, §5.5](https://arxiv.org/pdf/2612.14000v3). Start with a distinguished vertex \(v\) and six ordered vertices coloured red, blue, red, blue, red, blue. Orient every same-colour pair forward and every opposite-colour pair backward. Let \(v\) beat the red vertices and lose to the blue ones.

**Theorem 1.** \(I(G_3)=7/64\). Moreover every asymptotically extremal sequence converges in induced densities to the carousel limit. The quantitative estimate in §4 below detects both degree imbalance and failure of local transitivity.

The [certificate](certificates/G3.json) has 15 positive semidefinite blocks. Exactly ten of the 456 model inequalities are equalities. They are precisely the locally transitive tournaments of order seven. The proof of the upper bound uses only the attached integers and the elementary disjoint sampling argument below. Uniqueness additionally uses [Coregliano's characterization, Lemma 3.2](https://arxiv.org/pdf/1503.04124v2).

**Theorem 2.** For equal in-degree parity on five vertices, the maximum limiting density multiplied by 16 is at most
\[
 \frac{493500608922449}{315000000000000}
 <1.5668.
\]
This certifies and slightly sharpens the numerical value for which [Sikora and Kuc, Appendix B](https://arxiv.org/pdf/2612.14000v3#page=32) explicitly report no rational certificate. The corresponding order-seven upper bound in unscaled units is \(29677956948497/1008000000000000\).

**Theorem 3.** The inducibility of the Paley tournament on seven vertices satisfies
\[
 \frac5{817}\ \le I(P_7)\le\
 \frac{30844564081627}{5040000000000000}.
\]
The gap is \(8854689259/4117680000000000000<2.151\cdot10^{-9}\). Equality at the lower endpoint remains open in this work.

### Classification

| Tag | Count | Meaning here |
|---|---:|---|
| N2 | 4 | \(G_3\), \(E_7\), \(P_7\), and the third regular seven-tournament. Strict gains relative to the strongest applicable rigorous comparisons located, including general theorems specialized to the target. |
| N1 | 1 | \(E_5\). First exact proof located at the stated floating threshold. Counted once. |
| N0 | 7 | Four sharp controls and three additional five-vertex bounds with unresolved priority. |
| Total | 12 | Eight research targets and four controls. |

**Limits of the novelty claims.** Only \(G_3\) among the four N2 targets is closed exactly. Both noncarousel regular tournaments improve the ceiling inherited from the full regular class. For \(P_7\) the tighter comparison below uses the six-vertex Paley claim. I found no prior numerical table specific to the third regular tournament. Its improvement concerns the individual target. The joint regular-set maximum remains \(1/64\). The two parity objectives are sums of induced densities over several patterns. The search cannot establish universal priority. The [prior-art ledger](PRIOR_ART_FLAG_ALGEBRAS.md) records the full-text checks, late preprints and the defective five-vertex bibliography.

## 1. Exact intervals and comparisons

For a family of patterns \(H\) of order \(h\), let \(d_H(T)\) be the probability that a uniform \(h\)-subset induces one of them. Use \(I(H)\) for the limiting maximum, restricting hosts to the stated hereditary class if applicable. This limit exists by averaging over smaller induced submodels. All decimals in the **upper** column are rounded toward \(+\infty\) to nine places. The lower column gives exact witnesses, with the longer fractions in the table immediately following. They are the strongest constructions verified here or located for the respective targets. Optimality is asserted only when the endpoints agree.

| Certificate and target | Lower | Exact upper \(U\) | Upper ↑ | Prior upper or comparison | Gain over comparison | Tag |
|---|---:|---:|---:|---|---:|---|
| [G3](certificates/G3.json) pivot | \(7/64\) | 7/64 | 0.109375000 | \(7/32\) [Schubr, Thm 3.3](https://doi.org/10.5281/zenodo.25640335), by rooting | \(7/64\) | N2 |
| [E7](certificates/E7.json) equal parity | \(L_7\) | 29677956948497/1008000000000000 | 0.029442418 | \(C_7\) [SK, (11)](https://arxiv.org/pdf/2612.14000v4) | \(>0.02232008\) | N2 |
| [P7](certificates/P7.json) Paley | \(5/817\) | 30844564081627/5040000000000000 | 0.006119954 | \(120/19607\) via [Besevic, Thm 1.1](https://hexagonmath.org/pdf/2612.01058v1) | \(>0.0000003099\) | N2 |
| [other7](certificates/other7.json) regular, mask 232706 | \(5/817\) | 3710977427979/560000000000000 | 0.006626746 | \(1/64\) [all regular types](https://rainwangphy.github.io/aftd-platform/blog/2026-12-29-op-3410/) | \(5039022572021/560000000000000\) | N2 |
| [E5](certificates/E5.json) equal parity | \(L_5\) | 493500608922449/5040000000000000 | 0.097916788 | \(C_5\) rigorous, \(1.5668/16\) numerical [SK, App. B](https://arxiv.org/pdf/2612.14000v3) | \(>0.06817091\) rigorous, \(>0.00000821\) numerical | N1 |
| [sandwich](certificates/sandwich.json) \(1\to C_3\to1\) | \(L_S\) | 92820251231759/1008000000000000 | 0.092083583 | \(C_5\) by inclusion in [SK](https://arxiv.org/pdf/2612.14000v4) | \(>0.07400412\) | N0 |
| [twotop](certificates/twotop.json) \(Tr_2\to C_3\) | \(L_T\) | 652060840317319/5040000000000000 | 0.129377151 | \(5B/2\) by [BLPP](https://arxiv.org/pdf/2103.07047v2) and deletion | \(>0.26437451\) | N0 |
| [cone](certificates/cone.json) \(1\to R_4\) | \(L_D\) | 1037171102205593/5040000000000000 | 0.205787918 | \(5B/2\) by [BLPP](https://arxiv.org/pdf/2103.07047v2) and deletion | \(>0.18796375\) | N0 |
| [Reg7](certificates/Reg7.json) all regular types | \(1/64\) | 1/64 | 0.015625000 | [AFTD, OP-3410](https://rainwangphy.github.io/aftd-platform/blog/2026-12-29-op-3410/) \(1/64\) | 0 | N0 |
| [C3](certificates/C3.json) cyclic triangle | \(1/4\) | 1/4 | 0.250000000 | [Coregliano–Razborov](https://arxiv.org/pdf/1501.04074) \(1/4\) | 0 | N0 |
| [Mantel](certificates/Mantel.json) edge in triangle-free graphs | \(1/2\) | 1/2 | 0.500000000 | [Mantel, 1907](https://www.its.caltech.edu/~dconlon/EGT1.pdf#page=1), \(1/2\) | 0 | N0 |
| [two_triples](certificates/two_triples.json) exactly two triples on four vertices | \(3/4\) | 3/4 | 0.750000000 | [Falgas-Ravry–Vaughan, Thm 18](https://arxiv.org/pdf/1201.4326) \(3/4\) | 0 | N0 |

| Witness | Exact lower \(L\) | Approximate size |
|---|---|---:|
| \(L_5\) | 12529952703340036510511/128000000000000000000000 | 0.097890255495 |
| \(L_7\) | 56108202426326324953064665589091669/3200000000000000000000000000000000000 | 0.017533813258 |
| \(L_S\) | 11781140603512632422150921/128000000000000000000000000 | 0.092040160965 |
| \(L_T\) | 369040361812831384245/2852440135683721049728 | 0.129377075156 |
| \(L_D\) | 32010290058005404885595/156250067313584594045762 | 0.204865768114 |

Here the arrow between parts means that every possible arc goes from the earlier part to the later part, including nonconsecutive parts. \(Tr_2\) is a directed pair, \(C_3\) is cyclic, and \(R_4\) is the unique strong four-tournament. The three five-vertex single-pattern bounds also hold for their reversals, since reversing all host arcs preserves the optimization domain. I have not counted reversals separately.

### How the comparisons were obtained

1. In the reduced tournament at a pivot, reverse mixed pairs and colour the pivot's out-neighbours red. A \(G_3\) copy supplies an alternating transitive six-set at exactly one pivot, identified by its outdegree. Schubr's bound for the two possible initial colours combined gives \(n\binom{n-1}6(1/32+o(1))\) copies at most. Division by \(\binom n7\) gives \(7/32\). The direct bound of [Sikora–Kuc, Corollary 1.8](https://arxiv.org/pdf/2612.14000v3) is \(5040(e/12)^6\).
2. For parity write \(A_m=m!(e/(2m))^m\), the printed limiting ceiling from SK Theorem 1.3. A slightly stronger comparison follows from their equation (11) by putting \(t=2m/n\), retaining the singletons as well as the term of order \(m\), and taking limits. Since \(\lambda(t)=\exp(\operatorname{arsinh}(t/2))\), it gives
\[
 C_m=\frac{m!}{(2m)^m}(e^m-e^{-m}-2m).
\]
Here \(C_m\) denotes a comparison constant. Thus \(C_5\approx0.166087705387\) and \(C_7\approx0.051762500207\). The displayed gains follow, for example, by enclosing \(e\) between its Taylor sum through \(1/20!\) and that sum plus \(2/21!\). The exact improvement over the five-set numerical threshold, in unscaled units, is \(41391077551/5040000000000000\).
3. Write \(a\) for the number of \(P_7\) copies and \(b\) for the number of six-sets inducing the unique deletion type. Let \(d(S)\) count completions of such a six-set. Then \(\sum d=7a\) and \(\sum d^2\le na\). Indeed, for a fixed \(P_7\) copy \(X\), sum \(d(X-\{x\})\) over \(x\in X\). A vertex outside \(X\) cannot replace two different vertices. If it could, they would have identical arcs to the common five vertices by regularity before and after replacement. Their mutual arc would then give them different degrees. Each vertex in \(X\) can only restore its own deletion. This proves the second inequality. Cauchy gives \(49a^2\le bna\), hence \(I(P_7)\le I(P_7-v)/7\). The six-vertex preprint value \(120/2801\) implies the comparison in the table, which the new upper beats by \(4376007362773/14117040000000000000\). Independently, the regular-set \(1/64\) upper applies to both noncarousel targets. The new certificates do not assume the six-vertex preprint is correct.
4. For the other two deletion comparisons \(B=(8-9\sqrt[3]{3}+3\sqrt[3]{9})/8\) is the BLPP value for a source over \(C_3\). Each target has two of its five deletions of this type. No targeted prior theorem could be verified for those two or the sandwich. These elementary deductions do not justify a claim to priority for the three cases.

## 2. What the integer certificates prove

Encode a graph or tournament by bits on pairs in increasing order of the larger endpoint, breaking ties by the smaller endpoint, starting with bit zero. A tournament bit one means the smaller endpoint wins. For triples, use lexicographic order of the reversed increasing triple. Canonical masks are minima under relabelling. The JSON supplies actual edge or arc lists for each target and root. Model receipts give the canonical word, automorphism count and an integer slack numerator.

For cross-checking the pattern definitions, \(G_3\) has mask 99328. On five vertices the sandwich, two vertices above a cycle, and cone have masks 9, 2 and 8 respectively. Let \(E_m\) be the set of all tournaments of odd order \(m\) whose in-degrees are all congruent modulo two. The independently enumerated masks are

* \(E_5\) — 9 and 200.
* \(E_7\) — 32834, 32859, 32899, 32900, 35908, 35970, 36097, 36102, 39040, 232512, 232706 and 238754.

The last three members of \(E_7\) form the regular class. For each of the two parity targets the score counts membership in the entire list.

For root order \(t\), put \(\ell=(N+t)/2\). A type \(\sigma\) is a fully labelled structure on the first \(t\) vertices. An \(\ell\)-vertex flag has that root with all other vertices unlabelled. The checker enumerates extensions and minimizes only over permutations fixing the root pointwise. Columns are ordered by increasing canonical flag mask.

Uniformly order all \(N\) vertices of a model \(M\). Test the first \(t\) against the specified labelled type, then append the first and second disjoint batches of \(\ell-t\) vertices respectively to the root. Let \(C^\sigma_{ij}(M)\) count orders giving flags \(i,j\), assigning zero on root mismatch. Thus the exact product matrix is \(C^\sigma/N!\). There is **no conditional division by type density**. Let \(b(M)=N!d_H(M)\). For each certificate the common positive denominator \(D\) gives \(Q^\sigma=Z^\sigma/D\). The following quantities are integers for \(U=p/q\) in lowest terms.
\[
 s_M=D b(M)+\sum_{\sigma,i,j}Z^\sigma_{ij}C^\sigma_{ij}(M),
 \qquad
 r_M=pD N!-q s_M .
\]
The verifier checks \(r_M\ge0\) independently on every model. The actual slack is \(r_M/(qDN!)\). For the seven nonsharp rows it is strictly positive with minimum \(1/(5040\cdot10^{12})\). The upper bound is normalized by adding one to the maximum score before division by \(DN!\). For sharp certificates the maximum is used unchanged.

**Why this is sufficient.** In any large admissible host, average the verified inequalities over a uniform \(N\)-set. Sampling consistency gives the desired host target density. Conditional on a root embedding, let \(v_i\) be the extension probabilities. Sampling two independent batches, each internally injective, gives expected quadratic form \(v^\top Q^\sigma v\ge0\). Their chance of intersection is at most \((\ell-t)^2/(n-t)\). Conditioning on disjointness recovers the product used above and changes the expectation by at most twice that probability times the largest absolute entry. Root mismatches contribute zero. Summing the fixed number of blocks and taking the limit proves every upper bound. This argument also gives a finite bound by adding the indicated error terms.

**Exact PSD test.** First check symmetry. On the current integer upper triangle, with previous nonzero pivot \(d\) initially one and current diagonal \(a\), replace each remaining entry \(x_{ij}\) by \((ax_{ij}-x_{ki}x_{kj})/d\) using checked integer quotient and remainder. This is fraction-free symmetric elimination, the positive-pivot Schur complement multiplied by a positive minor. Each positive diagonal gives an LDL pivot \(a/d\). A negative diagonal fails. A zero diagonal is allowed precisely when the remaining row vanishes, as follows from the two-by-two principal minors. Such a row is skipped without changing \(d\). This proves semidefiniteness including singular cases.

## 3. Enumeration and search receipts

The verifier scans all incidence words, filtering labelled models directly for forbidden subgraphs. It builds permutation actions from vertex incidences. For each least unvisited word it counts the permutations fixing it and the distinct images, and checks that every image was admissible and unvisited. The orbit size times the stabilizer must equal \(N!\). Disjoint orbits must exhaust the original labelled count. The verifier uses no imported model, isomorphism or product tables.

| Class | Orders | Unlabelled counts | Labelled totals, also \(\sum_M N!/\lvert\operatorname{Aut} M\rvert\) |
|---|---|---|---|
| Graphs | 3, 4, 5, 6 | 4, 11, 34, 156 | 8, 64, 1024, 32768 |
| Tournaments | 3, 4, 5, 6, 7 | 2, 4, 12, 56, 456 | 8, 64, 1024, 32768, 2097152 |
| Triple systems | 3, 4, 5 | 2, 5, 34 | 2, 16, 1024 |
| Triangle-free graphs | 3 | 3 | 7 |

The seven-vertex instances use the following full blocks, except that Reg7 only needs the last row.

| \(t\) | \(\ell\) | Type masks in order | Flags per type |
|---:|---:|---|---:|
| 1 | 4 | 0 | 12 |
| 3 | 5 | 0, 2 | 64 |
| 5 | 6 | 0, 2, 8, 9, 64, 65, 66, 67, 72, 80, 81, 200 | 32 |

All nonsharp blocks have full rank. \(G_3\) has ranks \(8,46,46\) in the first three blocks and rank 23 for five-root masks \(0,64,72,200\), otherwise 32. Reg7 has the same four rank-23 blocks, rank 29 at \(8,65,66,81\), and rank 32 elsewhere. The small controls each use a single rank-one two-flag matrix. Their roots have size one for Mantel and the triangle, two for the triple system. The equality counts are 2, 2 and 3 respectively. Reg7 has 26 equalities.

**Search.** The CPU generator uses NumPy and SciPy to generate complete relabellings by bit indexing, accumulate ordered flag pairs and solve the primal moment SDP with an infeasible-start predictor–corrector and Nesterov–Todd scaling. It keeps only one representative per model and root isomorphism class. For strict bounds it symmetrizes and projects dual matrices to the PSD cone, rounds at scale \(10^{12}\), and adds one matrix dimension to each integer diagonal to guard against rounding. The independent PSD test is decisive.

For equality cases I searched for null directions on the support of the circle construction. A small auxiliary semidefinite feasibility search with Clarabel helped identify further forced zero directions. The resulting signed flag combinations are explicit in the generator. It solves again on those subspaces, then uses pivoted QR to select columns of the tight equations, repairs their residuals by exact Fraction elimination and clears denominators. Each expanded matrix is checked on the full space. The subspace choices need no optimality assumption. A second clean generation using Python 3.12, NumPy 2.5.5 and SciPy 1.18.1 reproduced all 12 files byte for byte on this host. Other numerical environments may give different valid certificates.

## 4. Sharpness and stability of the pivot tournament

The circular tournament is obtained from independent uniform points on a circle with arcs from each point to the points in the next open semicircle. Almost surely there are no antipodal ties. Sort the points modulo a half-turn. Each point independently chooses one of the two possible endpoints on its diameter. In this order same signs play forward and opposite signs play backward. Among the \(128\) binary words of length seven, 14 yield \(G_3\) and two yield a regular tournament. The checker enumerates the words and tests against the independently generated orbits. This proves the lower bounds \(7/64\) and \(1/64\), by taking expectations in arbitrarily large hosts.

Call a four-vertex tournament a diamond if it is a cyclic triangle with a source or a sink. Write \(d_\diamond(T)\) for the combined density and \(p_v=d^+(v)/(n-1)\). The following estimate holds for every tournament as \(n\) grows, with a uniform error term.
\[
 d_{G_3}(T)+\frac{d_\diamond(T)}{125}
 +\frac{144}{1000n}\sum_{v\in V(T)}(p_v-1/2)^4
 \le \frac7{64}+O(n^{-1}).
\]
To see this, the verifier establishes two additional facts.

* At order seven the slack is zero exactly when every in- and out-neighbourhood is transitive. Indeed a cyclic triple in either neighbourhood gives a diamond, and a tournament with no cyclic triple is transitive. Every other model has slack at least \(1/125\). This dominates \(d_\diamond(M)/125\) pointwise.
* On one-root four-flags define \(w_F=3\) when the root wins all three games or none, and \(-1\) otherwise. For the integer first block, the matrix \(1000Z-Dww^\top\) is PSD by an additional exact elimination. Thus one may retain the term \(ww^\top/1000\). Sampling three other vertices at the root, the expected contrast is
\[
 4(p_v^3+(1-p_v)^3)-1+O(n^{-1})
 =12(p_v-1/2)^2+O(n^{-1}).
\]
The error accounts for sampling without replacement. Independent batches square this expectation, and the disjoint sampling estimate in §2 applies.

Consequently an extremal sequence has vanishing diamond density and almost all normalized outdegrees tend to \(1/2\) in probability. Every convergent subsequence therefore has a balanced, locally transitive limit. By [Coregliano, Lemma 3.2](https://arxiv.org/pdf/1503.04124v2#page=14) this is the carousel limit. Compactness, or a diagonal subsequence on all the finite densities, gives the stated convergence of the whole sequence. This does not assert finite-order uniqueness.

## 5. Remaining lower constructions

**Prime regular tournaments.** With vertices in \(\mathbb Z_7\), \(P_7\) has positive differences \(1,2,4\), and the carousel has differences \(1,2,3\). The other regular type is the remaining orbit with constant degree three. Their masks in that order are 238754, 232512 and 232706. The verifier checks directly that neither noncarousel pattern has a proper homogeneous set of size at least two. A homogeneous set is one seen uniformly by every outside vertex. In a balanced iterated seven-part blow-up of either pattern, a successful sample must use seven different parts or lie in a single part, since any repeated part in a mixed sample would be homogeneous. The limiting density solves \(x=7!/7^7+7x/7^7\), giving \(5/817\).

**Parity constructions.** Independently assign vertices to parts with probabilities \(w_i\). Between parts use a template tournament \(T\). Within parts orient every pair independently and fairly. For occupancy vector \(s\) summing to odd \(m\), let \(a_i=\sum_{j\to i}s_j\). Common in-degree parity must be \(\theta=(m-1)/2\bmod 2\). Reversing one arc flips two parity bits, and the pair flips span the even-weight binary space. Hence the internal parity vector in an occupied part is uniform on the \(2^{s_i-1}\) vectors with coordinate sum \(\binom{s_i}2\bmod2\). The required probability is
\[
 \sum_{\sum s_i=m}\frac{m!}{\prod_i s_i!}\prod_i w_i^{s_i}
 \prod_{i:s_i>0}\left[2^{1-s_i}
 \mathbf{1}\!\left\{s_i(\theta-a_i)\equiv\binom{s_i}2\pmod2\right\}\right],
\]
where the product runs over occupied parts. The verifier evaluates this finite sum in integers before reducing the fraction.

* \(L_5\) uses the transitive template and weights \((233,1392,9730,77290,9730,1392,233)/100000\). It exceeds the SK five-part witness \(717435971/(16\cdot458066416)\).
* \(L_7\) uses mask 64 on five vertices, so the higher label wins except that 0 beats 4. The weights are \((14794,7179,56054,7179,14794)/100000\). It improves \(71/4096\), the two-part example of SK. In particular the constant in their Question 4.3 would have to be at least \(64L_7\) from this example alone. Their order-nine example already forces a larger constant.

**Sandwich.** Use a transitive chain of internally random parts with earlier parts beating later ones. Take weights \((265,1582,11000,74306,11000,1582,265)/100000\). The cyclic triangle must belong to one part. If its weight is \(y\) with earlier and later totals \(x,z\), the contribution is
\[
 5xzy^3+\tfrac58(x+z)y^4+\tfrac5{128}y^5.
\]
Indeed the triangle can be alone in its part, share it with one of the two outside roles, or share it with both. The corresponding random probabilities inside the part are \(1/4,1/8,5/128\). Summing gives \(L_S\).

**Two vertices above a cycle.** At each step split off a recursive top part of mass \(x=317488/10^6\) beating an internally random part of mass \(y=1-x\). Conditional on the target sample not lying wholly in the top, the bottom contains three, four or five vertices for a success. The unconditional contributions sum to
\[
 \tfrac52x^2y^3+\tfrac58xy^4+\tfrac5{128}y^5.
\]
Division by \(1-x^5\) gives \(L_T\). Equivalently truncate the recursion at depth \(r\), with error at most \(x^{5r}\).

**Cone.** Take \(x=200258/10^6\) in the same recursive split and use a circular bottom. The bottom alone cannot induce the cone since the out-neighbourhood of the source would contain a cycle. A split occurrence needs the source in the top and the entire strong four-tournament in the bottom. Its internal probability is \(1/2\), also checked by the signed-word computation. Thus \(L_D=5x(1-x)^4/(2(1-x^5))\).

**Small controls.** The balanced complete bipartite graph is triangle-free and attains edge density \(1/2\) in the limit. A fair random tournament has cyclic triangle probability \(2/8\). For the triple system, label every pair by an independent fair bit and include a triple when the sum of its three bits is odd. Among 64 assignments on four vertices exactly 48 give two triples. Each upper certificate is a multiple of \((1,-1)^\top(1,-1)\), with multipliers \(1/2,3/4,3/4\) for Mantel, \(C_3\) and the triple system, respectively. For random constructions, expectations already imply deterministic witnesses at each order.

## 6. Reproduction and audit

Run from the project directory with standard Python 3. The two checkers require only the standard library, and the generator is not part of the verification path.

```bash
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
python3 -I -B verify_flag_algebras.py
python3 -I -B mutate_flag_algebras.py
./audit_flag_algebras.sh
sha256sum -c SHA256SUMS
```

Optional regeneration uses `$HOME/.venvs/aletheia-gpu/bin/python3 -B generate_flag_algebras.py` on CPU. It rewrites the certificate files. Recheck them after a new solve. The AST check excludes true division, inexact literals, bare assertions and non-allowlisted imports. The parser rejects floating tokens, nonfinite constants and duplicate keys at every depth. The checker binds filenames to target definitions, validates labels, integer types, matrix dimensions, symmetry, normalizations and complete ordered model receipts. It never accepts a certificate by hash. In-memory reuse under mutation is keyed by the mathematical space, the root list or the complete previously checked integer matrix. The manifest is for transport integrity.

The checker separately verifies the arithmetic of the comparisons in §1. For the lower enclosure on \(C_m\) it substitutes \(\sum_{j=0}^{20}1/j!\) for \(e\) in the increasing function \(x^m-x^{-m}\). For \(B\) it brackets \(\sqrt[3]3\) between consecutive multiples of \(10^{-13}\) by exact cubing. The proofs of the SOS bounds are independent of the prior estimates.

| Program | Runs | Identical stdout SHA-256 in all three modes | stderr per run |
|---|---:|---|---:|
| verifier | 3 | `307ae4965196eacc2b5113e58fd4573bb5cbac802d68d3e34f4d98345e5fa2ae` | 0 bytes |
| mutation suite | 3 | `b4579c9ab099ae9e1611ca4ca70837f7c280bc9d29e96e22e69aadf361a1b47f` | 0 bytes |

The modes were `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`, using Python 3.14.8. The shell driver compares stdout with `cmp` and checks status and stderr separately. See [verification](verification.txt), [mutations](mutation_audit.txt), [parity](parity.txt) and [checksums](SHA256SUMS).

**Mutation result.** 1,547 of 1,547 killed per mode, zero survivors. The suite runs 47 cases each on Mantel and \(C_3\), 46 on the triple-system control, 159 each on eight full order-seven certificates and 135 on Reg7. Each original must pass first. Each mutant must fail with the specified reason. For every block the tests include wrong root size, missing and short rows, boolean entries, asymmetry, negative pivots, a zero pivot with a live row and an indefinite principal minor with positive diagonals. Additional cases cover duplicate keys, invalid labels, forbidden and target mismatches, wrong models and stabilizers, slack corruption and tightening \(U\) by \(2/(DN!)\), enough to cross the one-unit reserve even on strict certificates. The suite exhausts these specified cases. Other software defects could escape these tests.

## 7. Open questions

The Paley gap is small but positive. The other noncarousel regular type and the seven-set parity objective have substantially more room for improvement. The parity results concern fixed orders and do not resolve a uniform-in-order conjecture. I found no sound basis for treating the five-vertex source and sink cases as fully classified. They are reported separately even though all three certificates improve elementary ceilings. No new unrestricted graph or hypergraph record is claimed. Late exact claims for \(K_4^-\), tight \(C_5^{(3)}\) and \(J_4\), and the scale of the current tetrahedron computations, motivated concentrating the research portfolio on tournaments.

