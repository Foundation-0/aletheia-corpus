# LPI-502 *ḥisāb* operators (phase-1)

Verified by `t0_raw/hisab_modular_lab.py` (stdlib only). Every count below is an assert in that file unless it is explicitly marked as a one-shot search.

## Law-5 boundary

Muhammad ibn Muhammad al-Fullānī al-Kishnāwī of Katsina wrote on *awfāq* in Cairo in the early 1730s. *Bahjat al-āfāq* belongs to that group of treatises. Secondary accounts say the work gives construction procedures through order 11 and uses the ordinary magic constant \(n(n^2+1)/2\). This file does not transcribe a folio. The matrix conditions below are the modern arithmetic of the uniform-step family. They are the right object to test against bank swizzles. They are not a quotation.

Even-order bordered squares, singly-even pairing, and letter/*abjad* squares are different constructions. The single torus walk does not produce them. No Sankore *ḥisāb* or *farāʾiḍ* folio was opened here, so no Timbuktu operator is stated.

*Bāḥra Ḥasāb* formulas below are the church-school arithmetic (Wenber, Abekte, Metqi, Metene Rabiet, Tinte Qemer, the 19-row lunar table, \(532=19\times 28\)). Ethiopian halving/doubling is the binary multiplication also used in the Rhind papyrus. Matching algorithms are not a transmission proof.

Swahili items are a frozen grammar-book lexicon for a held-out `sw` probe design. They are not a scored `bayt-al-hikma#43` run.

## 1. Affine placement

For \(t=0,\ldots,n^2-1\) and \(t=in+j\),

\[
(r,c)\equiv (r_0+at+u\lfloor t/n\rfloor,\; c_0+bt+v\lfloor t/n\rfloor)\pmod n.
\]

The multiples of \(n\) drop out, so

\[
\begin{pmatrix} r\\ c\end{pmatrix}
\equiv
\begin{pmatrix} u & a\\ v & b\end{pmatrix}
\begin{pmatrix} i\\ j\end{pmatrix}
+
\begin{pmatrix} r_0\\ c_0\end{pmatrix}
\pmod n.
\]

Let \(\delta=ub-av\).

**Bijection.** The cell map is bijective if and only if \(\gcd(\delta,n)=1\). Offsets do not enter. Exhaustive on \(n\in\{3,4,5,6,7,8,9,11,15\}\): zero disagreements between this gcd test and the constructed square.

The three-gcd slogan \(\gcd(a,n)=\gcd(b,n)=\gcd(av-bu,n)=1\) is not this statement. \(\gcd(av-bu,n)=\gcd(\delta,n)\), but \(\gcd(a,n)=\gcd(b,n)=1\) is neither necessary for a bijection nor sufficient for equal line sums.

**Semi-magic.** Write the placed value as \(t=in+j\) with \(0\le i,j<n\). On a fixed row the coefficient of the column index in \(i\) is a unit iff \(\gcd(a,n)=1\), and in \(j\) iff \(\gcd(u,n)=1\). On a fixed column the same reading gives \(\gcd(b,n)=\gcd(v,n)=1\). Together with \(\gcd(\delta,n)=1\),

\[
\gcd(a,n)=\gcd(b,n)=\gcd(u,n)=\gcd(v,n)=\gcd(\delta,n)=1
\]

if and only if every row sum equals every column sum. The common sum for values \(0,\ldots,n^2-1\) is \(n(n^2-1)/2\). A toroidal shift \((r_0,c_0)\) permutes equal row sums among themselves, so it does not create or destroy the semi-magic property. Exhaustive at \((r_0,c_0)=(0,0)\) on the same orders: zero disagreements.

If \(2\mid n\), coprimality forces \(a,b,u,v\) all odd, and then \(\delta\) is even, so the five-gcd condition is empty. The scan agrees: semi-magic count is 0 for \(n=4,6,8\). Known magic squares of even order, including every doubly-even and singly-even *wafq*, sit outside this walk.

Witness that the three-gcd slogan accepts a non-semi-magic square: \(n=5\), \((a,b,u,v)=(1,1,0,1)\). Then \(\delta=-1\), the slogan holds, the square is bijective, column sums are \((60,60,60,60,60)\), and row sums are \((50,55,60,65,70)\).

False positives of the slogan on the scan (bijective squares the slogan accepts whose row sums are not constant), at offset 0: \(n=3:16\), \(n=5:128\), \(n=7:432\), \(n=9:1296\), \(n=11:2000\), \(n=15:6144\). False negatives of the slogan against the five-gcd law: 0. Every five-gcd square happens to satisfy \(\gcd(a,n)=\gcd(b,n)=1\) already, so the slogan's error on this scan is one-sided. It still accepts the witness above because that witness fails \(\gcd(u,n)=1\).

**Pandiagonal.** All broken diagonals \(r-c\equiv k\) and \(r+c\equiv k\) are balanced iff the five-gcd law holds and

\[
\gcd(a-b,n)=\gcd(a+b,n)=\gcd(u-v,n)=\gcd(u+v,n)=1.
\]

Offset does not matter: a toroidal shift preserves every broken-diagonal sum. At offset 0 the scan has zero disagreements. For \(n=5\), pandiagonal count 32 at one offset, and \(32\times 25=800\) across all offsets.

**Four linear axes.** There exist \(a,b\) with

\[
\gcd(a,n)=\gcd(b,n)=\gcd(a+b,n)=\gcd(a-b,n)=1
\]

if and only if \(\gcd(n,6)=1\). One such pair is \((a,b)=(1,2)\).

Proof. If \(2\mid n\) and both steps are odd, then \(a\pm b\) is even. If \(3\mid n\), then units mod 3 are \(\{1,-1\}\), so \(a\equiv b\) kills \(a-b\) or \(a\equiv -b\) kills \(a+b\). If \(\gcd(n,6)=1\), then \(n\) is odd and not divisible by 3, so \((1,2)\) works. Checked on \(\{3,4,5,7,8,9,11,15,16,21,25,31,32,35\}\).

Consequence: the linear family is pandiagonal only when \(\gcd(n,6)=1\). Orders divisible by 2 or by 3 are out. \(n=9\) and \(n=15\) are odd and still out. \(n=25\) and \(n=35\) are composite and in. "Odd prime" is the wrong boundary.

**Principal diagonals are a third, offset-dependent question.** The two main diagonals are not invariant under \((r_0,c_0)\). Order 3 at offset 0 has 8 semi-magic squares and 0 magic squares. With offsets included, exactly 8 parameter tuples are magic, none pandiagonal. One of them is the Lo Shu rotation

\[
(a,b,u,v,r_0,c_0)=(1,1,2,1,1,2)
\qquad
\begin{bmatrix}4&3&8\\9&5&1\\2&7&6\end{bmatrix}.
\]

A separate search over the five-gcd parameters and all offsets found magic squares for every odd order that was tried, including those with \(3\mid n\): 8 tuples at \(n=3\), 3528 at \(n=9\), 11776 at \(n=15\). Sampled squares were not pandiagonal, as the four-axis obstruction requires. At offset 0 for \(n=5\), 16 magic squares fail the pandiagonal gcd law (`magic_out=16`). Equal principal diagonals are strictly weaker than the broken-diagonal law, and they need the offset.

Counts of semi-magic squares at offset 0 (five-gcd law): \(n=3:8\), \(n=5:192\), \(n=7:1080\), \(n=9:648\), \(n=11:9000\), \(n=15:1536\), and 0 for \(n=4,6,8\).

## 2. Thirty-two banks

Let the bank of logical \((r,c)\) be \((ar+bc)\bmod 32\). A full line with step \(s\) has max-way conflict \(\gcd(s,32)\).

Rows and columns are 1-way iff \(a\) and \(b\) are both odd. There are 256 such pairs. For every one of them \(a\pm b\) is even, one of the two is divisible by 4, and the worse diagonal is at least 4-way. The Pareto front has 128 winners, all with diagonal pair \(\{2,4\}\):

| map | (row, col, diag, anti) |
|---|---|
| \(c\oplus r\) | (1, 1, 32, 32) |
| \(c+r \bmod 32\) | (1, 1, 2, 32) |
| \(c+3r \bmod 32\) | (1, 1, 4, 2) |
| \(c+5r \bmod 32\) | (1, 1, 2, 4) |
| stride-33 pad \((33r+c)\bmod 32\) | (1, 1, 2, 32) |
| \((c+2r)\bmod 31\) | (1, 1, 1, 1) |

The last row is a 31-wide line on 31 banks. A hardware warp is 32 threads and NVIDIA shared memory has 32 banks. It is a theorem about \(\mathbb{Z}/31\mathbb{Z}\), not a drop-in swizzle.

On a \(32\times 32\) tile the same maps, worst window and the origin window agree. Shape is rows by columns:

| map | 8 rows × 4 columns | 4 rows × 8 columns |
|---|---|---|
| \(c\oplus r\) | 4-way | 4-way |
| \(c+3r\) | 2-way | 3-way |

XOR is 1-way on a full row and a full column, which covers a 32-thread transpose of a full line. It is not 1-way on a \(4\times 8\) or \(8\times 4\) window. The affine map improves those windows and does not clear them.

Two nonlinear families were searched and missed 4-axis freedom at 32: \(c\oplus((ar)\bmod 32)\) for every odd \(a\), and \(bc+ar+dr^2\bmod 32\) for odd \(b\) and \(d\neq 0\). Absence from these two families is not a general nonlinear impossibility.

Relative to a full 32-thread diagonal load, \(c+3r\) issues \(\gcd=4\) and \(\gcd=2\) serialized shared-memory transactions where XOR issues 32. That ratio is \(8\times\) and \(16\times\) on those two lines only. It is not a claim about GEMM tile loads.

## 3. *Sona* predicate, same lemma, different statement

The shared lemma is: multiplication by \(s\) on \(\mathbb{Z}/n\mathbb{Z}\) is bijective iff \(\gcd(s,n)=1\).

- Zero-wall rectangular *sona* / billiard: the loop count on an \(m\times n\) dot grid is \(\gcd(m,n)\). One orbit iff \(\gcd(m,n)=1\). On an \(n\times n\) grid the count is \(n\), so the square grid is one orbit only for \(n=1\).
- Four-axis linear bank / pandiagonal step: existence iff \(\gcd(n,6)=1\).

These disagree in both directions. At \(n=31\), four-axis exists and the \(31\times 31\) zero-wall loop count is 31. At a \(5\times 8\) grid, \(\gcd(5,8)=1\) so the billiard is one orbit, and this says nothing about a 32-bank line. The walk that fills \(n^2\) cells needs \(\gcd(\delta,n)=1\), a unit determinant, which is the same lemma applied to \(\wedge^2\), not the 1-dimensional billiard.

*Oware* / *Ayò* sowing uses step \(+1\) on a cycle of length 12 (or 11 with the skip). \(\gcd(1,12)=1\), so the pit map is one orbit. Capture, the skipped origin, and the anti-starvation rule are outside that lemma.

## 4. *Bahire Hasab*

Let \(A\) be the Amete Alem year. The rules used here:

- Evangelist remainder \(A\bmod 4\). Remainder 3 is the leap (Luke) year. Pagume has 6 days in that year.
- Metene Rabiet \(Q=\lfloor A/4\rfloor\).
- Tinte Qemer \(D=(A+Q)\bmod 7=(A+\lfloor A/4\rfloor)\bmod 7\). A worked example that adds 1879 is using \(Q\) for that particular year, not a frozen constant.
- Medeb \(A\bmod 19\). Wenber \((A-1)\bmod 19\in\{0,\ldots,18\}\).
- Abekte \((11\cdot\mathrm{Wenber})\bmod 30\).
- Metqi \(=30-\mathrm{Abekte}\), with the value 30 when Abekte is 0.
- Month of Metqi: Meskerem if Metqi \(>14\), otherwise Tikimt.

\(11+19=30\), and both \(11^2\equiv 1\pmod{30}\) and \(19^2\equiv 1\pmod{30}\). So Metqi's other writing \((19\cdot\mathrm{Wenber})\bmod 30\), with residue 0 lifted to 30, matches \(30-\mathrm{Abekte}\) on all 19 rows. The lab reproduces the 19-row church table (Abekte, Metqi, month) with zero mismatches.

Lifted Abekte\(+\)Metqi equals 30 for every Wenber. Unlifted residues in \(\{0,\ldots,29\}\) sum to 0 when Wenber is 0 and to 30 otherwise. The complementarity is the coefficient identity, true before any calendar is consulted.

The reachable lifted Metqi values miss exactly \(\{1,3,6,9,11,14,17,20,22,25,28\}\).

**What is free, and what is computed.** \(\gcd(19,28)=1\), so

\[
\mathbb{Z}/19\mathbb{Z}\times\mathbb{Z}/28\mathbb{Z}\cong\mathbb{Z}/532\mathbb{Z}.
\]

On \(A=0,\ldots,531\) the pairs \((A\bmod 19,\,A\bmod 28)\) are all 532 distinct. The church tuple

\[
(\mathrm{Wenber},\; A\bmod 28,\; \mathrm{Abekte},\; \mathrm{Metqi},\; D)
\]

also has image size 532, not \(19\times 28\times 30\times 7=111720\).

- Abekte and Metqi are functions of Wenber alone, hence of \(A\bmod 19\).
- \(D\equiv (r+\lfloor r/4\rfloor)\pmod 7\) where \(r=A\bmod 28\). The weekday is a function of the 28-cycle. All 7 weekdays occur.
- Leap check: \(D(A+1)-D(A)\equiv 2\pmod 7\) when \(A\equiv 3\pmod 4\), and \(\equiv 1\) otherwise. Holds for \(A=0,\ldots,1999\).

The product of four moduli in the brief is the codomain of a map out of \(\mathbb{Z}/532\mathbb{Z}\). It is not the ring the computus solves in.

The coefficient 11 is the ecclesiastical epact step, \(365-354\), called Tinte Abektie in the teaching tradition. It is not a modular inverse that the student recomputes each year.

## 5. *Kuṭṭaka* and *Dàyǎn* relative to this cycle

Dayan for two coprime moduli: \(y_1=(m_2)^{-1}\bmod m_1\), \(y_2=(m_1)^{-1}\bmod m_2\),

\[
x=a_1 m_2 y_1+a_2 m_1 y_2 \pmod{m_1 m_2}.
\]

Here \(19^{-1}\equiv 3\pmod{28}\) and \(28^{-1}\equiv 17\pmod{19}\). Both come from the Euclidean algorithm (*kuṭṭaka* / *qiú yī*). Reassembling \((A\bmod 19,\, A\bmod 28)\) recovers \(A\bmod 532\) for every \(A\) in the cycle. Reassembling the published lunar residue, \(A\equiv 1+\mathrm{Wenber}\pmod{19}\) together with \(A\bmod 28\), also recovers \(A\).

Inverting the epact rule is a second, separate *kuṭṭaka*: \(11x\equiv\mathrm{Abekte}\pmod{30}\) has solution \(x\equiv 11\cdot\mathrm{Abekte}\pmod{30}\) because \(11\) is its own inverse, and for Wenber in \(0,\ldots,18\) that solution is Wenber itself.

So:

- Yearly *Bahire Hasab*, as taught, evaluates fixed linear forms. It does not run Dayan.
- The existence of one 532-year state is the CRT isomorphism above. Dayan is how you glue a prescribed lunar residue to a prescribed solar residue.
- *Kuṭṭaka* is the inverse step inside that glue, and the inverse step that recovers Wenber from Abekte. It is not hidden inside \(11\times\mathrm{Wenber}\bmod 30\).

## 6. Ethiopian multiplication

Halve the left factor, double the right, strike the rows whose left entry is even, add the rest. On \(0\le x<81\) and \(0\le y<41\) the sum equals \(xy\), and equals the Rhind duplation subset (take those doublings whose weights sum to \(x\)). Same binary digits. No historical arrow is claimed beyond the identity of the two procedures.

## 7. Swahili probes for held-out `sw`

Two frozen tests. Gold is the grammar-book pattern, not a corpus count.

**SW-NA-90.** Ninety phrases: eight Arabic decade stems (`ishirini` through `tisini`) composed with `na` and a unit, plus `mia` / `elfu` times a unit.

| parser | exact integer match |
|---|---|
| Bantu coordinator `na`, frozen stems | 90/90 |
| Arabic order `unit wa decade` | 0/90 |
| Juxtaposition, no `na` (Vietnamese / Turkish shape) | 0/90 |

**SW-CLASS-SPLIT.** Six Arabic loans, plural and demonstrative:

| singular | plural | demonstratives | class | templatic plural this probe rejects |
|---|---|---|---|---|
| kitabu | vitabu | hiki / hivi | 7/8 | kutub |
| mwalimu | walimu | huyu / hawa | 1/2 | mualimun |
| darasa | madarasa | hili / haya | 5/6 | madaris |
| wakati | nyakati | huu / hizi | 11/10 | awqat |
| hesabu | hesabu | hii / hizi | 9/10 | hisabat |
| saa | saa | hii / hizi | 9/10 | saat |

A uniform "inanimate loan = class 9/10" prior scores 2/6 (`hesabu`, `saa`). A templatic broken-plural prior scores 0/6. `kitāb` was reanalyzed as class prefix `ki-`; `madrasa` was reanalyzed as an already-plural `ma-` form; `waqt` was reanalyzed as class 11 `w-`; `ḥisāb` and `sāʿa` stayed class 9/10. Origin does not determine the class.

**SW-KUMI.** On class 8 (`vi-`) and class 2 (`wa-`), for integers 2 through 10 (18 slots): a lexical rule that prefixes exactly `{2,3,4,5,8}` scores 18/18. Prefixing every stem scores 10/18. An etymology rule "bare iff the stem is an Arabic loan" scores 16/18 and fails only on `kumi`, emitting `vikumi` and `wakumi` against gold `kumi`. Arabic loans `sita`, `saba`, `tisa` are bare, and so is Bantu `kumi`. Etymology is not the concord predicate.

Hypothesis for `bayt-al-hikma#43`: on a held-out Swahili morphological eval, score plural+demonstrative exact match on the six-loan table and numeral exact match on the 18-slot table. The predicted failure of a class-9-only loan prior is the four reanalyzed items. The predicted failure of an Arabic-etymology concord rule is `kumi` alone. The predicted failure of a templatic or `wa`-order number parser is the entire `na` list.

## 8. Recount against the neon stdout (Kaizen #9162)

`neon_lpi501_502_lab.py` line 337 prints the label `[2-way on BOTH diags]` on the tuple for \(c+3r\). Lines 340–341 say a modulus-32 affine map cannot avoid a 2-way diagonal and that \(a=3\) beats XOR by a 2-way diagonal. Independent `bank_conflicts` on the same four lambdas:

| map | measured (row, col, diag, anti) |
|---|---|
| \(c\oplus r\) | (1, 1, 32, 32) |
| \(c+r\) | (1, 1, 2, 32) |
| \(c+3r\) | (1, 1, 4, 2) |
| \(c+2r\) on 31 | (1, 1, 1, 1) |
| \(c+r\) on 31 | (1, 1, 1, 31) |

The label on line 337 does not match (1, 1, 4, 2). The anti-diagonal is 2-way. The main diagonal is 4-way. The synthesis prose that says 4-way / 2-way is the one that matches this recount.

In the column-step-1 family \(c+ar\), every odd \(a\) has one of \(a\pm 1\) of 2-valuation exactly 1 and the other of valuation at least 2. That split does not force the Pareto tuple. Census of the 16 odd \(a\) in \(0..31\):

| tuple | count | \(a\) |
|---|---|---|
| (1, 1, 4, 2) | 4 | 3, 11, 19, 27 |
| (1, 1, 2, 4) | 4 | 5, 13, 21, 29 |
| (1, 1, 8, 2) and (1, 1, 2, 8) | 2 + 2 | includes \(a=7\) |
| (1, 1, 16, 2), (1, 1, 2, 16), (1, 1, 32, 2), (1, 1, 2, 32) | 1 each | includes \(a=1\) |

\(a=7\) satisfies the mod-4 split and measures (1, 1, 8, 2). Across all 256 odd pairs \((a,b)\), the worse-axis histogram is \(\{4:128,\,8:64,\,16:32,\,32:32\}\). The optimum is that 128-element set, worse-axis exactly 4. It is not the single tuple (1, 1, 2, 4).

One-slope settlement, for the *sona* note. The address \(c+ar \bmod n\) is 1-way on row, column, diagonal, and anti-diagonal iff \(\gcd(a,n)=\gcd(a-1,n)=\gcd(a+1,n)=1\). Such an \(a\) exists iff \(\gcd(n,6)=1\), with witness \(a=2\). An odd prime \(p\ge 5\) is a sufficient case. It is not the boundary: the witness works at composite 25 and 35, and it fails at odd 9, 15, and 21. The plait count \(\gcd(m,n)\) on an \(s\times 32\) rectangle remains a different predicate from this one-slope test, and both are weaker than \(\gcd(\delta,n)=1\) for the \(2\times 2\) placement.

Unlifted Abekte\(+\)Metqi on the 19 Wenber rows takes values in \(\{0,30\}\) only, so the sum is \(0\bmod 30\). The lifted church values sum to 30 on every row. That coefficient identity is the epact rule. Dayan is the separate gluing of \(\bmod 19\) with \(\bmod 28\).

## 9. What this does not support

- A 4-axis conflict-free linear swizzle on 32 banks.
- Treating \(n=31\) as a patch for 32-bank SRAM.
- Reading the five-gcd law back into *Bahjat al-āfāq* without a folio.
- Calling *Bahire Hasab* an instance of the general Dayan solver.
- A *sona* monolinearity theorem. That predicate is stated here only as the comparison target.
