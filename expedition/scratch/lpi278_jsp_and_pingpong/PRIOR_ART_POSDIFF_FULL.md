# Full prior-art audit: positive-part differences and Erdos #539

Audit date: 2026-12-21. Method: web search plus fetched full text. Nothing below is from title memory, except where marked UNVERIFIED.

## 0. Sources actually read
- [PC26] J. Schmitt, T. Gehrunger, J. Dekoninck, G. Berczi, U. Kreitner, L. Price, D. Holmes, "ProofCouncil: An LLM Agent for Solving Open Mathematical Problems", arXiv:2607.09474v1, 10 Jul 2026, Appendix A (HTML version https://arxiv.org/html/2607.09474v1). Read via a fetch subagent; theorem statements below are its report.
- [SA26] S. Sarfraz, W. Ahmed, "Gcd quotients: a quantitative lower bound and sharp fixed-dimensional orders", Zenodo record 23481037 (https://zenodo.org/records/23481037), 19 Oct 2026, preprint, CC-BY, with Lean. I ran pdftotext on the PDF and read the intro, Thms 1.1, 1.2, 3.3, 5.2, Example 3.4 and the references myself. Not on arXiv, not refereed.
- [FC] google-deepmind formal-conjectures, FormalConjectures/ErdosProblems/539.lean (https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/539.lean) and issue #7456 (https://github.com/google-deepmind/formal-conjectures/issues/7456), via fetch subagent.
- Search-engine snippets only: Cambridge page for Holzman-Lev-Pinchasi (metadata only).

## 0b. Sources NOT readable (limits of this audit)
- https://www.erdosproblems.com/539: HTTP 403. Its current status text is known only through [PC26] ("the database has since been updated to record this bound") and [FC].
- Granville-Roesler, Amer. Math. Monthly 106 (1999) 338-344: JSTOR blocked. Theorem numbers unavailable.
- Erdos-Szemeredi 1983, Freiman-Lev (original), Holzman-Lev-Pinchasi CPC 17 (2008) 681-688, Bollobas-Leader (only seminar abstracts exist, per PC26/SA26), Pham 2026 manuscript, Kitamura Lean repos, Sanders and Tao: not read. PC26 does not cite Tao or Sanders. A Cambridge hit "On a problem of P. Erdos" (Mathematika 20, 1973, Szemeredi) is a different paper; I found no Freiman-Lev paper at that link.
- The four renyi.hu Erdos PDFs fetched were image-only; not identified.

## 1. Status of Erdos #539
Definition: Q(A) = {a/gcd(a,b)}, h(n) = min |Q(A)| over |A| = n.
- Lower sqrt(n) << h(n): attributed to Erdos-Szemeredi in [FC] (`sq_isBigO`). Erdos [Er73] remarked that lim log h / log n "should not be too difficult" ([FC] `limit` docstring).
- Upper n^(2/3): Granville-Roesler [GR99], construction due to Freiman-Lev "as reported in [GR99]" ([PC26], [SA26]).
- Jul 2026 [PC26] Thm A.1: for n >= 2, (1+sqrt(8n-7))/2 <= h(n) <= n^(1/2) exp(C sqrt(log n)); hence lim log h / log n = 1/2. [FC] now marks `limit` as solved with value 1/2 and the n^(2/3) lower-bound and O(sqrt n) variants as false (Theta(n^(2/3)) negated).
- Bollobas-Leader: unpublished announcement of a negative answer to the n^(2/3) question (Warwick DIMAP 23 Jun 2009; Oxford 7 Feb 2012, "Positive projections"); no written bound known ([PC26], [SA26]).
- Oct 2026 [SA26] Thm 1.1: h(n) >= sqrt(n) exp(c sqrt(log n / log log n)), c = 1/16000 (so h/sqrt n -> infinity). Pham's unrefereed claim sqrt(n) exp(c (log n)^(1/3)) is cited in [SA26].
- So: the current best upper bound is n^(1/2) exp(C sqrt log n), i.e. n^(1/2+o(1)). Neither n^(2/3) nor O(sqrt n) is current.

## 2. Result by result

### 2.1 Exponent 1/2 and the twisted doubling construction (our Results 2, 3)
Ours: S_(k+1) = {(a + zN_k, b + (m-1-z)N_k)}, dimension q = 2^k, |S| = m^(2q-1), |D_+| <= (3^q-2^q) m^q; h(n) <= sqrt(n) exp(4.1 sqrt(log n)).
[PC26] Lemma A.6: S_K(F) = {(j, x + jM1, y - jM1) : 0<=j<K, x,y in F} in Z^(2d+1); |S_K| = K m^2, |D| <= q^2 + 2(K-1) r, |S_K - S_K| = (2K-1) r^2. Iterated from the planar strip B_W (Lemma A.5), exponent alpha_s = 2^(s+1)/(2^(s+2)-1) in dimension 3*2^s - 1 (Prop A.8). Depth 2^s ~ sqrt(log n) gives Thm A.1.
Comparison: the recurrence |D_(k+1)| <= |D_k|^2 + 2(m-1)|E_k| is the same as ours. Differences: we drop the separate index coordinate (dimension 2d, not 2d+1) and start from an interval rather than a planar strip, so we reach exponent d/(2d-1) in dimension d = 2^k, whereas PC26 reaches it only along 2, 5, 11, ... [SA26 notes the sequence 2/3, 4/7, 8/15 in dimensions 2, 5, 11]. We give an explicit constant 4.1; PC26 has an unspecified C. This is a dimension-efficiency tweak, not a new theorem. Classification N1.
[SA26] then optimizes: u_d >= d/(2d-1) with equality for powers of two, consistent with our dimension-2^k sets.
Validity check (the requested "WAIT" item): the Python rebuild (k, m) = (1,2),(1,3),(1,4),(1,5),(2,2),(2,3) gave |S| = m^(2q-1) with all points distinct, and |D_+| = 8, 21, 40, 65, 114, 877 against the bound (3^q-2^q)m^q = 20, 45, 80, 125, 1040, 5265. The 21 and 877 match the report's table. All coordinates are >= 0 (b + (m-1-z)N >= 0), so S lies in Z_{>=0}^q; anyway D_+ is translation invariant. `lean PosDiffBounds.lean` compiles; `#print axioms` lists only propext, Classical.choice, Quot.sound for the main theorems (hexagon: propext only). `upper_bound` states m|A| = m^(2^(k+1)) and |D| <= (3m)^(2^k), consistent with the paper. I found no error. Caveat: the exp(4.1 sqrt log n) form is paper-only, not in Lean; `card_D` gives the sharper constant. Note the bound (3^q - 2^q) vs |S| shows the exponent only tends to 1/2 as m and q grow; for fixed q the exponent is q/(2q-1) > 1/2.

### 2.2 Universal lower bound h(n) >= ceil(sqrt(2n-1)) (Result 1)
Ours: |S-S| <= |D|^2 and |S-S| >= 2n-1.
[PC26] Lemma A.3 |F-F| >= 2n-1 and F-F inside D-D (Prop A.4): h(n) >= (1+sqrt(8n-7))/2. Since 0 in D, |D-D| <= |D|^2 - |D| + 1, which gives |D|(|D|-1) >= 2n-2. This is strictly stronger (e.g. n = 12: ours 5, theirs 6). Our Lean file proves only n <= |D|^2. Result: N1 and dominated. (Lean of PC26 covers the universal lower bound.)

### 2.3 h_2(n) = Theta(n^(2/3)) (Result 4)
Upper: Freiman-Lev via [GR99]; also [PC26] Lemma A.5 and [SA26] Example 3.4. Lower: [SA26] says "The sharp planar lower bound is due to Granville and Roesler" (we could not read GR99 to confirm); [SA26] Thm 1.2 with d = 2 gives |D(F)| >= 2^(-6) |F|^(2/3). Our planar strip |B_w| = 4w^3+w^2+w+1, |D_+| = 6w^2-w+1 and the rank-block lower bound n <= (2r-1)(r^2+M-1) are independent proofs, but the statement is known. N1. (The constants 13.5^(1/3) and 4^(-2/3) are ours; I did not find sharper published constants.)
Holzman-Lev-Pinchasi [HLP08], per [SA26]: h_3(n) >= n^(3/5)/6, h_4(n) >> n^(6/11) (log n)^(-2/11). Context for fixed dimension only; paper itself unread.

### 2.4 Fixed-dimension exponent recursion (our Result 5, part of the "2D" claim set)
Ours: e_1 = 1, e_d = s/(1+s), s = min(e_a+e_b). [SA26] eq. (2): u_d = min (u_p+u_s)/(1+u_p+u_s); identical (same function of the sum), same table (2/3, 5/8, 4/7, 31/55, 26/47, 67/123, 8/15). SA26 also proves the matching lower bound in every d (Thm 5.2), which we do not have (we claim only upper bounds for d >= 3, and flagged this as open). N1, and SA26 is stronger.

### 2.5 Small n: h(n) = n for n <= 6, h(7) = 6 (Result 6)
Searched the text of [SA26] (pdftotext; no hits for h(7), hexagon, exhaustive small cases) and the [PC26] report (only h(1) = 1 appears). [FC] and issue 7456: nothing. Not found in anything I could read. Status: N2 candidate, with the caveat that GR99, HLP08 and the erdosproblems.com page were unreadable, and a seven-point example with six quotients may be folklore (a hexagon-type example). Our proof is a finite computer enumeration (extreme-ray reduction); `verify_posdiff.py` and `certs/` are not re-run here. Not formalized in Lean.

### 2.6 Lean formalization (Result 5 in the task list)
Prior: [PC26] Appendix A.2, Lean 4.29.1 with mathlib (modules Erdos539.NumberBridge, NumberLower, Base, Suspension, Iteration, Main): universal lower bound, explicit upper bounds per depth, exponent limit 1/2. [SA26]: Lean proofs of its two headline results; Kitamura repos (KitaKen1) for the limit-1/2 statement per [FC]. Ours is zero-import (no mathlib), covers dimensions 2^k only, the product rule, hexagon, and n <= h^2. Novelty is only in being self-contained. Padding Z^d into Z^(2^k) is noted but not formalized. Also: the Lean statement is about lists in Z^(2^k), not about integers a/gcd(a,b); the bridge Q(A) <-> D_+(S) is not formalized here, whereas [PC26] Lemma A.2 proves h(n) = H(n) on paper and has a NumberBridge module.

## 3. Recommended wording
"We independently obtain the n^(1/2+o(1)) upper bound for Erdos 539 by a suspension construction essentially equivalent to ProofCouncil (arXiv:2607.09474, App. A); the fixed-dimensional exponents and h_2 = Theta(n^(2/3)) are in Sarfraz-Ahmed (Zenodo 23481037) and the planar case is classical (Freiman-Lev, GR99)." Claim as new only: the exact small-n values (pending a check of GR99/HLP08) and the mathlib-free formalization.

## 4. Open caveats
Priority dates: our files are timestamped 2026-12-21, after PC26 (10 Jul 2026) and SA26 (19 Oct 2026); earlier internal rounds (Round 1, Round 2) may predate them, but this is not evidenced here. Also re-check erdosproblems.com/539 in a browser for the live status text and forum thread.
