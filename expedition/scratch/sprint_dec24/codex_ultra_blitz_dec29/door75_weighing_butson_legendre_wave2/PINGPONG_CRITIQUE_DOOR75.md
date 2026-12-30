# Ping-pong critique: Door 75 weighing wave 2

Adversarial review of `DOOR75_WEIGHING_BUTSON_LEGENDRE_WAVE2_REPORT.md` before shipping. Not for commit.

## 1. The SS-2024-0379 Kharaghani array correction

**Claim under review.** For the eight-block array displayed in Lemma 2 of SS-2024-0379, commuting blocks plus complementary periodic autocorrelation (PAF) do not suffice; the exact condition is aggregate amicability D = 0, where D = sum over r of (A_{2r-1} A_{2r}^T - A_{2r} A_{2r-1}^T). The off-diagonal blocks at (1,2), (3,4), (5,6), (7,8) equal -D, their transposes sit at the reverse positions, and everything else off-diagonal is zero.

**Independent re-derivation (done in this review).** With words A_1 = I (circulant of [1,0,0]), A_2 = P (circulant of [0,1,0], P(0,1)=1), A_3..A_8 = 0 at m = 3:

- Commutation holds: all circulants commute pairwise.
- PAF sum is (2,0,0): shift 0 gives 1+1 = 2, nonzero shifts give 0. Checked entry by entry.
- D = I P^T - P I^T = P^T - P, so the (1,2) block is -D = P - P^T, which has a 1 at (0,1). The Gram matrix therefore has a nonzero off-diagonal entry and the array is not a weighing matrix.

The counterexample is arithmetically airtight, and it is checked in three independent places that agree: the Lean declarations `Counterexample.off_diagonal` / `Counterexample.fails`, the Python verifier's `counterexample()` (which asserts the (2,0,0) correlation, the unit off-diagonal dot, and Gram rejection), and the defect() test applied to all 99 K records. Two independent transcriptions of the block pattern (Lean and Python) producing the same residual structure is good evidence the displayed ordering was read correctly.

**Residual risk, not yet closed.** Airtight as a counterexample to *sufficiency of commutation + PAF*. Whether it is an *error* in the paper depends on Lemma 2's exact stated hypothesis list on page 18 of the PDF. If the lemma already assumes pairwise amicability or extra structure, our result is a clarification, not a correction. Before any upstream note is sent, re-read the lemma statement verbatim from the PDF and quote it.

**Upstream note: yes, log an erratum candidate.** Phrase it as a polite clarification request with the concrete m = 3 counterexample attached, not as an accusation. The paired-hole family (U,S,V,S,C,D0,E,F with U(1)=V(-1)=0) that produces weights 171, 173, 175, 179 at order 184 is exactly the kind of construction the corrected condition enables, so the note has practical value for the author.

One logical boundary worth keeping explicit in any writeup: D = 0 is necessary and sufficient *once the correlation test passes* (the diagonal blocks are the sum of the eight Grams and equal wI only under the PAF condition). The report states this conditioning correctly; do not let a summary drop it.

## 2. Follow-up targets for the same mechanism

The eight-block Kharaghani mechanism requires n = 8m; the four-block Golay/GS and padding mechanisms require n = 4m. Against the 46 residual candidates in `frontier/residual.csv` (164: six odd weights; 172: weight 167; 188: 39 weights):

- **188, 196, 204, 212, 220, 228, 236, 244 are 4m with m odd (47, 49, 51, 53, 55, 57, 59, 61).** The eight-block K array cannot apply at these orders at all. They fall only to the four-block GS/padding route, where this wave already records real obstructions: common signed multipliers excluded at 4m-5 and restricted at 4m-4 for m = 41, 43, 47, and no dihedral or quaternion block group of the required size at prime or odd m. Expect hard slog, not immediate falls.
- **200 = 8*25 is K-compatible but already covered** by the later nakanoh inventory; 196 = 4*49 likewise. No gap there despite the structural fit.
- **The immediate K targets are 208 (m=26), 224 (m=28), 240 (m=30), and in 260..300: 264 (m=33), 280 (m=35), 296 (m=37).** These are unrated (no public by-weight comparison located beyond 200), so the genuine prerequisite is building the baseline (direct sums, doubling, skew Hadamard n-1) before any gap claim means anything.
- **Parity caveat that gates "immediately":** the paired-hole search transferred cleanly at m = 23 (odd). For even m the negation map i -> -i has two fixed points (0 and m/2), which changes the mod-4 hole accounting that the hinge/split search relies on. Odd-m targets (264, 280, 296) transfer most directly; even-m targets (208, 224, 240) need the congruences re-derived first. Treat "immediate" as true only for odd m.
- **Butson gaps and the nine residual Legendre lengths (115, 145, 159, 161, 169, 175, 177, 185, 187) are a different mechanism** (cyclotomic determinant exclusions; compression/lift pair searches). The corrected amicability condition does not apply to them. Do not bundle them into a Kharaghani follow-up proposal.

Recommendation for the follow-up search: odd-m K targets 264, 280, 296 first, then even-m 208, 224, 240 after re-deriving the hole parity; four-block orders only with new ideas beyond the recorded multiplier obstructions.

## 3. Hygiene, Lean and replay edge cases

Found and confirmed resolved in the source tree:

1. **PAF-preserving rotation mutation.** The verifier rotates word U by one position, which preserves weight, row sums and every autocorrelation but breaks D = 0. All 99 such mutations are rejected via full Gram expansion. This is the single most important test in the suite because it exercises exactly the corrected condition; a PAF-only verifier would pass these. Present and 100% rejected.
2. **No bare asserts.** `run_r4_all.py` walks the AST of every .py file and fails on any `ast.Assert`; all rejections go through `require` raising ValueError. Confirmed by the audit running clean.
3. **Replay determinism under concurrency.** The three interpreter modes run in a ThreadPoolExecutor and receipts are compared byte-wise; each program must also produce empty stderr and a trailing newline. Any mode-dependent output (hash ordering, warnings) would break the equality and fail the run.
4. **Pinned inputs.** SHA-256 of `results/summary.csv` is hardcoded in the verifier; `frontier/comparison.csv` and `frontier/public.txt` are pinned in the runner audit. JSON records reject duplicate keys, symlinks and out-of-directory paths.
5. **Lean boundary, stated openly.** The .lean file proves the identities generically with a single `import Init` and no sorry/admit/axiom/native_decide/unsafe; certificate instantiation is verified in Python integer arithmetic, not inside Lean. The report says so explicitly. Keep that sentence in the shipped REPORT.md; it is the honest boundary of the formalization. leanchecker --fresh still to be run in the staging copy.
6. **Dual code path at m = 45.** `shifts()` special-cases the C3 x C3 x C5 group development (little-endian noncyclic coordinates) used by the order-180 GS records, and the verifier cross-checks those records against the `group/n*_hits` development data. Subtle but covered.
7. **Staging hygiene for the PR.** Source SHA256SUMS (244 entries, all OK) includes the two search logs and the report under its old name. In the staged copy: exclude all .log files, the critique file and any __pycache__; rename the report to REPORT.md; regenerate SHA256SUMS over the tracked files only. No dead local links exist in any .md (checked all relative link targets resolve).

No unresolved blocker found. Ship it.