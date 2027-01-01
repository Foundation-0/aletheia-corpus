# Three exact anomalies | Wave 2

| Sweep | Exact search size | CPU seconds¹ | Killed lead | Survivor |
|---|---|---:|---|---|
| A · Carries | 14,976 labelled maps, 47,121,984 words. Follow-up 134,217,720 words plus symbolic widths 3–75 | 3.090912 + 0.467314 + 6.721763 | Reversal count fails at width 10 | One odd cycle, logarithmic excess depth |
| B · Tensors | 262,144 binary 2×3×3 pencils, 65,536 binary 2×2×2×2 arrays, 29 nonzero orbits × 65,536 offsets, 781,444 Hankel controls | 0.976677 + 0.111252 + 0.141989 + 0.007373 | Literal 0/1 lifts miss every rank-4 failure in the four-way scan | A partial matching forces a fifth term |
| C · Strip maps | 2,580,776 branch lists screened. 349,440 follow-up maps, 245,180,976 grid points | 6.725146 + 0.949683 | 4,308 bounded-order passes insufficient for global periodicity | Unique maximizer of the period |

¹ Process times of the listed runs, excluding compilation and exploratory retries. Independent discovery here, priority unverified. Run `./verify_all.sh` for the three standalone C checks and the independent `python3 -I -B a_exact.py` extension of A.

## A · A single worst seed across 65 widths

Take a pointed cyclic binary word of length n≥3, read from its units bit. Let r be its one-step right rotation. Let C record each outgoing carry of x+r with initial carry 1, including overflow. Put
**F(x) = x + (r XOR C) mod 2ⁿ**. Write p for the largest odd integer ≤n.

**Conjecture, exact through 75.** Both constant words are fixed. All other words enter the same p-cycle containing 2ᵖ−2. Maximum first entry time is H(3)=2 and for n≥4

**H(n) = max(2⌊n/2⌋, n + ⌊log₂(n−3)⌋ − 3).**

The word 2 attains H for every n≥11 tested. The excess H−n jumps at 19, 35 and 67. A candidate mechanism is the observed seed checkpoint
$F^{2^j+j-1}(2)=2^{2^j+1}-2$ for n≥2ʲ+1. The hard part is bounding all other seeds. Interning suffix trees under a two-carry transducer showed the image of all nonconstant words first has size p at H, covering 2⁷⁶−154 inputs. The C walk independently checks through 26.

At n=8 the images of 1,2,3 are 130,4,133, excluding binary linearity and rotation equivariance. Reset the incoming carry and only two fixed cycles remain. Omit the outer addition and six fixed points remain. In the wider screen (bases 2,3,5, signed digit combinations and rotated or reversed operands), a reversal variant predicted 63 periodic words at width 10 and gave 72.

## B · The zero set decides rank

On two binary planes take the tensor product E of their nonzero alternating forms. Lift each form to an alternating form over ℤ/4 and take their product Ē. For any lift T of E let X=(T−Ē)/2 over 𝔽₂. On the two projective lines mark **(u,v) whenever X(u,u,v,v)=0**. Changing the alternating lifts leaves the marks unchanged.

**Exact finite result.** Four-factor CP rank over ℤ/4 is **5 iff the marks form a partial matching**, including the empty matching. Otherwise it is 4. Exactly 4,352 of 65,536 lifts fail at length four. These residue classes obstruct any integral four-term lift.

**Why a matching?** The crossed flattening is invertible in every case. Exhausting the 45 minimum binary decompositions reveals 36 whose lift spaces have dimension 14. They realize precisely the 18 ways to force two marks in one row or column, twice each. The other nine spaces have dimension 12 and force four marks each. No single linear constraint describes this union.

**Independent test.** For each decomposition subtract its literal sum and divide by two. Membership in the span of single-factor variations is necessary and sufficient since products of two corrections vanish modulo four. The code uses the unsigned off-diagonal form as base instead of an alternating lift. Their product difference divided by two vanishes on the paired diagonals.

The nine evaluations are independent. There are 1, 9, 18, 6 matchings of sizes 0 through 3, each with 128 preimages. A fifth term suffices because a doubled pure tensor can toggle exactly two entries in a chosen row (two distinct linear forms on the first plane, one repeated on the second). Choose two unmarked entries. This checks the upper bound independently of the obstruction count. Literal 0/1 targets alone showed only 48 rank-two and 480 rank-three failures in the four-way scan.

**Discarded controls.** For each cubic Hankel tensor and its four-way version duplicating the first index, `b_hankel.c` computes CP rank, slice rank, subrank and the gap to the largest flattening rank. All 16 inputs over 𝔽₂, 81 over 𝔽₃ and 25⁴ over ℚ (entries −12…12) reduce to splitting a quadratic or block rank. The binary pencil scan found 378 and 1,938 failed literal lifts at ranks two and three.

## C · A single kick pattern saturates the period bound

In the cyclic group of order N with chosen generator, let I be its first t residues starting at zero, t≥3. Give I arbitrary positive integer kicks h with **N>3(t−1)+max h**. On ordered pairs put T(x,y)=(y,x+h(y)) for y∈I and (y,−x−y) otherwise. Let L(a,b) count steps until (a,b)↦(b,a+h(b)) first leaves I², using integers.

**Proposed sharp law.** Every cycle has length ≤12(t−1), with equality on just one cycle exactly when **h=(3,1,…,1)**. The origin has period 1+3L(0,0). All other periods are multiples of three except gcd(3,N)−1 fixed points. Checked for t=3,…,8, every h∈{1,…,4}ᵗ and the four smallest admissible N.

**Mechanism.** T first swaps x with −x−y−h(y) on marked rows, then rotates the triple (x,y,−x−y). Draw these transpositions between rotation orbits. Clearance allows at most two marked entries except at the origin. A double mark (a,b) leads to (b,a+h(b)) or a leaf. The sum strictly increases. At the other end, seeds b<h(a) can pair only with (a,h(a)−a−b), or terminate. Hence paths, with each edge merging two rotation cycles. The singleton origin acquires L(0,0) triples.

A paired path gives 3(L+L′+2), with L≤min(2(t−a)−1,2(t−b)) by alternate increments. Unpaired paths have at most 3(L+2) points. For a=0 distinct positive seeds force the maximum only at {1,2}, hence h(0)=3. Maximal L(0,1) forces every later kick to be 1. For a≥1 equality would require a=1 and seeds {0,1}, forcing h(1)=2 and shortening L(1,1).

**Break tests.** At t=3, N=10 the kicks (1,−1,1) produce nontriple periods 4,4,8 and (1,0,1) give 22,1,2. At clearance equality t=3, N=7, h=(1,1,1) the origin returns in 13 instead of 16. The broad screen used 2–4 equal bands with signed x, slopes −2…2 and integral band shifts at grid scales 7,11,17,31.
