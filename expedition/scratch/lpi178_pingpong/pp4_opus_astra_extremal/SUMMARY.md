# Track 1B · PASS
Suggested PR title — Prove even-row Ramsey bounds and exact 10-, 12- and 14-row results
Branch `feat/pp4-extremal-ramsey-multiplicity` at `7e9ef369610ddd38fbf349c55b5936ae073904c2`. Local only.
For $K_{2,t}$ with its two vertices on the rows, take $t\ge2$, $N=2k(2k-1)$, $K=k(k-1)$, $P=4k-2$, $nK=Nq+s$, $0\le s<N$.
For all $k\ge1,n\ge0$, $M_{2k}\ge L$ where $L=N\binom qt+s\binom q{t-1}$ plus the following correction.
Only for $n=Pu+4j+1$, $1\le j\le k-2$, add $(k\min(j,k-1-j)+[k,j\text{ both odd}])\binom{(k-1)u+j-1}{t-2}$.
Equality holds at 10 rows for $n\ge10$, 12 rows for $n\ge12$, and 14 rows for $n\ge14$ except 17, which is unresolved here.
Every rectangle minimizer in these ranges minimizes all target sizes. At $n=2k-1$, $k\ge4$, every rectangle count strictly exceeds $L$.
For ten rows at widths 0–9, rectangle minima are 0, 0, 0, 4, 8, 20, 30, 54, 72, 104. Higher minima vanish except $M_{10}(9,3)=12$.
The collaboration combined residue targets, a general cut-parity proof, a transpose obstruction and new fourteen-row seeds. The final proof advances the uniform fourteen-row range from the proposed 54 to 18.
Lean 4.36.0, `Init` only, 68 public theorems, warnings as errors, 68/68 axiom lists within `propext`, `Classical.choice`, `Quot.sound`.
Kernel receipts in `r4/final/receipt` give build 0 (66 s), `leanchecker -v` 0 (65 s) and `leanchecker --fresh -v` 0 (117 s).
Python passed all three modes with identical bytes, 22,940 construction checks, zero floats, true division or bare assertions.
SHA-256 for Lean `93b091a28836e8979233cd0f7bb6c61bbf7b038c0857e365590f75895fbaba2d`
SHA-256 for Python `72d27d9e9a69f08395f2b2457b886eba4172e7d712181b091291e409acbe047a`
SHA-256 for stdout `2bb3c62f419a33a3d0c8c246b05f16ac8fbed11340adc385e53ac319259cae82`
SHA-256 for README `7fd0815dd02b94bc11a21d22622219bd7982480beea28d02746030a044d08bbd`
SHA-256 for manifest `08e340ecdfcb90b03cc391178ed37b2657c0c8879113c491e2c95b83c9dc33f0`
SHA-256 for PR body `9b728382670923150014186d6f4671dd1b128c3066dd543bfa483b2dc494b2af`
No universal attainment, priority or world-record claim. No push or PR.
