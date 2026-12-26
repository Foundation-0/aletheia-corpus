# Exact determinant, trace and Coulomb checks
PR https://github.com/Foundation-0/point-charges/pull/39 against main, commit 53f31fd588f194c8a2890705794df2414fa1ed87.
All 20 paths added, 0 changed or deleted, no overlap with 13 open PRs. [Exact transcript including deletion products](https://github.com/Foundation-0/point-charges/blob/53f31fd588f194c8a2890705794df2414fa1ed87/studies/exact-formal-conjectures-krawczyk/results.txt)
## Atiyah–Sutcliffe
The pinned Lean statement is independence. Mazur–Petrenko 1.2 and 1.3 give F=|D|²≥1 and F^(n−2)≥∏F(delete i).
For n=3,4,5, collinear F=1. Rational prefix F=121/100, 532594084/244140625, 419492333806144/95367431640625.
The integer triangle a=158563, b=158564 gives binary64 1−2^-52 against exact F=(632139449720469720653/632139449720469562090)²>1.
[Gauge centres](https://github.com/Foundation-0/point-charges/blob/53f31fd588f194c8a2890705794df2414fa1ed87/studies/exact-formal-conjectures-krawczyk/stationary.py) have radius 2^-44, ρ≤η<2^-24. Negative indices / dimensions and intervals for 10^9 F follow.
Triangle 2/2 [1265624999,1265625001], square 4/5 [2123160171,2123160172], tetrahedron 5/5 [2441406249,2441406251].
Pentagon 6/8 [4798127627,4798127628], square pyramid 7/8 [6922881338,6922881339], bipyramid 8/8 [6983741038,6983741039].
Collinear slice radii 2^-24, ρ≤η<1/32, indices 0/2, 0/4, 0/6. Spacings remain flat.
Fan F is the square of each fraction, in n order. At 1,000 starts 479098348209901/479098348165229, 2574697346383732872440283/2574697337498342697098900, 3453484010977905394217240693239993/3453483985438402665069862145316100.
At 500,000 starts 346354742837494/346354742835193, 5432627542988452486953713/5432627532290295103753460, 141764703902959660895479891502633/141764702971835946584517083540900.
Other winners have 10^20(F−1) in [a,a+1]. In transcript order at 1,000 starts a = 7703848429, 8572000710565, 79875953555192, 7830237, 50872453, 589940562, 287047, 66518675154, 6177024620668, 54088644060859.
At 500,000 starts a = 21228417, 1445641397972, 15604730070413, 47143, 1234146, 24911885, 8422, 667323640, 216767837007, 4877035502260.
## Open Quantum Problem 40
[Definitions and coefficients](https://github.com/Foundation-0/point-charges/blob/53f31fd588f194c8a2890705794df2414fa1ed87/studies/exact-formal-conjectures-krawczyk/BMV.md) for d=2..5, m=n+k=3..8. p=c_k/binom(m,k), E=tr exp(n log A+k log B)≤T on PD inputs.
At 2,400 trials min p/T singular and PD = 61768/61745 and 55942391/55938390. Min PD p/E ∈ [100011065274868,100011065274869]/10^14.
At 240,000 trials min p/T = 481038115469/481036921799 and 1217629319873/1217627144888. Min PD p/E ∈ [100000242377194,100000242377195]/10^14.
Long winners (c₄,T) = (4810381154690,68719560257) and (24352586397460,347893469968). Each scan certifies p−T>11/2 on 240 parameter boxes of radius 2^-64.
Rescoring 120 singular winners at s=2^-64 per scan gives min p/T = 357315541079532959229220728834392039221101569/357182490674066872290006549362886217850422273, 55700408392936860163866563166783458087508257473445380552390818198172779748700699306164231/55700270175393700256643558704528311166359626639383602166127711046445726302850484695138311.
Boundary d=2,3 t,s≥0 gives p≥T. At d=3 t=1 n=k=4, 0<s≤1 gives 1+1/10^6<p/E<1+1/150000. Binary64 loses s=2^-64 in 1+s.
## Maxwell
[Centres and indices](https://github.com/Foundation-0/point-charges/blob/53f31fd588f194c8a2890705794df2414fa1ed87/studies/exact-formal-conjectures-krawczyk/maxwell.py) use permutations of (a,b,b)/2^64, h=2^-32. Unit charges at 3eᵢ and axial sites P(t)=(t,t,t).
n=4 P(1) at 2^-10 gives exactly 9 (m₁,m₂)=(3,6), ρ≤η<2^-23. Exclusion leaves 1596+4.
n=6 P(1±1/4) at 541/131072 and P(1) at 2^-44 give exactly 29>25 (12,17), ρ≤η<2^-14. Exclusion leaves 9453+16.
N0 for n=5 belongs to Eonwoo Yoo, PALOMAR-2026-11-29-000135 v1, following Arathoon, Ball and Kvalheim.
## Reproduction
Single-thread GCC 16.2 C11 -O3, 500,000 starts / 1.266 s ≈395k/s and 240,000 trials / 0.237 s ≈1,013k/s. No GPU.
-O1 -g ASan/UBSan clean, both large and short transcripts byte-identical to -O3 and Python. Three isolated modes passed on CPython 3.12.16 and 3.14.8, peak <70 MiB.
Existing tests and all five certificate replays passed. Finite and local bounds only, exhaustive counts only for the two fixed charge configurations.
One CI query. All 5 checks QUEUED (study, verify, Juno and two CodeQL jobs). [CI snapshot target](https://github.com/Foundation-0/point-charges/pull/39/checks). Remote success unconfirmed.
