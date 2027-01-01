# Independent adversarial findings (working notes)

Oracle: `verify_inference_graph_ratchet_independent.py`; initial successful run: 21,520 checks, 86 matched nulls, 0 B stderr.

## Exact attacks
- 2x2 determinant-only bypass: M=2I gives det(I-M^T M)=9>0 but defect is negative definite. Leading minor rejects.
- Spectral-only bypass: M=[[1/2,2],[0,1/2]] has eigenvalues 1/2 but M e2=(2,1/2), output norm^2=17/4. Sylvester rejects.
- Exhaustive 2x2 entries {-2,-1,-1/2,0,1/2,1,2}: 2401 cases, 73 strict safe; leading and reverse completion agree.
- Uniform diagonal integer frames [-2,2]^4: 496 invertible; one-pass=80, two-pass=248, spectral=456; 11 exact damping probes agree with certificates.
- 3x3 M=[[1/2,9/20,9/20],[0,1/2,9/20],[0,0,1/2]]: rho=1/2; every proper principal 2x2 defect block PD; leading 2x2 minor=9/25>0; full det=-13419/160000; u=(1,1,1), ||Mu||^2=249/80, input=3, gain^2=83/80. Full 3x3 determinant is mandatory.
- Dwell v=99/100, U=[[1,4/3],[0,1]], r=v^9,t=v: two-pass unsafe exactly k=4..17 in 1..64; forward-rate matched null safe 1..64. For x=v^(4k), det=(1-x)H(x)/9, H=9-16x-16x^2+16x^3+16x^4-9x^9. On 0<=x<=1/2, H'<=-16+8x-81x^8<=-12; x0=v^72<1/2 and H(x0)>0, proving safety for all k>=18.
- FALSE CLAIM: single-pass monotone phi is not norm safety. At k=1 same dwell parameters, R=(U^-1 D U) expands on u=(1,-1), ||Ru||^2>2 and det defect<0, while phi strictly decreases over 1..64. Narrow any 'monotone safe dwell' wording.
- Feedback exact M=[[5/4,1],[-1/2,1/4]], P=[[1/2,1/2],[1/2,1]], M^T P M=(13/16)P. c=-1/2, b^T P b=5/8, sqrt(rho)<10/11, universal |d|<=1 cap=121*(5/8)=605/8. Greedy worst-case-style sign alignment and matched rotation/scramble stay under cap through 512; telescoping identity checked each step. Matched unguarded g=0 same c and constant input breaches cap at step 9; wrong-sign gain also breaches.
- Graph: 5913 permutations n=1..7 round-trip with address/payload conservation. Duplicate addresses and out-of-range addresses must be rejected. Live/scratch swap is reversible but contaminates clean scratch, so slot-type invariant is independent of reversibility. shell(3)=shell(4)=2: shell-only addressing aliases; full index resolves. Exact retrieval tested at 14 horizons through 16384 with scrambled-address nulls. Arbitrary permutation witness bit lengths factorial(8), factorial(16), factorial(32): 16<45<118, so no O(1) bit witness for arbitrary permutations.

## SOP27 T1-T4 definitions from prior art
T1 exact substitution; T2 change basis/metric/measured quantity; T3 dual construction/inversion/quotient; T4 hypotheses under which remaining obstruction has proof.

## Boundary
NO_FORCED_LINK: all results are exact finite algebra. No GPU wall-clock, throughput, perplexity, accuracy, or trained-weight claim measured or implied.
