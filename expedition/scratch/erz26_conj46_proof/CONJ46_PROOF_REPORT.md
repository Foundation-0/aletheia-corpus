# ERZ26 Conjecture 4.6 — proof-attack report (Law 4: strictly honest)

Object: B_n(t) = sum_{pi in Av_n(123,132)} t^{bdes(pi)}, bdes(pi) = |{k : pi_k > pi_{k+1}+1}|.
Claim attacked: B_n(t) log-concave for ALL n >= 1. **STATUS: PARTIAL_OBSTRUCTION — no all-n proof obtained.**
All arithmetic exact `int` (no floats, no Fraction on hot paths); 19/19 checks pass; runtime ~0.6 s.

## 1. Verified facts (finite ranges, exact)
- Binary-composition bijection Av_n(123,132) <-> {0,1}^{n-1}: verified n=1..13 by exhaustive
  composition enumeration; DP cross-checked against full permutation brute force n=1..9
  (fast avoidance test "each entry has <=1 larger entry to its right" proven equivalent to
  pattern test on ALL permutations n<=7). Word count 2^{n-1}, aggregates == B_n, first-part-1 == E_n.
- BOTH local formulas exact for every word n<=13: run formula (sum min(run,2) over runs of 1w1, minus 2)
  and neighbor formula |{j : w_j=1 and (w_{j-1}=0 or w_{j+1}=0)}| with padding 1w1.
- NEW 3-state word automaton (A,C,F) = words ending 0 / 01 / 11 (after a 0 seen), boundary runs capped 1:
  A_{n+1}=A_n+tC_n+t^2F_n+t, C_{n+1}=A_n, F_{n+1}=C_n+F_n, (A_2,C_2,F_2)=(1,0,0),
  B_n = A_n + tC_n + tF_n + 1. Per-word state weights match enumeration (n<=13); reconstruction
  matches E/D/B DP for ALL 2<=n<=250. A,C,F all log-concave for 2<=n<=250.
- E/D system: E_{n+1}=E_n+tD_n, D_{n+1}=D_n+tB_{n-1}, B_n=E_n+D_n; order-3 recurrence + GF,
  count 2^{n-1}, degree floor(2(n-1)/3) verified n<=250; B_200 coefficient sha256 matches portal687 cert.
- B_n log-concave for ALL 1<=n<=250; min margin 23 at (n,k)=(4,1). Ratio monotonicity n<=250.
- Mutual t-interlacing E_n <=_LR tD_n AND D_n <=_LR tE_n, with E_n,D_n log-concave: ALL 2<=n<=250.
- EXACT identity (checked coefficientwise, all n<=250): L_B(k) = L_E(k)+L_D(k)+J_0(E,D)_k+J_0(D,E)_k.

## 2. Exact conditional reduction (the algebra is unconditional; the premises are not proved)
Since E <=_LR tD iff J_0(E,D) >= 0 coefficientwise (and symmetrically), the identity gives:
  IF (E_n, D_n log-concave AND E_n <=_LR tD_n AND D_n <=_LR tE_n) THEN B_n log-concave.
This reduces Conjecture 4.6 to the mutual-t property for all n. That property is verified only
through n=250; NO induction closing it for all n was found. This is a reduction, not a proof.

## 3. LR truth table (exact; first counterexamples)
Requested full sandwich FAILS: B_{n-1} <=_LR D_n fails first at (n,k)=(11,1) [1771 < 1802];
D_n <=_LR E_n fails at (4,0) [2 < 3]; B_n <=_LR D_{n+1} fails at (10,1) [1771 < 1802];
D_{n+1} <=_LR E_{n+1} fails at (3,1) [2 < 3].
HOLD for all tested n: E_n <=_LR tB_{n-1}, D_n <=_LR tB_{n-1}, B_n <=_LR tB_{n-1} (n<=100);
E_{n+1} <=_LR tD_n, B_{n-1} <=_LR B_n, E_n <=_LR E_{n+1}, D_n <=_LR D_{n+1} (n<=100).
Automaton library (n<=60): F <=_LR C <=_LR A, F <=_LR B, F <=_LR B_{n-1}, B <=_LR tA, B <=_LR tC,
A <=_LR tC hold; A <=_LR tF fails at (6,2), C <=_LR B fails at (8,0). No cleaner full sandwich.

## 4. Cone-closure search (the obstruction)
Bilinear rays J_s(u,v)_k = u_k v_{k+s} - u_{k+1} v_{k+s-1}, L_u = J_0(u,u), free S_d(u) = u_k u_{k+d} >= 0;
exact expansion for M(t) = A0 + tA1 + t^2A2 (entry product P_iu Q_jv at shifts p,q -> ray J_{s+p-q}).
Bases: (E,D,B_{n-1}), (B,D,B_{n-1}), (A,C,F,1) [nonnegative], (B,C,F,1) [signed]; 1- and 2-step;
empirical signs n=2..60; backward closure capped |s|<=4 (truncation flagged, never silent).
RESULT: **no finite nonnegative cone closes inductively in any basis**: forward defects 72/80/117/226/304/977;
every backward search hits `sign_conflict` or `negative_free_S` (e.g. bcf_LB: J_{-2}(B,C) forces both
signs of J_{-1}(C,F)); all backward searches s-truncated. CLOSED_CONE_SIZE = 0.
The 3-state automaton is cleaner combinatorially but its cone does NOT close either.

## 5. Negative controls (honesty)
q-log-concavity FAILS: B_n^2 - B_{n-1}B_{n+1} coefficientwise mixed already at n=2 (neither >=0 nor <=0).
Strong q-LC fails at (a,b)=(1,1). Ultra-log-concavity fails first at (n,k)=(11,1), deficit -12.
So no stronger standard property is available to shortcut the induction.

## 6. Reproducibility
3 runs: `python3 -I -B`, `-I -O -B`, `-I -B -W error` — bit-exact parity of CONJ46_PROOF_CERT.json
(sha256 8796e78b0ac313c5486600db58344c168e7509f2f34f4ea57dbe1f2b7c18d38b) and of timestamp-normalized
stdout; 0 bare asserts (check() raises); no warnings under -W error; deterministic sort_keys JSON.
Prior-run hang root cause: unbounded backward ray closure (s -> s±1 forever) + q-LC at n=100; both bounded.

## 7. What an all-n proof would still need
A closed inductive certificate for (L_E, L_D, J_0(E,D), J_0(D,E)) — e.g. a larger state vector or
non-J ray family whose nonnegativity cone is forward-invariant — or a direct combinatorial injection
proving mutual t-interlacing for all n. Neither was found here; finite verification ends at n=250.
