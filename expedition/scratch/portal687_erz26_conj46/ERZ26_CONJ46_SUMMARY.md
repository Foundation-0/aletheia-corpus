# ERZ26 Conjecture 4.6 probe: B_n(t;123,132) log-concavity

Definition: bdes(pi)=|{k: pi_k>pi_{k+1}+1}|; B_n=sum t^bdes over Av_n(123,132).
Brute force over all perms n<=9 matches README anchors: B_7=[2,14,31,16,1] (low-to-high),
and B_n(t;132) has constant n and degree floor((2n-2)/3) for n<=9.

## Decomposition and DP
Put max n in pi. Left block L must be decreasing (else 123 with n) and every
entry of L exceeds every entry of R=right block (else 132 via L,n,R). So
pi = (n-1,...,m+1), n, R with R an avoiding perm of {1..m}, m=|R|. n is anywhere.
E_n = first-entry=n piece. DP: B_n=1+t*sum_{m=1}^{n-2}B_m+E_n,
E_n=t*B_{n-1}+(1-t)*E_{n-1}, B0=B1=E1=1, E0=0. DP=brute for all n=1..9.
Eliminating E and prefix sums: B_n=2B_{n-1}+(t-1)B_{n-2}+t(t-1)B_{n-3} (n>=4).
GF: F=P/Q, Q=1-2x-(t-1)x^2-t(t-1)x^3, P=1-x+(1-t)x^2-(1-t)^2x^3. Verified to n=200.
Also |Av_n|=2^(n-1) and deg B_n=floor(2(n-1)/3) verified to n=200.

## Findings to n=200 / Sturm to n=30
Log-concavity c_k^2>=c_{k-1}c_{k+1}: holds=True, min margin=23 at (n,k)=[4, 1].
No counterexample to n=200. Ultra-log-concavity fails: FAILS_FIRST_AT_n=11_k=1 (cert margin -12).
Exact Fraction Sturm (squarefree part): REAL_ROOTED_N<=6; NOT_REAL_ROOTED_FROM_N=7_TO_30.
So B_n is not real-rooted from n=7 (matches README B_7 witness); that explains
why ERZ26 Conjecture 4.6 states only log-concavity. Interlacing is moot from n=7.
Auxiliary (n<=200): E_n and D_n=B_n-E_n log-concave=True; ratio c(n,k)/c(n,k-1)
nondecreasing in n=True. B_200: degree 132, constant 2, top coeff 2411.

## Proof seam status
No unconditional all-n proof is closed here; Conjecture 4.6 stays open beyond n=200.
Candidate seam: D=B-E gives positive transitions E'=E+tD, D'=D+tB_{prev}, B=E+D.
An LR-order induction on (E,D,S) (sums of log-concave LR-ordered polys stay
log-concave) is the missing step; finite evidence to 200 is in the cert.
Pure-Init Lean route: define B,E by Nat recursion on List Int, prove the
triple case-analysis decomposition, derive the two recurrences by ring,
and formalize the LR preservation lemma; n<=200 checks are decide/rfl.

Cert: ERZ26_CONJ46_CERT.json sha256=a45487343c8a73637bd5d8f6ed0e38019be8882f0b72d1fc6f53b79c32be50f1
