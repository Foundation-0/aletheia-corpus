# Portal 686 / A278847 mod p^2 and mod p^3 lift probe

Definition: M(n,r,d)=per[i^(2r)+d*j^(2r)], 1<=i,j<=n, p=2n+1 prime.
A278847 (r=1,d=1) reproduced for n=1..6; n=4 gives 620964.
Exact identity: per[a_i+d*b_j]=sum_k d^k k!(n-k)! e_{n-k}(a)e_k(b).
Validated vs Ryser (n<=11 all, n=14 selected) and vs brute force.

Block law: g=gcd(2r,p-1)/2, m=n/g. Mod p, e_k=0 iff m does not
divide k; e_{tm}=(-1)^(t(m+1)) C(g,t). So c_k=0 mod p iff m|k fails.

Mod p^2 law: nonsurviving k have v_p(c_k)>=2, so
M(d)=sum_{m|k} c_k d^k (mod p^2), exact coefficients.
For g=1: M(d)=n!(n!)^(2r)(1+d^n) (mod p^2).

Mod p^3 law (g=1): M(d)=n!(n!)^(2r)(1+d^n)
  + p^2*sum_{k=1}^{n-1} d^k k!(n-k)! E_{n-k}E_k (mod p^3),
E_k=(e_k/p) mod p. Interior terms have v_p>=2, exactly 2 iff
E_{n-k}E_k nonzero mod p (recorded per prime in cert).

d=-1: if n odd (p=3 mod 4), M(-1)=0 EXACTLY for every r
(matrix a_i-a_j is skew-symmetric; permanent vanishes).
This is stronger than a p^2 or p^3 lift. If n even, M(-1) is
the surviving sum mod p^2; v_p>=1 exceptions are listed in cert:
p=5,r=2,g=2,vp=2; p=5,r=4,g=2,vp=2; p=5,r=6,g=2,vp=2; p=5,r=8,g=2,vp=2; p=5,r=10,g=2,vp=4; p=5,r=12,g=2,vp=2; p=13,r=6,g=6,vp=6; p=13,r=12,g=6,vp=6; p=17,r=8,g=8,vp=8; p=29,r=14,g=14,vp=14; p=37,r=2,g=2,vp=1; p=37,r=4,g=2,vp=1; p=37,r=8,g=2,vp=1; p=37,r=10,g=2,vp=1; p=37,r=18,g=18,vp=18; p=41,r=20,g=20,vp=20

Wilson bridge: (n!)^2=(-1)^(n+1)(1+p(H_n-w_p)) mod p^2,
H_n=sum_{i<=n} 1/i = -2 q_p(2) mod p, w_p=Wilson quotient.
Mod p^3: A=s(1-pW2)/T, T=prod(1-p/i)=1-pH1+p^2(H1^2-H2)/2,
H2=sum 1/i^2 = 0 mod p. All verified for the 12 primes <=43.

Bernoulli bridge (r=1): sum_{i=1}^{p-1} i^(2t)=p*B_{2t} mod p^2;
pi_t=(sum_{i<=n} i^(2t))/p=B_{2t}/2+t*sum_{i<=n} i^(2t-1) mod p;
Newton: E_k=(-1)^(k-1) pi_k/k mod p for 1<=k<=n-1.
No direct proportionality E_k vs B_{2k} or B_{p-1-2k} holds;
the Newton/power-sum route above is the correct bridge.

Checks passed: 14991/14991. Cert SHA256: c082a3b50535eb9b3785c2a8c8351be7a41f74defb6a5527fd5372d105c93ef9
Verdict: PASS
