# P3109 Neighbors Summary (s=3,p=3109; 5 lenses)

Lens 1 (4,7): Delta_1 lifts (val 2); step depth-2 val is exactly 3 for m=1..6 (also seen at controls), cumulative val stays 2 for m=1..5 inherited from Delta_1
Lens 1 Q7 coeffs low-to-high: [0, 0, 3, 3] degree 3
Lens 1 (3,3109): Q(m)=2256*m^2+2131*m mod 3109 degree 2 predictions_checked=[7, 137, -1, -2, 2026]
Lens 2: primes 7..400 name=75 best_single={'B1_3': {'best_count': 6, 'best': '1/6*H_sixth', 'n_primes': 75}, 'B1_4': {'best_count': 4, 'best': '1*q5', 'n_primes': 75}} best_pair={'B1_3': {'best_count': 6, 'best': '-5/6*q2+-5/3*q3', 'n_primes': 75}, 'B1_4': {'best_count': 6, 'best': '-1/3*q3+3/4*H_third', 'n_primes': 75}}
Lens 2 identity H_floor(p/2)=-2q_p(2) holds on every prime tested.
Lens 2 at 3109: mod12=1 a^2+3b^2=[[53, 10]] q2=3014 q3=1882 H1036=286 B3106=1290
Lens 2 lift: B1(3,3109) mod 3109^2 = 3805416 so digit1=1224 digit2=2910
Lens 2 Q bases: rising Q(m)=2984*m+1403*m(m+1)/2 mod 3109 ; binomial Q(m)=1278*C(m,1)+1403*C(m,2) mod 3109
Lens 3: fast=direct on 44 primes; hits<=15000 {'s3': [3109], 's4': [7], 'primes_scanned': 1752}
Lens 3 hunt 15000<p<=40000: {'s3': [], 's4': [], 'primes_scanned': 2449}
Lens 3 new hits mod p^3 keys: []
Lens 4 top-bucket zeros: {'5': [], '6': [3109], '7': [], '8': []}
Lens 4 full collapse v>=1: {'5': [], '6': [], '7': [], '8': []}
Lens 4 full collapse all v: {'5': [], '6': [], '7': [], '8': []}
Lens 5: v(p-s,k)=k-1-v(s,k); P_{p-s,p}(m)=sum_k w_k (C(m+k-1-v_k,k-1-v_k)-1) (mod p), exact
Lens 5 simple forms matching counts: {'eq': 0, 'neg': 0, 'refl_m1m': 0, 'neg_refl_m1m': 0, 'refl_negm': 0, 'neg_refl_negm': 0} of 240 pairs
Lens 5 floor checks=9744 perterm=3120 padic=750
Checks total=84724 cert_sha256=474bc4eb563da4abb5078d653caae48695494c5285bfb2c8ec62c140d6c74b18
Verdict: PASS (see receipt; FAILURES must be 0 in cert)
