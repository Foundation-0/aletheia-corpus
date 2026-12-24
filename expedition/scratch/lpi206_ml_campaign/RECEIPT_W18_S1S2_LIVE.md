# RECEIPT — W18-S1S2 LIVE (Qwen2.5-1.5B B+I, CPU/offline/guarded, probe_w18_s1s2_radial_kronecker.py)
H1 radial/tangential KL ratio: B median 9.22e-15 PASS; I median -1.85e-14 PASS (kill gate >1/10; both medians sit at the float64 noise floor, |ratio| ~ 1e-14 << 1/10; prediction (eps/rho^2)^2 ~ 3.01e-16).
H2: actual 2-bit L27 W_down error is tangential-dominated (radial energy fraction @RTN: B 0.0025, I 0.0022); KL(c) tracks tangential Fisher-RMSNorm risk (verdicts SUPPORTS_TANGENTIAL_FISHER_MECHANISM/SUPPORTS_TANGENTIAL_FISHER_MECHANISM), reproducing the 4.87x/5.07x collapse mechanism (KL@c=1.00 = 0.617648/0.636181 = W18-A5C RTN_MAX).
H3 held-out prose KL (2-bit L27 W_down, grid 0.35-1.00):
| obj | B KL | I KL | B arith | I arith |
|---|---|---|---|---|
| RAW | 0.126903 | 0.139366 | 135 | 139 |
| ACT_DIAG | 0.123329 | 0.125367 | 138 | 140 |
| KRON_SIGMA | 0.128243 | 0.130359 | 138 | 140 |
| TANG_KRON | 0.116443 | 0.118210 | 140 | 141 |
| SHUFFLED_SIGMA_0 | 0.122603 | 0.136302 | 137 | 139 |
| SHUFFLED_SIGMA_1 | 0.148661 | 0.148863 | 138 | 139 |
| SHUFFLED_SIGMA_2 | 0.122522 | 0.132601 | 137 | 139 |
H3 gate (>=3% over best existing AND < all 3 nulls, both models): B PROMOTED (best new TANG_KRON 0.116443 vs thr 0.119630); I PROMOTED (best new TANG_KRON 0.118210 vs thr 0.121596); OVERALL PROMOTED_BOTH.
Arithmetic preservation: FP32 140/141 of 142 (matches W18-A5C: True/True); TANG_KRON 140/141.
Arithmetic/consistency checks: cached-recompute parity max|diff| 0/0; RAW=FROB_MSE rel diff 0/0; 0 bare asserts.
SHA-256 script 501db30ea9918fde... json 623a2a6fb86bb378... 3xR4 verify digest fd0c7f089cd57d6f... (identical across -I -B, -I -O -B, -I -B -W error).
Full evidence: w18_s1s2_radial_kronecker_results.json; peel: SOP27_WHY_PEEL_W18BRIDGE1_RADIAL_KRONECKER.md.
