# RECEIPT — LPI-188 Exact Z/Q Holospheric Uniqueness vs Failure Walls

- **Verdict: PASS** — all 17,132 exact Z/Q checks pass; zero floats, zero bare asserts.
- **Verifier:** `scratch/verify_lpi188_holospheric_walls.py`
- **Test 1 (Motzkin):** 13x13 rational grid min = 0, zeros exactly 4 at (±1,±1); half-Newton support {1,xy,x²y,xy²}; exact coefficient elimination forces unique Gram diag(1,-3,1,1), and SOS needs G[xy,xy]=Σc_k²≥0 vs forced -3<0; degree-2 contrast 2x²+3xy+5y² = 2(x+3y/4)² + 31y²/8 (4ac-b²=31>0).
- **Test 2 (Parallelogram):** L² defect = 0 on orth (e₁,e₂), diagonal pair, and generic rational pairs; L¹ defects 4 and -8; L^∞ defects -2 and 4; L⁴ orth defect -4+2√2, diagonal 8-4√2, and rational Q⁶ pair defect 12 (norms² 8,9,23,23).
- **Test 3 (Wall 2):** Fritz John squared ratio exactly d (radius ratio √d) for d=1..20; CRT Z/222 ≅ Z/6 × Z/37 verified bijective with c=(1,6,36) ↦ ((1,0,0),(1,6,36≡-1)).
- **CRT separation:** cyclic λ∞=36 and min_j‖jc‖₂²=1333 vs CRT-product λ∞=1 (restricted nonzero-both 6) and product min L2²=1 (restricted 39); witness cube bracket 36²=1296 ≤ 1333 ≤ 3888=3·36².
- **Test 4 (Adelic CAT(0)):** p=2: 495 quadruples, 220 triples; p=3,5: 1365 quadruples, 455 triples each; strong 4-point inequality holds (max attained twice) in 100% of cases.
- **CAT(0) midpoint:** strict negative-curvature excess in 100% of triples (p=2 min 1/128 max 6; p=3 min 1/1458 max 81/2; p=5 min 1/50 max 625/2).
- **Test 5 (Wall 3):** G=[[0,1,1],[1,0,1],[1,1,0]] has Q(1,1,1)=6>0, Q(1,-1,0)=-2<0, Q(e₁)=0 isotropic; exact spectrum {2,-1,-1} via G=J-I, signature (1,2).
- **Hodge-primitive positivity:** H=(1,1,0) gives -Q|H⊥ Gram [[2,-2],[-2,4]] det 4>0 (identity 2((a-b)²+b²)>0); H=(1,1,1) gives -Q|H⊥ = diag(2,6), strictly positive-definite.
- **R4 parity (3 modes):** `-I -B`, `-I -O -B`, `-I -B -W error` all RC=0, 0 stderr bytes, byte-identical stdout.
- **Stdout SHA-256:** `2629858b67adfa58b6b4ad6bad6b43f7217721729f48fadf00ab32b14d7e60ef`
- **R4 artifacts:** `scratch/lpi188_r4/{out,err}_-I_-B.txt`, `..._-I_-O_-B.txt`, `..._-I_-B_-W_error.txt`.
