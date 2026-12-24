from pathlib import Path
p=Path('verify_muon_hodge_exact_q.py')
s=(Path('..')/p).read_text()
for old,new in [
("Exact-Q R4 Verifier for Strike 11:", "Exact rational checks for"),
("STRIKE 11 EXACT-Q R4","EXACT-Q"),
("Cayley-Polar, Strike 9","Cayley-Polar and contraction"),
("B6: Strike-9 (math0#321)","B6:"),
("B6_strike9_","B6_"),("S_st9","S_guard"),
("universal strict bound < (r-1)/r","strict bound < (r-1)/r for r >= 2, equality for r=1"),
("    Q_33_skew = mat_skew(Q_33)", """    Q_33_skew = mat_skew(Q_33)
    S, K = G_33_S, G_33_K
    S2 = mat_mul(S, S)
    mixed = mat_sub(mat_add(mat_mul(S2, K), mat_mul(K, S2)), mat_mul(mat_mul(S, K), S))
    S_cubed = mat_mul(S2, S)
    K_cubed = mat_mul(mat_mul(K, K), K)"""),
("            and Q_33_skew[1][2] == Q(-9, 50)", """            and Q_33_skew[1][2] == Q(-9, 50)
            and mixed[1][2] == Q(252, 25)
            and S_cubed[1][2] == Q(-54522, 3125)
            and K_cubed[1][2] == 0"""),
("Hodge-Muon NS/Halley keep [1,2]=0","mixed cubic 252/25, split skew 0, symmetric cube -54522/3125"),
("        if not mat_eq(RtR, mat_scale(expected_diag, mat_eye(2))):", """        R3 = cayley_rodrigues(tau, mat_scale(sig, Q_K3))
        expected3 = mat_sub(mat_eye(3), mat_scale(1 - expected_diag, P_im3))
        if not mat_eq(mat_mul(mat_T(R3), R3), expected3):
            defect_id_ok = False
        if not mat_eq(RtR, mat_scale(expected_diag, mat_eye(2))):"""),
("Exact R^T R = (1 - 4 tau^4 sig^2 (1-sig^2)/(1+tau^2)^2) I_2 verified",
 "Exact R^T R = I - c P on rank-two examples in dimensions 2 and 3"),
("            and disc == Q(1468309, 500000),", """            and disc == Q(1468309, 500000)
            # Fraction is reduced. A nonsquare denominator excludes rational
            # roots of the quadratic in x^2, hence nonzero rational fixed points.
            and 707**2 < disc.denominator < 708**2,"""),
('f"x_- in (868','f"irrational x_- in (868'),
("    # Verify fM^k(1) oscillates persistently (never settles to 1 or x_-): check k=1..8 all in (17/25, 57/50)","    # Check only the first eight iterates here."),
("fM^k(1) alternates below/above 1 inside (17/25, 57/50) indefinitely","First eight iterates in band, first five alternate around 1"),
("    # Super-linear escape","    # Escape"),
("and orb[1] == Q(701, 1000)","and orb[1] == Q(701, 1000)"),
("not all(bk > 0 for bk in B_tight),","not all(bk > 0 for bk in B_tight) and f_muon(Q(17, 25)) > Q(113, 100),"),
("cleanly rejected by Bernstein audit","rejected by direct evaluation at 17/25"),
]:
 if old not in s: raise ValueError(old)
 s=s.replace(old,new)
s='\n'.join(line for line in s.splitlines() if not any(t in line for t in ['# Wait', 'Earlier mental', 'check!)', "Let's check", "check v = ", "Apply 2 Muon NS steps + Halley", "x1^2 = (25", "condition number 25"]))+'\n'
(Path('package')/p).write_text(s)
