PASS [P1_reynolds_C4_zero_loss_strict_jensen] <Z,M>=-4 invariant; L1 2/15->4/27, L2^2 2/369->4/729, Linf 1/27
PASS [P1_reynolds_C5_collapses_fan_dual] <Z,M>=-55/81; L1 11/96->55/468 (=5*Linf=11/468), L2^2 121/43848->605/219024
PASS [P1_reynolds_K33M_equalizes_blocks] <Z,M>=-4/15; diag(Z_bar) uniform=52/45, L1=2/15, Linf=1/45
PASS [P2_holder_C4_exact_and_97p1pct] C_4(3/4): L1=1/6, Linf=1/24, L2^2=1/144; pure-Q proof Linf/gap > 971/1000
PASS [P2_holder_C5_exact_and_96p6pct] C_5(5/6): L1=11/96 (Reynolds 55/468), Linf=11/468; pure-Q proof Linf/gap > 966/1000
PASS [P2_holder_K33M_exact_and_98p1pct] K33\M(3/5): L1_cross=2/15, Linf_cross=1/45; pure-Q proof Linf/gap > 981/1000
PASS [P2_same_Z_recovers_exact_2SAT_k3] Same Z_curl at r=1: <Z,I+H>=-12, L1/2 = 3 == exact k*=3!
PASS [NC1_chirality_blind_to_conic_reynolds] SL_4 non-convex (det(avg)=0); Reynolds(V_4)=0 kills group; PD cone G=I+J blind to det(tau)=-1
PASS [NC2a_K5_LP_strict_integrality_gap] K_5 vertex cover: exact quotient-LP opt=5/2 < IP*=4 (gap 3/2 invisible to edge-LP duals)
PASS [NC2b_C5_SDP_elliptope_integrality_gap] Rational rank-3 X in E_5 gives k_SDP=1/2 < k*_int=1 (m copies: gap >= m/2 blind to ALL #29 PSD duals!)
PASS [NC3_multimodal_double_well_convex_erasure] U(+-1)=0, U(0)=1, U''(0)=-4; convex hull U**=0 on [-1,1] erases dynamical barrier completely
PASS [FAULT1_non_automorphism_breaks_M] unsigned shift breaks M_c4 invariance
PASS [FAULT2_C4_overstated_97p2pct_refuted] Linf/gap < 972/1000 proven rationally (brackets exact 97.1%-97.2%)
PASS [FAULT3_K33M_overstated_98p2pct_refuted] Linf/gap < 982/1000 proven rationally (brackets exact 98.1%-98.2%)
PASS [FAULT4_PSD_dual_cannot_refute_feasible_X] <Z_c5, X_c5_psd>=23/81 > 0 (soundness blocks false refutation)
PASS [FAULT5_indefinite_Z_rejected] non-PSD Z gives fake <Z,X>=-7/5 < 0 on valid PSD X, caught by is_psd_exact
PASS [FAULT6_chord_leak_rejected] Z=11^T leaks onto unobserved chords (0,2),(1,3)
PASS [FAULT7_A5_convex_avg_loses_invertibility] 1/2*(I + V_4((01)(23))) has det=0 despite both summands in SL_4(Q)!
TOTAL_CHECKS=18 PASSED=18 FAILED=0 FAULTS_CAUGHT=7/7
