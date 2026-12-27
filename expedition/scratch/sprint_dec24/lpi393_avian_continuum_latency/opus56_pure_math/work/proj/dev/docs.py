D={
"hasDerivAt_dot":"Product rule for the dot product of two moving vectors.",
"linear_decay":"The scalar equation `y' = -a y` has only the exponential solution.",
"ism_norm_sq_const":"Heading norms are constant along every solution.",
"ism_spin_dot_heading":"`s_i . v_i` decays exactly as `exp (-eta t / chi)`.",
"ism_orthogonality_preserved":"The constraint `s_i . v_i = 0` is preserved for all times.",
"exchange_torque_sum_zero":"Symmetric weights: the exchange torques sum to zero.",
"ism_total_spin":"Symmetric weights: total spin decays exactly as `exp (-eta t / chi)`.",
"ism_total_spin_conserved":"Symmetric weights and no friction: total spin is conserved.",
"ism_energy_dissipation":"Exact dissipation law `dH/dt = -(eta / chi^2) * sum |s_i|^2`.",
"ism_energy_antitone":"The energy never increases when `eta >= 0`.",
"se3Bracket_skew":"The bracket is skew.",
"se3Bracket_jacobi":"The bracket satisfies the Jacobi identity.",
"hamField_generates_bracket":"`{F, H}` is the derivative of `F` along the Hamiltonian field of `H`.",
"lpBracket_skew":"The Lie-Poisson bracket is skew.",
"reversible_power_zero":"The reversible part does no work.",
"casimir_spin_dot_heading":"`s . v` is a Casimir: it commutes with every observable.",
"friction_symm":"The friction operator is symmetric.",
"friction_quadratic":"The friction quadratic form is a single square.",
"friction_psd":"The friction operator is positive semidefinite.",
"gradient_flow_no_rotation":"A semidefinite times a symmetric matrix has no rotating plane.",
"no_magnetic_law_from_friction":"If `v x b = -M H v` for all `v` with `M >= 0`, `H` symmetric, then `b = 0`.",
"cayley_den_pos":"The Cayley denominator is positive.",
"cayley_norm_sq":"The Cayley step preserves the heading norm exactly.",
"cayley_axis_dot":"The Cayley step preserves the component along its axis exactly.",
"underdamped_root":"Above the critical eigenvalue: common decay rate `eta/(2 chi)` and real frequency.",
"overdamped_root":"Below the critical eigenvalue every root is real: no oscillation.",
"transit_crossover":"Ballistic time `L / c` beats diffusive time `eta L^2 / J` iff `L > sqrt (J chi) / eta`.",
"omegaC_spec":"Defining equation of the crossing frequency.",
"delayChar_of_parts":"Converse of `delayChar_parts`.",
"tauCrit_nonneg":"The critical delay is nonnegative.",
"tauCrit_undamped":"Without friction the critical delay is zero.",
"delay_quadrant_free":"Below the critical delay the closed first quadrant contains no root.",
"omegaC_mono":"The crossing frequency increases with the eigenvalue.",
"re_im_ext":"Equality of complex numbers written in real and imaginary parts.",
"transfer_deriv":"The transfer factor solves `T' = -g T`.",
"green1_ratio":"The normalised kernel is the transfer factor at `|x|`.",
"transfer_add":"Semigroup law of the transfer factor.",
"loxo_det":"The diagonal lift has determinant one.",
"loxo_add":"One-parameter group law.",
"green3_defect":"Exact failure of the semigroup law in three dimensions: the factor `4 pi r s/(r+s)`.",
"loxodromic_no_inner_product":"A nonzero radial rate excludes every invariant inner product.",
"hermitian_det_minkowski":"The determinant of a Hermitian matrix is the Minkowski form.",
"knn_similarity_invariant":"Any map scaling all distances by one factor leaves the relation unchanged.",
"knn_homothety_invariant":"Invariance under `x -> alpha R x + t` with `R` a linear isometry.",
"knn_laplacian_homothety_invariant":"The unweighted graph Laplacian is therefore the same matrix.",
"closer_card_lt":"Fewer than `N - 1` points are strictly closer than any given neighbour.",
"metric_disconnects":"A fixed radius loses every edge under a large enough dilation.",
"metric_completes":"A fixed radius gives the complete graph under a small enough contraction.",
"unionRel_symm":"The union relation is symmetric.",
"mutualRel_symm":"The mutual relation is symmetric.",
"mutual_knn_restores_spin":"The mutual graph also has zero total torque.",
"cb_nonneg":"The coefficients are nonnegative.",
"cb_le_one":"The coefficients are at most one.",
"cb_convolution":"Their convolution square is the constant sequence one.",
"zonal_abs_le_one":"Zonal harmonics are bounded by one.",
"zonal_aligned":"Zonal harmonics equal one in the aligned direction.",
"geometric_tail":"Geometric tail from degree `p + 1`.",
"zonal_truncation":"Certified remainder of the order-`p` expansion.",
"multipole_point":"Certified far-field error for one source.",
"shadow_union":"The silhouette of a union is the union of the silhouettes.",
"slowCount_wave_step":"Counting step along waves.",
"slowCount_stage_step":"Counting step along stages.",
"wave_spike_bound":"Wavefront time under the rotating delay.",
}
L=open('AvianSyncPureMath.lean').read().split('\n')
import re
out=[]
for i,l in enumerate(L):
    m=re.match(r'theorem (\S+)',l)
    if m and m.group(1) in D:
        j=len(out)
        if not out[j-1].rstrip().endswith('-/'):
            out.insert(j,f"/-- {D[m.group(1)]} -/")
    out.append(l)
s='\n'.join(out)
s=s.replace("/-- iff over unit headings -/","/-- Total torque vanishes for all unit headings iff the weights are symmetric. -/")
s=s.replace("/-- iff over unit headings. -/","/-- Total torque vanishes for all unit headings iff the weights are symmetric. -/")
s=s.replace("      = fun i j => ((lineDist","      = fun i j => ((lineDist")
s=re.sub(r"\n{3,}","\n\n",s)
open('AvianSyncPureMath.lean','w').write(s)
miss=[m for m in re.findall(r"(?<!-/)\n(?:omit [^\n]*\n)?theorem (\S+)",s)]
print(miss)

# FIXDEFS
s=open('AvianSyncPureMath.lean').read()
s=s.replace("abbrev V3 :=","/-- Three-component real vectors. -/\nabbrev V3 :=",1)
s=s.replace("def field (J","/-- Exchange field `h_i = J * sum_j W_ij v_j`. -/\ndef field (J",1)
s=s.replace("structure IsISM (χ","/-- Inertial spin equations on a weighted graph, for all times. -/\nstructure IsISM (χ",1)
s=s.replace("noncomputable def energy (χ","/-- Energy; the double sum runs over ordered pairs, so each undirected edge counts twice. -/\nnoncomputable def energy (χ",1)
s=s.replace("/-- Union and mutual symmetrisations. -/\ndef unionRel","/-- Union symmetrisation: keep an edge if either end lists the other. -/\ndef unionRel",1)
s=s.replace("\ndef mutualRel","\n/-- Mutual symmetrisation: keep an edge if both ends list each other. -/\ndef mutualRel",1)
open('AvianSyncPureMath.lean','w').write(s)
