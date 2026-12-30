#!/usr/bin/env python3
"""Generate paper6 non-Glennie Lean audit JSON (auditor's own paraphrases only)."""
import json, sys

A_ = "06_octonionic_reality_lean_OctonionicReality_AlgebrasAndTime.lean"
TH = "06_octonionic_reality_lean_OctonionicReality_ThermodynamicsAndFoundations.lean"
TB = "06_octonionic_reality_lean_OctonionicReality_ThreeBodyAndAperture.lean"
IM = "06_octonionic_reality_lean_OctonionicReality_IntelligenceAndMind.lean"

rows = []
def add(f, name, line, kind, cls, para, gap=None):
    rows.append(dict(file=f, decl_name=name, line=line, kind=kind, **{"class": cls},
                     paraphrase=para, docstring_gap=gap))

# ---- AlgebrasAndTime: 36 rfl component simp lemmas
line = 58
for op, ln0 in [("zero", 58), ("one", 65), ("add", 72), ("sub", 79), ("neg", 86), ("smul", 93)]:
    for i, comp in enumerate(["d1", "d2", "d3", "x1", "x2", "x3"]):
        add(A_, f"j3_{op}_{comp}", ln0 + i, "lemma (@[simp])", "T",
            f"Coordinate {comp} of the J3(O) {op} operation equals the obvious componentwise value; closed by rfl (infrastructure).")

for name, ln, para in [
    ("oct_mul_add_right", 100, "Concrete octonion product distributes over addition on the right; coordinate ring check."),
    ("oct_mul_add_left", 103, "Concrete octonion product distributes over addition on the left; coordinate ring check."),
    ("oct_mul_sub_right", 106, "Right distributivity over subtraction for the concrete octonion product."),
    ("oct_mul_sub_left", 109, "Left distributivity over subtraction for the concrete octonion product."),
    ("oct_mul_smul_right", 112, "Real scalars pull out of the right factor of an octonion product."),
    ("oct_mul_smul_left", 115, "Real scalars pull out of the left factor of an octonion product."),
    ("oct_conj_add", 118, "Octonion conjugation is additive."),
    ("oct_conj_sub", 121, "Octonion conjugation respects subtraction."),
    ("oct_conj_smul", 124, "Octonion conjugation commutes with real scaling."),
    ("j3_mul_add_right", 127, "Jordan product on J3(O) is additive in its second argument (27-coordinate ring check)."),
    ("j3_mul_sub_right", 143, "Jordan product on J3(O) respects subtraction in its second argument."),
    ("j3_mul_smul_right", 159, "Jordan product on J3(O) is homogeneous in its second argument."),
    ("j3_mul_one_right", 175, "Identity matrix is a right unit for the J3(O) Jordan product."),
    ("j3_mul_comm", 184, "J3(O) Jordan product is commutative."),
    ("j3_mul_self", 205, "Jordan product of X with itself equals the separately defined Jordan square."),
]:
    add(A_, name, ln, "lemma", "G", para + " Infrastructure-level.", None)

add(A_, "oct_fano_associator_jacobi_and_sedenion_zd", 241, "theorem", "G",
    "Explicit basis computations: a specific Fano associator equals -2e7, a cyclic double-commutator sum equals -12e7, and an explicit Cayley-Dickson sedenion pair of norm-2 elements multiplies to zero.",
    "Minor: associator fact is imported from Common (Oct.assoc_e1_e4_e2); sedenion product uses one specific CD sign convention defined locally.")
add(A_, "cross3_cross7_metric_recovery_and_inversion", 300, "theorem", "G",
    "Trace-of-cross-product-operator forms recover the dot product in R^3 and on Im(O); cross products are even and the 3-form odd under v -> -v.",
    "'Killing-trace metric emergence' is a polynomial identity for the specific defined trace form; no uniqueness/rigidity of cross products (prop:binary_frame_rigidity) is proved.")
add(A_, "pow_nine_eq_one_of_pos", 349, "lemma (private)", "A",
    "A positive real whose ninth power is 1 equals 1.", None)
add(A_, "det_sq_eq_cube_eq_one", 353, "lemma (private)", "A",
    "A nonzero real x with x^2 = x^3 equals 1.", None)
add(A_, "aut_cross3_and_bryant_7form_force_so", 365, "theorem", "C",
    "If a 3x3 matrix satisfies M^T M = det(M) I (or a 7x7 one det(M) M^T M = I with det>0), then det M = 1 and M is orthogonal.",
    "Docstring says orientation/orthogonality are FORCED by cross-product (resp. Bryant 7-form) invariance; that implication (cofactor identity / Bryant identity) is not proved — the derived matrix relation is assumed as hypothesis; only det-scalar arithmetic is proved.")
add(A_, "cayley_triple_locks_canonical_7frame_and_counts", 399, "theorem", "G",
    "e1,e2,e4 generate the other imaginary units under x7; a linear map fixing 1,e1,e2,e4 and preserving x7 is the identity; plus decide-checked factorial/power arithmetic.",
    "Docstring's group orders |B_7|, |B_7 cap G2| = 1344, ratios 480/240 are NOT computed for any group; Lean only checks the integer products/quotients by decide. 'Logarithmic frame locking' in name only.")
add(A_, "twoform_3d_lie_vs_7d_g2_derivation", 471, "theorem", "G",
    "3D cross product satisfies the bracket (Jacobi-type) identity; an explicit operator D12 on Im(O) is nonzero, killed by the 2-form contraction, and is a derivation of x7; plus binomial arithmetic.",
    "'Kernel dimensions 0 vs 14' are just C(3,2)-3 and C(7,2)-7 by decide, not dimension computations; 'so(3) Lie isomorphism' is only the bracket identity, no isomorphism stated.")
add(A_, "quat_right_complex_vs_oct_commutant_collapse", 555, "theorem", "G",
    "Right multiplication by -e3 squares to -1 and commutes with left quaternion multiplication; any map commuting with all octonion left multiplications is scalar, so no commuting complex structure.",
    "Octonion half re-exports Common lemmas (commutant_collapse, no_commuting_complex_structure) not audited here; 'time forces complex structure'/'octonionic atemporality' is name-level interpretation.")
add(A_, "j3o_freudenthal_adjoint_and_e6_boost", 596, "theorem", "G",
    "For every X in J3(O), X times its Freudenthal adjoint equals det(X) I; an explicit one-parameter diagonal exponential rescaling preserves the cubic determinant.",
    "Relies on imported albert_j3_oct_freudenthal_cubic (ParticleTheory). 'E6(-26) boost' is one specific diagonal family; no E6 group structure is formalized.")
add(A_, "s6_beta_haar_cdf_exact", 678, "theorem", "G",
    "Defined function 1-(1-t)^{3/2}(1+3t/2) has value 0 at 0 and 1 at 1, derivative (15/4) t sqrt(1-t) on (0,1), is continuous, strictly increasing, and its derivative integrates to 1.",
    "Name/docstring claim the SO(7)-Haar pushforward of S^6 -> S^2 is Beta(2,3/2); no measure, sphere or pushforward is formalized — the CDF is just defined and its calculus properties proved.")
add(A_, "quat_order_gap_and_fiber_lyapunov", 755, "theorem", "A",
    "Squared norm of a quaternion commutator equals 4 times squared cross product of vector parts; log(b/a) <= 0 when 0<b<=a, strict if b<a.",
    "'Nested fiber restriction F_k subset F_{k-1}' and 'Lyapunov arrow of time' are not modeled: the measure ordering is a hypothesis and the conclusion is log monotonicity. 'Vanishing iff collinear' not proved.")
add(A_, "quat_lti_fourier_vs_oct_obstruction", 818, "theorem", "G",
    "Explicit map C(x)H -> M2(C) is unital, multiplicative, with two-sided inverse; quaternion right-phase exponential is a group law commuting with left mult; octonion analogue impossible; complexified octonions have zero divisors.",
    "Docstring's tensor-power isomorphisms M_{2^n}(C) and the 'MIMO-LTI Fourier convolution theorem' are not stated; octonion obstruction reduces to imported Common lemma at theta = pi/2.")

# ---- ThermodynamicsAndFoundations
add(TH, "reeb_wolf_discrete_gibbs_kl_exact", 88, "theorem", "G",
    "For finite Gibbs weights: partition function positive, Gibbs entropy = beta<E>+lnZ, KL identity and KL >= 0 (Gibbs inequality); then heat equality from assumed entropy bookkeeping.",
    "Docstring says 'non-circular derivation' of Reeb-Wolf; the system-side unitary invariance and mutual information >= 0 are hypotheses on free real numbers (no quantum states). KL >= 0 and Gibbs identities are genuinely proved.")
add(TH, "reeb_wolf_zurek_landauer_and_monoid_entropy", 170, "theorem", "C",
    "Given real-number equations defining entropies, Gibbs form, KL and I >= 0, D >= 0, and an assumed ordering of three codeword lengths, linear-arithmetic consequences follow.",
    "Every physics input (unitary invariance, Gibbs, KL >= 0, Zurek-Landauer length ordering) is a hypothesis; no Kolmogorov complexity or Landauer principle is formalized.")
add(TH, "aperture_hbar_and_heisenberg_bound", 215, "theorem", "A",
    "With l_P defined from hbar,G,c, hbar can be rewritten as c^3/(4 eta G) and (c^2/G)Phi_vac; an assumed bound dx dp >= hbar/2 is restated in the new variables.",
    "Docstring is honest that hbar and Heisenberg are inputs; name 'heisenberg_bound' is a rescaling of an assumed inequality.")
add(TH, "hall_chsh_general_upper_bound", 277, "theorem", "G",
    "For +-1 local assignments on a finite space and four weightings within total-variation D of a probability weighting, the CHSH combination is bounded by 2 + 6D.",
    None)
add(TH, "oct_bell_gram_associator_tsirelson_and_hall", 369, "theorem", "G",
    "For quaternion-sector a,b and unit imaginary octonion lam, |[a,lam,lam b]|^2 = 4|lam_perp|^2|a x b|^2; a cosine sum equals 2sqrt2; 2+6D>=2sqrt2 gives D>=(sqrt2-1)/3; explicit 4-state Hall model.",
    "'Singlet correlator -cos' and Tsirelson saturation are numeric cosine evaluations, not derived from any state/Born rule; general Tsirelson bound lives in imported ParticleTheory file; 'vanishing iff' not proved.")
add(TH, "wigner_associator_and_pbr_disjoint_fibers", 540, "theorem", "G",
    "Associator of quaternion-sector a,b with transverse w has norm^2 4|a x b|^2|w|^2; a function cannot equal two distinct values; disjointly supported densities have zero pointwise min.",
    "The PBR clauses are tautologies (single-valuedness of a function); no PBR theorem, preparation independence or epistemic-overlap measure is formalized. Associator part uses imported lemma.")
add(TH, "prefixDoubleEnc_length", 577, "lemma", "G",
    "Bit-doubling code with 2-bit terminator has length 2|x|+2.", None)
add(TH, "prefixDoubleEnc_prefix_free", 586, "lemma", "G",
    "If one codeword is a prefix of another, the source strings are equal.", None)
add(TH, "kraftTerm_fiber_le", 628, "lemma (private)", "G",
    "Sum of code weights over strings of fixed length k in any finite set is at most (1/4)(1/2)^k (injection into Fin k -> Bool).", None)
add(TH, "kraftProofWeightInf_le_pow_half_succ", 676, "theorem", "G",
    "If every string satisfying a predicate has length >= d, the tsum of its code weights is at most (1/2)^(d+1).",
    "Genuine Kraft-sum tail bound; 'proofs'/'verifier' reading is name-level (V is an arbitrary predicate on bit lists).")
add(TH, "canonicalShortlexMin_unique_weight", 742, "theorem", "T",
    "If the predicate holds exactly at one string, its tsum weight equals that string's code weight (1/2)^(2|s|+2).",
    "'Canonical shortlex-minimal verifier' is not modeled; uniqueness is the hypothesis.")
add(TH, "kraftProofWeightInf_real_d_caps", 761, "theorem", "A",
    "If 16/p < bound < 2^M and p equals (1/2)^(2d+2) [resp. <= (1/2)^(d+1)], then 2d+6 < M [resp. d+5 < M].",
    "Planck-aperture ceiling is an assumed inequality; pure power-of-two arithmetic.")
add(TH, "hubble_multishot_enclosure", 814, "theorem", "A",
    "For a hardcoded rational ratio r, r^4(1+r^2/pi)^2 lies strictly between 2^1615 and 2^1616, with derived integer threshold equivalences.",
    "Physical constants enter as fixed rationals; 'aiming ceiling' and 'derivation-length caps' interpretation is name-level.")
add(TH, "godel_tarski_chaitin_completeness_and_censorship", 947, "theorem", "A",
    "Bundle: Futamura equations from assumed s-m-n equations; prefix-free Kraft sums (finite <1/2, tsum <=1/2); an exp limit; 4-case table; counting inequality; Cantor diagonal; rational power-of-2 enclosures.",
    "MAJOR: no formal theory, provability, Godel or Tarski content. Futamura parts are direct instances of assumed s-m-n hypotheses (T-level); 'Chaitin incompressibility' is a numeric inequality with no programs/complexity; 4-way classifier is a lookup table. Kraft parts are genuine (G-level).")
add(TH, "mem_boolListsOfLen", 1224, "lemma (private)", "G",
    "The recursive enumeration of length-k bit lists contains exactly the lists of length k.", None)
add(TH, "mem_boolListsLt", 1236, "lemma (private)", "G",
    "The enumeration of bit lists shorter than D contains exactly lists of length < D.", None)
add(TH, "no_zeno_supertask_step_cap", 1251, "theorem", "A",
    "For N defined as 1+floor(2ET/(pi hbar)): if 2GE/(c^4R)<1 then N <= 1+c^2RT/(pi Phi); a rate at/above that cap forces 2GE/(c^4R) >= 1.",
    "Margolus-Levitin step count is DEFINED as the floor formula, not derived; no computation, Turing machine or supertask is modeled ('no hypercomputation' is name-level).")
add(TH, "probabilistic_majority_cylinder_uniqueness", 1309, "theorem", "A",
    "Two monotone real sequences with pointwise sum <= 1: if one exceeds 1/2 somewhere, the other stays below 1/2 everywhere, and any >1/2 crossing identifies the first.",
    "No machine, halting cylinder or probability measure on programs; 'no probabilistic hypercomputation' is not stated.")
add(TH, "computable_schedule_infinitely_many_blinded_and_kraft_below", 1367, "theorem", "C",
    "If short proofs exist eventually, provability equals bounded search; if no cutoff collapses it, infinitely many m have only long proofs; long proofs give Kraft weight < 2^(-B).",
    "'Computable schedule' and 'undecidable Sigma^0_1 set' are never formalized (D is an arbitrary function, V arbitrary); the non-collapse premise carrying the undecidability content is assumed. No Mathlib Computable/Partrec used.")
add(TH, "malament_hogarth_blueshift_horizon_collapse", 1439, "theorem", "A",
    "If beta >= c^4R/(2GE) then 2G(beta E)/(c^4R) >= 1.",
    "Single division inequality; no spacetime, Cauchy horizon or supertask modeled.")
add(TH, "add_unit_nsmul", 1459, "lemma (private)", "G",
    "A function additive on [0,1] with F(0)=0 satisfies F(n x) = n F(x) when n x <= 1.", None)
add(TH, "plancherel_dft_uniqueness_and_cubic_counterexample", 1491, "theorem", "G",
    "lambda^(d(2/p-1))=1 iff p=2 and N^(1-p/2)=1 iff p=2; a nonnegative F on [0,1] with F(x)+F(y)+F(1-x-y)=1 is additive and equals identity; a cubic fails at 1/3, 1/4.",
    "No Fourier transform, Plancherel or L^p norm is formalized: the 'p=2 uniqueness' parts are exponent arithmetic. The F = id part is a genuine functional-equation proof but the simplex conservation law is a hypothesis; 'Born rule' reading is name-level.")

# ---- ThreeBodyAndAperture
add(TB, "kepler_lrl_so4_and_three_body_break", 198, "theorem", "G",
    "Hand-coded Kepler brackets: L, LRL conserved; (x,y) components of so(4) brackets; perturbation operator T formula, det T = -2(p.r)|L|^2, invertibility, kernels, explicit witness.",
    "Brackets are hand-written defs with manually typed partial derivatives (not computed from a Poisson-bracket operator), and only one (x,y) component of each so(4) relation is checked. 'Capture impossibility' clause is trivial (a constant function keeps its sign). No three-body hardness/chaos content.")
add(TB, "sbni_orbital_capture_continuum_preimage", 320, "theorem", "T",
    "A bijection has a unique preimage; E_in>0>E_orb implies E_in-E_orb>0; the interval (-inf,t) has continuum cardinality, which equals 2^aleph0.",
    "Continuum-many capture histories needs an injective insertion map that is not supplied (docstring concedes). SBNI/capture physics absent; components are Mathlib one-liners.")
add(TB, "lyapunov_ehrenfest_aperture_horizon", 347, "theorem", "A",
    "With delta0 = sqrt(hbar L/P): L/delta0 = sqrt(S/hbar); the log-horizon rewrites as (1/2lam)ln(S/hbar) = defined ehrenfestHorizon > 0, decreasing in Phi; h/ln2 > 0.",
    "Lyapunov-Ehrenfest physics is in the definition; theorem is log/sqrt algebra.")
add(TB, "planck_aperture_portal_bounds", 440, "theorem", "C",
    "Shannon entropy <= log(card) <= assumed holographic cap; union tail bound; rate identities; 2K < R^2/l_P^2; a bit-depth bound from an assumed hit-probability inequality; throttling inequalities.",
    "Holographic bound, Margolus-Levitin rate bound and Carruthers-Nieto inequality are hypotheses; the 'Cauchy-Schwarz S^1 hit probability' is never derived (its formula appears only as an antecedent). Shannon <= log N is genuinely proved.")
add(TB, "planck_aperture_parallel_and_multishot_censorship", 734, "theorem", "A",
    "Using arctan x < x, 2K+1 <= 3K and 3/pi < 1: summed or repeated hit-probability expressions >= 1/2 imply n < 4log2(R/l_P) - 4 (+ 2log2 N).",
    "The arctan hit-probability expression is posited, not derived from any S^1 wave model; 'censorship' is interpretation.")
add(TB, "planck_aperture_portal_general_alphabet", 931, "theorem", "C",
    "An assumed bound h/ln2 <= (2E/(pi hbar)) log2 d is rewritten via Phi_vac and chained with u_sys<1 and alpha<=1.",
    "Margolus-Levitin-type rate bound is the hypothesis; conclusions are rescalings.")
add(TB, "ehrenfest_first_passage_bracket", 998, "theorem", "C",
    "From assumed two-sided exponential stretch bounds at t_hit, t_hit lies within (1/lam)log C offsets of (1/lam)ln(L/delta0), and dividing by alpha preserves this.",
    "Exponential-stretch (Lyapunov) behavior is assumed as the bracket hypothesis.")
add(TB, "ehrenfest_first_passage_exists_and_bracket", 1058, "theorem", "G",
    "For a continuous function obeying assumed exponential bracket on [0,T], IVT and compactness give a least positive hitting time with the log bracket.",
    "Real analysis (IVT + compact least element) is genuine; the dynamics (bracket) is still assumed.")
add(TB, "three_body_squeezed_ehrenfest_and_mass_ratio_caps", 1164, "theorem", "A",
    "From assumed Heisenberg, box, stretch, Compton and no-black-hole inequalities: horizon <= 2 t_coh + const, m3/m1 < R^2/(2l_P^2), bit caps, rational 2-power enclosures, e^{-i(x+2pi q)} = e^{-ix}.",
    "'3-body QBF encodings' and 'fast-forwarding' are not modeled; phase identity is periodicity of exp. All physics inputs are hypotheses.")

# ---- IntelligenceAndMind
add(IM, "finite_definitional_system_has_cycle", 53, "theorem", "G",
    "On a finite nonempty type, a relation where every vertex has an out-edge admits an edge-following walk revisiting a vertex within |V| steps.",
    "Header lists a combined theorem name that does not exist in the file (split into two). 'Definitional system' reading is name-level.")
add(IM, "acyclic_finite_definitional_system_has_primitive", 79, "theorem", "G",
    "If no edge-following walk repeats a vertex within |V| steps, some vertex has no out-edge.", None)
add(IM, "bounded_behavioral_deterministic_realization", 95, "theorem", "T",
    "If every input has an allowed response and the acceptance predicate holds for every allowed response function, then some allowed function is accepted (axiom of choice).",
    "The hypothesis already grants acceptance of every compatible function; 'bounded transcripts' are not modeled. Conclusion is just choice.")
add(IM, "self_description_pigeonhole_and_closed_finite_endstate", 117, "theorem", "G",
    "Pigeonhole: map to smaller finite type is non-injective; self-map iterates repeat within |S| steps then cycle; injecting m-bit strings forces 2^m <= |S|.",
    "Elementary pigeonhole facts; 'self-description' and 'closed region' are name-level readings.")
add(IM, "closed_sector_conditioning_collapse", 169, "theorem", "A",
    "On a finite weighted space, if Y = g(S) then conditioning on S=s and Y=g(s) equals conditioning on S=s, and S=s with Y != g(s) has weight zero.",
    "This fact is NOT connected to the SelectionModel used in the main theorem; there the analogous property is an independent structure field (func_of_S_no_shift) about an arbitrary predicate ShiftedBy.")
add(IM, "open_7d_correlate_preserves_born_marginal", 220, "theorem", "A",
    "An explicit 4-point rational table: nonnegative, sums to 1, X-marginal 1/2, law of total probability, conditionals 3/4 and 1/4 differ from 1/2.",
    "Docstring claims Y is not a function of S; there is no S in the statement. 'Born' probability is just the number 1/2; '7D' appears only in the name.")
add(IM, "intelligence_uncomputable_and_7d_origin", 298, "theorem", "C",
    "Propositional consequences: given bare Props Conscious, Intelligent, QuantumOutcome and hypotheses C1, C2, E1, arena rule, deterministic/draw systems are not conscious, closed sector excludes free will, conscious implies arena D7.",
    "MAJOR: no computability notion (no Computable/Partrec/Turing); 'uncomputable' = X factors through S, excluded by definition of free will plus hypothesis C1. E1 hypothesis differs from (is stronger than) docstring E1. Arena D7 from assumed 'D3 implies deterministic' + 2-element case split. ShiftedBy is arbitrary; IsClosedSector forces S injective, hence determinism, making clause (ii) degenerate. Born/CTD/Bell not modeled.")

out = sys.argv[1]
with open(out, "w") as fh:
    json.dump(rows, fh, indent=1, ensure_ascii=False)
from collections import Counter
c = Counter((r["file"].split("_OctonionicReality_")[1], r["class"]) for r in rows)
for k in sorted(c): print(k, c[k])
print("total", len(rows))
long = [r["decl_name"] for r in rows if len(r["paraphrase"].split()) > 30]
print("paraphrases >30 words:", long)
