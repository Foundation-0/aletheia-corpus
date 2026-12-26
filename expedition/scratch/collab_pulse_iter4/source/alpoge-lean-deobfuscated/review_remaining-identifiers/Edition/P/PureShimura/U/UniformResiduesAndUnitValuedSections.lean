/- Reading edition
Shows that uniform residue control is preserved under products with homogeneous
polynomials. It also finds unit-valued bounded sections at local chart points and Galois
translates where pairs of sections are simultaneously units.
-/

import P.PureShimura.M.ModularSectionsAndPrimeFieldClosure

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Lattice3.Reduction25
open Matrix MvPowerSeries PureShimura2.MatrixGroup PureShimura2.ModPFrobenius
open PureShimura2.MatrixGroup.AuxiliaryBounds hiding X ext
open normProduct (Place2 IsBoundedIsogeny Eqv isAdaptedTripleBlock IsAdaptedSelfCentralizingSubspace queryKey ratMatrixToComplex translateWitt coprimeLevelSet inSomeLocalChart LocalAlgebraicChart Control UniformResiduesBelowDepth ResidueProductClosure commonUnitTranslate)
variable {D : Datum2} {C : D.ThetaFamilyData} {T : AuxiliaryBounds} {o : TorsionExponents T D} {m : T.termModel} {p j j' : ℕ} {A Δ : Subgroup T.G} {x : T.X} {v : Place2 p} {y : Vec2 D.n ℝ}
  {f f' : T.R}

theorem uniformResidues_mul_of_homogeneous {h h' : MvPolynomial (Fin (C.r 3)) v.V} (d : h'.IsHomogeneous j) (a : UniformResiduesBelowDepth v C h y) (b : UniformResiduesBelowDepth v C h' y) : UniformResiduesBelowDepth v C (h * h') y := by
  obtain ⟨i, a, u⟩ := a
  obtain ⟨i', b, u'⟩ := b
  have s : ∀ (ξ : _ → ℂ) (c : ℂ), MvPolynomial.aeval (fun i => ξ i * c) h' = MvPolynomial.aeval ξ h' * c ^ j := fun ξ c => by
    simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s k => ?_
    rw [← d (MvPolynomial.mem_support_iff.1 k)]
    simp [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum, mul_assoc]
  have e : v.V.valuation (C.θ 3 y i' / C.θ 3 y i) = 1 := ((v.V.valuation_le_one_iff _).2 (a.2.2.1 i')).antisymm
    ((inv_le_one₀ (v.V.valuation.pos_iff.2 (div_ne_zero b.2.1 a.2.1))).1 (by
      rw [← map_inv₀, inv_div]; exact (v.V.valuation_le_one_iff _).2 (b.2.2.1 i)))
  refine ⟨i, a, ?_⟩
  rw [map_mul, map_mul, u, one_mul, funext fun j => (div_mul_div_cancel₀ (a := C.θ 3 y j) (c := C.θ 3 y i) b.2.1).symm, s, map_mul, u', map_pow, e,
    one_pow, one_mul]
theorem exists_finite_valuation_conditions (monoElt : ∀ x, inSomeLocalChart v C (o.pr x) ↔ ∃ t : ℂˣ, m.CoordinateFamily v.V (t • x)) (K : PrimeFieldClosure2 m v.V Δ) (projectiveNumerator : m.CoordinateFamily v.V x) (hxBounded : m.CoordinatesIn AlgNumbers x) {O}
    (h : ValuationSeparates v o m A O) (a : y ∈ O) (i : inSomeLocalChart v C y) : ∃ z j, ∃ f ∈ m.B v.V A, m.CoordinateFamily v.V z ∧ o.pr z = y ∧ T.extendedDegree j f ∧ v.V.valuation (T.ev z f) = 1 ∧
      ∀ η ∈ Δ, v.V.valuation (T.ev (η • x) f) = 1 → translateWitt (o.mat η) (o.pr x) ∈ O := by
  obtain ⟨z, rfl⟩ := o.im.1.ge i.choose_spec.1
  obtain ⟨t, P⟩ := (monoElt z).1 i
  obtain ⟨j, f, b, d, u, k⟩ := h _ P ((pr_smul4 t z).symm ▸ a)
  exact ⟨_, j, f, b, P, pr_smul4 t z, d, u, fun η e w => o.eqv η x ▸ k _ (((K η e).1.2 x).2 projectiveNumerator)
    (fun i => by rw [← inv_inv η, ← ev_rho]; exact embed2 hxBounded _) w⟩
theorem exists_unit_evals_of_not_vanishes (K : PrimeFieldClosure2 m v.V Δ) (projectiveNumerator : m.CoordinateFamily v.V x) (b : f ∈ m.B v.V A) (b' : f' ∈ m.B v.V A) (d : T.extendedDegree j f) (d' : T.extendedDegree j' f')
    (h : ¬ VanishesAtPoint v.V Δ x (f * f')) : ∃ η ∈ Δ, v.V.valuation (T.ev (η • x) f) = 1 ∧ v.V.valuation (T.ev (η • x) f') = 1 := by
  by_contra! k
  refine h fun η e t u => ?_
  have P := ((K η e).1.2 x).2 projectiveNumerator
  have l := (v.V.valuation_le_one_iff _).2 (ev_mem_of_mem_boundedRing P b)
  have l' := (v.V.valuation_le_one_iff _).2 (ev_mem_of_mem_boundedRing P b')
  rw [valuation_ev_smul_of_homogeneous (degree_mul4 d d') u, map_mul, map_mul]
  exact l.eq_or_lt.elim (fun a => mul_lt_one_of_nonneg_of_lt_one_right l zero_le (l'.lt_of_ne (k η e a)))
    fun a => mul_lt_one_of_nonneg_of_lt_one_left zero_le a l'

theorem derivation_kernel_of_local_constancy (lv : F.CanonicalHeights2) : DerivationKernelReduction := by
  intro hBaseLemma hBoundedLift hLiftAux integral_subring_characterization_holds hDepthAux hProgAux progression hBranchAux coprime_similitude_spec_holds reduction_of_canonical_inputs hSmoothBranch hEtaleChart S al D c 𝔱 hModelPeriods n n0
  have M0 : 0 < 3 * n := by omega
  have hDvdMul := dvd_mul_right 3 n
  obtain ⟨T, o, m, is⟩ := expTower hBaseLemma (S.C D) M0 hDvdMul
  obtain ⟨x, rfl, hxBounded⟩ := (hProgAux _ _ _ _ o m M0 hDvdMul is).1 _ (progression D c 𝔱 hModelPeriods).1
  obtain ⟨I, -⟩ := m.theta_tangent_eq_zero_of_proportional x
  have := (progression D _ 𝔱 hModelPeriods).2.1.to_subtype
  refine splitData_mono_imp (splitData_and (reduction_of_canonical_inputs S al D _ 𝔱 _ T o m hModelPeriods M0 hDvdMul is) (hSmoothBranch S al D _ 𝔱 _ T o m hModelPeriods M0 hDvdMul is)) fun r _ hr ⟨ignoreExtra, den⟩ => ?_
  choose W _ _ _ ignoreExtra using fun U : {U | isAdaptedTripleBlock (o.pr x) 𝔱 U} => ignoreExtra U U.2 x rfl hxBounded I
  refine splitData_mono_imp (splitData_and (splitData_and (splitData_forall ignoreExtra) (splitData_and den (primeFieldClosure_eventually_of_isogeny coprime_similitude_spec_holds al M0 hDvdMul is hr))) (splitData_and (splitData_and (valData_to_split_alias (hProgAux _ _ _ _ o m M0 hDvdMul is).2)
    (valData_to_split_alias (hBranchAux _ _ _ _ o m M0 hDvdMul is).2.1)) (splitData_and (hEtaleChart S al D _ 𝔱 _ T o m hModelPeriods M0 hDvdMul is) (splitData_of_large_primes ((hBoundedLift T m m).2 x hxBounded)))))
    fun p v hp ⟨⟨ignoreExtra, den, K⟩, ⟨⟨G, monoElt, op, _, op'⟩, hDim⟩, hPrime2, projectiveNumerator⟩ => ?_
  obtain ⟨Δ, -, g, -⟩ := (hBranchAux _ _ _ _ o m M0 hDvdMul is).1 r (3 * n) ⊤
  have K₀ := K Δ fun η k => ((g η).1 k).1
  replace den := den Δ x g rfl projectiveNumerator
  have top : ∀ η ∈ Δ, PreservesSubspaceFixingCenter r (3 * n) ⊤ (o.mat η) := fun η k => ⟨(g η).1 k, fun _ _ => trivial, fun a h => by
    rw [show a = 0 from L.eq_zero_of_ad_eq_zero D.mem (ext_iff_mulVec.2 fun z => by rw [L.ad_mul_vec_antisymm, L.mem_centralizer_iff2.1 h z trivial, neg_zero, zero_mulVec]), mulVec_zero]⟩
  have out : ∀ {U} {Q : SquareMatrix D.n ℚ → Prop}, (∃ α, PreservesSubspaceFixingCenter r (3 * n) U α ∧ Q α) → ∃ j α, IsBoundedIsogeny D D (r ^ j) α ∧ Eqv r (3 * n) α 1 ∧ (∀ x ∈ U, α *ᵥ x ∈ U) ∧
      (∀ a, (∀ x ∈ U, ad D.L ℚ a *ᵥ x = 0) → α *ᵥ a = a) ∧ Q α := fun ⟨α, ⟨⟨⟨j, a⟩, b⟩, c, d⟩, e⟩ =>
    ⟨j, α, a, b, c, fun z h => d z (L.mem_centralizer_iff2.2 fun x k => by rw [L.ad_mul_vec_antisymm, h x k, neg_zero]), e⟩
  have two : ∀ U, isAdaptedTripleBlock (o.pr x) 𝔱 U → ∀ A, logT m A → m.EtaleIdentityChart v.V A → ∀ O O', ValuationSeparates v o m A O → ValuationSeparates v o m A O' → (∃ y ∈ D.subspaceSlice U (o.pr x), y ∈ O) →
      (∃ y ∈ D.subspaceSlice U (o.pr x), y ∈ O') → ∃ α, PreservesSubspaceFixingCenter r (3 * n) U α ∧ translateWitt α (o.pr x) ∈ O ∧ translateWitt α (o.pr x) ∈ O' := by
    rintro U rk A l e O O' h h' ⟨y, w, a⟩ ⟨y', w', a'⟩
    obtain ⟨-, Δ, -, g⟩ := (hBranchAux _ _ _ _ o m M0 hDvdMul is).1 r (3 * n) U
    have K := K Δ fun η k => ((g η).1 k).1.1
    obtain ⟨z, j, f, b, P, rfl, d, u, k⟩ := exists_finite_valuation_conditions monoElt K projectiveNumerator hxBounded h a ((ignoreExtra ⟨U, rk⟩).1 _ w)
    obtain ⟨z', j', f', b', P', rfl, d', u', k'⟩ := exists_finite_valuation_conditions monoElt K projectiveNumerator hxBounded h' a' ((ignoreExtra ⟨U, rk⟩).1 _ w')
    obtain ⟨η, s, t, t'⟩ := exists_unit_evals_of_not_vanishes K projectiveNumerator b b' d d' fun t => by
      have i := (hLiftAux T m _ p G A l.1 l.2.1 e).1
      obtain ⟨_, rfl | rfl, q, -⟩ := (ignoreExtra ⟨U, rk⟩).2 Δ j j' g f (energy_bound bot_le b) f' (energy_bound bot_le b') d d' (fun y I τ c => ⟨i y I τ c f b, i y I τ c f' b'⟩) t
      exacts [u.not_lt (q z P w), u'.not_lt (q z' P' w')]
    exact ⟨_, (g η).1 s, k η s t, k' η s t'⟩
  refine ⟨⟨fun k h h' d d' ⟨y, _, a⟩ ⟨y', _, a'⟩ => out ?_, fun U rk => ⟨fun k h h' d d' a a' => out ?_, (ignoreExtra ⟨U, rk⟩).1⟩⟩,
    fun M cp U u i f f' b b' e a a' => out ?_⟩
  · obtain ⟨z, j, f, b, P, rfl, c, u, k⟩ := exists_finite_valuation_conditions monoElt K₀ projectiveNumerator hxBounded (op k h d) a (a.imp fun _ => And.left)
    obtain ⟨z', j', f', b', P', rfl, c', u', k'⟩ := exists_finite_valuation_conditions monoElt K₀ projectiveNumerator hxBounded (op _ h' d') a' (a'.imp fun _ => And.left)
    obtain ⟨η, s, t, t'⟩ := exists_unit_evals_of_not_vanishes K₀ projectiveNumerator b b' c c' fun t => by
      have n : ∀ f (b : f ∈ m.B v.V m.Γ) z, m.CoordinateFamily v.V z → ⟨f, (integral_subring_characterization_holds T m _ p G).1.le b⟩ ∈ m.toFamily2 v.V ⊤ → v.V.valuation (T.ev z f) < 1 := fun f b z P s =>
        (hDepthAux T m _ p G).1 f (energy_bound bot_le b) (fun w W => (W _).2.2 s) z P
      obtain ⟨_, _, _, _, hPrime⟩ := G.2
      exact (hPrime.paired_common_condition_proof.mem_or_mem (den (⟨f, _⟩ * ⟨f', _⟩) t)).elim (fun s => u.not_lt (n f b z P s)) fun s => u'.not_lt (n f' b' z' P' s)
    exact ⟨_, top η s, uniformResidues_mul_of_homogeneous d' (k η s t) (k' η s t')⟩
  · obtain ⟨A, i, l, -⟩ := hDim 1 0 (Nat.coprime_one_left p)
    have w : ∀ O, ValuationSeparates v o m m.Γ O → ValuationSeparates v o m A O := fun O h x P a => (h x P a).imp fun _ => .imp fun _ => .imp_left (energy_bound l.2.1)
    exact (two U rk A l (hPrime2 1 0 A (Nat.coprime_one_left p) i) _ _ (w _ (op k h d)) (w _ (op k h' d')) a a').imp fun _ t => ⟨t.1, uniformResidues_mul_of_homogeneous d' t.2.1 t.2.2⟩
  obtain ⟨A, s, l, -⟩ := hDim M 0 cp
  have E := hPrime2 M 0 A cp s
  have op := (op' M 0 A cp s E).2.2 i
  obtain rfl | rk := u
  · obtain rfl := e rfl
    obtain ⟨y, -, a⟩ := a
    obtain ⟨z, j, f, b, P, rfl, c, u, k⟩ := exists_finite_valuation_conditions monoElt K₀ projectiveNumerator hxBounded (op _ b) a ⟨i, a.1⟩
    obtain ⟨η, s, t, -⟩ := exists_unit_evals_of_not_vanishes K₀ projectiveNumerator b b c c fun t => by
      have b := energy_bound bot_le (mul_mem b b)
      have := (hDepthAux T m _ p G).1 _ b (((hDepthAux T m _ p G).2 Δ x K₀ (grading_degree_le_of_relation lv is g) projectiveNumerator den).1 _ b t) z P
      simp [u] at this
    exact ⟨_, top η s, (k η s t).1, by rw [map_mul, (k η s t).2, one_mul]⟩
  · exact (two U rk A l E _ _ (op f b) (op f' b') a a').imp fun _ t => ⟨t.1, t.2.1.1, by rw [map_mul, t.2.1.2, t.2.2.2, one_mul]⟩

end PureShimura2.Lattice3.Reduction25
