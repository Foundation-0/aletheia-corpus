/- Reading edition
Identifies an adapted self-centralizing torus with the rational part of T. It also shows
that eigenvalues on root vectors lie in a field, using Galois fixed-field arguments over
countable subfields.
-/

import P.PureShimura.G.GaloisStableTorusAndTripleBlocks

set_option autoImplicit false
noncomputable section
namespace PureShimura2.normProduct.RealRootApproximation
open Matrix PureShimura2.LT PureShimura2.LT.A PureShimura2.Lie PureShimura2.L Complex Submodule
open Top (TriBits FrameReduction)
variable {D : Datum2} {E : TriBits} {p : FrameReduction D E} {x : Vec2 D.n ℂ} {𝔱 : RationalSubspace D.n}

theorem mem_of_fixed_by_automorphisms4 (a2 : Siegel2.F.GaloisTransitivity) (K : Subfield ℂ) (k : Countable K) {c : ℂ} (h : ∀ σ : IsIntegralAutomorph, (∀ e ∈ K, σ e = e) → σ c = c) : c ∈ K := by
  obtain ⟨-, a, b⟩ := a2 K k
  have al := a c ((Set.countable_singleton c).mono (by rintro _ ⟨σ, s, rfl⟩; exact h σ s))
  have x : ∀ i, IsAlgebraic K (![1, c] i) := Fin.forall_fin_two.2 ⟨isAlgebraic_one, al⟩
  obtain ⟨d, σ, s, -, ⟨L, _, l1, hLRel⟩, s2⟩ := b (Fin 2) ![1, c] (by simp) fun i j => (x j).mul (x i).inv
  have : d ≤ 1 := Fin.subsingleton_iff_le_one.1 ⟨fun i j => s2 i j ⟨1, one_ne_zero, funext
    (Fin.forall_fin_two.2 ⟨by simp, by simp [h _ (s _)]⟩)⟩⟩
  obtain rfl := IntermediateField.finrank_eq_one_iff.1 (le_antisymm (l1.trans this) Module.finrank_pos)
  obtain ⟨q, e⟩ := IntermediateField.mem_bot.1 (hLRel 0 1)
  exact (e.trans (div_one c) : q.1 = c) ▸ q.2
theorem mem_subfield_of_fixed (a2 : Siegel2.F.GaloisTransitivity) (cm : IsSpecialPoint E) {K : TriBits} (l : K ≤ E) {c : ℂ} (h : ∀ σ : IsIntegralAutomorph, (∀ e ∈ K, σ e = e) → σ c = c) : c ∈ K :=
  have := cm.1
  mem_of_fixed_by_automorphisms4 a2 K.toSubfield ((Module.finBasis ℚ E).equivFun.injective.comp (IntermediateField.inclusion_injective l)).countable h
theorem special_adjoin_of_integral (i : IsIntegral ℚ I) : IsSpecialPoint (IntermediateField.adjoin ℚ {I}) := by
  have m := IntermediateField.mem_adjoin_simple_self ℚ I
  refine ⟨IntermediateField.adjoin.finiteDimensional i, ⟨I, m, by simp⟩, fun σ a k => ?_⟩
  induction k using IntermediateField.adjoin_induction with
  | mem a k =>
    obtain rfl : a = I := k
    obtain e | e : σ I = I ∨ σ I = -I := sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, I_sq, map_neg, map_one])
    exacts [⟨e.symm ▸ m, by simp [e]⟩, ⟨e.symm ▸ neg_mem m, by simp [e]⟩]
  | algebraMap a => simp
  | add _ _ _ _ u v => exact ⟨map_add σ _ _ ▸ add_mem u.1 v.1, by simp only [star_add, map_add, u.2, v.2]⟩
  | inv _ _ u => exact ⟨map_inv₀ σ _ ▸ inv_mem u.1, by simp only [star_inv₀, map_inv₀, u.2]⟩
  | mul _ _ _ _ u v => exact ⟨map_mul σ _ _ ▸ mul_mem u.1 v.1, by simp only [star_mul', map_mul, u.2, v.2]⟩
theorem vecMul_eq_zero_of_orthogonal_orbit {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {𝓜 : Set (Fin r → ℤ)} {v : Fin r → ℤ} (c : eligible A) (hyPolar : Aᵀ = A)
    (ne : ∃ μ ∈ 𝓜, μ ≠ 0) (h : ∀ μ ∈ 𝓜, ∀ l, μ - A *ᵥ Pi.single l (μ l) ∈ 𝓜) (z : ∀ μ ∈ 𝓜, v ⬝ᵥ μ = 0) (l) : (v ᵥ* A) l = 0 := by
  have u := c.con {l | ∃ μ ∈ 𝓜, μ l ≠ 0} (let ⟨μ, a, b⟩ := ne; let ⟨l, d⟩ := Function.ne_iff.1 b; ⟨l, μ, a, d⟩)
    fun i ⟨μ, a, b⟩ j d => (eq_or_ne (μ j) 0).elim (fun e => ⟨_, h μ a i, by
      show μ j - A j ⬝ᵥ Pi.single i (μ i) ≠ 0
      rw [dotProduct_single, e, zero_sub, neg_ne_zero, show A j i = A i j from congrFun₂ hyPolar i j]
      exact mul_ne_zero d b⟩) fun e => ⟨μ, a, e⟩
  obtain ⟨μ, a, b⟩ := u.ge (Set.mem_univ l)
  have := z _ (h μ a l)
  rw [dotProduct_sub, z μ a, zero_sub, neg_eq_zero, dotProduct_mulVec, dotProduct_single] at this
  exact (mul_eq_zero.1 this).resolve_right b
theorem mem_torus_iff_commutes_conj_basepoint (al : p.everyAtom) : x ∈ T p ↔ ∀ σ, B D.L (S σ (permutationTags D.y₀)) x = 0 := by
  refine ⟨fun h σ => bracket_eq_zero_of_mem_torus (torus_galois_stable p σ _ (basepoint_mem_torus p)) h, fun h => mem_torus_of_commutes fun t a => ?_⟩
  let V := LinearMap.ker (dotProductEquiv ℂ _ (killingMatrix2 D.L ℂ *ᵥ B D.L t x))
  refine eq_zero_of_mulVec_eq_zero (killing_det_ne_zero D.mem) (dotProduct_eq_zero_iff.1 (all p (V := V) fun j σ y m => ?_))
  obtain ⟨q, R⟩ := exists_finite_fiber_values D.mem (bracket_mem_component p j)
  refine mem_comap.1 (R.span.trans ((span_le (p := V.comap (S σ))).2 fun y c => ?_) m)
  show (killingMatrix2 D.L ℂ *ᵥ B D.L t x) ⬝ᵥ S σ y = 0
  rw [dotProduct_comm]
  obtain ⟨i, rfl⟩ | ⟨-, v, v0, -, w⟩ := c
  · have := killing_ad_mulVec_left (L := D.L) t (S σ (coroot2 (p.P j) i)) x
    rw [← bracket_apply, bracket_eq_zero_of_mem_torus a (torus_galois_stable p σ _ (coroot_mem_torus p j i)), zero_dotProduct, eq_comm, neg_eq_zero] at this
    exact this
  obtain ⟨τ, d⟩ : ∃ τ, v ⬝ᵥ (p.P j).μ τ ≠ 0 := by_contra fun z => by
    obtain ⟨l, hlNeZero2⟩ := exists_vecMul_ne_zero (p.P j) v0
    exact hlNeZero2 (Int.cast_eq_zero.2 (vecMul_eq_zero_of_orthogonal_orbit (𝓜 := Set.range (p.P j).μ) (p.P j).isActiveSlot.1 (p.bounded_equiv_of_indep_specialization j).2.1
      (Set.exists_range_iff.2 (p.bounded_equiv_of_indep_specialization j).2.2.2) (Set.forall_mem_range.2 fun τ l => al j τ _ ⟨_, .s 0 l .z, by simp⟩)
      (Set.forall_mem_range.2 fun τ => by_contra fun d => z ⟨τ, d⟩) l))
  have e := congrArg (fun u => S σ (S τ.symm u)) (w.third_joint_of_generation_and_bounds p.cm τ)
  simp only [galoisMap_bracket, galoisMap_smul, galoisMap_symm_galoisMap] at e
  refine killing_orthogonal_of_weight_sum_ne_zero (b := 0) e ?_ ((add_zero _).trans_ne ((map_ne_zero σ).2 ((map_ne_zero τ.symm).2
    (mul_ne_zero I_ne_zero (Int.cast_ne_zero.2 d)))))
  rw [map_log_jacobian_det, bracket_eq_zero_of_mem_torus (torus_galois_stable p σ _ (torus_galois_stable p _ _ (basepoint_mem_torus p))) a, galoisMap_galoisMap, h]
  simp
theorem torus_eq_rationalPart (a2 : Siegel2.F.GaloisTransitivity) (al : p.everyAtom) (b : IsAdaptedSelfCentralizingSubspace D D.y₀ 𝔱) : 𝔱 = reindexRat (T p) :=
  have le : 𝔱 ≤ reindexRat (T p) := fun _ m => (mem_torus_iff_commutes_conj_basepoint al).2 fun σ => bracket_mem_of_complexSpan (V := ⊥) (fun u c w d => by
    rw [← rat_cast_ad_mulVec, (b.2.1 u).1 c w d]; exact castComplex_zero) (galois_mem_rationalSpan σ _ (ofReal_mem_rationalSpan_iff.2 b.1.2.2)) (cast_mem_complexSpan_iff.2 m)
  le.antisymm fun a m => (b.2.1 a).2 fun c d => (mem_centralizer_iff_commute2 a2 a).1 m c (le d)
theorem lieCenter_eq_self {c} (b : IsAdaptedSelfCentralizingSubspace D c 𝔱) : D.lieCenter 𝔱 = 𝔱 := Submodule.ext fun a =>
  mem_centralizer_iff2.trans ((b.2.1 a).trans (forall₂_congr fun x _ => by rw [ad_mul_vec_antisymm, neg_eq_zero])).symm
theorem exists_eigenvalue_in_field (a2 : Siegel2.F.GaloisTransitivity) {a} (m : a ∈ reindexRat (T p)) (j i) : ∃ l ∈ E, B D.L (A.ratVecToComplex a) ((p.P j).e i) = l • (p.P j).e i := by
  obtain ⟨l, e⟩ := (mem_torus_iff p).1 m j (.refl ℂ) i
  replace e : B D.L (A.ratVecToComplex a) ((p.P j).e i) = l • (p.P j).e i := e.symm
  refine ⟨l, mem_subfield_of_fixed a2 p.cm le_rfl fun σ s => ?_, e⟩
  have := congrArg (S σ) e
  rw [galoisMap_bracket, galois_fixes_rat_cast, galoisMap_smul, show S σ ((p.P j).e i) = (p.P j).e i from funext fun k => s _ ((degree_blockSum_ge _).hMemSmul i k), e] at this
  exact (smul_left_injective ℂ ((degree_blockSum_ge _).e0 i) this).symm
theorem le_of_span_eigen (a2 : Siegel2.F.GaloisTransitivity) {K : TriBits} (le : K ≤ E) (j i) {Γ : Set (Vec2 D.n ℚ)} (g : reindexRat (T p) ≤ span ℚ Γ) (g' : ∀ a ∈ Γ, a ∈ reindexRat (T p))
    (h : ∀ a ∈ Γ, ∀ l ∈ E, B D.L (A.ratVecToComplex a) ((p.P j).e i) = l • (p.P j).e i → l ∈ K) : E ≤ K := fun z hzMem => mem_subfield_of_fixed a2 p.cm le fun σ s => by
  have t := degree_blockSum_ge (p.P j)
  have h2 : B D.L (coroot2 (p.P j) i) ((p.P j).e i) ≠ 0 := (t.bracket_h_e_self i).trans_ne (smul_ne_zero two_ne_zero (t.e0 i))
  have ind : ∀ V : Submodule ℂ (Vec2 D.n ℂ), (∀ a ∈ Γ, A.ratVecToComplex a ∈ V) → coroot2 (p.P j) i ∈ V := fun V h =>
    degreeBlock_le_iff2.2 (fun u c => (span_le (p := reindexRat V)).2 h (g c)) ((complexSpan_rationalPart_eq a2 (torus_galois_stable p)).ge (coroot_mem_torus p j i))
  obtain ⟨a, m, l, lE, hlNeZero2, e⟩ : ∃ a ∈ Γ, ∃ l ∈ E, l ≠ 0 ∧ B D.L (A.ratVecToComplex a) ((p.P j).e i) = l • (p.P j).e i := by_contra fun z =>
    h2 (ind (LinearMap.ker ((B D.L).flip ((p.P j).e i))) fun a m => let ⟨l, lE, e⟩ := exists_eigenvalue_in_field a2 (g' a m) j i
      e.trans (smul_eq_zero_of_left (by_contra fun d => z ⟨a, m, l, lE, d, e⟩) _))
  obtain ⟨c, hc⟩ := mem_span_singleton.1 (mem_comap.1 (ind ((ℂ ∙ ((p.P j).e i, S σ ((p.P j).e i))).comap
    (((B D.L).flip ((p.P j).e i)).prod ((B D.L).flip (S σ ((p.P j).e i))))) fun a m => by
      obtain ⟨l, lE, e⟩ := exists_eigenvalue_in_field a2 (g' a m) j i
      have := congrArg (S σ) e
      rw [galoisMap_bracket, galois_fixes_rat_cast, galoisMap_smul, s l (h a m l lE e)] at this
      exact mem_comap.2 (mem_span_singleton.2 ⟨l, Prod.ext e.symm this.symm⟩)))
  have c1 : c • (p.P j).e i = B D.L (coroot2 (p.P j) i) ((p.P j).e i) := congrArg Prod.fst hc
  have c2 : c • S σ ((p.P j).e i) = B D.L (coroot2 (p.P j) i) (S σ ((p.P j).e i)) := congrArg Prod.snd hc
  have pl := ((p.bounded_equiv_of_indep_specialization j).1 σ).resolve_right fun z => smul_ne_zero (left_ne_zero_of_smul (c1.trans_ne h2)) (galoisMap_ne_zero (t.e0 i)) (c2.trans (by
    rw [bracket_antisymm, map_log_jacobian_det, show B D.L (S σ ((p.P j).e i)) ((p.P j).e i) = 0 from (z i i).1,
      show B D.L (S σ ((p.P j).e i)) ((p.P j).f i) = 0 from (z i i).2]
    simp))
  have sk : star l = -l := (fiberPerm D.mem (t := countable_algebraicClosure_rat a) (ofReal_injective2 ((ofReal_ad_mulVec _ _).trans ((bracket_eq_zero_of_mem_torus (basepoint_mem_torus p) (g' a m)).trans
    (funext fun _ => ofReal_zero.symm))))).1 (t.e0 i) e
  have hStarMem : star z ∈ E := (p.cm.2.2 powAct z hzMem).1
  have e1 := pl _ (add_mem hzMem hStarMem) (by rw [star_add, star_star, add_comm])
  have e2 := pl _ (div_mem (sub_mem hzMem hStarMem) lE) (by rw [star_div₀, star_sub, star_star, sk, div_neg, ← neg_div, neg_sub])
  rw [map_div₀, s l (h a m l lE e), div_left_inj' hlNeZero2, map_sub] at e2
  rw [map_add] at e1
  linear_combination (e1 + e2) / 2
theorem full_of_rescale {n r : ℕ} {L : LieLattice2 n} {J U} {A : Matrix (Fin r) (Fin r) ℤ} {P P' : RationalSlTwoFrame L J E A U} (F : P.IsGaloisCompatible2)
    (h : ∀ i, ∃ l : ℂ, P'.e i = l • P.e i ∧ P.f i = l • P'.f i) : P'.IsGaloisCompatible2 := fun σ => (F σ).imp_right fun z i j => by
  obtain ⟨l, a, -⟩ := h i
  obtain ⟨m, b, c⟩ := h j
  have hBeZero : B L (S σ (P.e i)) (P.e j) = 0 := (z i j).1
  have hBfZero : B L (S σ (P.e i)) (P.f j) = 0 := (z i j).2
  rw [c, map_smul, smul_eq_zero_iff_right (left_ne_zero_of_smul (b.symm.trans_ne (P'.mem j).1))] at hBfZero
  show B L (S σ (P'.e i)) (P'.e j) = 0 ∧ B L (S σ (P'.e i)) (P'.f j) = 0
  rw [a, b, galoisMap_smul, map_smul (B L), LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hBeZero, hBfZero, smul_zero, smul_zero]
  exact ⟨rfl, rfl⟩

end PureShimura2.normProduct.RealRootApproximation
