/- Reading edition
Collects closure properties of automorphism matrices under products, inverses and ring
maps, and combines them with polynomial approximation data to produce a unit intertwining
a projected representation.
-/

import P.PureShimura.S.ScalarExtensionOfProjectionCommutation
import P.PureShimura.L.LieDomainTransportUnderIsomorphism
set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5.ProjectionAlgebra
open Matrix Filter Topology PureShimura2.L Polynomial
variable {D : Datum2} {K : Type} [CommRing K] {g h p r r' η : SquareMatrix D.n K}

theorem exists_nhds_list_prod_mem {M : Type} [Monoid M] [TopologicalSpace M] [ContinuousMul M] (m : ℕ) : ∀ O₁ ∈ 𝓝 (1 : M), ∃ O ∈ 𝓝 (1 : M),
    ∀ w : List M, (∀ x ∈ w, x ∈ O) → w.length ≤ m → w.prod ∈ O₁ := by
  induction m with
  | zero => exact fun O h => ⟨O, h, fun w _ l => by rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 l)]; exact mem_of_mem_nhds h⟩
  | succ m ih =>
    intro O₁ h
    obtain ⟨V, v1, v2⟩ := exists_nhds_one_split h
    obtain ⟨O, hMem63, hMatch2⟩ := ih V v1
    refine ⟨V ∩ O, inter_mem v1 hMem63, fun w a l => ?_⟩
    cases w with
    | nil => exact mem_of_mem_nhds h
    | cons x w => exact v2 _ (a x List.mem_cons_self).1 _ (hMatch2 w (fun y hy => (a y (List.mem_cons_of_mem _ hy)).2) (Nat.le_of_succ_le_succ l))
theorem hTLeL (a : SquareMatrix D.n ℝ) : Tendsto (fun b => a * b) (𝓝 1) (𝓝 a) := (continuous_const.mul continuous_id).tendsto' 1 _ (mul_one _)
theorem isUnit_of_isAutomorphism (a : N.isAutomorphismMatrix D g) : IsUnit g := (isUnit_iff_isUnit_det _).2 a.1
theorem mul_mem6 (a : N.isAutomorphismMatrix D g) (b : N.isAutomorphismMatrix D h) : N.isAutomorphismMatrix D (g * h) := ⟨by rw [det_mul]; exact a.1.mul b.1, harm.mul a.2 b.2⟩
theorem inv_mem2 (a : N.isAutomorphismMatrix D g) : N.isAutomorphismMatrix D g⁻¹ := ⟨isUnit_nonsing_inv_det _ a.1, fun x => (isUnit_of_isAutomorphism a).mul_left_cancel (by
  rw [mul_nonsing_inv_cancel_left _ _ a.1, ← mul_assoc, a.2, mulVec_mulVec, mul_nonsing_inv _ a.1, one_mulVec,
    mul_nonsing_inv_cancel_right _ _ a.1])⟩
theorem inv_commute_of_commute (a : N.isAutomorphismMatrix D g) (e : g * p = p * g) : g⁻¹ * p = p * g⁻¹ := (isUnit_of_isAutomorphism a).mul_left_cancel (by
  rw [mul_nonsing_inv_cancel_left _ _ a.1, ← mul_assoc, e, mul_nonsing_inv_cancel_right _ _ a.1])
theorem mapMatrix_mem {S : Type} [CommRing S] (f : K →+* S) (a : N.isAutomorphismMatrix D g) : N.isAutomorphismMatrix D (f.mapMatrix g) :=
  ⟨(isUnit_iff_isUnit_det _).1 ((isUnit_of_isAutomorphism a).map _), top (LinearMap.eqLocus (LinearMap.mulLeft S _ ∘ₗ adLinear D.L S)
    (LinearMap.mulRight S _ ∘ₗ adLinear D.L S ∘ₗ mulVecLin _)) f fun x => by
      show f.mapMatrix g * ad D.L S (f ∘ x) = ad D.L S (f.mapMatrix g *ᵥ (f ∘ x)) * f.mapMatrix g
      rw [mapMatrix_mulVec_comp, ← ad_map_ringHom, ← ad_map_ringHom, ← map_mul, a.2, map_mul]⟩
theorem isAutomorphism_of_arithmetic (el : SpecialPointStructure2) {g : SquareMatrix D.n ℚ} (a : padicGL D g) : N.isAutomorphismMatrix D g := ⟨Ne.isUnit fun z => ((el D).2.1 g a).2.1.1.1.ne_zero
  (((Rat.castHom ℝ).map_det g).symm.trans (by rw [z, map_zero])), a.1.2.2.1⟩
variable [Algebra ℚ K] {α : SquareMatrix D.n ℚ} {x : Vec2 D.n ℚ} {x' : Vec2 D.n K}
theorem conj_mul_aeval_of_conj (h0 : η * p = p * η) (pp : p * p = p) (c : p * r = r * p) (c' : p * r' = r' * p) (h : η * (p * r) = p * r' * η) (P : ℚ[X]) :
    η * (p * aeval r P) = p * aeval r' P * η := right_base_of_compatible_forms (LinearMap.mulLeft K η) (LinearMap.mulRight K η) (fun m => by
  have k : ∀ {r : SquareMatrix D.n K} d, p * r = r * p → p * (r * d) = p * r * (p * d) := fun d c => by
    rw [← mul_assoc (p * _), mul_assoc p _ p, ← c, ← mul_assoc p p, pp, mul_assoc]
  show η * _ = _ * η
  induction m with
  | zero => rw [pow_zero, pow_zero, mul_one, h0]
  | succ m ih => rw [pow_succ', pow_succ', k _ c, k _ c', ← mul_assoc, h, mul_assoc, ih, ← mul_assoc]) P
def AdPolynomialCompatible (p : SquareMatrix D.n K) (α : SquareMatrix D.n ℚ) (x : Vec2 D.n ℚ) (r : SquareMatrix D.n K) (x' : Vec2 D.n K) : Prop := ∀ P : ℚ[X],
  (α = aeval (ad D.L ℚ x) P → r = p * aeval (ad D.L K x') P) ∧ (ad D.L ℚ x = aeval α P → p * ad D.L K x' = p * aeval r P)
theorem AdPolynomialCompatible.conj (ce : IsAdCompatible p) (a : N.isAutomorphismMatrix D η) (h0 : η * p = p * η) (c : p * r = r * p) (c' : p * r' = r' * p) (e : r' * η = η * r)
    (h : AdPolynomialCompatible p α x r x') : AdPolynomialCompatible p α x r' (η *ᵥ x') := fun P =>
  have k : η * (p * ad D.L K x') = p * ad D.L K (η *ᵥ x') * η := by rw [← mul_assoc, h0, mul_assoc, a.2, mul_assoc]
  ⟨fun q => (isUnit_of_isAutomorphism a).mul_right_cancel (by
    rw [e, (h P).1 q, conj_mul_aeval_of_conj h0 ce.id (ce.stabilizer_proj_eq_of_cond_indep (ad_mem_adjoin _)) (ce.stabilizer_proj_eq_of_cond_indep (ad_mem_adjoin _)) k]), fun q => (isUnit_of_isAutomorphism a).mul_right_cancel (by
    rw [← k, (h P).2 q, conj_mul_aeval_of_conj h0 ce.id c c' (by rw [← mul_assoc, h0, mul_assoc, ← e, mul_assoc])])⟩
theorem AdPolynomialCompatible.self (ce : IsAdCompatible p) (c : p * ratMatrixMap K α = ratMatrixMap K α * p) : AdPolynomialCompatible p α x (p * ratMatrixMap K α) (algebraMap ℚ K ∘ x) := fun P =>
  ⟨fun q => by rw [← ratMap_ad_eq_ad_map, aeval_algHom_apply, ← q], fun q => by
    have := conj_mul_aeval_of_conj (η := 1) (r' := p * ratMatrixMap K α) (by simp) ce.id c (by rw [mul_assoc, ← c]) (by
      rw [one_mul, mul_one, ← mul_assoc, ce.id]) P
    rwa [one_mul, mul_one, aeval_algHom_apply, ← q, ratMap_ad_eq_ad_map] at this⟩

theorem exists_unit_intertwining_projection (el : SpecialPointStructure2) (slotDegree : LiftingStatement3) (fx : CommutationCriterion) {F : Type} [Field F] [Algebra ℚ F] [Algebra F K] {π : SquareMatrix D.n F} {V c U}
    (t : D.IsMinimalLie V D.y₀) (s : D.subspaceSlice V D.y₀ = D.X) (ce : IsAdCompatible π)
    (hFlatRep : ∀ x, π *ᵥ x ∈ Submodule.span F ((algebraMap ℚ F ∘ ·) '' (V : Set (Vec2 D.n ℚ)))) (cm : D.IsSpecialPoint c) (hU : U ∈ 𝓝[D.X] c)
    (hp : p = π.map (algebraMap F K)) (gp : ∀ g, padicGL D g → ratMatrixMap K g * p = p * ratMatrixMap K g) (ℰ : Set (SquareMatrix D.n F))
    (nd : ∀ b ∈ Algebra.adjoin F (Set.range fun x => ad D.L F (π *ᵥ x)), (∀ ε ∈ ℰ, ∀ b' ∈ Algebra.adjoin F
      (Set.range fun x => ad D.L F (π *ᵥ x)), (ε * π * b' * b).trace = 0) → π * b = 0) (ρ : SquareMatrix D.n ℚ → SquareMatrix D.n K)
    (h : ∀ g, padicGL D g → realMatrix g *ᵥ c ∈ U → N.isAutomorphismMatrix D (ρ g) ∧ ρ g * p = p * ρ g ∧
      (∀ g', padicGL D g' → realMatrix g' *ᵥ c ∈ U → realMatrix (g * g') *ᵥ c ∈ U → ρ (g * g') * p = ρ g * ρ g' * p) ∧ ∀ q ∈ U, realMatrix g *ᵥ q = q →
        (∀ ε ∈ ℰ, (ε.map (algebraMap F K) * (ρ g * p)).trace = algebraMap F K (ε * π * ratMatrixMap F g).trace) ∧
        ∀ x, SubmoduleReindexing D g q x → ∃ x', AdPolynomialCompatible p g x (p * ρ g) x') :
    ∃ u, N.isAutomorphismMatrix D u ∧ u * p = p * u ∧ u * (1 - p) = 1 - p ∧
      ∀ g, padicGL D g → U ∈ 𝓝[D.X] (realMatrix g *ᵥ c) → ρ g * u * p = u * ratMatrixMap K g * p := by
  subst hp
  have T := slotDegree D V F K π t s ce.id (fun x => ⟨ce.l x, ce.r x, hFlatRep x⟩) c cm.1
  have hCeMap := ce.map (algebraMap F K)
  set p := π.map (algebraMap F K)
  have pp : p * p = p := hCeMap.id
  have hRealMatrixProperty : ∀ g, padicGL D g → EntrywiseAnalyticAt.hasFamilySizeWithAdvice D (realMatrix g) := fun g a => ((el D).2.1 g a).2.1
  have hMulClosed : ∀ {g g'}, padicGL D g → padicGL D g' → padicGL D (g * g') := fun a b => ((el D).2.1 _ a).2.2.1 _ b
  have g1 : padicGL D 1 := by
    have := (el D).2.2.1 1 (one_mem _)
    rwa [show castMap2 (1 : IntGL D.n) = 1 from cast_integral_matrix_one] at this
  have nb : ∀ a : SquareMatrix D.n ℝ, U ∈ 𝓝[D.X] (a *ᵥ c) → ∀ᶠ b in 𝓝 a, b *ᵥ c ∈ D.X → b *ᵥ c ∈ U := fun a m =>
    ((continuous_id.matrix_mulVec continuous_const).tendsto a).eventually (eventually_nhdsWithin_iff.1 m)
  obtain ⟨_, -, f⟩ := fx D c cm.1 1 fun e => by
    have := congrArg Complex.im e
    rw [Complex.exp_ofReal_mul_I_im] at this
    exact (_root_.Real.sin_pos_of_pos_of_le_one one_pos le_rfl).ne' this
  obtain ⟨_, d1, δ, ⟨x₀, m₀, d2, d3, hDeltaWitness⟩, rfl⟩ := mem_closure_iff_nhds.1 (((el D).1 c cm).2.2 1) _ (f U hU).eventually_nhds
  obtain ⟨O, hMem63, hMatch2⟩ := exists_nhds_list_prod_mem (3 * D.n ^ 2 + 1) _ (((hTLeL (realMatrix δ)).eventually
    (d1.and (nb _ (d3.symm ▸ hU)))).and (nb 1 ((one_mulVec c).symm ▸ hU)))
  have hCMemU : c ∈ U := mem_of_mem_nhdsWithin cm.1 hU
  have W : ∀ w : List (SquareMatrix D.n ℚ), (∀ α ∈ w, (∃ y ∈ U, ∃ x, SubmoduleReindexing D α y x) ∧ realMatrix α ∈ O) → w.length ≤ 3 * D.n ^ 2 + 1 → padicGL D w.prod ∧
      realMatrix w.prod *ᵥ c ∈ U ∧ realMatrix (δ * w.prod) *ᵥ c ∈ U ∧ ∃ q ∈ U, realMatrix (δ * w.prod) *ᵥ q = q := fun w a l => by
    have b : padicGL D w.prod := List.prod_induction (padicGL D) (fun _ _ => hMulClosed) g1 fun α m => (a α m).1.elim fun _ k => k.2.elim fun _ k => k.1
    have := hMatch2 (w.map realMatrix) (List.forall_mem_map.2 fun α m => (a α m).2) (by rwa [List.length_map])
    rw [show (w.map realMatrix).prod = realMatrix w.prod from (map_list_prod (Rat.castHom ℝ).mapMatrix w).symm, Set.mem_setOf_eq, ← ratMatrixToReal_mul] at this
    exact ⟨b, this.2 ((hRealMatrixProperty _ b).2 c cm.1), this.1.2 ((hRealMatrixProperty _ (hMulClosed d2 b)).2 c cm.1),
      (this.1.1 (hRealMatrixProperty _ (hMulClosed d2 b)).1).imp fun _ k => ⟨k.1, k.2.1⟩⟩
  have hAlphaMemAndAction : ∀ α, (∃ y ∈ U, ∃ x, SubmoduleReindexing D α y x) ∧ realMatrix α ∈ O → padicGL D α ∧ realMatrix α *ᵥ c ∈ U := fun α a => by
    have := W [α] (by simpa using a) (Nat.le_add_left _ _)
    rw [List.prod_singleton] at this
    exact ⟨this.1, this.2.1⟩
  have hShortWord : ∀ w : List (SquareMatrix D.n ℚ), (∀ α ∈ w, (∃ y ∈ U, ∃ x, SubmoduleReindexing D α y x) ∧ realMatrix α ∈ O) → w.length ≤ 3 * D.n ^ 2 + 1 →
      p * (w.map fun α => p * ρ α).prod = ρ w.prod * p := fun w => by
    induction w with
    | nil =>
      intro a l
      have k := (W [] a l).2.1
      have := (h 1 g1 k).2.2.1 1 g1 k ((mul_one (1 : SquareMatrix D.n ℚ)).symm ▸ k)
      rw [mul_one, mul_assoc] at this
      exact (mul_one p).trans ((isUnit_of_isAutomorphism (h 1 g1 k).1).mul_left_cancel this)
    | cons α w ih =>
      intro a l
      have a' := fun y hy => a y (List.mem_cons_of_mem _ hy)
      have l' := Nat.le_of_succ_le l
      obtain ⟨b, b'⟩ := hAlphaMemAndAction α (a α List.mem_cons_self)
      rw [List.map_cons, List.prod_cons, List.prod_cons, (h α b b').2.2.1 _ (W w a' l').1 (W w a' l').2.1 (W _ a l).2.1,
        ← mul_assoc, ← mul_assoc, pp, ← (h α b b').2.1, mul_assoc, ih a' l', mul_assoc]
  obtain ⟨u, u1, hUAux, hURelation, u4⟩ := (T U hU O hMem63).2 ℰ δ (ρ δ) (fun α => p * ρ α) (isUnit_of_isAutomorphism (isAutomorphism_of_arithmetic el d2))
    (Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_image_of_mem _ (((el D).2.2.2.2 V t s c cm.1).1 m₀))) hDeltaWitness) nd
    (fun α a y hy x e => ((h α (hAlphaMemAndAction α a).1 (hAlphaMemAndAction α a).2).2.2.2 y hy e.2.2.1).2 x e) fun ε m w a l => by
      obtain ⟨hWordCondition, hWordAux, hWordBound, q, hQCondition, hQAux⟩ := W w a (l.trans (Nat.le_succ _))
      rw [mul_assoc, hShortWord w a (l.trans (Nat.le_succ _)), mul_assoc, ← mul_assoc (ρ δ), ← (h δ d2 (d3.symm ▸ hCMemU)).2.2.1 _ hWordCondition hWordAux hWordBound]
      exact ((h _ (hMulClosed d2 hWordCondition) hWordBound).2.2.2 q hQCondition hQAux).1 ε m
  refine ⟨u, u1, hUAux, hURelation, fun g a m => ?_⟩
  have hActionMem := mem_of_mem_nhdsWithin ((hRealMatrixProperty g a).2 c cm.1) m
  obtain ⟨r1, r2, hGAux, -⟩ := h g a hActionMem
  have hGProperty := isAutomorphism_of_arithmetic el a
  have v := mul_mem6 u1 (mapMatrix_mem (algebraMap ℚ K) hGProperty)
  change N.isAutomorphismMatrix D (u * ratMatrixMap K g) at v
  have vp : u * ratMatrixMap K g * p = p * (u * ratMatrixMap K g) := by rw [mul_assoc, gp g a, ← mul_assoc, hUAux, mul_assoc]
  have := (T (U ∩ (realMatrix g).mulVec ⁻¹' U) (inter_mem hU (((continuous_const.matrix_mulVec continuous_id).continuousWithinAt.tendsto_nhdsWithin
      (hRealMatrixProperty g a).2) m)) _ (inter_mem hMem63 ((((hTLeL (realMatrix g)).mul_const (realMatrix g⁻¹)).eventually (p := (· ∈ O)) (by
        rwa [← ratMatrixToReal_mul, mul_nonsing_inv _ hGProperty.1, realMatrix_one])).and ((hTLeL (realMatrix g)).eventually (nb _ m))))).1 ((u * ratMatrixMap K g)⁻¹ * (ρ g * u))
    (mul_mem6 (inv_mem2 v) (mul_mem6 r1 u1)) (fun α ⟨⟨y, ⟨hYMem, y2⟩, x, e⟩, hAlphaCondition, hAlphaAux, hAlphaRelation⟩ => (isUnit_of_isAutomorphism v).mul_left_cancel (by
      have m1 : (∃ y ∈ U, ∃ x, SubmoduleReindexing D α y x) ∧ realMatrix α ∈ O := ⟨⟨y, hYMem, x, e⟩, hAlphaCondition⟩
      have hConjWitnessAndMem : (∃ y ∈ U, ∃ x, SubmoduleReindexing D (g * α * g⁻¹) y x) ∧ realMatrix (g * α * g⁻¹) ∈ O :=
        ⟨⟨_, y2, _, ((el D).2.1 g a).2.2.2 α y x e⟩, by rwa [ratMatrixToReal_mul, ratMatrixToReal_mul]⟩
      have e0 := nonsing_inv_mul_cancel_right g (g * α) hGProperty.1
      rw [← ratMatrixToReal_mul] at hAlphaRelation
      replace hAlphaRelation := hAlphaRelation ((hRealMatrixProperty _ (hMulClosed a e.1)).2 c cm.1)
      have e1 : p * ρ α * u = u * p * ratMatrixMap K α := u4 α m1
      have e2 : p * ρ (g * α * g⁻¹) * u = u * p * ratMatrixMap K (g * α * g⁻¹) := u4 _ hConjWitnessAndMem
      obtain ⟨-, s2, hConjAux, -⟩ := h _ (hAlphaMemAndAction _ hConjWitnessAndMem).1 (hAlphaMemAndAction _ hConjWitnessAndMem).2
      have hConjRelation := hConjAux g a hActionMem (e0.symm ▸ hAlphaRelation)
      rw [e0, hGAux α e.1 (hAlphaMemAndAction α m1).2 hAlphaRelation] at hConjRelation
      have hIntertwineConj : u * ratMatrixMap K g * (p * ratMatrixMap K α) = p * ρ (g * α * g⁻¹) * (u * ratMatrixMap K g) := by
        rw [← mul_assoc _ u, e2, mul_assoc (u * p), ← map_mul, e0, map_mul, ← mul_assoc, mul_assoc u, gp g a, ← mul_assoc, mul_assoc]
      show _ * (_ * (p * ratMatrixMap K α)) = _ * (p * ratMatrixMap K α * _)
      rw [mul_assoc (_⁻¹), mul_nonsing_inv_cancel_left _ _ v.1, ← mul_assoc (u * ratMatrixMap K g), hIntertwineConj, mul_assoc (p * _),
        mul_nonsing_inv_cancel_left _ _ v.1, mul_assoc, ← mul_assoc u, ← e1, ← s2, ← (h α e.1 (hAlphaMemAndAction α m1).2).2.1, ← mul_assoc,
        ← mul_assoc, hConjRelation, mul_assoc _ (ρ g) p, r2]
      simp only [mul_assoc])) (by
      rw [mul_assoc, mul_assoc, hUAux, ← mul_assoc (ρ g), r2, mul_assoc, ← mul_assoc, inv_commute_of_commute v vp, mul_assoc])
  rw [← this, ← mul_assoc (u * ratMatrixMap K g), mul_nonsing_inv_cancel_left _ _ v.1, this]

end PureShimura2.scaleFactor5.ProjectionAlgebra
