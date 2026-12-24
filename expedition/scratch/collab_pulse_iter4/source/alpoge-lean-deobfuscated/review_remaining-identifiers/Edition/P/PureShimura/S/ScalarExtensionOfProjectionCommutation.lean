/- Reading edition
Transfers rational matrices through towers of scalar extensions and shows special elements
lie in the adjoint algebra by writing them as polynomials in adjoint matrices.
-/

import P.PureShimura.A.AdjointAlgebraAndCompatibleProjections
set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5.ProjectionAlgebra
open Matrix Filter Topology PureShimura2.L Polynomial
variable {D : Datum2} {U : RationalSubspace D.n} {F K : Type} [Field F] [CommRing K] [Algebra ℚ F] [Algebra F K] [Algebra ℚ K] {π : SquareMatrix D.n F}
  {α : SquareMatrix D.n ℚ} {y : Vec2 D.n ℝ} {x : Vec2 D.n ℚ}

theorem algebraMap_algebraMap_rat (q : ℚ) : algebraMap F K (algebraMap ℚ F q) = algebraMap ℚ K q :=
  DFunLike.congr_fun (Subsingleton.elim ((algebraMap F K).comp (algebraMap ℚ F)) (algebraMap ℚ K)) q
theorem algebraMap_mapMatrix_ratMap (a : SquareMatrix D.n ℚ) : (algebraMap F K).mapMatrix (ratMatrixMap F a) = ratMatrixMap K a := Matrix.ext fun _ _ => algebraMap_algebraMap_rat _
theorem pieceRange (h : ∀ x, π *ᵥ x ∈ Submodule.span F ((algebraMap ℚ F ∘ ·) '' (U : Set (Vec2 D.n ℚ)))) (W : Submodule K (Vec2 D.n K))
    (hW : ∀ x ∈ U, algebraMap ℚ K ∘ x ∈ W) : ∀ x, (algebraMap F K).mapMatrix π *ᵥ x ∈ W :=
  top (W.comap (mulVecLin _)) (algebraMap F K) fun x => by
    show (algebraMap F K).mapMatrix π *ᵥ (algebraMap F K ∘ x) ∈ W
    rw [mapMatrix_mulVec_comp]
    refine Submodule.span_le (p := (W.restrictScalars F).comap ((Algebra.linearMap F K).compLeft _)) |>.2 ?_ (h x)
    rintro _ ⟨z, hz, rfl⟩
    show algebraMap F K ∘ algebraMap ℚ F ∘ z ∈ W
    rw [show algebraMap F K ∘ algebraMap ℚ F ∘ z = algebraMap ℚ K ∘ z from funext fun _ => algebraMap_algebraMap_rat _]
    exact hW z hz
theorem exists_poly_eq_aeval_ad (h : SubmoduleReindexing D α y x) : ∃ P : ℚ[X], α = aeval (ad D.L ℚ x) P := by
  have := h.2.2.2.2.le (Algebra.self_mem_adjoin_singleton ℚ α)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at this
  exact this.imp fun _ => Eq.symm
theorem exists_poly_ad_eq_aeval (h : SubmoduleReindexing D α y x) : ∃ P : ℚ[X], ad D.L ℚ x = aeval α P := by
  have := h.2.2.2.2.ge (Algebra.self_mem_adjoin_singleton ℚ _)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at this
  exact this.imp fun _ => Eq.symm
theorem aeval_mem5 {c} (h : c ∈ FinalAssembly D K) (P : ℚ[X]) : aeval c P ∈ FinalAssembly D K :=
  Algebra.adjoin_le (S := (FinalAssembly D K).restrictScalars ℚ) (Set.singleton_subset_iff.2 h) (aeval_mem_adjoin_singleton ℚ c)
theorem cast_mem_of_reindexing (h : SubmoduleReindexing D α y x) : ratMatrixMap K α ∈ FinalAssembly D K := by
  obtain ⟨P, rfl⟩ := exists_poly_eq_aeval_ad h
  rw [← aeval_algHom_apply, ratMap_ad_eq_ad_map]
  exact aeval_mem5 (ad_mem_adjoin _) P
theorem right_base_of_compatible_forms {p c c' : SquareMatrix D.n K} (ψ χ : SquareMatrix D.n K →ₗ[K] SquareMatrix D.n K) (h : ∀ m, ψ (p * c ^ m) = χ (p * c' ^ m)) (P : ℚ[X]) :
    ψ (p * aeval c P) = χ (p * aeval c' P) := by
  induction P using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, mul_add, ha, hb]
  | monomial m a => simp only [aeval_monomial, ← Algebra.smul_def, mul_smul_comm, LinearMap.map_smul_of_tower, h]

theorem mem_intertwiner_iff (el : SpecialPointStructure2) (hModLoc : TraceAlgebraExtension) : LiftingStatement3 := by
  intro D U F K _ _ _ _ _ π t s h1 h2 c hc S hS O hO p 𝒜 B
  have cF : IsAdCompatible π := ⟨h1, fun x => (h2 x).1, fun x => (h2 x).2.1⟩
  have hcK : IsAdCompatible p := cF.map (algebraMap F K)
  have G : ∀ W : Submodule K (Vec2 D.n K), (∀ x ∈ W, ∀ y ∈ W, ad D.L K x *ᵥ y ∈ W) → (∀ α ∈ 𝒜, ∀ y ∈ S, ∀ x, SubmoduleReindexing D α y x →
      algebraMap ℚ K ∘ x ∈ W) → ∀ x, p *ᵥ x ∈ W := fun W a b => pieceRange (fun x => (h2 x).2.2) W
    (gen el t s hc hS hO W a fun α y hy x e o => b α ⟨⟨y, hy, x, e⟩, o⟩ y hy x e)
  refine ⟨fun z az hz zp => ?_, fun ℰ δ δ' ρ hE mδ nd hρ tr => ?_⟩
  · have hzUnit := (isUnit_iff_isUnit_det _).2 az.1
    have := G (LinearMap.eqLocus (mulVecLin (z * p)) (mulVecLin p)) (fun x a y b => ?_) fun α a y _ x e => ad_injective2 (D := D) ?_
    · refine mulVec_injective (funext fun x => ?_)
      have : (z * p) *ᵥ p *ᵥ x = p *ᵥ p *ᵥ x := this x
      rwa [mulVec_mulVec, mulVec_mulVec, mul_assoc, hcK.id] at this
    · have a : (z * p) *ᵥ x = p *ᵥ x := a
      have b : (z * p) *ᵥ y = p *ᵥ y := b
      show (z * p) *ᵥ _ = p *ᵥ _
      rw [← mulVec_mulVec] at a b ⊢
      rw [hcK.monoElt, harm.monoElt az.2, a, b]
    · obtain ⟨P, hP⟩ := exists_poly_ad_eq_aeval e
      have m := cast_mem_of_reindexing (K := K) e
      have := right_base_of_compatible_forms (p := p) (c := ratMatrixMap K α) (c' := ratMatrixMap K α) (LinearMap.mulLeft K z) (LinearMap.mulRight K z) (fun k => by
        show z * _ = _ * z
        induction k with
        | zero => rw [pow_zero, mul_one, zp]
        | succ k ih => rw [pow_succ', hcK.mul m, ← mul_assoc, show z * (p * ratMatrixMap K α) = p * ratMatrixMap K α * z from hz α a, mul_assoc, ih, ← mul_assoc]) P
      rw [aeval_algHom_apply, ← hP, ratMap_ad_eq_ad_map, hcK.l] at this
      show ad D.L K ((z * p) *ᵥ _) = ad D.L K (p *ᵥ _)
      rw [← mulVec_mulVec]
      exact hzUnit.mul_right_cancel ((az.2 _).symm.trans this)
  rcases Nat.eq_zero_or_pos D.n with n0 | n0
  · haveI : IsEmpty (Fin D.n) := by rw [n0]; infer_instance
    exact ⟨1, ⟨by simp, fun _ => Subsingleton.elim _ _⟩, Subsingleton.elim _ _, Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩
  let ι := {w : List (SquareMatrix D.n ℚ) // (∀ α ∈ w, α ∈ 𝒜) ∧ w.length ≤ D.n ^ 2}
  have hWordProdMem : ∀ w : List (SquareMatrix D.n ℚ), (∀ α ∈ w, α ∈ 𝒜) → ratMatrixMap F w.prod ∈ FinalAssembly D F := fun w a => by
    rw [map_list_prod]
    exact list_prod_mem fun b hb => by
      obtain ⟨α, m, rfl⟩ := List.mem_map.1 hb
      obtain ⟨⟨y, -, x, e⟩, -⟩ := a α m
      exact cast_mem_of_reindexing e
  have rc : ∀ α ∈ 𝒜, ∃ c ∈ FinalAssembly D K, ρ α = p * c := fun α a => by
    obtain ⟨y, hy, x, e⟩ := a.1
    obtain ⟨x', h⟩ := hρ α a y hy x e
    obtain ⟨P, hP⟩ := exists_poly_eq_aeval_ad e
    exact ⟨_, aeval_mem5 (ad_mem_adjoin x') P, (h P).1 hP⟩
  have hWordMapProdEq : ∀ w : List (SquareMatrix D.n ℚ), (∀ α ∈ w, α ∈ 𝒜) → ∃ c ∈ FinalAssembly D K, p * (w.map ρ).prod = p * c := fun w => by
    induction w with
    | nil => exact fun _ => ⟨1, one_mem _, rfl⟩
    | cons α w ih =>
      intro a
      obtain ⟨c, c1, c2⟩ := rc α (a α List.mem_cons_self)
      obtain ⟨d, d1, d2⟩ := ih fun y hy => a y (List.mem_cons_of_mem _ hy)
      exact ⟨c * d, mul_mem c1 d1, by
        rw [List.map_cons, List.prod_cons, c2, ← mul_assoc, ← mul_assoc, hcK.id, mul_assoc, hcK.mul c1, d2, ← hcK.mul c1]⟩
  let a := fun w : List (SquareMatrix D.n ℚ) => π * ratMatrixMap F w.prod
  let a' := fun w : List (SquareMatrix D.n ℚ) => p * (w.map ρ).prod
  have am : ∀ w v, (∀ α ∈ w, α ∈ 𝒜) → a w * a v = a (w ++ v) ∧ a' w * a' v = a' (w ++ v) := fun w v m =>
    ⟨by simp only [a]; rw [List.prod_append, map_mul, cF.mul (hWordProdMem w m)], by
      obtain ⟨c, c1, c2⟩ := hWordMapProdEq w m
      simp only [a']
      rw [List.map_append, List.prod_append, ← mul_assoc p, c2, ← hcK.mul c1, mul_assoc]⟩
  have red : ∀ B₁ ≤ FinalAssembly D F, (∀ x, ad D.L F (π *ᵥ x) ∈ B₁) → ∀ c ∈ FinalAssembly D F, ∃ b ∈ B₁, π * b = π * c := fun B₁ le h c hc =>
    cF.indicator2 ((Subalgebra.toSubmodule B₁).map (LinearMap.mulLeft F π)) ⟨1, one_mem B₁, mul_one π⟩
      (fun x => ⟨_, h x, by rw [← cF.l]; exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) h1)⟩)
      (fun _ _ _ _ ⟨u, u1, hLeMul3⟩ ⟨v, v1, v2⟩ => ⟨u * v, B₁.mul_mem u1 v1, by rw [← hLeMul3, ← v2]; exact cF.mul (le u1) v⟩) hc
  have sp : ∀ c ∈ FinalAssembly D F, π * c ∈ Submodule.span F (Set.range fun w : ι => a w.1) := fun c m => by
    obtain ⟨b, b1, hbSpec⟩ := red (Algebra.adjoin F (ratMatrixMap F '' 𝒜)) (Algebra.adjoin_le (by
      rintro _ ⟨α, ⟨⟨y, -, x, e⟩, -⟩, rfl⟩; exact cast_mem_of_reindexing e)) (pieceRange (K := F) (fun x => (h2 x).2.2)
        ((Subalgebra.toSubmodule (Algebra.adjoin F (ratMatrixMap F '' 𝒜))).comap (adLinear D.L F)) (gen el t s hc hS hO _ (fun x hx y hy => by
          show ad D.L F _ ∈ Algebra.adjoin F (ratMatrixMap F '' 𝒜)
          rw [ad_bracket_eq_commutator]; exact sub_mem (mul_mem hx hy) (mul_mem hy hx)) fun α y hy x e o => by
          show ad D.L F _ ∈ Algebra.adjoin F (ratMatrixMap F '' 𝒜)
          rw [← ratMap_ad_eq_ad_map]
          exact ratMap_mem_of_mem_adjoin _ (fun b k => by
            rw [show b = α from k]
            exact Algebra.subset_adjoin (Set.mem_image_of_mem _ (show α ∈ 𝒜 from ⟨⟨y, hy, x, e⟩, o⟩)))
            (e.2.2.2.2.ge (Algebra.self_mem_adjoin_singleton ℚ _)))) c m
    rw [← hbSpec]
    refine Submodule.span_le (p := (Submodule.span F (Set.range fun w : ι => a w.1)).comap (LinearMap.mulLeft F π)) |>.2 ?_ (mem_span_bounded_products_of_mem_adjoin _ _ b1)
    rintro _ ⟨w, hwMem, periodVector3, rfl⟩
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, ← sq] at periodVector3
    exact Submodule.subset_span ⟨⟨w, hwMem, periodVector3⟩, congrArg (π * ·) (map_list_prod (ratMatrixMap F) w)⟩
  have hDeltaMem : ratMatrixMap F δ ∈ FinalAssembly D F := ratMap_mem_of_mem_adjoin _ (by rintro _ ⟨x, -, rfl⟩; rw [ratMap_ad_eq_ad_map]; exact ad_mem_adjoin _) mδ
  obtain ⟨⟨η, hEtaMem⟩, hMulEtaEq⟩ := (LinearMap.injective_iff_surjective (f := LinearMap.mulLeft F (⟨_, hDeltaMem⟩ : FinalAssembly D F))).1
    (fun u v e => Subtype.ext ((hE.map (ratMatrixMap F)).mul_left_cancel (congrArg Subtype.val e))) 1
  replace hMulEtaEq : ratMatrixMap F δ * η = 1 := congrArg Subtype.val hMulEtaEq
  have hBLe : B ≤ FinalAssembly D F := Algebra.adjoin_le (by rintro _ ⟨x, rfl⟩; exact ad_mem_adjoin _)
  let spanK := Submodule.span K (Set.range fun w : ι => (a w.1).map (algebraMap F K))
  have hPiMulMemSpan : ∀ c ∈ FinalAssembly D F, (algebraMap F K).mapMatrix (π * c) ∈ spanK := fun c m =>
    Submodule.span_le (p := (spanK.restrictScalars F).comap (Algebra.ofId F K).mapMatrix.toLinearMap) |>.2
      (by rintro _ ⟨w, rfl⟩; exact Submodule.subset_span (R := K) ⟨w, rfl⟩) (sp c m)
  have hSpanMulLe : spanK * spanK ≤ spanK := by
    rw [Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨w, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
    have := hPiMulMemSpan _ (mul_mem (hWordProdMem w.1 w.2.1) (hWordProdMem v.1 v.2.1))
    rwa [cF.mul (hWordProdMem w.1 w.2.1), map_mul] at this
  have hPMulMemSpan : ∀ c ∈ FinalAssembly D K, p * c ∈ spanK := fun c m => hcK.indicator2 spanK (by simpa using hPiMulMemSpan 1 (one_mem _))
    (top (spanK.comap (LinearMap.mulLeft K p ∘ₗ adLinear D.L K)) (algebraMap F K) fun x => by
      have := hPiMulMemSpan _ (ad_mem_adjoin x)
      rwa [map_mul, ad_map_ringHom] at this) (fun _ _ _ _ u v => hSpanMulLe (Submodule.mul_mem_mul u v)) m
  have hShortWordProp : ∀ ε ∈ ℰ, ∀ w : List (SquareMatrix D.n ℚ), (∀ α ∈ w, α ∈ 𝒜) → w.length ≤ 3 * D.n ^ 2 →
      (ε.map (algebraMap F K) * δ' * a' w).trace = algebraMap F K (ε * ratMatrixMap F δ * a w).trace := fun ε m w u v => by
    have := tr ε m w u v
    rwa [show (δ * w.prod).map (algebraMap ℚ F) = ratMatrixMap F δ * ratMatrixMap F w.prod from map_mul (ratMatrixMap F) _ _, mul_assoc _ p, ← mul_assoc (ε * π),
      mul_assoc ε π, cF.stabilizer_proj_eq_of_cond_indep hDeltaMem, ← mul_assoc ε, mul_assoc _ π] at this
  obtain ⟨ψ, hPsiApply, hPsiMul⟩ := hModLoc F K ι (ℰ × ι) D.n (fun w => a w.1) (fun w => a' w.1) (fun m => m.1.1 * ratMatrixMap F δ * a m.2.1)
    (fun m => m.1.1.map (algebraMap F K) * δ' * a' m.2.1)
    (fun w v => by rw [← cF.mul (hWordProdMem w.1 w.2.1)]; exact sp _ (mul_mem (hWordProdMem w.1 w.2.1) (hWordProdMem v.1 v.2.1))) (fun b hb h => by
      obtain ⟨b, b1, rfl⟩ := Submodule.span_le (p := (Subalgebra.toSubmodule B).map (LinearMap.mulLeft F π)) |>.2 (by
        rintro _ ⟨w, rfl⟩; exact red B hBLe (fun x => Algebra.subset_adjoin ⟨x, rfl⟩) _ (hWordProdMem w.1 w.2.1)) hb
      refine nd b b1 fun ε m b' m' => ?_
      have : (ε * ratMatrixMap F δ * (π * (η * b')) * (π * b)).trace = 0 := Submodule.span_le (p := LinearMap.ker (traceLinearMap _ F F ∘ₗ
        LinearMap.mulRight F (π * b) ∘ₗ LinearMap.mulLeft F (ε * ratMatrixMap F δ))) |>.2 (by rintro _ ⟨w, rfl⟩; exact h (⟨ε, m⟩, w))
        (sp _ (mul_mem hEtaMem (hBLe m')))
      rwa [mul_assoc, ← cF.mul (mul_mem hEtaMem (hBLe m')), ← mul_assoc, mul_assoc ε, ← cF.stabilizer_proj_eq_of_cond_indep hDeltaMem, ← mul_assoc, ← mul_assoc, mul_assoc ε,
        mul_assoc π, hMulEtaEq, mul_one] at this)
    (fun w => by obtain ⟨c, c1, c2⟩ := hWordMapProdEq w.1 w.2.1; exact (congrArg (· ∈ spanK) c2).mpr (hPMulMemSpan c c1)) fun ⟨ε, u⟩ w v => by
      have hLeMul3 := u.2.2
      have periodVector3 := w.2.2
      have v2 := v.2.2
      simp only [mul_assoc _ (a u.1), mul_assoc _ (a' u.1), (am _ _ w.2.1).1, (am _ _ w.2.1).2, (am _ _ u.2.1).1, (am _ _ u.2.1).2]
      exact ⟨hShortWordProp _ ε.2 _ (List.forall_mem_append.2 ⟨u.2.1, w.2.1⟩) (by rw [List.length_append]; omega), hShortWordProp _ ε.2 _
        (List.forall_mem_append.2 ⟨u.2.1, List.forall_mem_append.2 ⟨w.2.1, v.2.1⟩⟩) (by simp only [List.length_append]; omega)⟩
  have q0 : ψ p = p := by simpa [a, a'] using hPsiApply ⟨[], by simp, Nat.zero_le _⟩
  have hPsiEqRho : ∀ α ∈ 𝒜, ψ (p * ratMatrixMap K α) = ρ α := fun α m => by
    obtain ⟨c, -, c2⟩ := rc α m
    have : ψ ((algebraMap F K).mapMatrix (π * ratMatrixMap F [α].prod)) = p * ([α].map ρ).prod :=
      hPsiApply ⟨[α], by simpa using m, Nat.one_le_pow _ _ n0⟩
    rwa [map_mul, algebraMap_mapMatrix_ratMap, List.map_singleton, List.prod_singleton, List.prod_singleton, c2, ← mul_assoc, hcK.id, ← c2] at this
  have hPsiMulOnP : ∀ c ∈ FinalAssembly D K, ∀ d ∈ FinalAssembly D K, ψ (p * c * (p * d)) = ψ (p * c) * ψ (p * d) := fun c u d v => hPsiMul _ (hPMulMemSpan c u) _ (hPMulMemSpan d v)
  obtain ⟨u, u1, hLeMul3, hUSpec, u4⟩ := isAut_unipotent_real hcK ψ q0 hPsiMulOnP fun x => by
    obtain ⟨x', h⟩ := G ((LinearMap.range (adLinear D.L K ∘ₗ mulVecLin p)).comap (ψ.toLinearMap ∘ₗ adLinear D.L K ∘ₗ mulVecLin p))
      (fun x ⟨x', u⟩ y ⟨y', v⟩ => ⟨ad D.L K x' *ᵥ y', by
        have u : ad D.L K (p *ᵥ x') = ψ (ad D.L K (p *ᵥ x)) := u
        have v : ad D.L K (p *ᵥ y') = ψ (ad D.L K (p *ᵥ y)) := v
        show ad D.L K (p *ᵥ _) = ψ (ad D.L K (p *ᵥ _))
        rw [hcK.monoElt, hcK.monoElt, ad_bracket_eq_commutator, ad_bracket_eq_commutator, u, v, map_sub, ← hcK.l, ← hcK.l, hPsiMulOnP _ (ad_mem_adjoin x) _ (ad_mem_adjoin y), hPsiMulOnP _ (ad_mem_adjoin y) _ (ad_mem_adjoin x)]⟩)
      (fun α m y hy x e => by
        obtain ⟨x', h⟩ := hρ α m y hy x e
        obtain ⟨P, hP⟩ := exists_poly_ad_eq_aeval e
        obtain ⟨c, c1, c2⟩ := rc α m
        have := right_base_of_compatible_forms (p := p) (c := ratMatrixMap K α) (c' := ρ α) ψ.toLinearMap LinearMap.id (fun k => by
          show ψ _ = p * _
          induction k with
          | zero => rw [pow_zero, pow_zero, mul_one, q0]
          | succ k ih =>
            rw [pow_succ, hcK.mul (pow_mem (cast_mem_of_reindexing e) k), hPsiMulOnP _ (pow_mem (cast_mem_of_reindexing e) k) _ (cast_mem_of_reindexing e), ih, hPsiEqRho α m, pow_succ, mul_assoc]) P
        rw [aeval_algHom_apply, ← hP, ratMap_ad_eq_ad_map, ← (h P).2 hP, hcK.l, hcK.l] at this
        exact ⟨x', this.symm⟩) x
    have h : ad D.L K (p *ᵥ x') = ψ (ad D.L K (p *ᵥ p *ᵥ x)) := h
    rw [mulVec_mulVec, hcK.id] at h
    exact ⟨x', h.symm⟩
  refine ⟨u, u1, hLeMul3, hUSpec, fun α m => ?_⟩
  obtain ⟨y, -, x, e⟩ := m.1
  rw [← hPsiEqRho α m, u4 _ (cast_mem_of_reindexing e), ← mul_assoc]; rfl

end PureShimura2.scaleFactor5.ProjectionAlgebra
