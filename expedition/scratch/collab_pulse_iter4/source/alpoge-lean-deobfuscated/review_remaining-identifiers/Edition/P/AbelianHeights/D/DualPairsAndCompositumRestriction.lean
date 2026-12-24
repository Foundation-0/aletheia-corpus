/- Reading edition
In a dual pair, enlarging one subgroup shrinks the other. Restrict
algebra maps to intermediate fields, check the compositum conditions
and combine the Galois and translation results for dual pairs.
-/

module
public import P.AbelianHeights.M.ModularHypothesisChainStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
namespace DualPairCompositum

section Group
variable {E H : Type} [Field E] [Algebra AlgebraicNumbers3 E] [AddCommGroup H] (Θ : ThetaGroup E H)

theorem t_zero_apply (x : E) : Θ.t 0 x = x := by
  have h := Θ.t_add2 0 0 x
  rw [add_zero] at h
  exact ((Θ.t 0).injective h).symm

theorem exists_const_eq_r_zero : ∃ c : AlgebraicNumbers3, algebraMap AlgebraicNumbers3 E c = Θ.r 0 :=
  Θ.const 0 (zero_mem _)

theorem dual_pair_antitone {G₀ G₁ G₀' G1Dual : AddSubgroup H} (h₀ : Θ.isDualPair G₀ G₀') (h₁ : Θ.isDualPair G₁ G1Dual)
    (hle : G₀ ≤ G₁) : G1Dual ≤ G₀' := fun m hm =>
  (h₀.2 m).2 fun l hl => (h₁.2 m).1 hm l (hle hl)

end Group

section Restrict
variable {Φ A : Type} [Field Φ] [Algebra AlgebraicNumbers3 Φ] [Field A] [Algebra AlgebraicNumbers3 A]

def codRestrictAlgHom (F : IntermediateField AlgebraicNumbers3 Φ) (f : A →ₐ[AlgebraicNumbers3] Φ) (h : ∀ x, f x ∈ F) : A →ₐ[AlgebraicNumbers3] F where
  toFun x := ⟨f x, h x⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)
  commutes' c := Subtype.ext (by simp)

end Restrict

theorem linearIndependent_iff_ringHom {K A : Type} [Field K] [Field A] (f : K →+* A) {n : ℕ}
    (x : Fin n → A) :
    (letI := f.toAlgebra; LinearIndependent K x) ↔ ∀ g : Fin n → K, ∑ i, f (g i) * x i = 0 → ∀ i, g i = 0 := by
  letI := f.toAlgebra
  rw [Fintype.linearIndependent_iff]
  simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra]

theorem compositum_restrict {E Φ F₁ F₂ : Type} [Field E] [Algebra AlgebraicNumbers3 E] [Field Φ] [Algebra AlgebraicNumbers3 Φ] [Field F₁]
    [Algebra AlgebraicNumbers3 F₁] [Field F₂] [Algebra AlgebraicNumbers3 F₂] (i₁ i₂ : E →ₐ[AlgebraicNumbers3] Φ) (j₁ : F₁ →ₐ[AlgebraicNumbers3] E)
    (j₂ : F₂ →ₐ[AlgebraicNumbers3] E) (hEmbed7 : isCompositumPair i₁ i₂) (F : IntermediateField AlgebraicNumbers3 Φ)
    (hF : F = IntermediateField.adjoin AlgebraicNumbers3 (Set.range (i₁.comp j₁) ∪ Set.range (i₂.comp j₂)))
    (h₁ : ∀ x, i₁.comp j₁ x ∈ F) (h₂ : ∀ x, i₂.comp j₂ x ∈ F) :
    isCompositumPair (codRestrictAlgHom F (i₁.comp j₁) h₁) (codRestrictAlgHom F (i₂.comp j₂) h₂) := by
  subst hF
  obtain ⟨-, hind, -⟩ := hEmbed7
  refine ⟨RingHom.ext fun c => by
    rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.coe_toRingHom, AlgHom.coe_toRingHom, AlgHom.commutes,
      AlgHom.commutes], ?_, ?_⟩
  · intro n x hx
    have hx₁ := (linearIndependent_iff_ringHom _ x).1 hx
    have hE : ∀ g : Fin n → AlgebraicNumbers3, ∑ i, algebraMap AlgebraicNumbers3 E (g i) * j₁ (x i) = 0 → ∀ i, g i = 0 := by
      intro g hg
      refine hx₁ g (j₁.toRingHom.injective ?_)
      simpa [map_sum] using hg
    have h := (linearIndependent_iff_ringHom _ _).1
      (hind n (j₁ ∘ x) ((linearIndependent_iff_ringHom _ _).2 hE))
    refine (linearIndependent_iff_ringHom _ _).2 fun g hg i => ?_
    have hg' := congrArg Subtype.val hg
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, IntermediateField.coe_zero] at hg'
    have := h (j₂ ∘ g) hg'
    simpa using this i
  · rw [eq_top_iff]
    rintro ⟨z, hz⟩ -
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact Subfield.subset_closure (Or.inr ⟨w, rfl⟩)
      · exact Subfield.subset_closure (Or.inl ⟨w, rfl⟩)
    | algebraMap c =>
      exact Subfield.subset_closure (Or.inr ⟨algebraMap AlgebraicNumbers3 F₁ c, Subtype.ext ((i₁.comp j₁).commutes c)⟩)
    | add x y hx hy ihx ihy => exact Subfield.add_mem _ ihx ihy
    | inv x hx ih => exact Subfield.inv_mem _ ih
    | mul x y hx hy ihx ihy => exact Subfield.mul_mem _ ihx ihy

end DualPairCompositum

open DualPairCompositum in
public theorem dual_pair_assembly : galoisAssemblyStep := by
  intro hCompositumAut hAux hDualPairWitness E H _ _ _ _ Θ hSetup23 F₁ F₂ _ _ _ _ j₁ j₂ G₀ G₁ G₀' subgroupOne a b ζ σ₁ σ₂ hp₀ hp₁ hle ha hb hab
    hj₁ hj₂ hSigmaOneApply hPowerRelation
  obtain ⟨Φ, _, _, i₁, i₂, μ, hSetup23⟩ := hSetup23
  have hEmbed7 : isCompositumPair i₁ i₂ := hSetup23.1
  have hle' : subgroupOne ≤ G₀' := dual_pair_antitone Θ hp₀ hp₁ hle
  obtain ⟨β₀, hβ₀, hBeta0Fix⟩ := hDualPairWitness E H Θ Φ i₁ i₂ μ G₀ G₀' hSetup23 hp₀
  obtain ⟨β₁, hβ₁, hBeta1Fix⟩ := hDualPairWitness E H Θ Φ i₁ i₂ μ G₁ subgroupOne hSetup23 hp₁
  have hMuNe : ∀ m, μ (Θ.r m) ≠ 0 := fun m => by simpa using Θ.r_ne_zero m
  have hRNe2 : ∀ m, i₂ (Θ.r m) ≠ 0 := fun m => by simpa using Θ.r_ne_zero m
  set y : Φ := β₁ / β₀ with hy
  have hy0 : y ≠ 0 := div_ne_zero hβ₁ hβ₀
  have hfix : ∀ (τ : Φ ≃ₐ[AlgebraicNumbers3] Φ), ∀ a ∈ G₀, ∀ b ∈ subgroupOne, (∀ x, τ (i₁ x) = i₁ (Θ.t a x)) →
      (∀ x, τ (i₂ x) = i₂ (Θ.t b x)) → τ y = y := by
    intro τ a' ha' b' hb' h₁ h₂
    have e₀ := hBeta0Fix τ a' ha' b' (hle' hb') h₁ h₂
    have e₁ := hBeta1Fix τ a' (hle ha') b' hb' h₁ h₂
    have hTauBetaZeroEq : τ β₀ ≠ 0 := by simpa using hβ₀
    rw [hy, map_div₀, div_eq_div_iff hTauBetaZeroEq hβ₀]
    apply mul_right_cancel₀ (hMuNe b')
    linear_combination β₀ * e₁ - β₁ * e₀
  have hyS := hAux E H Θ Φ i₁ i₂ G₀ subgroupOne y hEmbed7 hfix
  set F : IntermediateField AlgebraicNumbers3 Φ :=
    IntermediateField.adjoin AlgebraicNumbers3 (Set.range (i₁.comp j₁) ∪ Set.range (i₂.comp j₂)) with hF
  have hS : i₁ '' {x | ∀ a ∈ G₀, Θ.t a x = x} ∪ i₂ '' {x | ∀ b ∈ subgroupOne, Θ.t b x = x} =
      Set.range (i₁.comp j₁) ∪ Set.range (i₂.comp j₂) := by
    have e₁ : {x | ∀ a ∈ G₀, Θ.t a x = x} = Set.range j₁ := Set.ext fun x => (hj₁ x).symm
    have e₂ : {x | ∀ b ∈ subgroupOne, Θ.t b x = x} = Set.range j₂ := Set.ext fun x => (hj₂ x).symm
    rw [e₁, e₂, AlgHom.coe_comp, AlgHom.coe_comp, Set.range_comp, Set.range_comp]
  rw [hS] at hyS
  have h₁ : ∀ x, i₁.comp j₁ x ∈ F := fun x =>
    IntermediateField.subset_adjoin _ _ (Or.inl ⟨x, rfl⟩)
  have h₂ : ∀ x, i₂.comp j₂ x ∈ F := fun x =>
    IntermediateField.subset_adjoin _ _ (Or.inr ⟨x, rfl⟩)
  set k₁ := codRestrictAlgHom F (i₁.comp j₁) h₁
  set k₂ := codRestrictAlgHom F (i₂.comp j₂) h₂
  have hCompat : isCompositumPair k₁ k₂ := compositum_restrict i₁ i₂ j₁ j₂ hEmbed7 F hF h₁ h₂
  obtain ⟨σ', ⟨hσ'₁, hSigmaPRight⟩, -⟩ := hCompositumAut E E Φ i₁ i₂ hEmbed7 (Θ.t a) (AlgEquiv.refl)
  obtain ⟨τ', ⟨hTauLeft, hTauRight⟩, -⟩ := hCompositumAut E E Φ i₁ i₂ hEmbed7 (AlgEquiv.refl) (Θ.t b)
  obtain ⟨ρ, -, hρ⟩ := hCompositumAut E E Φ i₁ i₂ hEmbed7 (Θ.t a) (Θ.t b)
  have hcomm : ∀ z, σ' (τ' z) = τ' (σ' z) := by
    have e₁ := hρ (τ'.trans σ') ⟨fun x => by simp [hTauLeft, hσ'₁], fun x => by simp [hTauRight, hSigmaPRight]⟩
    have e₂ := hρ (σ'.trans τ') ⟨fun x => by simp [hTauLeft, hσ'₁], fun x => by simp [hTauRight, hSigmaPRight]⟩
    intro z
    have := congrArg (fun e : Φ ≃ₐ[AlgebraicNumbers3] Φ => e z) (e₁.trans e₂.symm)
    simpa using this
  obtain ⟨σ, ⟨hSigmaLeft, hSigmaRight⟩, -⟩ := hCompositumAut F₁ F₂ F k₁ k₂ hCompat σ₁ AlgEquiv.refl
  obtain ⟨τ, ⟨hTauLeft2, hTauRight2⟩, -⟩ := hCompositumAut F₁ F₂ F k₁ k₂ hCompat AlgEquiv.refl σ₂
  have hk₁ : ∀ w, ((k₁ w : F) : Φ) = i₁ (j₁ w) := fun w => rfl
  have hk₂ : ∀ w, ((k₂ w : F) : Φ) = i₂ (j₂ w) := fun w => rfl
  have hσσ' : ∀ z : F, (σ z : Φ) = σ' z := by
    have e := IntermediateField.algHom_ext_of_eq_adjoin AlgebraicNumbers3 hF (φ₁ := F.val.comp σ.toAlgHom)
      (φ₂ := σ'.toAlgHom.comp F.val) (by
        rintro _ (⟨w, rfl⟩ | ⟨w, rfl⟩)
        · change ((σ (k₁ w) : F) : Φ) = σ' (i₁ (j₁ w))
          rw [hSigmaLeft, hk₁, hSigmaOneApply, hσ'₁]
        · change ((σ (k₂ w) : F) : Φ) = σ' (i₂ (j₂ w))
          rw [hSigmaRight, hk₂, hSigmaPRight]
          simp only [AlgEquiv.coe_refl, id_eq])
    exact fun z => congrArg (fun f => f z) e
  have hττ' : ∀ z : F, (τ z : Φ) = τ' z := by
    have e := IntermediateField.algHom_ext_of_eq_adjoin AlgebraicNumbers3 hF (φ₁ := F.val.comp τ.toAlgHom)
      (φ₂ := τ'.toAlgHom.comp F.val) (by
        rintro _ (⟨w, rfl⟩ | ⟨w, rfl⟩)
        · change ((τ (k₁ w) : F) : Φ) = τ' (i₁ (j₁ w))
          rw [hTauLeft2, hk₁, hTauLeft]
          simp only [AlgEquiv.coe_refl, id_eq]
        · change ((τ (k₂ w) : F) : Φ) = τ' (i₂ (j₂ w))
          rw [hTauRight2, hk₂, hPowerRelation, hTauRight])
    exact fun z => congrArg (fun f => f z) e
  obtain ⟨c, hc⟩ := exists_const_eq_r_zero Θ
  have hr₀ : μ (Θ.r 0) = i₂ (Θ.r 0) := by rw [← hc, AlgHom.commutes, AlgHom.commutes]
  have hFixBeta : σ' β₁ = β₁ := by
    have e := hBeta1Fix σ' a ha 0 (zero_mem _) hσ'₁ (fun x => by rw [hSigmaPRight, AlgEquiv.coe_refl, id_eq, t_zero_apply])
    rw [hr₀] at e
    exact mul_right_cancel₀ (hRNe2 0) e
  have hTauBetaZeroEq : τ' β₀ * μ (Θ.r b) = β₀ * i₂ (Θ.r b) :=
    hBeta0Fix τ' 0 (zero_mem _) b hb (fun x => by rw [hTauLeft, AlgEquiv.coe_refl, id_eq, t_zero_apply]) hTauRight
  have hζ : ζ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hab
    exact Θ.r_ne_zero b ((Θ.t a).injective (hab.trans (map_zero _).symm))
  have hζ' : algebraMap AlgebraicNumbers3 Φ ζ ≠ 0 := (map_ne_zero _).mpr hζ
  have hSigmaMu : σ' (μ (Θ.r b)) = algebraMap AlgebraicNumbers3 Φ ζ * μ (Θ.r b) := by
    rw [hSetup23.2 σ' a 0 hσ'₁ (fun x => by rw [hSigmaPRight, AlgEquiv.coe_refl, id_eq, t_zero_apply]), add_zero, hab,
      map_smul, Algebra.smul_def]
  have hσi : σ' (i₂ (Θ.r b)) = i₂ (Θ.r b) := by rw [hSigmaPRight, AlgEquiv.coe_refl, id_eq]
  have hQ : σ' (τ' β₀) * (algebraMap AlgebraicNumbers3 Φ ζ * μ (Θ.r b)) = σ' β₀ * i₂ (Θ.r b) := by
    rw [← hSigmaMu, ← hσi, ← map_mul, ← map_mul, hTauBetaZeroEq]
  have hT : τ' β₀ = β₀ * i₂ (Θ.r b) / μ (Θ.r b) := eq_div_of_mul_eq (hMuNe b) hTauBetaZeroEq
  have hQ' : σ' (τ' β₀) = σ' β₀ * i₂ (Θ.r b) / (algebraMap AlgebraicNumbers3 Φ ζ * μ (Θ.r b)) :=
    eq_div_of_mul_eq (mul_ne_zero hζ' (hMuNe b)) hQ
  have hP : σ' β₀ ≠ 0 := (map_ne_zero _).mpr hβ₀
  have hX : τ' β₁ ≠ 0 := (map_ne_zero _).mpr hβ₁
  have key : σ' (τ' y) * y = algebraMap AlgebraicNumbers3 Φ ζ * (σ' y * τ' y) := by
    rw [hy, map_div₀, map_div₀, map_div₀, hcomm β₁, hFixBeta, hQ', hT]
    have := hRNe2 b
    have := hMuNe b
    field_simp
  refine ⟨F, inferInstance, inferInstance, k₁, k₂, σ, τ, ⟨y, hyS⟩, hCompat, hSigmaLeft,
    fun x => by rw [hSigmaRight, AlgEquiv.coe_refl, id_eq], fun x => by rw [hTauLeft2, AlgEquiv.coe_refl, id_eq], hTauRight2, ?_, ?_⟩
  · intro h
    exact hy0 (congrArg Subtype.val h)
  · apply Subtype.ext
    have hA : ((algebraMap AlgebraicNumbers3 F ζ : F) : Φ) = algebraMap AlgebraicNumbers3 Φ ζ := rfl
    have hM : ∀ u v : F, ((u * v : F) : Φ) = (u : Φ) * v := fun _ _ => rfl
    rw [hM, hM, hM, hA, hσσ', hσσ', hττ']
    exact key

end ArithmeticCore.AbelianHeights2.Dual
