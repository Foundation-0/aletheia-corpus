module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Statements.Statement

public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

private def transportMap (A : Matrix (Fin g) (Fin g) ℂ) (ε : Fin g → ℂ) (q : (Fin g → ℂ) → ℂ)
    (k : ℕ) : ((Fin g → ℂ) → ℂ) →ₗ[ℂ] ((Fin g → ℂ) → ℂ) where
  toFun f z := exp (k * q z) * f (A *ᵥ z + ε)
  map_add' f h := by
    funext z
    simp only [Pi.add_apply]
    ring
  map_smul' c f := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private lemma transportMap_mul (A : Matrix (Fin g) (Fin g) ℂ) (ε : Fin g → ℂ)
    (q : (Fin g → ℂ) → ℂ) (a b : ℕ) (f h : (Fin g → ℂ) → ℂ) :
    transportMap A ε q (a + b) (f * h) = transportMap A ε q a f * transportMap A ε q b h := by
  funext z
  simp only [transportMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply, Nat.cast_add, add_mul,
    Complex.exp_add]
  ring

private lemma transportMap_inverse (A : Matrix (Fin g) (Fin g) ℂ) (hA : IsUnit A.det)
    (ε : Fin g → ℂ) (q : (Fin g → ℂ) → ℂ) (k : ℕ) (F : (Fin g → ℂ) → ℂ) :
    transportMap A ε q k
      (fun w => exp (-(k * q (A⁻¹ *ᵥ (w - ε)))) * F (A⁻¹ *ᵥ (w - ε))) = F := by
  funext z
  have hz : A⁻¹ *ᵥ (A *ᵥ z + ε - ε) = z := by
    rw [add_sub_cancel_right, mulVec_mulVec, nonsing_inv_mul A hA, one_mulVec]
  simp only [transportMap, LinearMap.coe_mk, AddHom.coe_mk, hz, ← mul_assoc,
    ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

theorem thetaProductsSpanOf_holds : ThetaProductsSpanOf := by
  intro hAct hRed hPartsDef24 hTransferStatement₂ g
  obtain ⟨c, hc, hred⟩ := hRed g
  obtain ⟨N₀, hN⟩ := hPartsDef24 g c hc
  refine ⟨max N₀ 1, fun a b ha hb τ hτ F hF => ?_⟩
  have ha0 : 0 < a := lt_of_lt_of_le Nat.one_pos (le_of_max_le_right ha)
  have hb0 : 0 < b := lt_of_lt_of_le Nat.one_pos (le_of_max_le_right hb)
  obtain ⟨γ, hγ, hγred⟩ := hred τ hτ
  have hγτ : Siegel (symplecticAction γ τ) := (hAct g γ hγ τ hτ).2.1
  obtain ⟨A, ε, q, hA, hT⟩ := hTransferStatement₂ g γ hγ τ hτ
  set T := transportMap A ε q
  set F' : (Fin g → ℂ) → ℂ :=
    fun w => exp (-(((a + b : ℕ) : ℂ) * q (A⁻¹ *ᵥ (w - ε)))) * F (A⁻¹ *ᵥ (w - ε))
  have hTF' : T (a + b) F' = F := transportMap_inverse A hA ε q (a + b) F
  have hF' : IsLevelTheta (a + b) (symplecticAction γ τ) F' := by
    refine (hT (a + b) (Nat.add_pos_left ha0 b) F').2 ?_
    have : (fun z => exp (((a + b : ℕ) : ℂ) * q z) * F' (A *ᵥ z + ε)) = T (a + b) F' := rfl
    rw [this, hTF']
    exact hF
  have hmem : F' ∈ productSpan a b (symplecticAction γ τ) :=
    hN a b (le_of_max_le_left ha) (le_of_max_le_left hb) _ hγτ hγred F' hF'
  have hle : productSpan a b (symplecticAction γ τ) ≤
      (productSpan a b τ).comap (T (a + b)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨f, h, hf, hh, rfl⟩
    refine Submodule.subset_span ⟨T a f, T b h, (hT a ha0 f).1 hf, (hT b hb0 h).1 hh, ?_⟩
    exact transportMap_mul A ε q a b f h
  have := hle hmem
  rwa [Submodule.mem_comap, hTF'] at this

end AbcNumberFields.ThetaHeights
