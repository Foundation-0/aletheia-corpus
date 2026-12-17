/- Reading edition
Combines the iterated comap chain with division coefficient matrices to show each mapped
chain stage lies in the local sum space attached to the corresponding saturated piece.
-/

module

public import P.Zeta.N.NodePolynomialDivisionLifts
public import P.Zeta.I.IteratedComapChainRelations
public import P.Zeta.P.PadicJetRelativeIndexBound
public import P.Zeta.T.TruncationMatricesAndChains
public import P.Zeta.S.ShiftedMultiplicationMatrices

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.BlockChain

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial

variable {A : ArithmeticModel} {k : ℕ} (F : UniformNodeData A k)

theorem map_chain_le_localSum (ℓ : Nat.Primes) {b : ℕ} (hb : 1 ≤ b) (hBDvd : b ∣ 2 * F.radius8)
    {B : ℕ → SaturatedFamily A.M} (hB : Antitone B) (hfin : ∀ i, (B i).HasFiniteDegree) {t : ℕ} (ht : t < 2 * F.radius8 / b) :
    (comapChain (A.pl ℓ).T ((A.placeImage ℓ (F.stackedSampledJets b B)).map F.nodeInterpolationMatrix) (fun s => divCoeffMatrix F b (s * b)) t).map
        (divCoeffMatrix F b (t * b)) ≤
      F.jetPolyImage ℓ (B (2 * F.radius8 - t * b)) b (2 * F.radius8 - t * b) := by
  have hm : t * b + b ≤ 2 * F.radius8 := by
    have h1 : t + 1 ≤ 2 * F.radius8 / b := ht
    calc t * b + b = (t + 1) * b := by ring
      _ ≤ 2 * F.radius8 / b * b := Nat.mul_le_mul_right _ h1
      _ ≤ 2 * F.radius8 := Nat.div_mul_le_self _ _
  have hComplement : TruncationMatrices.upperMask F (t * b) = 1 - TruncationMatrices.lowerMask F (t * b) := by
    unfold TruncationMatrices.upperMask TruncationMatrices.lowerMask
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
    congr 1
    funext q
    split_ifs <;> omega
  have hMapEq : (A.placeImage ℓ (F.stackedSampledJets b B) ⊓ SubmoduleModel.Sub.comap2 (TruncationMatrices.lowerMask F (t * b)) ⊥).map
      (TruncationMatrices.upperMask F (t * b)) =
      A.placeImage ℓ (F.stackedSampledJets b B) ⊓ SubmoduleModel.Sub.comap2 (TruncationMatrices.lowerMask F (t * b)) ⊥ := by
    letI : Module ℤ (A.pl ℓ).T.W := (A.pl ℓ).T.mod
    have key : ∀ y ∈ (A.placeImage ℓ (F.stackedSampledJets b B) ⊓ SubmoduleModel.Sub.comap2 (TruncationMatrices.lowerMask F (t * b)) ⊥).1,
        act2 (A.pl ℓ).T.W (TruncationMatrices.upperMask F (t * b)) y = y := by
      intro y hy
      have h0 := SubmoduleModel.Sub.mem_comap2.1 (SubmoduleModel.Sub.le_iff_pointwise.1 inf_le_right hy)
      simp only [SubmoduleModel.Sub.val_bot2, Submodule.mem_bot] at h0
      rw [hComplement, arithmeticAction_sub_apply, arithmeticAction_one_apply, h0, sub_zero]
    ext x
    rw [SubmoduleModel.Sub.mem_map2]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [key y hy]; exact hy
    · intro hx
      exact ⟨x, hx, key x hx⟩
  calc _ ≤ ((A.placeImage ℓ (F.stackedSampledJets b B) ⊓ SubmoduleModel.Sub.comap2 (TruncationMatrices.lowerMask F (t * b)) ⊥).map F.nodeInterpolationMatrix).map
          (divCoeffMatrix F b (t * b)) :=
        SubmoduleModel.Sub.map_mono2 _ (TruncationMatrices.chain_le_inf_comap_map F ℓ hb hBDvd hB hfin ht)
    _ = (A.placeImage ℓ (F.stackedSampledJets b B) ⊓ SubmoduleModel.Sub.comap2 (TruncationMatrices.lowerMask F (t * b)) ⊥).map
          (TruncationMatrices.shiftedCoeffMatrix F b (t * b)) := by
        conv_lhs => rw [← hMapEq]
        rw [SubmoduleModel.Sub.map_map2, SubmoduleModel.Sub.map_map2,
          TruncationMatrices.divMatrix_mul_projector_mul_upperMask F hm]
    _ ≤ _ := TruncationMatrices.inf_comap_map_le_localSum F ℓ hb hBDvd hB hfin ht

end ZetaTheory.Probabilistic.BlockChain
