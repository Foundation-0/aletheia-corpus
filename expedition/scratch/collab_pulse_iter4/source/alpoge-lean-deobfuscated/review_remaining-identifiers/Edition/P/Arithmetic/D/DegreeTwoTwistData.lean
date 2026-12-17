/- Reading edition
Constructs scalars and node functions whose Frobenius lift orders are plus or minus one at
the four branches around a valence two component chain
-/

import P.Arithmetic.S.SemistableReductionStepStatements
import P.Arithmetic.R.ResidueOrdersAndOrderSums

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.SemistableReduction2

open Module
open scoped NNReal Classical

theorem degree_two_twist_data_exists : DegreeTwoTwistStep := by
  intro G K hT L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ h2 hPhiMem
  have hC := G.saturated_of_lift_base
  have hV := hM.toIsReductionModel
  obtain ⟨f1, f2, -, hSkel⟩ := (K.skel L S).2.2.2.1 β hβ h2
  have tt := (hSkel _ (S.swap_mem_branches_iff.mpr f1)).mpr (.inr rfl)
  unfold GaussianRayAgreement.branchLengthPairSum
  generalize S.proximity2 β = φ at *
  obtain ⟨c₁, hc1Ne, -, e1⟩ := (hM.par β).2.2 hβ
  obtain ⟨c₂, hc2Ne, -, e2⟩ := (hM.par φ).2.2 f1
  have hParValOne : ∀ γ, M.v γ.1 (M.par γ) = 1 := fun γ => (K.coord L Ω F t hB X b S M hM γ).2.2.1
  have nz : ∀ γ, M.par γ ≠ 0 := fun γ h => by simpa [h] using hParValOne γ
  have hParProd : ∀ γ c, M.par γ * M.par (S.other4 γ) = algebraMap Ω F c →
      M.v (S.other4 γ).1 (M.par γ) = b.1 c ∧ M.v γ.1 (M.par (S.other4 γ)) = b.1 c := fun γ c h =>
    ⟨by rw [← hV.ext (S.other4 γ).1, ← h, map_mul, hParValOne, mul_one], by rw [← hV.ext γ.1, ← h, map_mul, hParValOne, one_mul]⟩
  have hOtherBeta := S.other β (S.mem_int_image_iff.mp hβ)
  have hOtherPhi := S.other φ (S.mem_int_image_iff.mp f1)
  let s : S.ι → Ω := fun i => if i = β.1 then 1 else if i = (S.other4 β).1 then c₁⁻¹ else (c₁ * c₂)⁻¹
  have s0 : ∀ i, s i ≠ 0 := fun i => by
    simp only [s]
    split_ifs
    exacts [one_ne_zero, inv_ne_zero hc1Ne, inv_ne_zero (mul_ne_zero hc1Ne hc2Ne)]
  have s1 : s β.1 = 1 := if_pos rfl
  have s2 : s (S.other4 β).1 = c₁⁻¹ := (if_neg hOtherBeta).trans (if_pos rfl)
  have hsInv : s (S.other4 φ).1 = c₁⁻¹ := tt ▸ s2
  have hsPhi : s φ.1 = (c₁ * c₂)⁻¹ := (if_neg hPhiMem).trans (if_neg (tt ▸ hOtherPhi.symm))
  have a1 : M.v β.1 (M.par β)⁻¹ = b.1 (s β.1) := by rw [s1, map_inv₀, hParValOne, inv_one, map_one]
  have a2 : M.v (S.other4 β).1 (M.par β)⁻¹ = b.1 (s (S.other4 β).1) := by rw [s2, map_inv₀, map_inv₀, (hParProd β _ e1).1]
  have a3 : M.v (S.other4 φ).1 (c₁ • M.par (S.other4 φ))⁻¹ = b.1 (s (S.other4 φ).1) := by
    rw [hsInv, map_inv₀, map_inv₀, hV.val_smul3, hParValOne, mul_one]
  have hValScaled : M.v φ.1 (c₁ • M.par (S.other4 φ))⁻¹ = b.1 (s φ.1) := by
    rw [hsPhi, map_inv₀, map_inv₀, hV.val_smul3, (hParProd φ _ e2).2, map_mul]
  have ex : ∀ γ ∈ S.nodeSupport2, ∃ g : F, (M.v γ.1 g = b.1 (s γ.1) ∧ M.v (S.other4 γ).1 g = b.1 (s (S.other4 γ).1)) ∧
      (γ = β ∨ γ = S.other4 β → g = (M.par β)⁻¹) ∧ (γ = φ ∨ γ = S.other4 φ → g = (c₁ • M.par (S.other4 φ))⁻¹) := by
    intro γ hγ
    by_cases p1 : γ = β ∨ γ = S.other4 β
    · refine ⟨_, ?_, fun _ => rfl, fun p2 => False.elim ?_⟩
      · rcases p1 with rfl | rfl
        exacts [⟨a1, a2⟩, ⟨a2, by rwa [S.mapEq]⟩]
      · rcases p1 with rfl | rfl <;> rcases p2 with h | h
        exacts [f2 h.symm, hOtherBeta (tt.symm.trans (congrArg _ h.symm)), hOtherPhi (tt.trans (congrArg _ h)),
          f2 (S.swap_injective2 h).symm]
    by_cases p2 : γ = φ ∨ γ = S.other4 φ
    · refine ⟨_, ?_, fun h => (p1 h).elim, fun _ => rfl⟩
      rcases p2 with rfl | rfl
      exacts [⟨hValScaled, a3⟩, ⟨a3, by rwa [S.mapEq]⟩]
    · obtain ⟨g, hg⟩ := (hT L Ω F t hB X b S M hM γ hγ).2 _ _ (s0 γ.1) (s0 (S.other4 γ).1)
      exact ⟨g, hg, fun h => (p1 h).elim, fun h => (p2 h).elim⟩
  choose! g g1 g2 hComp10 using ex
  obtain ⟨r, -, r1, -⟩ := exists_involution_transversal S.other4 S.nodeSupport2 (fun _ => S.swap_mem_branches_iff.mpr) (fun γ _ => S.mapEq γ)
    (fun _ => S.mem_int_image_iff.mp) (fun _ => True) fun _ _ => .inl trivial
  let H : S.ComponentPlace → F := fun γ => if γ ∈ r then g γ else g (S.other4 γ)
  have H0 : ∀ γ ∈ S.nodeSupport2, H (S.other4 γ) = H γ ∧ M.v γ.1 (H γ) = b.1 (s γ.1) := fun γ hγ => by
    by_cases h : γ ∈ r
    · simp only [H, if_pos h, if_neg ((r1 γ hγ).mp h), S.mapEq]
      exact ⟨trivial, (g1 γ hγ).1⟩
    · simp only [H, if_neg h, if_pos (not_not.mp ((r1 γ hγ).not.mp h))]
      exact ⟨trivial, by simpa only [S.mapEq] using (g1 _ (S.swap_mem_branches_iff.mpr hγ)).2⟩
  have H1 : H β = (M.par β)⁻¹ := by
    simp only [H, g2 β hβ (.inl rfl), g2 _ (S.swap_mem_branches_iff.mpr hβ) (.inr rfl), ite_self]
  have H2 : H φ = (c₁ • M.par (S.other4 φ))⁻¹ := by
    simp only [H, hComp10 φ f1 (.inl rfl), hComp10 _ (S.swap_mem_branches_iff.mpr f1) (.inr rfl), ite_self]
  have inv : ∀ γ : S.ComponentPlace, γ.2.order3 (M.red γ.1 (M.par γ)⁻¹) = -1 := fun γ => by
    rw [hV.red_inv (hParValOne γ), γ.2.valuation_order_inv hC.existence3 ((hV.val_eq_one_iff_reduce_ne_zero (hParValOne γ).le).mp (hParValOne γ)), (hM.par γ).2.1]
  have cF : algebraMap Ω F c₁ ≠ 0 := (map_ne_zero _).mpr hc1Ne
  refine ⟨s, H, s0, s1, ?_, H0, fun x => ⟨fun hx => ?_, fun hx => ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [hsPhi, map_inv₀, neg_log_inv, map_mul, neg_log_mul ((map_ne_zero _).mpr hc1Ne) ((map_ne_zero _).mpr hc2Ne), GaussianRayAgreement.branchLength,
      GaussianRayAgreement.branchLength, (hParProd β _ e1).1, (hParProd φ _ e2).1]
  · rw [H1, x.valuation_order_inv hC.existence3 (nz β), (K.clear L Ω F t hB X b S M hM β).2.1 hβ x hx, neg_zero]
  · rw [H2, x.valuation_order_inv hC.existence3 (smul_ne_zero hc1Ne (nz _)), Algebra.smul_def,
      x.order_const_mul hC.existence3 hC.valZero hc1Ne,
      (K.clear L Ω F t hB X b S M hM _).2.1 (S.swap_mem_branches_iff.mpr f1) x (M.over_swap_iff.mpr hx), neg_zero]
  · rw [GaussianRayAgreement.reduceScaledValue, s1, H1, inv_one, one_smul, inv]
  · rw [GaussianRayAgreement.reduceScaledValue, s2, (H0 β hβ).1, H1, inv_inv, Algebra.smul_def, ← e1, mul_comm, inv_mul_cancel_left₀ (nz β),
      (hM.par _).2.1]
  · rw [GaussianRayAgreement.reduceScaledValue, hsInv, (H0 φ f1).1, H2, inv_inv, smul_inv₀, smul_inv_smul₀ hc1Ne, inv]
  · rw [GaussianRayAgreement.reduceScaledValue, hsPhi, H2, inv_inv, smul_inv₀, mul_comm, mul_smul, smul_inv_smul₀ hc1Ne, Algebra.smul_def, ← e2,
      mul_inv_cancel_right₀ (nz _), (hM.par _).2.1]

end ArithmeticCore.ValuedFunctionFields.SemistableReduction2
