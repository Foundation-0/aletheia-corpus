module

public import AbcConjecture.Foundations.Spectral.ExtensionModOne.Catalyst

@[expose] public section

open Finset

namespace AbcFoundations.ExtendMod.Setup
open Extend SpectralPoints

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω] [Inhabited P]
  (D : Setup P Z Ω)

theorem exists_spectralPoint_monotone_modOne : ∃ ψ : BundledTensor ℚ (P ⊕ Z) → ℝ, Sp ψ ∧ (∀ W : BundledTensor ℚ (P ⊕ Z), W.f ≠ 0 → ψ W ≤ D.u W.f) ∧
    (∀ x : Placed P, x.T ≠ 0 → Real.exp (D.F.val x / D.G) ≤ ψ (tn (push (Sum.inl ∘ x.y) x.T))) ∧
    ∀ S T : BundledTensor ℚ (P ⊕ Z), TensorLeModOne D.O S.f T.f → ψ S ≤ ψ T := by
  have drop : ∀ U : BundledTensor ℚ (P ⊕ Z), AbcFoundations.Res U.f (1 * U).f := fun U =>
    AbcFoundations.Res.sub' (fun _ a => ((), a)) fun _ => (one_mul _).symm
  have pad : ∀ U : BundledTensor ℚ (P ⊕ Z), AbcFoundations.Res (1 * U).f U.f := fun U =>
    AbcFoundations.Res.sub' (fun _ => Prod.snd) fun _ => one_mul _
  obtain ⟨ψ, hψ, H⟩ := (gauge_ν (D := D)).sp ν_one
    {r | (∃ W : BundledTensor ℚ (P ⊕ Z), W.f ≠ 0 ∧ r = (1, W, D.u W.f, 1)) ∨
      (∃ x : Placed P, x.T ≠ 0 ∧ r = (Real.exp (D.F.val x / D.G), 1, 1, tn (push (Sum.inl ∘ x.y) x.T))) ∨
      ∃ S T : BundledTensor ℚ (P ⊕ Z), TensorLeModOne D.O S.f T.f ∧ r = (1, S, 1, T)} (by
      rintro _ (⟨W, hW, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨S, T, h, rfl⟩) U <;> simp only [one_mul]
      · exact ν_le_mul (D.u_of_ne hW ▸ Real.exp_pos _) fun r hr => (hr.res (drop U)).kronecker_left₂ W.f
      · have hφ : D.φ (push x.y x.T) = Real.exp (D.F.val x / D.G) := by rw [φ, D.F.push']; rfl
        have move : AbcFoundations.Res (push Sum.inl (push x.y x.T)) (push (Sum.inl ∘ x.y : x.V → P ⊕ Z) x.T) :=
          AbcFoundations.Res.sub' (fun _ a v => a (x.y v) v) fun _ => rfl
        rw [← hφ, ← le_inv_mul_iff₀ (D.φ_pos _)]
        exact ν_le_mul (inv_pos.2 (D.φ_pos _)) fun r hr =>
          ((hr.res (move.kr (AbcFoundations.Res.refl U.f))).of_kronecker_inl (push_ne_zero hx _)).res (pad U)
      · exact le_ν fun r hr => ν_le (Covered.of_tLe h hr))
  refine ⟨ψ, hψ, fun W hW => ?_, fun x hx => ?_, fun S T h => ?_⟩
  · simpa [hψ.one] using H _ (.inl ⟨W, hW, rfl⟩)
  · simpa [hψ.one] using H _ (.inr (.inl ⟨x, hx, rfl⟩))
  · simpa using H _ (.inr (.inr ⟨S, T, h, rfl⟩))

theorem ext_finite : ∃ G : PFun (P ⊕ Z), G.Mod D.O ∧ G.comap Sum.inl = D.F ∧ ∀ x, G.val x ≤ mean D.F D.w D.σ x := by
  obtain ⟨ψ, hψ, hu, hφ, hmod⟩ := D.exists_spectralPoint_monotone_modOne
  obtain ⟨G, hG⟩ := PFun.exists_of_spectralPoint hψ
  have hpos : ∀ x : Placed (P ⊕ Z), x.T ≠ 0 → 0 < ψ (tn (push x.y x.T)) := fun x hx =>
    let ⟨t, ht⟩ := Function.ne_iff.1 (push_ne_zero hx x.y)
    one_pos.trans_le (hψ.one_le _ t ht)
  have hG0 : ∀ {Q : Type} (H : PFun Q) (x : Placed Q), x.T = 0 → H.val x = 0 := fun H x hx =>
    (congrArg (fun T => H.val (at' T x.y)) hx).trans (H.zero _)
  have upper : ∀ x, (G.scale _ D.G_pos.le).val x ≤ mean D.F D.w D.σ x := fun x => by
    by_cases hx : x.T = 0
    · exact (hG0 _ x hx).trans_le (mean_nonneg _ _ D.nonneg x)
    rw [PFun.scale_val, hG, ← le_div_iff₀' D.G_pos, ← mean_push, Real.log_le_iff_le_exp (hpos x hx)]
    exact (hu _ (push_ne_zero hx _)).trans_eq (D.u_of_ne (push_ne_zero hx _))
  refine ⟨G.scale _ D.G_pos.le, PFun.Mod.scale (fun {V} _ _ _ _ _ _ S T y _ _ hS hT h => ?_) _ _,
    PFun.ext (funext fun x => le_antisymm ((upper _).trans_eq (D.mean_inl x)) ?_), upper⟩
  · rcases isEmpty_or_nonempty V with hV | hV
    · rw [G.onePlace S y fun v => isEmptyElim v, G.onePlace T y fun v => isEmptyElim v]
    rw [hG, hG]
    exact Real.log_le_log (hpos (at' S y) hS) (hmod _ _ (h.push y))
  · by_cases hx : x.T = 0
    · exact (hG0 _ x hx).trans_le (PFun.nonneg _ x)
    show _ ≤ D.G * G.val (at' x.T (Sum.inl ∘ x.y))
    rw [hG, ← div_le_iff₀' D.G_pos, Real.le_log_iff_exp_le (hpos (at' x.T (Sum.inl ∘ x.y)) hx)]
    exact hφ x hx

end AbcFoundations.ExtendMod.Setup
