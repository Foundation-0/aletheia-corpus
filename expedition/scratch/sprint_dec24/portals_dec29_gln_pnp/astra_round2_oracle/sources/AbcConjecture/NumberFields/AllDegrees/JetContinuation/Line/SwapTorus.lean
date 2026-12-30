import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.Statement

open Filter
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Line
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA)

namespace SwapTorus

variable {p m : ℕ}

theorem swap_basis_of_ne {s : FinitaryGLZModPow p m} {i a : ℕ} (hs : IsSwap s i) (ha0 : a ≠ 0) (hai : a ≠ i) : s.1 (eA a) = eA a := by
  rw [hs, Equiv.swap_apply_of_ne_of_ne ha0 hai]

variable [Fact p.Prime]

theorem mv_hyp_swap {s : FinitaryGLZModPow p m} {i a : ℕ} (hs : IsSwap s i) (ha0 : a ≠ 0) (hai : a ≠ i) :
    mv s (hyp 1 a) = hyp 1 a := by
  have hsa : Equiv.swap 0 i a = a := Equiv.swap_apply_of_ne_of_ne ha0 hai
  have ne : ∀ l, l ≠ a → Equiv.swap 0 i l ≠ a := fun l hl h =>
    hl ((Equiv.swap 0 i).injective (h.trans hsa.symm))
  rw [mv_hyp, mul_one, hyp, hyp]
  congr 1
  ext v
  constructor
  · rintro ⟨l, hl, rfl⟩
    exact ⟨Equiv.swap 0 i l, ne l hl, (hs l).symm⟩
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, ne l hl, ?_⟩
    change s.1 (eA _) = eA l
    rw [hs, Equiv.swap_apply_self]

variable {Ω : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ}

theorem swap_level_of_ne (X : ExactModuleSystem m Ω κ) {s : FinitaryGLZModPow p m} {i a : ℕ} (hs : IsSwap s i) (ha0 : a ≠ 0) (hai : a ≠ i) :
    X.mvL s (X.nl a) = X.nl a := by
  refine Lvl.ext ?_ ?_
  · change X.act.fil s (X.nl a).up = (X.nl a).up
    rw [X.nl_up_eq_zeta_span_eA, X.equi s _ (.inl (Submodule.fg_span_singleton _)), sp, mv_span, Set.image_singleton,
      swap_basis_of_ne hs ha0 hai]
  · change X.act.fil s (X.nl a).dn = (X.nl a).dn
    rw [X.nameLevel_down, X.equi s _ (.inr (CoordinateModules.cof_hyp_one a)), mv_hyp_swap hs ha0 hai]

end SwapTorus

open SwapTorus in
theorem swapTorus : SwapTorus := by
  intro hNL p _ m Ω κ X s i a t y y' hs ha0 hai hy hT
  have comm : ∀ D, X.a s • ofUnit ((X.nl a).tor p D (rootUnit D t)) • y =
      ofUnit ((X.nl a).tor p D (rootUnit D t)) • y := fun D => by
    rw [smul_smul, X.a_mul_tor, swap_level_of_ne X hs ha0 hai, mul_smul, hy]
  have hT' : TendsNear p (fun D => ofUnit ((X.nl a).tor p D (rootUnit D t)) • y) (X.a s • y') := by
    obtain ⟨c, hc⟩ := hT
    refine ⟨c, hc.mono fun D hD => ?_⟩
    have h := hD.smul (X.a s)
    rwa [comm D] at h
  exact ((hNL p Ω _).2.1 _ _ hT hT').symm

end AbcNumberFields.DegreeFree.Continued.Line
