import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.RenamingStatement

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Line
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA)

namespace LineAtFar

variable {p : ℕ} {m : ℕ} {s : FinitaryGLZModPow p m} {i : ℕ}

theorem fr_swap (hs : IsSwap s i) (l : ℕ) : JetTheory.fr s l = JetTheory.fr 1 (Equiv.swap 0 i l) := by
  simp only [JetTheory.fr, hs l]
  rfl

theorem swap_basis_zero (hs : IsSwap s i) : s.1 (eA 0) = eA i := by
  rw [hs 0, Equiv.swap_apply_left]

theorem hyp_swap (hs : IsSwap s i) : hyp s 0 = hyp 1 i := by
  unfold hyp
  congr 1
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun h => hl ?_, (fr_swap hs l).symm⟩
    rw [Set.mem_singleton_iff] at h ⊢
    exact (Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_left 0 i).symm)
  · rintro ⟨l, hl, rfl⟩
    refine ⟨Equiv.swap 0 i l, fun h => hl ?_, ?_⟩
    · rw [Set.mem_singleton_iff] at h ⊢
      exact (Equiv.swap 0 i).injective (h.trans (Equiv.swap_apply_right 0 i).symm)
    · rw [fr_swap hs, Equiv.swap_apply_self]

theorem livesOff_swap [Fact p.Prime] (hs : IsSwap s i) {N : Sm p m} (h : LivesOffFrameVector 1 0 N) : LivesOffFrameVector 1 i (mv s N) := by
  have moved := h.mv s
  rw [mul_one] at moved
  unfold LivesOffFrameVector at moved ⊢
  rw [hyp_swap hs, fr_swap hs, Equiv.swap_apply_left] at moved
  exact moved

variable [Fact p.Prime] {Ω : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ} {X : ExactModuleSystem m Ω κ}

theorem filtrationMap_aut_smul (g : FinitaryGLZModPow p m) {M : FiniteLengthSystem.{0} (Kb p)} {Φ : Ω.toPP.Hom M.toPP} (h : FiniteLengthSystem.PreservesLength Φ) (x : Ω.F) :
    homFiltration h (X.a g • x) = homFiltration ((X.act.keepsLg g).comp h) x :=
  Fil.ext (funext fun _ => rfl)

theorem over_swap (hs : IsSwap s i) {y : Ω.F} (hy : X.Over {N | LivesOffFrameVector 1 0 N} y) :
    X.Over {N | LivesOffFrameVector 1 i N} (X.a s • y) := fun M Φ h n hn => by
  rw [filtrationMap_aut_smul]
  refine hy M _ _ n fun N hN => ?_
  rw [← filtrationMap_aut_smul, X.a_zeta s (LivesOffFrameVector.adms hN)]
  exact hn _ (livesOff_swap hs hN)

end LineAtFar

open LineAtFar in
theorem lineAtFar : LineAtFar := by
  intro p _ m Ω κ X Λ s i v j hs hv0 hvi hv hj
  have fix : X.a s • Λ.line v j = Λ.line v j := Λ.swap s i v j hv0 hvi hv hj hs
  refine ⟨fix ▸ over_swap hs (Λ.lives v j hv0 hv hj), ?_⟩
  have law := congrArg (X.a s • ·) (Λ.modular v j hv0 hv hj)
  simp only [ValuePreservingAut.smul_box] at law
  rwa [fix, X.a_zeta s (.inl (fg_line (eA 0) (m + 1 - j))),
    X.a_zeta s (.inl (Submodule.fg_span_singleton (eA 0 : AA p m))), map_line₂, mv_span, Set.image_singleton,
    swap_basis_zero hs] at law

end AbcNumberFields.DegreeFree.Continued.Line
