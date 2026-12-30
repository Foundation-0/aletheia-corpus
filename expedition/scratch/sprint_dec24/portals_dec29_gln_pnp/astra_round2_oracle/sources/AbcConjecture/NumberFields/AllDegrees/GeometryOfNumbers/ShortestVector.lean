import AbcConjecture.NumberFields.AllDegrees.Lattice

namespace AbcNumberFields.DegreeFree
open scoped InnerProductSpace
open InnerProductSpace Submodule

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


theorem exists_norm_le_of_linearIndependent {d : ℕ} (b : Fin d → E) (hb : LinearIndependent ℝ b) (hd : 0 < d) :
    ∃ v ∈ span ℤ (Set.range b), v ≠ 0 ∧ ∀ x ∈ span ℤ (Set.range b), x ≠ 0 → ‖v‖ ≤ ‖x‖ := by
  classical
  set f := Fintype.linearCombination ℝ b with hf_def
  have hinj : Function.Injective f := hb.fintypeLinearCombination_injective
  obtain ⟨K, -, hK⟩ := (LinearMap.injective_iff_antilipschitz f).mp hinj
  have hmem : ∀ x, x ∈ span ℤ (Set.range b) ↔ ∃ c : Fin d → ℤ, f (fun i => (c i : ℝ)) = x := by
    intro x
    rw [Submodule.mem_span_range_iff_exists_fun]
    simp [hf_def, Fintype.linearCombination_apply, Int.cast_smul_eq_zsmul]
  set R := ‖b ⟨0, hd⟩‖
  set N : ℕ := ⌈(K : ℝ) * R⌉₊
  set box : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N with hbox
  set T : Set E := {x | x ∈ span ℤ (Set.range b) ∧ x ≠ 0 ∧ ‖x‖ ≤ R}
  have hT : T.Finite := by
    refine ((box : Set (Fin d → ℤ)).toFinite.image (fun c => f (fun i => (c i : ℝ)))).subset ?_
    rintro x ⟨hx, -, hxR⟩
    obtain ⟨c, rfl⟩ := (hmem x).1 hx
    refine ⟨c, ?_, rfl⟩
    rw [Finset.mem_coe, hbox, Fintype.mem_piFinset]
    intro i
    have h1 : ‖(fun i => (c i : ℝ))‖ ≤ K * ‖f (fun i => (c i : ℝ))‖ :=
      ZeroHomClass.bound_of_antilipschitz f hK _
    have h2 : |(c i : ℝ)| ≤ N := by
      calc |(c i : ℝ)| = ‖(fun i => (c i : ℝ)) i‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fun i => (c i : ℝ)‖ := norm_le_pi_norm (fun i => (c i : ℝ)) i
        _ ≤ K * R := h1.trans (by gcongr)
        _ ≤ N := Nat.le_ceil _
    have h3 : |c i| ≤ (N : ℤ) := by exact_mod_cast h2
    exact Finset.mem_Icc.mpr (abs_le.mp h3)
  have hne : T.Nonempty := ⟨b ⟨0, hd⟩, subset_span ⟨_, rfl⟩, hb.ne_zero _, le_rfl⟩
  obtain ⟨v, ⟨hv, hv0, hvR⟩, hmin⟩ := Set.exists_min_image T (fun x => ‖x‖) hT hne
  refine ⟨v, hv, hv0, fun x hx hx0 => ?_⟩
  by_cases hxR : ‖x‖ ≤ R
  · exact hmin x ⟨hx, hx0, hxR⟩
  · exact hvR.trans (le_of_not_ge hxR)

end AbcNumberFields.DegreeFree
