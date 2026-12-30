module

public import AbcConjecture.Foundations.WittJets.LevelOperators.WeightedLevels
public import AbcConjecture.Foundations.WittJets.ExactJets.Submodules

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
namespace AbcFoundations.WittJets.SplitModules
open AbcFoundations.JetTheory

section Lattice
variable {α : Type*} [Lattice α] [BoundedOrder α] [IsModularLattice α] {A A' : α} (c : IsCompl A A') (B : α)
include c

theorem split_sup : ((B ⊔ A) ⊓ A' ⊔ B ⊓ A) ⊔ A = B ⊔ A := by
  rw [sup_assoc, sup_eq_right.2 (inf_le_right : B ⊓ A ≤ A), inf_sup_assoc_of_le _ le_sup_right,
    c.symm.sup_eq_top, inf_top_eq]

theorem split_inf : ((B ⊔ A) ⊓ A' ⊔ B ⊓ A) ⊓ A = B ⊓ A := by
  rw [sup_comm, sup_inf_assoc_of_le _ inf_le_right, inf_assoc, c.symm.inf_eq_bot, inf_bot_eq, sup_bot_eq]
end Lattice

variable {p m : ℕ} [Fact p.Prime] {N N' : Sm p m} {a : ℕ}

theorem ideal_eq_span_pow {n : ℕ} (I : Ideal (ZMod (p ^ n))) : ∃ i ≤ n, I = .span {(p : ZMod (p ^ n)) ^ i} := by
  have onto : Function.Surjective (Int.castRingHom (ZMod (p ^ n))) := ZMod.ringHom_surjective _
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal (I.comap (Int.castRingHom (ZMod (p ^ n))))).principal
  have dvd : d ∣ (p : ℤ) ^ n := by
    rw [← Ideal.mem_span_singleton, ← Ideal.submodule_span_eq, ← hd, Ideal.mem_comap, ← Nat.cast_pow, map_natCast,
      ZMod.natCast_self]
    exact I.zero_mem
  obtain ⟨i, hi, assoc⟩ := (dvd_prime_pow (Nat.prime_iff_prime_int.1 Fact.out) n).1 dvd
  refine ⟨i, hi, ?_⟩
  rw [← I.map_comap_of_surjective _ onto, hd, Ideal.submodule_span_eq, Ideal.span_singleton_eq_span_singleton.2 assoc,
    Ideal.map_span, Set.image_singleton, map_pow, map_natCast]

theorem eq_line_of_le_span {v : AA p m} (h : N ≤ sp v) : ∃ j ≤ m + 1, N = ln v j := by
  obtain ⟨i, hi, e⟩ := ideal_eq_span_pow (N.comap (LinearMap.toSpanSingleton _ _ v))
  refine ⟨m + 1 - i, Nat.sub_le _ _, ?_⟩
  rw [← Submodule.map_comap_eq_self (h.trans (LinearMap.span_singleton_eq_range _ _ v).le), e, ln,
    Nat.sub_sub_self hi, ← Ideal.submodule_span_eq, Submodule.map_span, Set.image_singleton]
  rfl

theorem ln_le_span_singleton₂ (v : AA p m) (j : ℕ) : ln v j ≤ sp v :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))

theorem disjoint_line {g : FinitaryGLZModPow p m} {l : ℕ} (h : N ≤ hyp g l) (j : ℕ) : Disjoint N (ln (JetTheory.fr g l) j) :=
  (isCompl_hyp g l).disjoint.symm.mono h (ln_le_span_singleton₂ _ j)

theorem span_frame_le_hyperplane (g : FinitaryGLZModPow p m) {l l' : ℕ} (h : l' ≠ l) : sp (JetTheory.fr g l') ≤ hyp g l :=
  Submodule.span_mono (Set.singleton_subset_iff.2 ⟨l', h, rfl⟩)

theorem isCompl_name (a : ℕ) : IsCompl (sp (eA a) : Sm p m) (hyp 1 a) := isCompl_hyp 1 a

theorem map_prj (B : Sm p m) (a : ℕ) : B.map (prj a) = (B ⊔ sp (eA a)) ⊓ hyp 1 a := by
  have prj_eq : ∀ v : AA p m, prj a v = v - v a • eA a := fun v => by simp [prj]
  have line : ∀ r : ZMod (p ^ (m + 1)), r • eA a ∈ (sp (eA a) : Sm p m) :=
    fun r => Submodule.smul_mem _ r (Submodule.mem_span_singleton_self _)
  ext w
  rw [Submodule.mem_map, Submodule.mem_inf, mem_hyp]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [prj_eq]
    exact ⟨Submodule.sub_mem _ (Submodule.mem_sup_left hv) (Submodule.mem_sup_right (line _)), by simp⟩
  · rintro ⟨hw, h0⟩
    obtain ⟨v, hv, z, hz, rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have hr : r = -v a := eq_neg_of_add_eq_zero_right (by simpa using h0)
    exact ⟨v, hv, by rw [prj_eq, hr, neg_smul, sub_eq_add_neg]⟩

theorem homog_single (h : N ≤ hyp 1 a) (h' : N' ≤ sp (eA a)) (c : ℤ) : Homog (Finsupp.single a c) (N ⊔ N') := by
  refine le_antisymm (sup_le ?_ ?_) (iSup_le fun _ => inf_le_left)
  · refine le_iSup_of_le 0 (le_inf le_sup_left fun v hv => ?_)
    refine (Finsupp.mem_supported' _ _).2 fun l hl => ?_
    obtain rfl : l = a := by_contra fun ne => hl (Finsupp.single_eq_of_ne ne)
    exact mem_hyp.1 (h hv)
  · refine le_iSup_of_le c (le_inf le_sup_right (h'.trans ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)))
    exact Finsupp.single_mem_supported _ _ Finsupp.single_eq_same

theorem livesOffFrameVector_of_ne {l : ℕ} (h : l ≠ a) : LivesOffFrameVector 1 a (sp (eA l) : Sm p m) ∧ LivesOffFrameVector 1 a (hyp 1 l : Sm p m) :=
  ⟨.inl ⟨Submodule.fg_span_singleton _, span_frame_le_hyperplane 1 h⟩, .inr ⟨cof_hyp 1 l, Submodule.subset_span ⟨a, h.symm, rfl⟩⟩⟩

end AbcFoundations.WittJets.SplitModules
