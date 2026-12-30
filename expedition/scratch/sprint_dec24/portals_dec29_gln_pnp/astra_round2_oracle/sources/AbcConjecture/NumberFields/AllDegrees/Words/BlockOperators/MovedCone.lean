import AbcConjecture.NumberFields.AllDegrees.Words.BlockOperators.Statement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Words.WittPointBlockOperators
open AbcFoundations AbcFoundations.Heights AbcFoundations.WittJets AbcFoundations.WittJets.AutomorphicFormDictionary AbcNumberFields.DegreeFree HCone

namespace MovedCone
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : JetTheory.ResData p} {n : ℕ} {ζ : Comb W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → NameSampleSpace → ZMod (p ^ n)}

omit [Fintype σ] in
theorem chi_insert {β : σ} {T : Finset σ} (h : β ∉ T) : chi (insert β T) = Pi.single β 1 + chi T := by
  ext β' : 1
  by_cases e : β' = β
  · simp [chi, e, h]
  · simp [chi, e]

omit [Fintype σ] in
theorem chi_empty : chi (∅ : Finset σ) = 0 := by
  ext β : 1
  simp [chi]

theorem movedCone_zero_eq_zero (d : Dat ζ κ j E) : conePoint₂ ζ j E 0 0 0 = 0 := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  have h := zeta.smul (frG 0 E) 0 (wtG n j 0 0) (d.unif_frG 0)
  have w : wtG n j (0 : σ → ℝ≥0) 0 = 0 := funext fun q => by simp [wtG]
  simp only [zero_smul, HCone.zero_smul] at h
  change ζ (frG 0 E) (wtG n j 0 0) = 0
  rw [w]
  exact h

theorem blockSumPoint_insert₂ (d : Dat ζ κ j E) {β : σ} {T : Finset σ} (h : β ∉ T) :
    conePoint₂ ζ j E 0 (chi (insert β T)) 0 = (d.lw β 0).up ⊞₂ conePoint₂ ζ j E 0 (chi T) 0 := by
  have single := d.conePoint_single_zero 0 β
  simp only [Pi.zero_apply, Int.cast_zero] at single
  rw [← single, ← d.conePoint_add, chi_insert h, add_zero]

theorem shifts_zero {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} (φ : End M) : Shifts φ 0 0 0 := fun a => by
  rw [sub_zero, Fil.zero_step]
  split_ifs
  · exact le_top
  · exact (PP.Sub.mapEnd_bot φ).le

theorem shifts_orderedBlockProd (d : Dat ζ κ j E) {D : ℕ} {c : ℝ} (u : ∀ β, WittVectorAction (d.lw β) D c)
    (ξ : WittPolynomials.Pt p σ (PrimeFieldClosure₂ p)) (β : σ) {y : W.M.F} {ε : ℝ}
    (h : Shifts ((u β).U (ξ β)).1 (d.lw β 0).up y ε) :
    Shifts (orderedBlockProd fun β => ((u β).U (ξ β)).1) (d.lw β 0).up y ε := by
  set f : σ → End W.M := fun β => ((u β).U (ξ β)).1
  have com : ∀ a b, Commute (f a) (f b) := fun a b => by
    rcases eq_or_ne a b with rfl | ne
    · exact Commute.refl _
    · exact ((u a).over (ξ a)).commute (d.keeps_lw_of_ne ne) ((u b).over (ξ b))
  have mem : β ∈ (Finset.univ : Finset σ).toList := Finset.mem_toList.2 (Finset.mem_univ β)
  have nd := Finset.nodup_toList (Finset.univ : Finset σ)
  have split : orderedBlockProd f = f β * ((Finset.univ.toList.erase β).map f).prod := by
    rw [orderedBlockProd, ← List.prod_cons, ← List.map_cons]
    exact ((List.perm_cons_erase mem).map f).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun a b => com a b))
  have stab : ∀ a, JetTheory.Stab ((Finset.univ.toList.erase β).map f).prod ((d.lw β 0).up.step a) := fun a =>
    List.prod_induction (fun φ => JetTheory.Stab φ _) (fun _ _ h h' => h.mul h') (JetTheory.Stab.one _) fun x hx => by
      obtain ⟨β', hβ', rfl⟩ := List.mem_map.1 hx
      have ne : β' ≠ β := (nd.mem_erase_iff.1 hβ').1
      exact (u β').stab_U (ξ β') fun z => (d.keeps_lw_of_ne ne z 0).1 a
  rw [split]
  simpa using h.mul (Shifts.of_stab stab)

end MovedCone

open MovedCone in
theorem movedCone : MovedCone := by
  intro p _ _ W n ζ κ σ _ _ j E d D c u ξ t cone ε cone_empty cone_insert shift T
  induction T using Finset.induction_on with
  | empty =>
    rw [chi_empty, movedCone_zero_eq_zero d, cone_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact shifts_zero _
  | insert β T hβ ih =>
    rw [blockSumPoint_insert₂ d hβ, cone_insert β T hβ, Finset.card_insert_of_notMem hβ, Nat.cast_succ, add_one_mul]
    exact ((shifts_orderedBlockProd d u ξ β (shift β)).box ih).mono (add_comm _ _).le

end AbcNumberFields.DegreeFree.Words.WittPointBlockOperators
