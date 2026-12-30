module

public import AbcConjecture.Foundations.WittJets.LengthDimension.JointLaws
public import AbcConjecture.Foundations.WittJets.LengthDimension.Subquotient
public import AbcConjecture.Foundations.WittJets.LevelOperators.Main
import AbcConjecture.Foundations.WittJets.LengthDimension.BlockProducts.PolynomialFamilies
import AbcConjecture.Foundations.WittJets.LengthDimension.BlockProducts.CellIdempotents

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.AutomorphicFormDictionary
open FiniteLengthSystem PP
open HCone AbcFoundations.JetTheory
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} {n : ℕ} {ζ : Heights.Comb W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → NameSampleSpace → ZMod (p ^ n)}

omit [Fintype σ] in
private theorem chi_insert {β : σ} {T : Finset σ} (h : β ∉ T) : chi (insert β T) = Pi.single β 1 + chi T := by
  ext β' : 1
  by_cases e : β' = β
  · simp [chi, e, h]
  · simp [chi, e]

namespace Dat
variable (d : Dat ζ κ j E)

private theorem conePoint_insert (z : σ → ℤ) {β : σ} {T : Finset σ} (h : β ∉ T) :
    conePoint₂ ζ j E z (chi (insert β T)) 0 = (d.lw β (z β)).up ⊞₂ conePoint₂ ζ j E z (chi T) 0 := by
  rw [← d.conePoint_single_zero, ← d.conePoint_add, chi_insert h, add_zero]

include d in
private theorem conePoint_congr {z z' : σ → ℤ} {T : Finset σ} (h : ∀ β ∈ T, z β = z' β) :
    conePoint₂ ζ j E z (chi T) 0 = conePoint₂ ζ j E z' (chi T) 0 := by
  induction T using Finset.induction_on with
  | empty => exact (d.fix z fun _ => le_rfl).trans (d.fix z' fun _ => le_rfl).symm
  | insert β T hβ ih =>
    rw [d.conePoint_insert z hβ, d.conePoint_insert z' hβ, h β (Finset.mem_insert_self β T),
      ih fun β' hβ' => h β' (Finset.mem_insert_of_mem hβ')]

private theorem keep (β β' : σ) (h : β ≠ β') (w w') :
    (d.lw β w).Keeps (d.lw β' w').up ∧ (d.lw β w).Keeps (d.lw β' w').dn := d.keeps_lw_of_ne h w w'

variable {d} {D : ℕ} {c : ℝ} (u : ∀ β, WittVectorAction (d.lw β) D c)

private def jU (ξ : WittJets.WittPolynomials.Pt p σ (PrimeFieldClosure₂ p)) : (End W.M)ˣ :=
  bunit d.keep (fun β => (u β).U (ξ β)) fun β => (u β).over (ξ β)

private theorem jU_val_eq_orderedBlockProd (ξ : WittJets.WittPolynomials.Pt p σ (PrimeFieldClosure₂ p)) : (jU u ξ).1 = orderedBlockProd fun β => ((u β).U (ξ β)).1 := rfl
private theorem jointProduct_inv (ξ : WittJets.WittPolynomials.Pt p σ (PrimeFieldClosure₂ p)) : (jU u ξ)⁻¹.1 = orderedBlockProd fun β => ((u β).U (ξ β))⁻¹.1 := rfl

private theorem jointProduct_zero : jU u 0 = 1 := Units.ext (by simp only [jU_val_eq_orderedBlockProd, Pi.zero_apply, WittVectorAction.U_zero]; exact orderedBlockProd_one)

private theorem homPoly_orderedBlockProd {f : σ → WittVector p (PrimeFieldClosure₂ p) → End W.M} {co : ∀ β, (Fin (j β + 1) →₀ ℕ) → End W.M}
    (hf : ∀ β ξ, Over (d.lw β) (f β ξ)) (gr : ∀ β, Graded (d.lw β 0) D (f β) (co β)) :
    d.geo.HomPoly D fun ξ => orderedBlockProd fun β => f β (ξ β) := fun k k' => by
  have cell := d.geo.e_lvl d.isCells.z_up d.isCells.z_dn D
  have pr : ∀ (k : σ → ℤ) β, Over (d.lw β) ((d.lw β 0).pr p D (k β)) := fun _ _ => .fn 0 _
  obtain ⟨x, wt, val⟩ := list_prod_mem_pol (fun β => (gr β).mem_pol (k' β) (k β)) Finset.univ.toList
  refine ⟨x, fun I hI β => ?_, fun ξ => ?_⟩
  · rw [wt I hI, Finset.sum_map_toList, Finset.univ_sum_single]
  · rw [cell, cell, orderedBlockProd_mul d.keep (pr k') fun β => hf β _,
      orderedBlockProd_mul d.keep (fun β => (pr k' β).mul (hf β _)) (pr k)]
    exact val ξ

private theorem stab_jointProduct {S : W.M.Sub Unit} (h : ∀ β w, (d.lw β w).KeepsSub S) (ξ : WittJets.WittPolynomials.Pt p σ (PrimeFieldClosure₂ p)) :
    Stab (jU u ξ).1 S := stab_list_prod (fun β => (u β).stab_U _ (h β)) _

private theorem jointProduct_commute_e_preimage (ξ : WittJets.WittPolynomials.Pt p σ (PrimeFieldClosure₂ p)) {F : Set (σ → ℝ)} (hF : MeasurableSet F) :
    Commute (jU u ξ).1 (d.geo.e (vv ⁻¹' F)) :=
  d.geo.commute_e (measurable_levelCoord hF) (stab_jointProduct u (fun β w => d.keeps_v β w hF) ξ)
    (stab_jointProduct u (fun β w => d.keeps_v β w hF.compl) ξ)

private theorem cell_mapEnd_jointProduct (ξ : WittJets.WittPolynomials.Pt p σ (PrimeFieldClosure₂ p)) (β : σ) (a : ℝ) :
    (d.C.cell {ω | a ≤ (ω β).2}).mapEnd (jU u ξ).1 = d.C.cell {ω | a ≤ (ω β).2} := by
  rw [d.isCells.x_up, ← d.conePoint_zero_single 0]
  exact eq_of_le_of_length_le₂ (stab_jointProduct u (fun β' w => d.keeps_off β' w 0 rfl a) ξ) (length_mapEnd_unit _ _).ge

variable (hc : 0 ≤ c)
include hc

private theorem shifts_jointProduct_cocycle (ξ ε : WittJets.WittPolynomials.Pt p σ (PrimeFieldClosure₂ p)) (β : σ) :
    Shifts ((jU u ε)⁻¹ * (jU u ξ)⁻¹ * jU u (ξ + ε)).1 (d.lw β 0).up (d.lw β 0).up
      (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have inv : ∀ (ξ : WittJets.WittPolynomials.Pt p σ (PrimeFieldClosure₂ p)) β, Over (d.lw β) ((u β).U (ξ β))⁻¹.1 := fun ξ β => ((u β).over _).inv
  rw [Units.val_mul, Units.val_mul, jointProduct_inv, jointProduct_inv, jU_val_eq_orderedBlockProd, orderedBlockProd_mul d.keep (inv ε) (inv ξ),
    orderedBlockProd_mul d.keep (fun β => (inv ε β).mul (inv ξ β)) fun β => (u β).over _, ← Finset.card_univ,
    ← Finset.length_toList]
  refine shifts_list_prod (fun β' => ?_) _
  by_cases h : β' = β
  · subst h
    exact (near_unit_iff.1 ((u β').cocycleNear (ξ β') (ε β'))).1
  · have kept := fun a w => (d.keeps_lw_of_ne h w 0).1 a
    refine (Shifts.of_stab fun a => ?_).mono (by positivity)
    exact (((u β').stab_inv _ (kept a)).mul ((u β').stab_inv _ (kept a))).mul ((u β').stab_U _ (kept a))

private theorem shifts_block {z z' : σ → ℤ} {β : σ} (h₀ : z β = 0) (off : ∀ β', β' ≠ β → z' β' = z β')
    (T : Finset σ) : Shifts ((u β).U (z' β)).1 (conePoint₂ ζ j E z (chi T) 0) (conePoint₂ ζ j E z' (chi T) 0) (c / (p : ℝ) ^ D) := by
  have rest : ∀ T : Finset σ, β ∉ T → Shifts ((u β).U (z' β)).1 (conePoint₂ ζ j E z (chi T) 0) (conePoint₂ ζ j E z' (chi T) 0) 0 :=
    fun T hT => by
    rw [d.conePoint_congr (z := z') (z' := z) fun β' hβ' => off β' fun e => hT (e ▸ hβ')]
    exact .of_stab fun a => (u β).stab_U _ fun w => d.keeps_off β w z (ite_eq_right hT) a
  by_cases hβ : β ∈ T
  · rw [← Finset.insert_erase hβ, d.conePoint_insert z (T.notMem_erase β), d.conePoint_insert z' (T.notMem_erase β), h₀,
      Int.cast_zero]
    simpa only [add_zero] using (near_unit_iff.1 ((u β).pt (z' β))).1.box (rest _ (T.notMem_erase β))
  · exact (rest T hβ).mono (by positivity)

private theorem shifts_list (z : σ → ℤ) (T : Finset σ) {l : List σ} (hl : l.Nodup) :
    Shifts (l.map fun β => ((u β).U (z β)).1).prod (conePoint₂ ζ j E 0 (chi T) 0)
      (conePoint₂ ζ j E (fun β => if β ∈ l then z β else 0) (chi T) 0) (l.length * (c / (p : ℝ) ^ D)) := by
  induction l with
  | nil => simpa [Pi.zero_def] using Shifts.of_stab fun a => Stab.one ((conePoint₂ ζ j E 0 (chi T) 0).step a)
  | cons β l ih =>
    obtain ⟨hβ, hl⟩ := List.nodup_cons.1 hl
    have step := shifts_block u hc (z := fun β => if β ∈ l then z β else 0)
      (z' := fun β' => if β' ∈ β :: l then z β' else 0) (ite_eq_right hβ) (fun β' h => by simp [h]) T
    rw [ite_eq_left List.mem_cons_self] at step
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    exact (step.mul (ih hl)).mono (add_comm _ _).le

private theorem shifts_jointProduct_integerPoint (z : σ → ℤ) (T : Finset σ) : Shifts (jU u (WittJets.WittPolynomials.auxiliaryPoint p (PrimeFieldClosure₂ p) z)).1 (conePoint₂ ζ j E 0 (chi T) 0)
    (conePoint₂ ζ j E z (chi T) 0) (Fintype.card σ * (c / (p : ℝ) ^ D)) := by
  have all := shifts_list u hc z T Finset.univ.nodup_toList
  simp only [Finset.mem_toList, Finset.mem_univ, ite_true, Finset.length_toList, Finset.card_univ] at all
  exact all
end Dat

theorem Dat.exists_wData (d : Dat ζ κ j E) (hp : p ≠ 2) : ∃ c : ℕ, ∀ᶠ D in atTop, Nonempty (PolynomialUnitFamily d.geo D c) := by
  choose c hc using fun β => exists_wAct hp (d.b.X β) (d.b.lg β)
  obtain ⟨C, hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨Fintype.card σ * ⌈C⌉₊, (eventually_all.2 hc).mono fun D hD => ?_⟩
  let u : ∀ β, WittVectorAction (d.lw β) D ⌈C⌉₊ := fun β => (hD β).some.mono ((hC ⟨β, rfl⟩).trans (Nat.le_ceil C))
  have const : ((Fintype.card σ * ⌈C⌉₊ : ℕ) : ℝ) / (p : ℝ) ^ D = Fintype.card σ * (⌈C⌉₊ / (p : ℝ) ^ D) := by
    rw [Nat.cast_mul, mul_div_assoc]
  refine ⟨{ U := jU u
            zero := jointProduct_zero u
            poly := homPoly_orderedBlockProd (fun β => (u β).over) fun β => (u β).graded
            poly_inv := homPoly_orderedBlockProd (fun β ξ => ((u β).over ξ).inv) fun β => (u β).graded'
            commV := fun ξ _ => jointProduct_commute_e_preimage u ξ
            keepX := cell_mapEnd_jointProduct u
            cocycleCellLe := fun ξ ε β a => ?_
            pt := fun z T a => const ▸ shifts_jointProduct_integerPoint u (Nat.cast_nonneg _) z T a }⟩
  rw [const]
  exact (congrArg _ (d.isCells.z_up β a)).trans_le
    ((shifts_jointProduct_cocycle u (Nat.cast_nonneg _) ξ ε β a).trans_eq (d.isCells.z_up β _).symm)

end AbcFoundations.WittJets.AutomorphicFormDictionary
