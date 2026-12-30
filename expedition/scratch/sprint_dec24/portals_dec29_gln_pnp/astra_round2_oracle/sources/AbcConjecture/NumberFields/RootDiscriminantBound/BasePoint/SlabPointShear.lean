import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone
open AbcNumberFields.E (IVar IsConfiguration₂ Off mvF)
open AbcNumberFields.E.Scale (app Sep wtN)
open AbcNumberFields.G (Blk BlockVariableName)

variable {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : Ctx A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

omit [DecidableEq ι] in
private theorem sep_top (hR : RungLaws K dep τ) :
    Sep (fun β : Blk dep => base K dep τ (β, false)) fun β => (Sum.inr (β, true) : VariableIndex K dep) := by
  refine ⟨fun β β' h => congrArg Prod.fst (hR.base_inj h), fun β β' => ?_⟩
  change rung K dep β (rr K τ (G.Blk.l β)) ≠ _
  exact hR.chainVariable_ne β β' _

omit [DecidableEq ι] in
private theorem weight_top_eq (hR : RungLaws K dep τ) (ω : ι → ℝ≥0) (β : Blk dep)
    (h : ω (G.Blk.l β) = τ (G.Blk.l β)) :
    (fun j => (a0 K dep τ + thI K dep τ ω) (base K dep τ (β, false), j)) =
      fun j => (a0 K dep τ + thI K dep τ ω) (Sum.inr (β, true), j) := by
  funext j
  have h₁ : thI K dep τ ω (base K dep τ (β, false), j) = 0 := (hR.thI_base ω).1 (β, false) j
  change a0 K dep τ (base K dep τ (β, false), j) + thI K dep τ ω (base K dep τ (β, false), j) =
    0 + th K dep τ ω ((β, true), j)
  rw [h₁, hR.a0_top β j]
  simp [th, h]

theorem anchorShearOf : AnchorShearOf := by
  intro rungCombinatoricsOf₂ standardRepLaws₂ rowFacts boxMoves rpDist A n ι _ _ K dep τ hK hS R q m hg ω z g hz hoff
  have hR := rungCombinatoricsOf₂ K dep τ hK hS
  have L := standardRepLaws₂ K hK R.Z (K.rows (VariableIndex K dep))
  have hrow := (rowFacts K).1 (VariableIndex K dep)
  have hloc := R.conf.1
  have h2 : 1 + 1 ≤ K.Q ^ 60 :=
    le_trans (by norm_num) (le_trans hK.Q_ge (Nat.le_self_pow (by norm_num) _))
  have h6 : 3 + 3 ≤ K.Q ^ 59 :=
    le_trans (by norm_num) (le_trans hK.Q_ge (Nat.le_self_pow (by norm_num) _))
  set top : Blk dep → VariableIndex K dep := fun β => base K dep τ (β, false)
  set bot : Blk dep → VariableIndex K dep := fun β => Sum.inr (β, true)
  have hsep : Sep top bot := sep_top hR
  have hkind : ∀ β, Kind.int (top β) = false ∧ Kind.int (bot β) = true :=
    fun β => ⟨hR.kind.2 (β, false), rfl⟩
  have rw₀ : K.IsStandardRep R.Z (K.rows _) (a0 K dep τ + thI K dep τ ω) (R.y₀ ⊞₂ R.Θ ω)
      (K.er 60 + K.er 60 + 1) 100 (1 + 1 + 1) :=
    L.box _ _ _ _ _ _ _ _ _ R.rep₀' (R.repΘ' ω) h2
  have rw₁ : K.IsStandardRep R.Z (shearO top bot (fun _ => (0 : A.O)) (K.rows _)) (a0 K dep τ + thI K dep τ ω)
      (R.y₀ ⊞₂ R.Θ ω) (K.er 60 + K.er 60 + 1) (99 + 1) (1 + 1 + 1) :=
    (L.shear top bot _ _ _ _ _ _ hsep fun _ => Or.inl rfl).2 rw₀
  have hpull := (hrow.shear top bot (fun β => z (G.Blk.l β)) hsep).2.2 hkind fun _ => 0
  have hoff' : Off (mvF g R.Z) (app (shT K dep τ z) R.Z) (((1 : ℕ) : ℝ) * K.π) := by
    rwa [Nat.cast_one, one_mul]
  have L₀ := standardRepLaws₂ K hK R.Z (shearO top bot (fun _ => (0 : A.O)) (K.rows (VariableIndex K dep)))
  have rs := L₀.carry R.Z (shT K dep τ z) _ g _ _ _ 99 1 _ hloc hoff' hpull rw₁
  have rz : K.IsStandardRep R.Z (K.rows _) (a0 K dep τ + thI K dep τ ω) (g • (R.y₀ ⊞₂ R.Θ ω))
      (K.er 60 + K.er 60 + 1) 99 (1 + 1 + 1) := by
    refine (L.shear top bot _ _ _ _ _ _ hsep fun β => ?_).1 rs
    by_cases h : ω (G.Blk.l β) = τ (G.Blk.l β)
    · refine Or.inr fun l => le_of_eq ?_
      exact congrArg (fun f => lev f l) (weight_top_eq hR ω β h)
    · refine Or.inl ?_
      simp [hz _ h, Ctx.val]
  have fam : K.S.Fam R.Z ((10 : ℕ) * K.π) :=
    ((boxMoves K hK).2 R.Z (sz K dep) R.conf hR.card.1).1 (fun α => (hR.size α).2) 10 (by norm_num)
  have hd := rpDist K hK R.Z _ _ _ _ _ _ _ 99 100 _ _ fam rz rw₀ (by norm_num) (by norm_num) h6
  have one_le := hK.one_le_geomScale (i := 60) (by norm_num)
  have hdw : dist (g • (R.y₀ ⊞₂ R.Θ ω)) (R.y₀ ⊞₂ R.Θ ω) ≤ 7 * K.er 60 := by
    have := (abs_le.1 hd.1).2
    rw [hd.2.2.2.2, sub_zero] at this
    linarith
  have hν : dist (g • R.referenceLattice q m ω) (R.referenceLattice q m ω) ≤ m * (7 * K.er 60) := by
    unfold Ref.referenceLattice
    rw [← (A.nu_smul q g ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω)) 0 Chain.o).1]
    refine ((A.pl q).dist_nu_le _ _).trans ?_
    rw [LeveledPartitionPartyModel.mv_smul, ← LeveledPartitionPartyModel.smul_def, HCone.dist_smul, NNReal.coe_natCast]
    exact mul_le_mul_of_nonneg_left hdw (Nat.cast_nonneg m)
  have hlog : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have hmL : m * Real.log (q : ℕ) ≤ K.L := hg.hi.trans (by linarith [hK.zs.1])
  have hfin : K.L * (7 * K.er 60) ≤ K.er 10 * K.J := by
    have e₁ := hK.hundred_mul_geomScale_le (i := 10) (j := 73) (by norm_num)
    have e₂ := hK.geomScale_pos 73
    have e₃ := Ctx.Nums.L_mul_geomScale (K := K) 60
    have hJ := hK.J_pos
    calc K.L * (7 * K.er 60) = 7 * (K.er 73 * K.J) := by rw [← e₃]; ring
      _ ≤ 100 * K.er 73 * K.J := by nlinarith
      _ ≤ K.er 10 * K.J := mul_le_mul_of_nonneg_right e₁ hJ.le
  calc Real.log (q : ℕ) * dist (g • R.referenceLattice q m ω) (R.referenceLattice q m ω)
      ≤ Real.log (q : ℕ) * (m * (7 * K.er 60)) := mul_le_mul_of_nonneg_left hν hlog
    _ = (m * Real.log (q : ℕ)) * (7 * K.er 60) := by ring
    _ ≤ K.L * (7 * K.er 60) := mul_le_mul_of_nonneg_right hmL (by linarith)
    _ ≤ K.er 10 * K.J := hfin

end AbcNumberFields.DegreeFree.Layer.Bounded
