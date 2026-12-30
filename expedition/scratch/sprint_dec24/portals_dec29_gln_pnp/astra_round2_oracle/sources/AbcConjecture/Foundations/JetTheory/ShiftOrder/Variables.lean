module

public import AbcConjecture.Foundations.JetTheory.IndependenceClass

@[expose] public section

open scoped NNReal
noncomputable section
namespace AbcFoundations.JetTheory.ShiftOrder
open HCone Hadamard
variable {Γ Δ Θ : Type}

theorem funOf_refl (Z : NameSampleSpace → Γ) : FunOf Z Z := fun _ _ e => e
theorem funOf_fst (Z : NameSampleSpace → Γ) (Z' : NameSampleSpace → Δ) : FunOf Z (pair Z Z') := fun _ _ e => congrArg Prod.fst e
theorem funOf_snd (Z : NameSampleSpace → Γ) (Z' : NameSampleSpace → Δ) : FunOf Z' (pair Z Z') := fun _ _ e => congrArg Prod.snd e
theorem funOf_comp (f : Γ → Δ) (Z : NameSampleSpace → Γ) : FunOf (fun ω => f (Z ω)) Z := fun _ _ e => congrArg f e

theorem indep_fst {Z : NameSampleSpace → Γ} {Y : NameSampleSpace → Δ} {Y' : NameSampleSpace → Θ} (h : Indep Z (pair Y Y')) : Indep Z Y :=
  h.mono (funOf_refl Z) (funOf_fst Y Y')
theorem indep_snd {Z : NameSampleSpace → Γ} {Y : NameSampleSpace → Δ} {Y' : NameSampleSpace → Θ} (h : Indep Z (pair Y Y')) : Indep Z Y' :=
  h.mono (funOf_refl Z) (funOf_snd Y Y')

theorem exists_conj_dependsOn_disjoint_pair {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (h : Indep Z Z') : ∃ (g : Ren) (I I' : Finset Name),
    Disjoint I I' ∧ DependsOn (variableMap₂ g Z) (I : Set Name) ∧ DependsOn (variableMap₂ g Z') (I' : Set Name) := by
  obtain ⟨B, hB, hB'⟩ := h.exists_blk
  have back : ∀ {Θ : Type} {Y : Var Name} {V : NameSampleSpace → Θ}, Y.move B.g.1 ≤ Setoid.ker V →
      Y ≤ Setoid.ker (variableMap₂ B.g⁻¹ V) := fun {_ Y V} e => by
    rw [← Var.move_le_move B.g.1, ker_varMove, ← Var.move_mul, ← Subgroup.coe_mul, mul_inv_cancel]
    exact e
  obtain ⟨A, hA⟩ := (hB'.1.variableMap₅ B.g⁻¹).exists_on
  exact ⟨B.g⁻¹, B.I, A \ B.I, Finset.disjoint_sdiff, dependsOn_iff_on.2 (back hB),
    dependsOn_iff_on.2 ((fine_sdiff A B.I).le.trans (sup_le hA (back hB'.2)))⟩

theorem dependsOn_of_funOf {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} {I : Set Name} (h : DependsOn Z I) (h' : FunOf Z' Z) :
    DependsOn Z' I := fun _ _ e => h' _ _ (h e)
theorem funOf_vmv_of_funOf {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ} (h : FunOf Z' Z) (g : Ren) : FunOf (variableMap₂ g Z') (variableMap₂ g Z) :=
  fun _ _ e => h _ _ e

variable [Fintype Γ]
theorem exists_conj {E E' : NameSampleSpace → Γ} {Z : NameSampleSpace → Δ} (hE : Unif E) (hE' : Unif E') (h : Indep E Z) (h' : Indep E' Z) :
    ∃ g : Ren, variableMap₂ g E = E' ∧ variableMap₂ g Z = Z := by
  obtain ⟨g, hg⟩ := conj' (hE.1.pair h.2.1) (hE'.1.pair h.2.1) fun c => by
    simp only [Prod.ext_iff]
    rw [h.2.2, h'.2.2, hE.2, hE'.2]
  exact ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω), funext fun ω => congrArg Prod.snd (congrFun hg ω)⟩

theorem nrm_eqv {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {x : (NameSampleSpace → Γ) → W.M.F} (hx : Eqv x) {E E' : NameSampleSpace → Γ}
    (hE : Unif E) (hE' : Unif E') : nrm (x E) = nrm (x E') := by
  obtain ⟨g, rfl⟩ := conj' hE.1 hE'.1 fun c => by rw [hE.2, hE'.2]
  rw [← hx g E hE, nrm, nrm, ← dist_smul g, g_zero]

variable [AddCommGroup Γ]
theorem shift {E : NameSampleSpace → Γ} {Z : NameSampleSpace → Δ} (hE : Unif E) (h : Indep E Z) (κ : Δ → Γ) :
    Unif (fun ω => E ω + κ (Z ω)) ∧ Indep (fun ω => E ω + κ (Z ω)) Z :=
  h.shear hE fun z => Equiv.addRight (κ z)

structure Free (A D : NameSampleSpace → Γ) (Z : NameSampleSpace → Δ) : Prop where
  unifA : Unif A
  unifD : Unif D
  indA : Indep A (pair D Z)
  indD : Indep D Z

theorem exists_free {A : NameSampleSpace → Γ} {Z : NameSampleSpace → Δ} (hA : Unif A) (h : Indep A Z) : ∃ D, Free A D Z := by
  obtain ⟨D, hD, ind⟩ := exists_indep Γ (hA.1.pair h.2.1)
  exact ⟨D, hA, hD, (ind.assoc h).2, indep_snd ind⟩

namespace Free
variable {A D : NameSampleSpace → Γ} {Z : NameSampleSpace → Δ} (h : Free A D Z)
include h
omit [AddCommGroup Γ] in
theorem indep_pair_shear : Indep D (pair A Z) := (h.indA.assoc h.indD).2
omit [AddCommGroup Γ] in
theorem indep_fst_third : Indep A Z := indep_snd h.indA
omit [AddCommGroup Γ] in
theorem unif : Unif (pair A D) := unif_pair_iff.2 ⟨h.unifA, h.unifD, indep_fst h.indA⟩
theorem left (κ : Γ × Δ → Γ) : Free (fun ω => A ω + κ (D ω, Z ω)) D Z :=
  ⟨(shift h.unifA h.indA κ).1, h.unifD, (shift h.unifA h.indA κ).2, h.indD⟩
theorem right (κ : Δ → Γ) : Free A (fun ω => D ω + κ (Z ω)) Z :=
  ⟨h.unifA, (shift h.unifD h.indD κ).1,
    h.indA.mono (funOf_refl A) (funOf_comp (fun p : Γ × Δ => (p.1 + κ p.2, p.2)) (pair D Z)),
    (shift h.unifD h.indD κ).2⟩
end Free

end AbcFoundations.JetTheory.ShiftOrder
