module

public import AbcConjecture.Foundations.Heights.FanoPlane.ThreeLabelCurves
public import AbcConjecture.Foundations.JetTheory.PartyGradings.VariableFiltrations

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights.FanoPlane
open HCone AbcFoundations.JetTheory
variable {K : Type} [Field K] (W : LeveledPartitionPartyModel K) (l : ℝ≥0) {q : ℕ} [NeZero q]

theorem label_eq_smul {Γ : Type} (Z : NameSampleSpace → Γ) : lab W l Z = l • FZ W Z := rfl

omit [Field K] in
theorem unif_map {Γ Δ : Type} [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] {E : NameSampleSpace → Γ} (h : Unif E)
    (f : Γ → Δ) (add : ∀ a b, f (a + b) = f a + f b) (onto : Function.Surjective f) : Unif fun ω => f (E ω) :=
  h.comp (balanced_hom (AddMonoidHom.mk' f add) onto)

section Pairs
variable {U V : NameSampleSpace → ZMod q}

theorem norm_sq_label_uniform (h : Unif U) : HCone.nrm (lab W l U) ^ 2 = l ^ 2 * Real.log q := by
  rw [norm_sq_label_eq_entropy W l h.1, h.H, ZMod.card]

omit [Field K] in
theorem unif_add (h : Unif (pair U V)) : Unif (U + V) :=
  unif_map h (fun a => a.1 + a.2) (fun _ _ => add_add_add_comm _ _ _ _) fun c => ⟨(c, 0), add_zero c⟩

theorem label_boxAdd_eq_label_pair (h : Unif (pair U V)) : lab W l U ⊞₂ lab W l V = lab W l (pair U V) := by
  rw [label_eq_smul, label_eq_smul, label_eq_smul, (varFiltration_pair (unif_pair_iff.1 h).2.2).1, smul_box]

theorem label_sub_boxAdd_label_add (ho : Odd q) (h : Unif (pair U V)) :
    lab W l (U - V) ⊞₂ lab W l (U + V) = lab W l U ⊞₂ lab W l V := by
  have two : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).2 (Nat.coprime_two_left.2 ho)
  let f : ZMod q × ZMod q → ZMod q × ZMod q := fun a => (a.1 - a.2, a.1 + a.2)
  have inj : Function.Injective f := fun a b e => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
    exact Prod.ext (two.mul_left_cancel (by linear_combination h₁ + h₂))
      (two.mul_left_cancel (by linear_combination h₂ - h₁))
  have unif : Unif (pair (U - V) (U + V)) := unif_map h f
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) (Finite.surjective_of_injective inj)
  rw [label_boxAdd_eq_label_pair W l unif, label_boxAdd_eq_label_pair W l h, label_eq_smul, label_eq_smul]
  exact congrArg _ (varFiltration_congr (fun _ _ e => congrArg f e) fun _ _ e => inj e)

variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
theorem nrm_tri_congr {U' V' : NameSampleSpace → ZMod q} (h : Unif (pair U V)) (h' : Unif (pair U' V')) :
    HCone.nrm (tri p (lab W l U') (lab W l (U' + V')) (lab W l V')) =
      HCone.nrm (tri p (lab W l U) (lab W l (U + V)) (lab W l V)) := by
  obtain ⟨g, hg⟩ := conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm
  obtain rfl : variableMap₂ g U = U' := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  obtain rfl : variableMap₂ g V = V' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  obtain ⟨hU, hV, -⟩ := unif_pair_iff.1 h
  rw [← group_smul_label W g l hU.1, ← group_smul_label W g l hV.1, show variableMap₂ g U + variableMap₂ g V = variableMap₂ g (U + V) from rfl,
    ← group_smul_label W g l (unif_add h).1, ← smul_tri, HCone.nrm, HCone.nrm, ← _root_.dist_smul g (tri p _ _ _), g_zero]
end Pairs

section Names
omit [NeZero q]
variable {W} (hq : 2 ≤ q)
include hq
theorem variableFiltration_coord (a : ℕ) : FZ W (coord q a) = W.F (LeveledPartitionParty.F (fine {nm q a})) :=
  congrArg (fun Y => W.F (LeveledPartitionParty.F Y)) (is_coord hq a)

theorem opp_coord (a : ℕ) : Fil.Opp (lab W l (coord q a)) (l • negCoordinateFiltration W {nm q a}) := by
  rw [label_eq_smul, variableFiltration_coord hq]
  exact (W.opp_top _).smul l

theorem keeps_coord {a b : ℕ} (h : a ≠ b) :
    Fil.Keeps (lab W l (coord q a)) (l • negCoordinateFiltration W {nm q a}) (lab W l (coord q b)) := by
  have hd : Disjoint ({nm q a} : Finset Name) {nm q b} :=
    Finset.disjoint_singleton.2 fun e => h (congrArg Prod.snd e)
  have keeps := W.top_keeps LeveledPartitionParty.isOn_zero (LeveledPartitionParty.isOn_F (Y := fine {nm q b}) le_rfl) hd
  rw [LeveledPartitionParty.add_comm', LeveledPartitionParty.add_zero'] at keeps
  rw [label_eq_smul, label_eq_smul, variableFiltration_coord hq, variableFiltration_coord hq]
  exact (W.opp_top _).smul_keeps ((W.opp_top _).keeps_smul keeps l) l
end Names

def form (X Y Z : NameSampleSpace → ZMod q) : Fin 4 → Fin 4 → NameSampleSpace → ZMod q :=
  ![![0, X - Z, Y - Z, Y - X], ![X - Z, 0, Y + X, Y + Z], ![Y - Z, Y + X, 0, X + Z], ![Y - X, Y + Z, X + Z, 0]]

omit [NeZero q] in
theorem form_symm (X Y Z : NameSampleSpace → ZMod q) (i j : Fin 4) : form X Y Z i j = form X Y Z j i := by
  fin_cases i <;> fin_cases j <;> rfl

variable [Infinite K] [CharP K 2] [PerfectRing K 2]
theorem nrm_tri_le (hq : 2 ≤ q) (ho : Odd q) {U V : NameSampleSpace → ZMod q} (h : Unif (pair U V)) :
    HCone.nrm (tri 2 (lab W l U) (lab W l (U + V)) (lab W l V)) ^ 2 ≤ 9 / 2 * (l ^ 2 * Real.log q) := by
  have unif : Unif fun ω (α : Fin 3) => coord q α ω := unif_coord hq Fin.valEmbedding
  set X := coord q 0
  set Y := coord q 1
  set Z := coord q 2
  have p₀ : Unif (pair (X - Z) (Y - X)) := unif_map unif (fun w => (w 0 - w 2, w 1 - w 0))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_sub_add_comm _ _ _ _)) fun c => ⟨![0, c.2, -c.1], by simp⟩
  have p₁ : Unif (pair (X - Z) (Y + Z)) := unif_map unif (fun w => (w 0 - w 2, w 1 + w 2))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) fun c => ⟨![c.1, c.2, 0], by simp⟩
  have p₂ : Unif (pair (Y - Z) (X + Z)) := unif_map unif (fun w => (w 1 - w 2, w 0 + w 2))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) fun c => ⟨![c.2, c.1, 0], by simp⟩
  have p₃ : Unif (pair (Y - X) (X + Z)) := unif_map unif (fun w => (w 1 - w 0, w 0 + w 2))
    (fun a b => Prod.ext (add_sub_add_comm _ _ _ _) (add_add_add_comm _ _ _ _)) fun c => ⟨![0, c.1, c.2], by simp⟩
  have XZ : Unif (pair X Z) := unif_map unif (fun w => (w 0, w 2)) (fun _ _ => rfl) fun c => ⟨![c.1, 0, c.2], rfl⟩
  have YZ : Unif (pair Y Z) := unif_map unif (fun w => (w 1, w 2)) (fun _ _ => rfl) fun c => ⟨![0, c.1, c.2], rfl⟩
  have YX : Unif (pair Y X) := unif_map unif (fun w => (w 1, w 0)) (fun _ _ => rfl) fun c => ⟨![c.2, c.1, 0], rfl⟩
  have t₀ := nrm_tri_congr W l 2 h p₀
  have t₁ := nrm_tri_congr W l 2 h p₁
  have t₂ := nrm_tri_congr W l 2 h p₂
  have t₃ := nrm_tri_congr W l 2 h p₃
  rw [show X - Z + (Y - X) = Y - Z by ring] at t₀
  rw [show X - Z + (Y + Z) = Y + X by ring] at t₁
  rw [show Y - Z + (X + Z) = Y + X by ring] at t₂
  rw [show Y - X + (X + Z) = Y + Z by ring] at t₃
  have fst : ∀ {A B : NameSampleSpace → ZMod q}, Unif (pair A B) → HCone.nrm (lab W l A) ^ 2 = l ^ 2 * Real.log q :=
    fun h => norm_sq_label_uniform W l (unif_pair_iff.1 h).1
  have snd : ∀ {A B : NameSampleSpace → ZMod q}, Unif (pair A B) → HCone.nrm (lab W l B) ^ 2 = l ^ 2 * Real.log q :=
    fun h => norm_sq_label_uniform W l (unif_pair_iff.1 h).2.1
  have orth : ∀ {A B : NameSampleSpace → ZMod q}, Unif (pair A B) → HCone.ip (lab W l A) (lab W l B) = 0 := fun h => by
    rw [label_eq_smul, label_eq_smul, coneInner_smul_smul, (varFiltration_pair (unif_pair_iff.1 h).2.2).2, mul_zero]
  have h₀ := nrm_tri_pairs 2 (opp_coord (W := W) l hq 0) (opp_coord l hq 1) (opp_coord l hq 2)
    (keeps_coord l hq (by decide)) (keeps_coord l hq (by decide)) (keeps_coord l hq (by decide))
    ((HCone.coneInner_comm _ _).trans (orth YX)) ((HCone.coneInner_comm _ _).trans (orth XZ))
    ((HCone.coneInner_comm _ _).trans (orth YZ))
  have count := fanoPlane_count W.mass (fun i j => lab W l (form X Y Z i j)) fun i j => by rw [form_symm]
  simp only [form, Matrix.cons_val] at count
  rw [t₀, t₁, t₂, t₃, label_sub_boxAdd_label_add W l ho XZ, label_sub_boxAdd_label_add W l ho YZ, label_sub_boxAdd_label_add W l ho YX,
    box_comm (lab W l Y) (lab W l X), h₀, nrm_box_sq, nrm_box_sq, nrm_box_sq, orth XZ, orth YZ,
    HCone.coneInner_comm, orth YX, fst XZ, fst YZ, snd XZ, fst p₀, fst p₂, fst p₃, snd p₁, snd p₂,
    norm_sq_label_uniform W l (unif_add YX)] at count
  linarith

end AbcFoundations.Heights.FanoPlane
