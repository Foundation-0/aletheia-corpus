module

public import AbcConjecture.Foundations.Heights.Transfer.HarderNarasimhanProperties
public import AbcConjecture.Foundations.Heights.Transfer.HarderNarasimhanInequalities
public import AbcConjecture.Foundations.Places
public import AbcConjecture.Foundations.Heights.FanoPlane.Nodes
import AbcConjecture.Foundations.Heights.FanoPlane.Forms
import AbcConjecture.Foundations.Places.Words

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights
open HCone

def wv (q l : ℕ) : NameSampleSpace → ℕ := fun ω => ω (JetTheory.nm q l)
def fl {K : Type} [Field K] (W : LeveledPartitionPartyModel K) (l : ℝ≥0) (q l₁ l₂ : ℕ) : Fin 3 → W.M.F :=
  ![lab W l (wv q l₁), lab W l fun ω => (wv q l₁ ω + wv q l₂ ω) % q, lab W l (wv q l₂)]
def pairLabel {K : Type} [Field K] (W : LeveledPartitionPartyModel K) (l : ℝ≥0) (q l₁ l₂ : ℕ) : W.M.F :=
  lab W (3 / 2 * l) (JetTheory.pair (wv q l₁) (wv q l₂))

def labelVariables (q l₁ l₂ : ℕ) : Fin 3 → NameSampleSpace → ℕ := ![wv q l₁, fun ω => (wv q l₁ ω + wv q l₂ ω) % q, wv q l₂]
def nm2 (q l₁ l₂ : ℕ) : Finset Name := {JetTheory.nm q l₁, JetTheory.nm q l₂}
section Names
variable {q l₁ l₂ : ℕ} {l : ℝ≥0}
theorem formLabel_eq_label {K : Type} [Field K] (W : LeveledPartitionPartyModel K) (v : Fin 3) : fl W l q l₁ l₂ v = lab W l (labelVariables q l₁ l₂ v) := by
  fin_cases v <;> rfl
theorem dependsOn_pair : DependsOn (JetTheory.pair (wv q l₁) (wv q l₂)) (nm2 q l₁ l₂ : Set Name) := fun ω ω' h => by
  simp only [JetTheory.pair, wv, h (JetTheory.nm q l₁) (by simp [nm2]), h (JetTheory.nm q l₂) (by simp [nm2])]
theorem dependsOn_flv_names (v : Fin 3) : DependsOn (labelVariables q l₁ l₂ v) (nm2 q l₁ l₂ : Set Name) := fun ω ω' h => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (dependsOn_pair h)
  fin_cases v <;> simp [labelVariables, h₁, h₂]

theorem reduction_formLabel {A : Arith} (P : Nat.Primes) (v : Fin 3) :
    A.reduceFiltration P (fl A.toLeveledPartitionPartyModel l q l₁ l₂ v) = fl (A.res P) l q l₁ l₂ v := by
  rw [formLabel_eq_label, formLabel_eq_label, redF_label_eq_label_res P ⟨_, dependsOn_flv_names v⟩]
theorem redF_pairLabel {A : Arith} (P : Nat.Primes) :
    A.reduceFiltration P (pairLabel A.toLeveledPartitionPartyModel l q l₁ l₂) = pairLabel (A.res P) l q l₁ l₂ :=
  redF_label_eq_label_res P ⟨_, dependsOn_pair⟩

private theorem representative_eq_val_coord (hq : 2 ≤ q) (a : ℕ) : wv q a = fun ω => (JetTheory.coord q a ω).val := funext fun ω => by
  have lt : (ω (JetTheory.nm q a) : ℕ) < q - 2 + 2 := (ω (JetTheory.nm q a)).2
  exact (ZMod.val_cast_of_lt (lt.trans_eq (Nat.sub_add_cancel hq))).symm
private theorem uniform_pair_coord [NeZero q] (hq : 2 ≤ q) (h : l₁ ≠ l₂) : Unif (JetTheory.pair (JetTheory.coord q l₁) (JetTheory.coord q l₂)) :=
  FanoPlane.unif_map (JetTheory.unif_coord hq ⟨![l₁, l₂], by simp [h]⟩) (fun w => (w 0, w 1)) (fun _ _ => rfl)
    fun c => ⟨![c.1, c.2], rfl⟩

variable {K : Type} [Field K] (W : LeveledPartitionPartyModel K)
private theorem label_comp_of_injective {Γ Δ : Type} (Z : NameSampleSpace → Γ) {f : Γ → Δ} (hf : Function.Injective f) :
    lab W l (fun ω => f (Z ω)) = lab W l Z :=
  congrArg (l • ·) (JetTheory.varFiltration_congr (fun _ _ e => congrArg f e) fun _ _ e => hf e)
private theorem formLabel_eq_coord [NeZero q] (hq : 2 ≤ q) : fl W l q l₁ l₂ =
    ![lab W l (JetTheory.coord q l₁), lab W l (JetTheory.coord q l₁ + JetTheory.coord q l₂), lab W l (JetTheory.coord q l₂)] := by
  simp only [fl, representative_eq_val_coord hq, ← ZMod.val_add, label_comp_of_injective W _ (ZMod.val_injective q)]
  rfl
private theorem pairLabel_coord [NeZero q] (hq : 2 ≤ q) :
    pairLabel W l q l₁ l₂ = lab W (3 / 2 * l) (JetTheory.pair (JetTheory.coord q l₁) (JetTheory.coord q l₂)) := by
  rw [pairLabel, representative_eq_val_coord hq, representative_eq_val_coord hq]
  exact label_comp_of_injective W (JetTheory.pair (JetTheory.coord q l₁) (JetTheory.coord q l₂)) ((ZMod.val_injective q).prodMap (ZMod.val_injective q))
end Names

theorem norm_sq_and_inner_node_labels {K : Type} [Field K] (W : LeveledPartitionPartyModel K) (l : ℝ≥0) {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (h : l₁ ≠ l₂) :
    HCone.nrm (pairLabel W l q l₁ l₂) ^ 2 = 9 / 2 * (l ^ 2 * Real.log q) ∧
    ∀ v, HCone.nrm (fl W l q l₁ l₂ v) ^ 2 = l ^ 2 * Real.log q ∧
      HCone.ip (fl W l q l₁ l₂ v) (pairLabel W l q l₁ l₂) = 3 / 2 * (l ^ 2 * Real.log q) := by
  have : NeZero q := ⟨by omega⟩
  have unif := uniform_pair_coord hq h
  have nested : ∀ {Z : NameSampleSpace → ZMod q}, Unif Z → JetTheory.FunOf Z (JetTheory.pair (JetTheory.coord q l₁) (JetTheory.coord q l₂)) →
      HCone.nrm (lab W l Z) ^ 2 = l ^ 2 * Real.log q ∧
        HCone.ip (lab W l Z) (pairLabel W l q l₁ l₂) = 3 / 2 * (l ^ 2 * Real.log q) := fun hZ fn => by
    rw [pairLabel_coord W hq, HCone.coneInner_comm, inner_label_eq_entropy W _ _ unif.1 fn, hZ.H, ZMod.card]
    exact ⟨FanoPlane.norm_sq_label_uniform W l hZ, by push_cast; ring⟩
  refine ⟨?_, fun v => ?_⟩
  · rw [pairLabel_coord W hq, norm_sq_label_eq_entropy W _ unif.1, unif.H, Fintype.card_prod, ZMod.card, Nat.cast_mul,
      Real.log_mul (NeZero.ne _) (NeZero.ne _)]
    push_cast
    ring
  · rw [formLabel_eq_coord W hq]
    fin_cases v
    · exact nested (JetTheory.unif_pair_iff.1 unif).1 fun _ _ e => congrArg Prod.fst e
    · exact nested (FanoPlane.unif_add unif) fun _ _ e => congrArg (fun a => a.1 + a.2) e
    · exact nested (JetTheory.unif_pair_iff.1 unif).2.1 fun _ _ e => congrArg Prod.snd e
theorem dist_roundClip_formLabel_le {K : Type} [Field K] (W : LeveledPartitionPartyModel K) {l : ℝ≥0} {q l₁ l₂ ρ : ℕ} (hq : 2 ≤ q) (h : l₁ ≠ l₂)
    (hρ : 0 < ρ) (v : Fin 3) :
    dist (rc ρ (fl W l q l₁ l₂ v)) (fl W l q l₁ l₂ v) ≤ 2 + 2 * (l ^ 2 * Real.log q) / ρ := by
  have loc : Loc (labelVariables q l₁ l₂ v) := ⟨_, dependsOn_flv_names v⟩
  rw [← ((norm_sq_and_inner_node_labels W l hq h).2 v).1, formLabel_eq_label, norm_sq_label_eq_entropy _ _ loc, dist_comm]
  exact dist_label_roundedClipped_le _ l loc hρ
theorem norm_sq_strongCurve_le_charTwo {K : Type} [Field K] [Infinite K] [CharP K 2] [PerfectRing K 2] (W : LeveledPartitionPartyModel K) (l : ℝ≥0)
    {q l₁ l₂ : ℕ} (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂) (s : OnePoint K) :
    HCone.nrm (hS 2 (N3 K) (fl W l q l₁ l₂) s) ^ 2 ≤ 9 / 2 * (l ^ 2 * Real.log q) := by
  have : NeZero q := ⟨by omega⟩
  rw [formLabel_eq_coord W (by omega), FanoPlane.nrm_hS_three 2 W.mass]
  exact FanoPlane.nrm_tri_le W l (by omega) ho (uniform_pair_coord (by omega) h)
theorem end_two {A : Arith} {d : Degree A} {C} (hA : d.HeightLaws C) (l : ℝ≥0) {q l₁ l₂ ρ : ℕ} (hq : 3 ≤ q)
    (ho : Odd q) (h : l₁ ≠ l₂) (hρ : 0 < ρ) :
    HCone.nrm (hI A.mass (N3 ℚ) (fun v => rc ρ (fl A.toLeveledPartitionPartyModel l q l₁ l₂ v)) (0, 1)) ≤
      √(9 / 2 * (l ^ 2 * Real.log q)) + 3 * (2 + 2 * (l ^ 2 * Real.log q) / ρ) := by
  let P : Nat.Primes := ⟨2, Nat.prime_two⟩
  have red := nrm_hI_le_hS hA (y := fun v => rc ρ (fl A.toLeveledPartitionPartyModel l q l₁ l₂ v))
    (fun v => formLabel_eq_label A.toLeveledPartitionPartyModel v ▸ finite_roundedClippedLabel hA ⟨_, dependsOn_flv_names v⟩) (fun v => intLab_rc ρ _) P
  simp only [reduction_roundClip, reduction_formLabel] at red
  have near := (hS_lip (A.res P).mass P N3_injective (fun v => rc ρ (fl (A.res P) l q l₁ l₂ v))
    (fl (A.res P) l q l₁ l₂) (0 : Kbar P)).1.trans
    (Finset.sum_le_card_nsmul _ _ _ fun v _ => dist_roundClip_formLabel_le (A.res P) (by omega) h hρ v)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at near
  have char2 := Real.le_sqrt_of_sq_le (norm_sq_strongCurve_le_charTwo (K := AlgebraicClosure (ZMod 2)) (A.res P) l hq ho h (0 : Kbar P))
  exact red.trans ((dist_triangle _ _ 0).trans ((add_le_add near char2).trans_eq (add_comm _ _)))

end AbcFoundations.Heights
