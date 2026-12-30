module

public import AbcConjecture.Foundations.JetTheory.Order

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
namespace SubspacePoints

section Flat
variable {X : Type} [MetricSpace X] [HCone X] [Hadamard X] {σ τ : Type} {s t : Finset σ} {u v : σ → X}

def FlatOn (s : Finset σ) (u : σ → X) : Prop := ∃ 𝒦 : Set X, FlatCone 𝒦 ∧ ∀ i ∈ s, u i ∈ 𝒦

theorem finsetBoxSum_empty₂ (u : σ → X) : finsetBoxSum ∅ u = 0 := by simp [finsetBoxSum]
theorem finsetBoxSum_singleton (a : σ) (u : σ → X) : finsetBoxSum {a} u = u a := by simp [finsetBoxSum]
theorem finsetBoxSum_congr₂ (h : ∀ i ∈ s, u i = v i) : finsetBoxSum s u = finsetBoxSum s v := by
  rw [finsetBoxSum, finsetBoxSum, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem FlatOn.mono (h : FlatOn s u) (ht : t ⊆ s) : FlatOn t u := h.imp fun _ h => ⟨h.1, fun i hi => h.2 i (ht hi)⟩
theorem FlatOn.insert [DecidableEq σ] {a : σ} (h : FlatOn (insert a s) u) (ha : a ∉ s) :
    finsetBoxSum (insert a s) u = u a ⊞₂ finsetBoxSum s u := h.elim fun _ h => finsetBoxSum_insert h.1 ha h.2
theorem FlatOn.erase [DecidableEq σ] {a : σ} (h : FlatOn s u) (ha : a ∈ s) :
    finsetBoxSum s u = u a ⊞₂ finsetBoxSum (s.erase a) u := by
  rw [← FlatOn.insert (by rwa [Finset.insert_erase ha]) (Finset.notMem_erase a s), Finset.insert_erase ha]
theorem FlatOn.erase₂ [DecidableEq σ] {a b : σ} (h : FlatOn s u) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    finsetBoxSum s u = (u a ⊞₂ u b) ⊞₂ finsetBoxSum ((s.erase a).erase b) u := by
  rw [h.erase ha, (h.mono (Finset.erase_subset a s)).erase (Finset.mem_erase.2 ⟨hab.symm, hb⟩)]
  obtain ⟨𝒦, flat, mem⟩ := h
  exact (flat.assoc (mem a ha) (mem b hb) (IsCone.finsetBoxSum₂ ⟨flat.zero, flat.smul, flat.box⟩ fun i hi =>
    mem i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)))).symm
theorem FlatOn.map {s : Finset τ} (e : τ ↪ σ) (h : FlatOn (s.map e) u) : finsetBoxSum (s.map e) u = finsetBoxSum s (u ∘ e) := by
  classical
  obtain ⟨𝒦, flat, mem⟩ := h
  induction s using Finset.induction_on with
  | empty => rw [Finset.map_empty, finsetBoxSum_empty₂, finsetBoxSum_empty₂]
  | insert a s ha ih =>
    rw [Finset.map_insert] at mem ⊢
    rw [finsetBoxSum_insert flat (by simpa using ha) mem, ih fun i hi => mem i (Finset.mem_insert_of_mem hi),
      finsetBoxSum_insert (u := u ∘ e) flat ha fun i hi => mem (e i) (by simpa using hi), Function.comp_apply]
theorem FlatOn.coe (h : FlatOn s u) : finsetBoxSum s u = finsetBoxSum Finset.univ fun i : s => u i := by
  have e : (Finset.univ : Finset s).map (Function.Embedding.subtype _) = s := Finset.attach_map_val
  conv_lhs => rw [← e]
  exact FlatOn.map _ (e.symm ▸ h)
theorem finsetBoxSum_single [DecidableEq σ] {a : σ} (ha : a ∈ s) (y : X) : finsetBoxSum s (fun i => if i = a then y else 0) = y := by
  have zero : ∀ l : List σ, a ∉ l → (l.map fun i => if i = a then y else 0).foldr (· ⊞₂ ·) 0 = 0 := fun l hl => by
    induction l with
    | nil => rfl
    | cons b l ih =>
      rw [List.map_cons, List.foldr_cons, ite_eq_right fun e : b = a => hl (e ▸ List.mem_cons_self), zero_box,
        ih fun h => hl (List.mem_cons_of_mem b h)]
  have one : ∀ l : List σ, l.Nodup → a ∈ l → (l.map fun i => if i = a then y else 0).foldr (· ⊞₂ ·) 0 = y := by
    intro l hl ha
    induction l with
    | nil => simp at ha
    | cons b l ih =>
      obtain ⟨hb, hl⟩ := List.nodup_cons.1 hl
      rcases eq_or_ne b a with rfl | hne
      · rw [List.map_cons, List.foldr_cons, zero l hb, box_zero, ite_eq_left rfl]
      · rw [List.map_cons, List.foldr_cons, ite_eq_right hne, zero_box, ih hl (by simpa [hne.symm] using ha)]
  exact one _ s.nodup_toList (Finset.mem_toList.2 ha)
end Flat

variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {σ Γ : Type} {Z : σ → NameSampleSpace → Γ} {s : Finset σ} {x x' : σ → W.M.F}

theorem inInvariantPolarCone_zero₂ : InInvariantPolarCone (0 : W.M.F) := fun p _ => (coneInner_zero_left p).le
structure PolarSumPair (E : NameSampleSpace → Γ) (x x' : W.M.F) : Prop where
  inN : InInvariantPolarCone x
  inN' : InInvariantPolarCone x'
  box : InInvariantPolarCone (x ⊞₂ x')
  fix : Fix E x
  fix' : Fix E x'
theorem PolarSumPair.symm {E : NameSampleSpace → Γ} {x x' : W.M.F} (h : PolarSumPair E x x') : PolarSumPair E x' x :=
  ⟨h.inN', h.inN, box_comm x x' ▸ h.box, h.fix', h.fix⟩
theorem polarSumPair_zero {E : NameSampleSpace → Γ} {x : W.M.F} (h : InInvariantPolarCone x) (hx : Fix E x) : PolarSumPair E x 0 :=
  ⟨h, inInvariantPolarCone_zero₂, by rwa [box_zero], hx, (cone_fix E).1.zero⟩
theorem polarSumPair_self {E : NameSampleSpace → Γ} {x : W.M.F} (h : InInvariantPolarCone x) (hx : Fix E x) : PolarSumPair E x x :=
  ⟨h, h, by simpa [← smul_box_smul] using h.smul (1 + 1), hx, hx⟩

variable [W.IsDense]
theorem flatOn_of_indep (hZ : IndepF fun i : s => Z i) (hx : ∀ i ∈ s, InInvariantPolarCone (x i) ∧ Fix (Z i) (x i)) : FlatOn s x :=
  let ⟨𝒦, flat, mem, _⟩ := N_flat hZ (x := fun i : s => x i) fun i => hx i i.2
  ⟨𝒦, flat, fun i hi => mem ⟨i, hi⟩⟩

theorem inner_box_finsetBoxSum_of_indep (hZ : IndepF fun i : s => Z i) (hx : ∀ i ∈ s, PolarSumPair (Z i) (x i) (x' i)) :
    InInvariantPolarCone (finsetBoxSum s x) ∧ ip (finsetBoxSum s x) (finsetBoxSum s x') = ∑ i ∈ s, ip (x i) (x' i) ∧
      finsetBoxSum s x ⊞₂ finsetBoxSum s x' = finsetBoxSum s fun i => x i ⊞₂ x' i := by
  have loc : Loc fun ω (i : s) => Z i ω := Loc.pi hZ.1
  obtain ⟨E, -, ind⟩ := exists_indep Unit loc
  have flat := fun i : s => flat_pair (x i) (x' i)
  have mem : ∀ i : s, ∀ y ∈ {y | ∃ a b : ℝ≥0, y = a • x i ⊞₂ b • x' i}, InInvariantPolarCone y ∧ Fix (Z i) y := by
    rintro i _ ⟨a, b, rfl⟩
    obtain ⟨n, n', n'', f, f'⟩ := hx i i.2
    exact ⟨inInvariantPolarCone_smul_box_smul n n' n'' (fun p hp => ⟨n.inner_eq_zero_of_invariant (f.onFin (hZ.1 i)) hp, n'.inner_eq_zero_of_invariant (f'.onFin (hZ.1 i)) hp⟩) a b,
      (cone_fix _).1.box _ ((cone_fix _).1.smul a _ f) _ ((cone_fix _).1.smul b _ f')⟩
  obtain ⟨h₁, -, h₂, h₃⟩ := N_prodF hZ ind.symm (fun i => ⟨(flat i).zero, (flat i).smul, (flat i).box⟩) mem
    (x := fun i => x i) (x' := fun i => x' i) (fun i => ⟨1, 0, by simp⟩) (fun i => ⟨0, 1, by simp⟩)
    (cone_fix E).1.zero (cone_fix E).1.zero
  rw [(flatOn_of_indep hZ fun i hi => ⟨(hx i hi).inN, (hx i hi).fix⟩).coe,
    (flatOn_of_indep hZ fun i hi => ⟨(hx i hi).inN', (hx i hi).fix'⟩).coe,
    (flatOn_of_indep hZ (x := fun i => x i ⊞₂ x' i) fun i hi =>
      ⟨(hx i hi).box, (cone_fix _).1.box _ (hx i hi).fix _ (hx i hi).fix'⟩).coe, ← Finset.sum_coe_sort]
  exact ⟨h₁, by simpa using h₂, h₃⟩

theorem inner_box_finsetBoxSum_point [DecidableEq σ] (hZ : IndepF fun i : s => Z i) (hx : ∀ i ∈ s, InInvariantPolarCone (x i) ∧ Fix (Z i) (x i))
    {a : σ} (ha : a ∈ s) {y : W.M.F} (hy : PolarSumPair (Z a) (x a) y) : ip (finsetBoxSum s x) y = ip (x a) y ∧
      finsetBoxSum s x ⊞₂ y = finsetBoxSum s fun i => if i = a then x a ⊞₂ y else x i := by
  obtain ⟨-, h₁, h₂⟩ := inner_box_finsetBoxSum_of_indep hZ (x := x) (x' := fun i => if i = a then y else 0) fun i hi => by
    split_ifs with e
    exacts [e ▸ hy, polarSumPair_zero (hx i hi).1 (hx i hi).2]
  rw [finsetBoxSum_single ha] at h₁ h₂
  refine ⟨h₁.trans ?_, h₂.trans (finsetBoxSum_congr₂ fun i _ => ?_)⟩
  · rw [Finset.sum_eq_single_of_mem a ha fun i _ hi => by rw [ite_eq_right hi, coneInner_zero_right], ite_eq_left rfl]
  · split_ifs with e
    exacts [by rw [e], box_zero _]

end SubspacePoints
end AbcFoundations.JetTheory
