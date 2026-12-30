import ForMathlib.CatZeroCone.Associativity

open Set Filter Topology NNReal CatZeroCone RealInnerProductSpace

namespace EuclideanCone

variable {X : Type*} [CatZeroCone X] {ι : Type*} {s : Finset ι} {u v : ι → X}

@[simp] theorem coneSum_singleton (a : ι) (u : ι → X) : coneSum {a} u = u a := by
  simp [coneSum]

theorem coneSum_induction_on₂ {Y : Type*} [CatZeroCone Y] {w : ι → Y} {P : Finset ι → X → Y → Prop}
    (s : Finset ι) (zero : P ∅ 0 0)
    (step : ∀ i ∈ s, ∀ t (hi : i ∉ t) x y, P t x y → P (t.cons i hi) (u i ∔ x) (w i ∔ y)) :
    P s (coneSum s u) (coneSum s w) := by
  have of_list (l : List ι) (nodup : l.Nodup) (mem : ∀ i ∈ l, i ∈ s) :
      P ⟨l, nodup⟩ ((l.map u).foldr (· ∔ ·) 0) ((l.map w).foldr (· ∔ ·) 0) := by
    induction l with
    | nil => exact zero
    | cons i l ih =>
      obtain ⟨hi, hl⟩ := List.forall_mem_cons.1 mem
      exact step i hi ⟨l, nodup.of_cons⟩ nodup.notMem _ _ (ih nodup.of_cons hl)
  simpa [coneSum] using of_list s.toList s.nodup_toList (by simp)

@[elab_as_elim]
theorem coneSum_induction_on {P : Finset ι → X → Prop} (s : Finset ι) (zero : P ∅ 0)
    (step : ∀ i ∈ s, ∀ t (hi : i ∉ t) x, P t x → P (t.cons i hi) (u i ∔ x)) :
    P s (coneSum s u) :=
  coneSum_induction_on₂ (w := u) (P := fun t x _ => P t x) s zero fun i hi t ht x _ =>
    step i hi t ht x

theorem coneSum_eq_single {a : ι} (ha : a ∈ s) (h : ∀ i ≠ a, u i = 0) : coneSum s u = u a := by
  classical
  refine (coneSum_induction_on (P := fun t x => x = if a ∈ t then u a else 0) s (by simp)
    ?_).trans (if_pos ha)
  rintro i - t hi _ rfl
  obtain rfl | hia := eq_or_ne i a
  · simp [hi]
  · simp [h i hia, hia.symm]

theorem coneSum_single [Fintype ι] [DecidableEq ι] (i : ι) (x : X) :
    coneSum .univ (Pi.single i x) = x :=
  (coneSum_eq_single (Finset.mem_univ i) fun _ ne => by simp [ne]).trans (by simp)

theorem coneSum_single_smul [Fintype ι] [DecidableEq ι] (i : ι) :
    coneSum .univ (fun j => (Pi.single i 1 : ι → ℝ≥0) j • u j) = u i :=
  (coneSum_eq_single (Finset.mem_univ i) fun _ ne => by simp [ne, EuclideanCone.zero_smul]).trans
    (by simp)

theorem coneSum_congr (h : ∀ i ∈ s, u i = v i) : coneSum s u = coneSum s v := by
  rw [coneSum, coneSum, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]

theorem map_coneSum {Y : Type*} [CatZeroCone Y] {f : X → Y}
    (map_zero : f 0 = 0) (map_coneAdd : ∀ x y, f (x ∔ y) = f x ∔ f y) (s : Finset ι) (u : ι → X) :
    f (coneSum s u) = coneSum s fun i => f (u i) := by
  simp only [coneSum, List.foldr_map, ← map_zero, List.foldr_hom f fun _ _ => (map_coneAdd ..).symm]

theorem sum_inner_le_inner_coneSum (z : X) (s : Finset ι) (u : ι → X) :
    ∑ i ∈ s, ⟪z, u i⟫ ≤ ⟪z, coneSum s u⟫ := by
  refine coneSum_induction_on (P := fun t x => ∑ i ∈ t, ⟪z, u i⟫ ≤ ⟪z, x⟫) s (by simp) ?_
  intro i _ t hi x ih
  grw [Finset.sum_cons, ih, inner_add_inner_le]

end EuclideanCone
