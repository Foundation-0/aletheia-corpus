module

public import AbcConjecture.Foundations.JetTheory.IndependenceClass

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.GradedStructure
open HCone Hadamard

section Cone
variable {X : Type} [MetricSpace X] [HCone X] [Hadamard X] {σ : Type} {𝒦 : Set X} {s : Finset σ} {u v : σ → X}

theorem isCone (h : FlatCone 𝒦) : IsCone 𝒦 := ⟨h.zero, h.smul, h.box⟩
@[simp] theorem boxSum_empty (u : σ → X) : finsetBoxSum ∅ u = 0 := by simp [finsetBoxSum]
theorem boxSum_congr₂ (h : ∀ i ∈ s, u i = v i) : finsetBoxSum s u = finsetBoxSum s v := by
  rw [finsetBoxSum, finsetBoxSum, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem smul_boxSum₂ (c : ℝ≥0) (s : Finset σ) (u : σ → X) : c • finsetBoxSum s u = finsetBoxSum s fun i => c • u i := by
  rw [finsetBoxSum, finsetBoxSum]
  induction s.toList with
  | nil => exact HCone.smul_zero c
  | cons a l ih => exact (smul_box c _ _).trans (congrArg _ ih)

theorem box_box (h : FlatCone 𝒦) {x y z w : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (hz : z ∈ 𝒦) (hw : w ∈ 𝒦) :
    (x ⊞₂ y) ⊞₂ (z ⊞₂ w) = (x ⊞₂ z) ⊞₂ (y ⊞₂ w) := by
  rw [h.assoc hx hy (h.box _ hz _ hw), ← h.assoc hy hz hw, box_comm y z, h.assoc hz hy hw,
    ← h.assoc hx hz (h.box _ hy _ hw)]

theorem boxSum_box_distrib (h : FlatCone 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) (hv : ∀ i ∈ s, v i ∈ 𝒦) :
    (finsetBoxSum s fun i => u i ⊞₂ v i) = finsetBoxSum s u ⊞₂ finsetBoxSum s v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hu' := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hv' := fun i hi => hv i (Finset.mem_insert_of_mem hi)
    rw [finsetBoxSum_insert h ha fun i hi => h.box _ (hu i hi) _ (hv i hi), finsetBoxSum_insert h ha hu, finsetBoxSum_insert h ha hv,
      ih hu' hv', box_box h (hu a (by simp)) (hv a (by simp)) ((isCone h).finsetBoxSum₂ hu') ((isCone h).finsetBoxSum₂ hv')]

theorem boxSum_const₂ (h : FlatCone 𝒦) {x : X} (hx : x ∈ 𝒦) (s : Finset σ) :
    (finsetBoxSum s fun _ => x) = (s.card : ℝ≥0) • x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [finsetBoxSum_insert h ha fun _ _ => hx, ih, Finset.card_insert_of_notMem ha, Nat.cast_succ, add_comm,
      ← smul_box_smul, one_smul]

theorem inner_boxF_eq_sum (h : FlatCone 𝒦) {z : X} (hz : z ∈ 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    ip z (finsetBoxSum s u) = ∑ i ∈ s, ip z (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hu' := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    rw [finsetBoxSum_insert h ha hu, h.add _ (hu a (by simp)) _ ((isCone h).finsetBoxSum₂ hu') _ hz, ih hu', Finset.sum_insert ha]

theorem boxSum_map (h : FlatCone 𝒦) {τ : Type} (f : τ ↪ σ) {t : Finset τ} (hu : ∀ i ∈ t, u (f i) ∈ 𝒦) :
    finsetBoxSum (t.map f) u = finsetBoxSum t fun i => u (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.map_insert, finsetBoxSum_insert h (by simpa using ha) (by simpa using hu), finsetBoxSum_insert h ha hu,
      ih fun i hi => hu i (Finset.mem_insert_of_mem hi)]

variable {u : ℕ → X} {n : ℕ}
theorem boxSum_range_succ (h : FlatCone 𝒦) (hu : ∀ i < n + 1, u i ∈ 𝒦) :
    finsetBoxSum (Finset.range (n + 1)) u = finsetBoxSum (Finset.range n) u ⊞₂ u n := by
  rw [Finset.range_add_one, finsetBoxSum_insert h Finset.notMem_range_self (by simpa [← Finset.range_add_one] using hu),
    box_comm]
theorem boxSum_range_succ_shift (h : FlatCone 𝒦) (hu : ∀ i < n + 1, u i ∈ 𝒦) :
    finsetBoxSum (Finset.range (n + 1)) u = u 0 ⊞₂ finsetBoxSum (Finset.range n) fun i => u (i + 1) := by
  rw [Finset.range_add_one', finsetBoxSum_insert h (by simp) (by simpa [← Finset.range_add_one'] using hu),
    boxSum_map h _ fun i hi => hu (i + 1) (by simpa using hi)]
  rfl
theorem boxSum_range_eq_univ_fin (h : FlatCone 𝒦) (hu : ∀ i < n, u i ∈ 𝒦) :
    finsetBoxSum (Finset.range n) u = finsetBoxSum Finset.univ fun i : Fin n => u i := by
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, boxSum_map h _ fun i _ => hu _ i.2]
  rfl
theorem boxSum_range_of_zero (h : FlatCone 𝒦) {j : ℕ} (hj : j ≤ n) (hu : ∀ i < j, u i ∈ 𝒦)
    (h0 : ∀ i, j ≤ i → i < n → u i = 0) : finsetBoxSum (Finset.range n) u = finsetBoxSum (Finset.range j) u := by
  induction n, hj using Nat.le_induction with
  | base => rfl
  | succ n hj ih =>
    have mem : ∀ i < n + 1, u i ∈ 𝒦 := fun i hi =>
      (lt_or_ge i j).elim (hu i) fun hji => (h0 i hji hi).symm ▸ h.zero
    rw [boxSum_range_succ h mem, h0 n hj n.lt_succ_self, box_zero, ih fun i hi hi' => h0 i hi (hi'.trans n.lt_succ_self)]

theorem isCone_par {n n' : X} (h : n ⊞₂ n' = 0) : IsCone {z | Par n n' z} :=
  ⟨par_zero n n', fun c _ hx => Par.smul hx c, fun _ hx _ hy => Par.box h hx hy⟩
end Cone

variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} [W.IsDense]
theorem boxSum_grading {σ : Type} (s : Finset σ) {n n' : σ → W.M.F} (opp : ∀ i ∈ s, n i ⊞₂ n' i = 0)
    (comm : ∀ i ∈ s, ∀ l ∈ s, Par (n i) (n' i) (n l) ∧ Par (n i) (n' i) (n' l))
    (hn : ∀ i ∈ s, InInvariantPolarCone (n i) ∧ OnFin (n i)) (hn' : ∀ i ∈ s, InInvariantPolarCone (n' i) ∧ OnFin (n' i)) :
    finsetBoxSum s n ⊞₂ finsetBoxSum s n' = 0 ∧ InInvariantPolarCone (finsetBoxSum s n) ∧ InInvariantPolarCone (finsetBoxSum s n') ∧
      ∀ z, (∀ i ∈ s, Par (n i) (n' i) z) → Par (finsetBoxSum s n) (finsetBoxSum s n') z := by
  simp only [← Finset.mem_toList] at opp comm hn hn' ⊢
  unfold finsetBoxSum
  suffices ∀ l : List σ, (∀ i ∈ l, i ∈ s.toList) →
      (∀ i ∈ s.toList, Par (n i) (n' i) ((l.map n).foldr (· ⊞₂ ·) 0) ∧
        Par (n i) (n' i) ((l.map n').foldr (· ⊞₂ ·) 0)) ∧
      (l.map n).foldr (· ⊞₂ ·) 0 ⊞₂ (l.map n').foldr (· ⊞₂ ·) 0 = 0 ∧ InInvariantPolarCone ((l.map n).foldr (· ⊞₂ ·) 0) ∧
      InInvariantPolarCone ((l.map n').foldr (· ⊞₂ ·) 0) ∧ ∀ z, (∀ i ∈ s.toList, Par (n i) (n' i) z) →
        Par ((l.map n).foldr (· ⊞₂ ·) 0) ((l.map n').foldr (· ⊞₂ ·) 0) z from (this _ fun _ hi => hi).2
  intro l hl
  induction l with
  | nil => exact ⟨fun _ _ => ⟨par_zero _ _, par_zero _ _⟩, box_zero _, fun q _ => (coneInner_zero_left q).le,
      fun q _ => (coneInner_zero_left q).le, fun z _ => by simp [Par]⟩
  | cons a l ih =>
    obtain ⟨kept, opp', inN, inN', keeps⟩ := ih fun i hi => hl i (List.mem_cons_of_mem a hi)
    have ha := hl a List.mem_cons_self
    obtain ⟨sum, both⟩ := opp_box (opp a ha) opp' (kept a ha).1 (kept a ha).2
    have shift := fun {x : W.M.F} (hx : InInvariantPolarCone x) (k : Par (n a) (n' a) x) =>
      N'_shift (opp a ha) (hn a ha) (hn' a ha) hx ((Fil.Opp.keeps_iff (opp a ha) x).2 k) 1
    simp only [one_smul] at shift
    simp only [List.map_cons, List.foldr_cons]
    refine ⟨fun i hi => ⟨Par.box (opp i hi) (comm i hi a ha).1 (kept i hi).1,
      Par.box (opp i hi) (comm i hi a ha).2 (kept i hi).2⟩, ?_⟩
    rw [box_comm (n a), box_comm (n' a)]
    exact ⟨sum, (shift inN (kept a ha).1).1, (shift inN' (kept a ha).2).2, fun z hz => both z (hz a ha) (keeps z hz)⟩

variable {Γ Δ : Type} {Z : NameSampleSpace → Γ} {Z' : NameSampleSpace → Δ}
omit [W.IsDense] in
theorem inInvariantPolarCone_zero : InInvariantPolarCone (0 : W.M.F) := fun q _ => (coneInner_zero_left q).le
theorem inner_box_eq_of_indep (h : Indep Z Z') {x y u : W.M.F} (hN : InInvariantPolarCone x) (hx : Fix Z x) (hy : Fix Z' y) (hu : Fix Z' u) :
    ip (x ⊞₂ y) u = ip y u := by
  simpa using (N_prod_var h hN inInvariantPolarCone_zero (by simpa using hN) hx (cone_fix Z).1.zero hy hu).2.1
theorem prod_ray (h : Indep Z Z') {x y y' : W.M.F} (hN : InInvariantPolarCone x) (hx : Fix Z x) (hy : Fix Z' y) (hy' : Fix Z' y')
    (a b : ℝ≥0) : ip (a • x ⊞₂ y) (b • x ⊞₂ y') = a * b * nrm x ^ 2 + ip y y' ∧
      (a • x ⊞₂ y) ⊞₂ (b • x ⊞₂ y') = (a + b) • x ⊞₂ (y ⊞₂ y') := by
  have := (N_prod_var h (hN.smul a) (hN.smul b) (smul_box_smul a b x ▸ hN.smul _) ((cone_fix Z).1.smul a _ hx)
    ((cone_fix Z).1.smul b _ hx) hy hy').2
  rwa [coneInner_smul_smul, coneInner_self, smul_box_smul] at this
theorem near_box (h : Indep Z Z') {F Ξ x y : W.M.F} (hN : InInvariantPolarCone F) (hF : Fix Z F) (hΞ : Fix Z' Ξ) (hx : Fix Z' x)
    (hy : Fix Z' y) (c : ℝ≥0) (hn : Near Ξ x y) : Near (c • F ⊞₂ Ξ) (F ⊞₂ x) (F ⊞₂ y) := by
  have cone := (cone_fix (X := W.M.F) Z').1
  have split : ∀ (t : ℝ≥0) {z : W.M.F}, Fix Z' z →
      (F ⊞₂ z) ⊞₂ t • (c • F ⊞₂ Ξ) = (1 + t * c) • F ⊞₂ (z ⊞₂ t • Ξ) := fun t z hz => by
    rw [smul_box, ← mul_smul, ← (prod_ray h hN hF hz (cone.smul t _ hΞ) 1 (t * c)).2, one_smul]
  rw [Near, dRay, ← hn, dRay]
  refine congrArg iInf (funext fun t => ?_)
  rw [split t hx, split t hy]
  exact (N_cancel_var h (hN.smul _) ((cone_fix Z).1.smul _ _ hF) (cone.box _ hx _ (cone.smul t _ hΞ))
    (cone.box _ hy _ (cone.smul t _ hΞ))).1

end AbcFoundations.JetTheory.GradedStructure
