/- Reading edition
Defines fibre reweightings and iterated chains of graded families, and shows truncated row
filters are controlled by chains of fibre weights, including shifted and zero-weight
variants.
-/

module
public import P.Zeta.F.FrameGramDefinitions
public import P.Zeta.R.RefiningPartitionSubcone
public import P.Zeta.A.ActionComparisonCalculus

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.ChainApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2}

section Defs

variable {Γ : Type} [Fintype Γ]

open Classical in
def eval2 {Θ : Type} (f : Γ → Θ) (a : Γ) : Finset Γ := Finset.univ.filter fun a' => f a' = f a

def fibreReweight {Θ : Type} (c : ℝ≥0) (f : Γ → Θ) : StructuralData w Γ := reweight c (eval2 f) topPath

def chainPartialSum (t : ℕ → StructuralData w Γ) : ℕ → StructuralData w Γ
  | 0 => topPath
  | n + 1 => add (chainPartialSum t n) (t n)

private theorem genericFiber_eq_iff {Θ : Type} (f : Γ → Θ) (a b : Γ) : eval2 f a = eval2 f b ↔ f a = f b := by
  classical
  constructor
  · intro h
    have ha : a ∈ eval2 f b := by
      rw [← h]
      simp [eval2]
    simpa [eval2] using ha
  · intro h
    ext x
    simp [eval2, h]

private theorem partition_element_eq_of_fibers_eq {Θ targetType : Type} (Z : SampleDomain → Θ) (Z' : SampleDomain → targetType)
    (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') : partitionValue w.A.toEquivariantModel Z = partitionValue w.A.toEquivariantModel Z' :=
  partitionElement_eq_of_refines (fun ω ω' e => (h ω ω').2 e) (fun ω ω' e => (h ω ω').1 e)

private theorem chain_Y_eq_boxSum {𝒦 : Set w.A.M.F} (hCone5 : FlatSubcone 𝒦) (t : ℕ → StructuralData w Γ) (X : SampleDomain → Γ)
    (u : ℕ → w.A.M.F) (n : ℕ) (hu : ∀ i < n, (t i).Y X = u i ∧ u i ∈ 𝒦) :
    (chainPartialSum t n).Y X = coneSum (Finset.range n) u := by
  induction n with
  | zero =>
    rw [Finset.range_zero, finsetBoxSum_empty]
    rfl
  | succ n ih =>
    have hmem : ∀ i ∈ insert n (Finset.range n), u i ∈ 𝒦 := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_range] at hi
      exact (hu i (by omega)).2
    rw [Finset.range_add_one, finset_box_sum_insert_of_flat hCone5 (by simp) hmem]
    show (chainPartialSum t n).Y X ⊞₂ (t n).Y X = _
    rw [ih (fun i hi => hu i (by omega)), (hu n (by omega)).1, box_comm]

theorem fibreReweight_Y {Θ : Type} (c : ℝ≥0) (f : Γ → Θ) (X : SampleDomain → Γ) :
    (fibreReweight (w := w) c f).Y X = c • partitionValue w.A.toEquivariantModel (fun o => f (X o)) := by
  show (0 : w.A.M.F) ⊞₂ c • partitionValue w.A.toEquivariantModel (fun o => eval2 f (X o)) = _
  rw [zero_box, partition_element_eq_of_fibers_eq (fun o => eval2 f (X o)) (fun o => f (X o)) (fun ω ω' => genericFiber_eq_iff f _ _)]

theorem le_compose_of_mostly_eq {Δ : Type} [Fintype Δ] {act : Γ → Δ → Γ} (hact : ∀ d, Function.Bijective fun a => act a d)
    {t : ℕ → StructuralData w Γ} {y : ℕ → StructuralData w Δ} {δ : ℕ → ℝ} (n : ℕ) (h : ∀ i < n, Le act (t i) (y i) (δ i)) :
    Le act (chainPartialSum t n) (chainPartialSum y n) (∑ i ∈ Finset.range n, δ i) := by
  induction n with
  | zero =>
    refine ⟨hact, fun A X _ => ?_⟩
    rw [Finset.range_zero, Finset.sum_empty]
    exact (dist_self _).le
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact add_le_two_pow (ih fun i hi => h i (by omega)) (h n (by omega))

end Defs

section AuxLemmas3

variable {Γ Φ : Type} [Fintype Γ]

private def truncatedRows {m : ℕ} (v : IntegralProjectivePoint) (i : ℕ) (x : Φ × Fin (m + 1) → ℤ) : Φ × Fin (m + 1) → ℤ :=
  fun p => if (p.2 : ℕ) ≤ i then rowTransform v (fun l => x (p.1, l)) p.2 else 0

private theorem truncatedRows_eq_iff {m : ℕ} (v : IntegralProjectivePoint) (i : ℕ) (x y : Φ × Fin (m + 1) → ℤ) :
    truncatedRows v i x = truncatedRows v i y ↔ prefixRows v i x = prefixRows v i y := by
  constructor
  · intro h
    funext p
    have hp := congrFun h (p.1, p.2.1)
    simpa [truncatedRows, p.2.2, prefixRows] using hp
  · intro h
    funext p
    by_cases hp : (p.2 : ℕ) ≤ i
    · have h' := congrFun h (p.1, ⟨p.2, hp⟩)
      simpa [truncatedRows, hp, prefixRows] using h'
    · simp [truncatedRows, hp]

private theorem truncatedRows_eq_of_le {m : ℕ} (v : IntegralProjectivePoint) {i j : ℕ} (hij : i ≤ j) {x y : Φ × Fin (m + 1) → ℤ}
    (h : truncatedRows v j x = truncatedRows v j y) : truncatedRows v i x = truncatedRows v i y := by
  funext p
  by_cases hp : (p.2 : ℕ) ≤ i
  · have h' := congrFun h p
    simpa [truncatedRows, hp, hp.trans hij] using h'
  · simp [truncatedRows, hp]

omit [Fintype Γ] in
private theorem partition_truncatedRows_eq {m : ℕ} (v : IntegralProjectivePoint) (i : ℕ) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : SampleDomain → Γ) :
    partitionValue w.A.toEquivariantModel (fun o => truncatedRows v i (T (X o))) =
      partitionValue w.A.toEquivariantModel (fun o => prefixRows v i (T (X o))) :=
  partition_element_eq_of_fibers_eq _ _ fun _ _ => truncatedRows_eq_iff v i _ _

theorem filterFamily_controlled_by_chain (m : ℕ) (v : IntegralProjectivePoint) (T : Γ → Φ × Fin (m + 1) → ℤ) :
    ControlledApprox (filterFamily (w := w) m v T) (chainPartialSum (fun i => fibreReweight 1 fun a => prefixRows v i (T a)) m) 0 := by
  intro X hX
  obtain ⟨𝒦, hCone5, hmem⟩ := ZetaTheory.GradedFlag.StepPathGramFormula.exists_flat_subcone_of_refining (w := w) X hX (fun i a => truncatedRows v i (T a))
    (fun i j hij a b h => truncatedRows_eq_of_le v hij h)
  have hF : ∀ i, partitionValue w.A.toEquivariantModel (fun o => prefixRows v i (T (X o))) ∈ 𝒦 := fun i => by
    rw [← partition_truncatedRows_eq]
    exact hmem i
  have h1 : (filterFamily (w := w) m v T).Y X =
      coneSum (Finset.range m) fun i => partitionValue w.A.toEquivariantModel (fun o => prefixRows v i (T (X o))) := rfl
  rw [h1, chain_Y_eq_boxSum hCone5 _ X _ m fun i _ => ⟨by simp only [fibreReweight_Y, one_smul], hF i⟩]
  exact (dist_self _).le

theorem shifted_filter_controlled {k m : ℕ} (hkm2 : k ≤ m) (s : ℤ) (T : Γ → Φ × Fin (k + 1) → ℤ) :
    ControlledApprox (reweight ((m - k : ℕ) : ℝ≥0) id (filterFamily (w := w) k (some s) T))
      (chainPartialSum (fun i => if i < k then fibreReweight 1 (fun a => prefixRows (some s) i (T a)) else fibreReweight 1 id) m)
      0 := by
  intro X hX
  obtain ⟨𝒦, hCone5, hmem⟩ := ZetaTheory.GradedFlag.StepPathGramFormula.exists_flat_subcone_of_refining (w := w) X hX
    (fun i a => if i < k then (Sum.inl (truncatedRows (some s) i (T a)) : (Φ × Fin (k + 1) → ℤ) ⊕ Γ)
      else Sum.inr a)
    (fun i j hij a b h => by
      by_cases hj : j < k
      · have hi : i < k := by omega
        simp only [hj, hi, ite_true, Sum.inl.injEq] at h ⊢
        exact truncatedRows_eq_of_le _ hij    h
      · simp only [hj, ite_false, Sum.inr.injEq] at h
        rw [h])
  have hF : ∀ i < k, partitionValue w.A.toEquivariantModel (fun o => prefixRows (some s) i (T (X o))) ∈ 𝒦 := fun i hi => by
    have h' := hmem i
    simp only [hi, ite_true] at h'
    rwa [partition_element_eq_of_fibers_eq (fun o => (Sum.inl (truncatedRows (some s) i (T (X o))) : (Φ × Fin (k + 1) → ℤ) ⊕ Γ))
      (fun o => prefixRows (some s) i (T (X o)))
      (fun ω ω' => Sum.inl.inj_iff.trans (truncatedRows_eq_iff _ _ _ _))] at h'
  have hPartitionXMem : partitionValue w.A.toEquivariantModel X ∈ 𝒦 := by
    have h' := hmem k
    simp only [lt_irrefl, ite_false] at h'
    rwa [partition_element_eq_of_fibers_eq (fun o => (Sum.inr (X o) : (Φ × Fin (k + 1) → ℤ) ⊕ Γ)) X
      (fun ω ω' => Sum.inr.inj_iff)] at h'
  set p : ℕ → w.A.M.F := fun i => partitionValue w.A.toEquivariantModel (fun o => prefixRows (some s) i (T (X o))) with hp
  set u : ℕ → w.A.M.F := fun i => if i < k then p i else partitionValue w.A.toEquivariantModel X with hu
  have hUMemAll : ∀ i, u i ∈ 𝒦 := fun i => by
    by_cases hi : i < k
    · simp only [hu, hi, ite_true]
      exact hF i hi
    · simp only [hu, hi, ite_false]
      exact hPartitionXMem
  have h1 : (reweight ((m - k : ℕ) : ℝ≥0) id (filterFamily (w := w) k (some s) T)).Y X =
      coneSum (Finset.range k) p ⊞₂ ((m - k : ℕ) : ℝ≥0) • partitionValue w.A.toEquivariantModel X := rfl
  have h2 := chain_Y_eq_boxSum hCone5 (fun i => if i < k then fibreReweight 1 (fun a => prefixRows (some s) i (T a))
      else fibreReweight 1 id) X u m fun i _ => ⟨by
        by_cases hi : i < k
        · simp only [hu, hp, hi, ite_true, fibreReweight_Y, one_smul]
        · simp only [hu, hi, ite_false, fibreReweight_Y, one_smul]
          rfl, hUMemAll i⟩
  have hsplit : Finset.range m = Finset.range k ∪ Finset.Ico k m := by
    ext i
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range k) (Finset.Ico k m) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2
    omega
  have e1 : coneSum (Finset.range k) u = coneSum (Finset.range k) p := finsetBoxSum_congr fun i hi => by
    have hi' : i < k := Finset.mem_range.1 hi
    simp only [hu, hi', ite_true]
  have e2 : coneSum (Finset.Ico k m) u = coneSum (Finset.Ico k m) fun _ => partitionValue w.A.toEquivariantModel X :=
    finsetBoxSum_congr fun i hi => by
      have hi' : ¬ i < k := by
        simp only [Finset.mem_Ico] at hi
        omega
      simp only [hu, hi', ite_false]
  rw [h1, h2, hsplit, FlatSubcone.cone_sum_union hCone5 hdisj fun i _ => hUMemAll i, e1, e2, cone_sum_const, Nat.card_Ico]
  exact (dist_self _).le

theorem zero_reweight_filter_controlled {k m : ℕ} (hkm2 : k ≤ m) (T : Γ → Φ × Fin (k + 1) → ℤ) :
    ControlledApprox (reweight 0 id (filterFamily (w := w) k none T))
      (chainPartialSum (fun i => if i + k < m then topPath else fibreReweight 1 fun a => prefixRows none (i + k - m) (T a)) m)
      0 := by
  intro X hX
  obtain ⟨𝒦, hCone5, hmem⟩ := ZetaTheory.GradedFlag.StepPathGramFormula.exists_flat_subcone_of_refining (w := w) X hX (fun i a => truncatedRows none i (T a))
    (fun i j hij a b h => truncatedRows_eq_of_le none hij h)
  set p : ℕ → w.A.M.F := fun i => partitionValue w.A.toEquivariantModel (fun o => prefixRows none i (T (X o))) with hp
  have hF : ∀ i, p i ∈ 𝒦 := fun i => by
    simp only [hp]
    rw [← partition_truncatedRows_eq]
    exact hmem i
  set u : ℕ → w.A.M.F := fun i => if i + k < m then 0 else p (i + k - m) with hu
  have hUMemAll : ∀ i, u i ∈ 𝒦 := fun i => by
    by_cases hi : i + k < m
    · simp only [hu, hi, ite_true]
      exact FlatSubcone.zero hCone5
    · simp only [hu, hi, ite_false]
      exact hF _
  have h1 : (reweight 0 id (filterFamily (w := w) k none T)).Y X =
      coneSum (Finset.range k) p ⊞₂ (0 : ℝ≥0) • partitionValue w.A.toEquivariantModel X := rfl
  have h2 := chain_Y_eq_boxSum hCone5 (fun i => if i + k < m then topPath else fibreReweight 1 fun a => prefixRows none (i + k - m) (T a))
      X u m fun i _ => ⟨by
        by_cases hi : i + k < m
        · simp only [hu, hi, ite_true]
          rfl
        · simp only [hu, hp, hi, ite_false, fibreReweight_Y, one_smul], hUMemAll i⟩
  rw [h1, h2, MetricCone.zero_smul2, box_zero]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm2
  have h3 : coneSum (Finset.range (k + d)) u = coneSum (Finset.range k) p := by
    refine FlatSubcone.cone_sum_eq_of_inner_sum_eq hCone5 (fun i _ => hUMemAll i) (fun i _ => hF i) fun z _ => ?_
    rw [show k + d = d + k from Nat.add_comm k d, Finset.sum_range_add,
      Finset.sum_eq_zero fun i hi => by
        rw [Finset.mem_range] at hi
        simp only [hu, show i + k < k + d by omega, ite_true, inner_zero_right2], zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hu, show ¬ (d + j + k < k + d) by omega, ite_false, show d + j + k - (k + d) = j by omega]
  rw [h3]
  exact (dist_self _).le

end AuxLemmas3

end ZetaTheory.BlockIndex3.ChainApproximation
