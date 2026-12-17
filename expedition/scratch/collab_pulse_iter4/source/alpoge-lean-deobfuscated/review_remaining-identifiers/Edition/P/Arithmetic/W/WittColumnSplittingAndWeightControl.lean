/- Reading edition
Separates one column of a universal Witt matrix, recovers segment coefficients by
evaluation, and bounds the total weight of the resulting nested monomials.
-/

import P.Arithmetic.W.WittDirectionalAndRescalingReductions

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial)

section Helpers
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem truncate_eq_of_coeff_eq4 {R : Type} [CommRing R] {n : ℕ} {a b : WittVector p R}
    (h : ∀ j < n, a.coeff j = b.coeff j) :
    WittVector.truncate n a = WittVector.truncate n b := by
  ext i
  simp only [WittVector.coeff_truncate]
  exact h i i.2

omit [Fact p.Prime] in
private theorem wittVariables_coeff2 {S ι : Type} [CommRing S] (l : ι) {j : ℕ} (hj : j < m + 1) :
    (wittVariables p (fun _ : ι => m + 1) S l).coeff j = X (⟨(l, j), hj⟩ : CoordIndex fun _ : ι => m + 1) := by
  simp only [wittVariables, WittVector.coeff_mk, hj, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
private theorem ev_C7 {K S ι : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (z : CoordinateFamily p ι S) (c : K) : ev K dep z (C c) = algebraMap K S c := by
  simp [ev]

private theorem map_segment_point {K S S' ι κ : Type} [Field K] [CommRing S] [Algebra K S]
    [CommRing S'] [Algebra K S'] [Fintype κ]
    (F : (CoordPolynomial S fun _ : κ => m + 1) →ₐ[K] CoordPolynomial S' fun _ : κ => m + 1) (f : S → S')
    (hC : ∀ s, F (C s) = C (f s)) (hX : ∀ v, F (X v) = X v)
    {x : CoordinateFamily p ι S} {ν : Matrix ι κ (WittVector p S)} {x' : CoordinateFamily p ι S'}
    {ν' : Matrix ι κ (WittVector p S')}
    (hx : ∀ l, ∀ j < m + 1, f ((x l).coeff j) = (x' l).coeff j)
    (hν : ∀ l k, ∀ j < m + 1, f ((ν l k).coeff j) = (ν' l k).coeff j) (Q : WittCoordinatePolynomial K (m + 1) ι) :
    F (segmentPoint p m x ν Q) = segmentPoint p m x' ν' Q := by
  unfold segmentPoint
  rw [ev_map_eq]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun l => ?_) Q
  simp only [CoordinateFamily.map, map_add, map_sum, map_mul]
  congr 1
  · exact truncate_eq_of_coeff_eq4 fun j hj => by simp [WittVector.map_coeff, hC, hx l j hj]
  · refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    · exact truncate_eq_of_coeff_eq4 fun j hj => by simp [WittVector.map_coeff, hC, hν l k j hj]
    · exact truncate_eq_of_coeff_eq4 fun j hj => by
        rw [WittVector.map_coeff, wittVariables_coeff2 _ hj, wittVariables_coeff2 _ hj]; exact hX _

private theorem map_shift4 {K S S' ι : Type} [Field K] [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S'] (F : (CoordPolynomial S fun _ : ι => m + 1) →ₐ[K] CoordPolynomial S' fun _ : ι => m + 1) (f : S → S')
    (hC : ∀ s, F (C s) = C (f s)) (hX : ∀ v, F (X v) = X v) {x : CoordinateFamily p ι S} {x' : CoordinateFamily p ι S'}
    (hx : ∀ l, ∀ j < m + 1, f ((x l).coeff j) = (x' l).coeff j) (Q : WittCoordinatePolynomial K (m + 1) ι) :
    F (shift p m x Q) = shift p m x' Q := by
  unfold shift
  rw [ev_map_eq]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun l => ?_) Q
  simp only [CoordinateFamily.map, Pi.add_apply, map_add]
  congr 1
  · exact truncate_eq_of_coeff_eq4 fun j hj => by simp [WittVector.map_coeff, hC, hx l j hj]
  · exact truncate_eq_of_coeff_eq4 fun j hj => by
      rw [WittVector.map_coeff, wittVariables_coeff2 _ hj, wittVariables_coeff2 _ hj]; exact hX _

private theorem coeff_shift_eq_ev {K S ι : Type} [Field K] [CommRing S] [Algebra K S] (x : CoordinateFamily p ι S)
    (Q : WittCoordinatePolynomial K (m + 1) ι) (I : WittMultiIndex fun _ : ι => m + 1) :
    (shift p m x Q).coeff I = ev K _ x (D p K I Q) := by
  have h := map_shift4 (mapAlgHom (ev K (fun _ : ι => m + 1) x)) (ev K _ x)
    (fun s => by simp [mapAlgHom_apply]) (fun v => by simp [mapAlgHom_apply])
    (x := wittVariables p _ K) (x' := x) (fun l j hj => by rw [wittVariables_coeff2 _ hj]; exact ev_X (K := K) x _) Q
  rw [← h, diff_eq_coeff_addition_pullback, mapAlgHom_apply, coeff_map]
  rfl

omit [Fact p.Prime] in
private theorem sum_slotDegree_eq_weight4 {ι : Type} [Fintype ι] [DecidableEq ι] (a : WittMultiIndex fun _ : ι => m + 1) :
    ∑ l, slotDegree p a l = Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 => p ^ v.1.2) a := by
  simp only [slotDegree, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

private theorem indexWeight_one_eq_weight_div {ι : Type} (a : WittMultiIndex fun _ : ι => m + 1) :
    indexWeight p (1 : ι → ℝ) a =
      (Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 => p ^ v.1.2) a : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [indexWeight, coordWeight, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ]
  field_simp

end Helpers

section GaussianRayData
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {ι κ : Type} [DecidableEq κ] (k : κ)

private def forgetColumnCoord (v : CoordIndex fun _ : ι × κ => m + 1) : CoordIndex fun _ : ι => m + 1 :=
  ⟨(v.1.1.1, v.1.2), v.2⟩

private def columnMultiIndex (b : WittMultiIndex fun _ : ι × κ => m + 1) : WittMultiIndex fun _ : ι => m + 1 :=
  Finsupp.mapDomain forgetColumnCoord (b.filter fun v => v.1.1.2 = k)

private def shiftedChains (b : WittMultiIndex fun _ : ι × κ => m + 1) : WittMultiIndex fun _ : ι × κ => m + 1 :=
  b.filter fun v => ¬ v.1.1.2 = k

omit [Fact p.Prime] in
private theorem column_weight_add_off_column_weight (w : ℕ → ℕ) (b : WittMultiIndex fun _ : ι × κ => m + 1) :
    Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 => w v.1.2) (columnMultiIndex k b) +
      Finsupp.weight (fun v : CoordIndex fun _ : ι × κ => m + 1 => w v.1.2) (shiftedChains k b) =
    Finsupp.weight (fun v : CoordIndex fun _ : ι × κ => m + 1 => w v.1.2) b := by
  have h1 : Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 => w v.1.2) (columnMultiIndex k b) =
      Finsupp.weight (fun v : CoordIndex fun _ : ι × κ => m + 1 => w v.1.2)
        (b.filter fun v => v.1.1.2 = k) := by
    simp only [columnMultiIndex, Finsupp.weight_apply]
    rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul])]
    rfl
  rw [h1, shiftedChains, ← map_add, Finsupp.filter_add_filter_not]

omit [Fact p.Prime] in
private theorem column_multi_index_single (v : CoordIndex fun _ : ι × κ => m + 1) (n : ℕ) :
    columnMultiIndex k (Finsupp.single v n) =
      if v.1.1.2 = k then Finsupp.single (forgetColumnCoord v) n else 0 := by
  split_ifs with h
  · rw [columnMultiIndex, Finsupp.filter_single_of_pos
      (p := fun v : CoordIndex fun _ : ι × κ => m + 1 => v.1.1.2 = k) h, Finsupp.mapDomain_single]
  · rw [columnMultiIndex, Finsupp.filter_single_of_neg
      (p := fun v : CoordIndex fun _ : ι × κ => m + 1 => v.1.1.2 = k) h, Finsupp.mapDomain_zero]

omit [Fact p.Prime] in
private theorem off_column_multi_index_single (v : CoordIndex fun _ : ι × κ => m + 1) (n : ℕ) :
    shiftedChains k (Finsupp.single v n) = if v.1.1.2 = k then 0 else Finsupp.single v n := by
  split_ifs with h
  · exact Finsupp.filter_single_of_neg
      (p := fun v : CoordIndex fun _ : ι × κ => m + 1 => ¬ v.1.1.2 = k) (not_not.2 h)
  · exact Finsupp.filter_single_of_pos
      (p := fun v : CoordIndex fun _ : ι × κ => m + 1 => ¬ v.1.1.2 = k) h

omit [Fact p.Prime] in
private theorem column_multi_index_add (b b' : WittMultiIndex fun _ : ι × κ => m + 1) :
    columnMultiIndex k (b + b') = columnMultiIndex k b + columnMultiIndex k b' := by
  rw [columnMultiIndex, columnMultiIndex, columnMultiIndex, Finsupp.filter_add, Finsupp.mapDomain_add]

omit [Fact p.Prime] in
private theorem off_column_multi_index_add (b b' : WittMultiIndex fun _ : ι × κ => m + 1) :
    shiftedChains k (b + b') = shiftedChains k b + shiftedChains k b' :=
  Finsupp.filter_add

private theorem ev_monomial2 {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (z : CoordinateFamily p (ι × κ) (CoordPolynomial (CoordPolynomial S fun _ : ι × κ => m + 1) fun _ : ι => m + 1))
    (hz : ∀ v : CoordIndex fun _ : ι × κ => m + 1, (z v.1.1).coeff v.1.2 =
      if v.1.1.2 = k then X (forgetColumnCoord v) else C (X v))
    (b : WittMultiIndex fun _ : ι × κ => m + 1) (c : K) :
    ev K _ z (monomial b c) =
      monomial (columnMultiIndex k b) (monomial (shiftedChains k b) (algebraMap K S c)) := by
  have hProdEq : b.prod (fun v n => ((z v.1.1).coeff v.1.2) ^ n) =
      monomial (columnMultiIndex k b) (monomial (shiftedChains k b) (1 : S)) := by
    induction b using Finsupp.induction with
    | zero =>
      simp only [Finsupp.prod_zero_index, columnMultiIndex, shiftedChains, Finsupp.filter_zero,
        Finsupp.mapDomain_zero, ← C_apply, map_one]
    | single_add v n b hWitness hn ih =>
      rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
        Finsupp.prod_single_index (by simp), ih, hz, column_multi_index_add, off_column_multi_index_add,
        column_multi_index_single, off_column_multi_index_single]
      by_cases h : v.1.1.2 = k
      · simp only [h, ↓reduceIte]
        rw [X_pow_eq_monomial, monomial_mul_monomial, zero_add,
          one_mul]
      · simp only [h, ↓reduceIte]
        rw [← C_pow, X_pow_eq_monomial, C_mul_monomial,
          monomial_mul_monomial, zero_add, one_mul]
  simp only [ev, aeval_monomial]
  rw [hProdEq, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_apply, C_mul_monomial,
    C_mul_monomial, mul_one]

end GaussianRayData

section Substitution3
variable {S σ τ α β : Type} [CommRing S]

omit [CommRing S] in
private theorem mem_coeff_submodule_iff {K : Type} [Field K] [CommRing S] [Algebra K S] {𝔅 : Submodule K S}
    {f : MvPolynomial σ S} : f ∈ coefficientSubmodule2 𝔅 ↔ ∀ b, f.coeff b ∈ 𝔅 :=
  Iff.rfl

private theorem exists_term_of_nested_coeff_ne_zero (T : Finset α) (U : α → Finset β)
    (g : α → β → σ →₀ ℕ) (h : α → β → τ →₀ ℕ) (r : α → β → S) {a : σ →₀ ℕ} {b : τ →₀ ℕ}
    (hNonzero : ((∑ i ∈ T, ∑ j ∈ U i, monomial (g i j) (monomial (h i j) (r i j)) :
      MvPolynomial σ (MvPolynomial τ S)).coeff a).coeff b ≠ 0) :
    ∃ i ∈ T, ∃ j ∈ U i, g i j = a ∧ h i j = b ∧ r i j ≠ 0 := by
  by_contra hc
  push_neg at hc
  apply hNonzero
  simp only [coeff_sum]
  refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
  classical
  rw [coeff_monomial]
  split_ifs with h1
  · rw [coeff_monomial]
    split_ifs with h2
    · exact hc i hi j hj h1 h2
    · rfl
  · simp

private theorem exists_term_of_coeff_not_mem {K : Type} [Field K] [Algebra K S]
    (𝔅 : Submodule K S) (T : Finset α) (U : α → Finset β) (g : α → β → σ →₀ ℕ)
    (h : α → β → τ →₀ ℕ) (r : α → β → S) {a : σ →₀ ℕ}
    (hn : (∑ i ∈ T, ∑ j ∈ U i, monomial (g i j) (monomial (h i j) (r i j)) :
      MvPolynomial σ (MvPolynomial τ S)).coeff a ∉ coefficientSubmodule2 𝔅) :
    ∃ i ∈ T, ∃ j ∈ U i, g i j = a ∧ r i j ∉ 𝔅 := by
  by_contra hc
  push_neg at hc
  apply hn
  rw [coeff_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [coeff_sum]
  refine Submodule.sum_mem _ fun j hj => ?_
  rw [mem_coeff_submodule_iff]
  intro b
  classical
  rw [coeff_monomial]
  split_ifs with h1
  · rw [coeff_monomial]
    split_ifs with h2
    · exact hc i hi j hj h1
    · exact 𝔅.zero_mem
  · simpa using 𝔅.zero_mem

end Substitution3

section ForGenericSequence
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem weight_le_of_shift_coeff_ne_zero {K S ι : Type} [Field K] [CommRing S] [Algebra K S]
    [Fintype ι] {d : ℕ} {Q : WittCoordinatePolynomial K (m + 1) ι} (hQ : Q ∈ weightAtMost p _ K 1 d) (x : CoordinateFamily p ι S)
    {I : WittMultiIndex fun _ : ι => m + 1} (h : (shift p m x Q).coeff I ≠ 0) :
    Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 => p ^ v.1.2) I ≤ d * p ^ m := by
  classical
  rw [coeff_shift_eq_ev] at h
  have hD : D p K I Q ≠ 0 := fun h0 => h (by rw [h0, map_zero])
  obtain ⟨a, ha⟩ := ne_zero_iff.1 hD
  obtain ⟨b, hb, hbSpec⟩ := slot_degree_of_mem_diff_support (mem_support_iff.2 ha)
  have hbWeight := mem_weightAtMost_iff.1 hQ b hb
  have hp : (0 : ℝ) < (p : ℝ) ^ m := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  rw [indexWeight_one_eq_weight_div, div_le_iff₀ hp] at hbWeight
  have h1 : Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 => p ^ v.1.2) I ≤
      Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 => p ^ v.1.2) b := by
    rw [← sum_slotDegree_eq_weight4, ← sum_slotDegree_eq_weight4, hbSpec]
    exact Finset.sum_le_sum fun l _ => by rw [Pi.add_apply]; exact Nat.le_add_left _ _
  have h2 : Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 => p ^ v.1.2) b ≤ d * p ^ m := by
    exact_mod_cast hbWeight
  exact h1.trans h2

variable {K S ι κ : Type} [Field K] [CommRing S] [Algebra K S] [Fintype κ] [DecidableEq κ]

private theorem variable_column_coeff_eq_X {R : Type} [CommRing R] (k : κ)
    (ν : Matrix ι κ (WittVector p R)) (l : ι) {j : ℕ} (hj : j < m + 1) :
    (translatedColumnMatrix p m 0 k ν l k).coeff j = X (⟨(l, j), hj⟩ : CoordIndex fun _ : ι => m + 1) := by
  simp only [translatedColumnMatrix, ↓reduceIte, Pi.zero_apply, Nat.cast_zero, zero_add]
  exact wittVariables_coeff2 l hj

private theorem segment_coeff_eq_ev_variable_column (Q : WittCoordinatePolynomial K (m + 1) ι) (x : CoordinateFamily p ι S) (I : WittMultiIndex fun _ : κ => m + 1)
    (k : κ) (ν : Matrix ι κ (WittVector p S)) :
    (segmentPoint p m x ν Q).coeff I = ev S _ (fun l => ν l k)
      (((segmentPoint p m (CoordinateFamily.map C (CoordinateFamily.map C x)) (translatedColumnMatrix p m 0 k (universalWittMatrix p m S ι κ))
        Q).coeff I).map (ev S _ fun q : ι × κ => ν q.1 q.2).toRingHom) := by
  set φ := ev S (fun _ : ι × κ => m + 1) (fun q : ι × κ => ν q.1 q.2) with hφ
  set ψ := ev S (fun _ : ι => m + 1) (fun l => ν l k) with hψ
  set ν₁ : Matrix ι κ (WittVector p (CoordPolynomial S fun _ : ι => m + 1)) :=
    fun l k' => if k' = k then wittVariables p _ S l else WittVector.map C (ν l k') with hν₁
  have hx1 : ∀ l, ∀ j < m + 1, mapAlgHom (φ.restrictScalars K)
      ((CoordinateFamily.map (C : (CoordPolynomial S fun _ : ι × κ => m + 1) →+*
          CoordPolynomial (CoordPolynomial S fun _ : ι × κ => m + 1) fun _ : ι => m + 1)
        (CoordinateFamily.map (C : S →+* CoordPolynomial S fun _ : ι × κ => m + 1) x) l).coeff j) =
      (CoordinateFamily.map (C : S →+* CoordPolynomial S fun _ : ι => m + 1) x l).coeff j := by
    intro l j hj
    simp [CoordinateFamily.map, WittVector.map_coeff, mapAlgHom_apply, hφ, ev_C7]
  have hMapCoeff : ∀ l k', ∀ j < m + 1, mapAlgHom (φ.restrictScalars K)
      ((translatedColumnMatrix p m 0 k (universalWittMatrix p m S ι κ) l k').coeff j) = (ν₁ l k').coeff j := by
    intro l k' j hj
    by_cases h : k' = k
    · subst h
      have e : ν₁ l k' = wittVariables p _ S l := by simp [hν₁]
      rw [variable_column_coeff_eq_X _ _ l hj, e, wittVariables_coeff2 _ hj]
      exact MvPolynomial.map_X _ _
    · simp only [translatedColumnMatrix, universalWittMatrix, hν₁, h, ↓reduceIte, WittVector.map_coeff,
        wittVariables_coeff2 _ hj]
      refine (MvPolynomial.map_C _ _).trans (congrArg C ?_)
      exact ev_X (K := S) (fun q : ι × κ => ν q.1 q.2) _
  have h1 := map_segment_point (mapAlgHom (mapAlgHom (φ.restrictScalars K)))
    (mapAlgHom (φ.restrictScalars K)) (fun s => by simp [mapAlgHom_apply])
    (fun v => by simp [mapAlgHom_apply]) hx1 hMapCoeff Q
  have hx2 : ∀ l, ∀ j < m + 1, (ψ.restrictScalars K) ((CoordinateFamily.map C x l).coeff j) = (x l).coeff j := by
    intro l j hj
    simp [CoordinateFamily.map, WittVector.map_coeff, hψ, ev_C7]
  have hRestrictCoeff : ∀ l k', ∀ j < m + 1, (ψ.restrictScalars K) ((ν₁ l k').coeff j) = (ν l k').coeff j := by
    intro l k' j hj
    by_cases h : k' = k
    · subst h
      simp only [hν₁, ↓reduceIte, wittVariables_coeff2 _ hj, AlgHom.coe_restrictScalars', hψ]
      exact ev_X (K := S) (fun l => ν l k') _
    · simp [hν₁, h, WittVector.map_coeff, hψ, ev_C7]
  have h2 := map_segment_point (mapAlgHom (ψ.restrictScalars K)) (ψ.restrictScalars K)
    (fun s => by simp [mapAlgHom_apply]) (fun v => by simp [mapAlgHom_apply]) hx2 hRestrictCoeff Q
  have e1 : ((segmentPoint p m (CoordinateFamily.map C (CoordinateFamily.map C x)) (translatedColumnMatrix p m 0 k (universalWittMatrix p m S ι κ))
      Q).coeff I).map φ.toRingHom = (segmentPoint p m (CoordinateFamily.map C x) ν₁ Q).coeff I := by
    rw [← h1, mapAlgHom_apply, coeff_map]
    rfl
  have e2 : ψ ((segmentPoint p m (CoordinateFamily.map C x) ν₁ Q).coeff I) = (segmentPoint p m x ν Q).coeff I := by
    rw [← h2, mapAlgHom_apply, coeff_map]
    rfl
  rw [e1, e2]

end ForGenericSequence

section Top
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
private theorem weight_eq_of_row_slot_degree_sums {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {b : WittMultiIndex fun _ : ι × κ => m + 1} {I' : WittMultiIndex fun _ : ι => m + 1}
    (h : ∀ i, ∑ k, slotDegree p b (i, k) = slotDegree p I' i) :
    Finsupp.weight (fun v : CoordIndex fun _ : ι × κ => m + 1 => p ^ v.1.2) b =
      Finsupp.weight (fun v : CoordIndex fun _ : ι => m + 1 => p ^ v.1.2) I' := by
  rw [← sum_slotDegree_eq_weight4, ← sum_slotDegree_eq_weight4, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => h i

theorem segment_column_coeff_weight_bounds : UniversalColumnCoeffReduction := by
  intro hL p _ m Γ θ d K S ι κ _ _ _ _ _ _ _ Q x 𝔅 I k hΓ hQ hRelCond hI
  classical
  set x' : CoordinateFamily p ι (CoordPolynomial (CoordPolynomial S fun _ : ι × κ => m + 1) fun _ : ι => m + 1) :=
    CoordinateFamily.map C (CoordinateFamily.map C x) with hx'
  refine ⟨(segmentPoint p m x' (translatedColumnMatrix p m 0 k (universalWittMatrix p m S ι κ)) Q).coeff I,
    fun ν => segment_coeff_eq_ev_variable_column Q x I k ν, fun b => ?_, ?_⟩
  · set f := ev (CoordPolynomial S fun _ : ι × κ => m + 1) (fun _ : ι => m + 1) (fun l =>
      ((b l : ℕ) : WittVector p (CoordPolynomial (CoordPolynomial S fun _ : ι × κ => m + 1) fun _ : ι => m + 1)) +
        wittVariables p _ _ l) with hf
    have hx : ∀ l, ∀ j < m + 1, (f.restrictScalars K) ((x' l).coeff j) = (x' l).coeff j := by
      intro l j hj
      simp [hx', CoordinateFamily.map, WittVector.map_coeff, hf, ev_C7]
    have hν : ∀ l k', ∀ j < m + 1,
        (f.restrictScalars K) ((translatedColumnMatrix p m 0 k (universalWittMatrix p m S ι κ) l k').coeff j) =
          (translatedColumnMatrix p m b k (universalWittMatrix p m S ι κ) l k').coeff j := by
      intro l k' j hj
      by_cases h : k' = k
      · subst h
        rw [variable_column_coeff_eq_X _ _ l hj, AlgHom.coe_restrictScalars', hf]
        refine (MvPolynomial.aeval_X _ _).trans ?_
        simp [translatedColumnMatrix]
      · simp [translatedColumnMatrix, h, WittVector.map_coeff, hf, ev_C7]
    have h := map_segment_point (mapAlgHom (f.restrictScalars K)) (f.restrictScalars K)
      (fun s => by simp [mapAlgHom_apply]) (fun v => by simp [mapAlgHom_apply]) hx hν Q
    rw [← h, mapAlgHom_apply, coeff_map]
    rfl
  obtain ⟨M, hM, hMSpec⟩ := hL p m Γ K ι κ hΓ
  have hsum : (segmentPoint p m x' (translatedColumnMatrix p m 0 k (universalWittMatrix p m S ι κ)) Q).coeff I =
      ∑ I' ∈ (shift p m x' Q).support, ∑ b ∈ (M I' I).support,
        monomial (columnMultiIndex k b) (monomial (shiftedChains k b)
          ((shift p m x Q).coeff I' * algebraMap K S ((M I' I).coeff b))) := by
    have hShiftCoeff : ∀ I', (shift p m x' Q).coeff I' = C (C ((shift p m x Q).coeff I')) := by
      intro I'
      have h := map_shift4 (mapAlgHom (IsScalarTower.toAlgHom K S
          (CoordPolynomial (CoordPolynomial S fun _ : ι × κ => m + 1) fun _ : ι => m + 1)))
        (IsScalarTower.toAlgHom K S _) (fun s => by simp [mapAlgHom_apply])
        (fun v => by simp [mapAlgHom_apply]) (x := x) (x' := x')
        (fun l j hj => by simp [hx', CoordinateFamily.map, WittVector.map_coeff, MvPolynomial.algebraMap_apply]) Q
      rw [← h, mapAlgHom_apply, coeff_map]
      simp [MvPolynomial.algebraMap_apply]
    have hz : ∀ v : CoordIndex fun _ : ι × κ => m + 1,
        ((fun q : ι × κ => translatedColumnMatrix p m 0 k (universalWittMatrix p m S ι κ) q.1 q.2) v.1.1).coeff
          v.1.2 = if v.1.1.2 = k then X (forgetColumnCoord v) else C (X v) := by
      intro v
      by_cases h : v.1.1.2 = k
      · rw [if_pos h]
        dsimp only
        rw [h, variable_column_coeff_eq_X _ _ _ v.2]
        rfl
      · rw [if_neg h]
        simp only [translatedColumnMatrix, h, ↓reduceIte, universalWittMatrix, WittVector.map_coeff, wittVariables_coeff2 _ v.2]
        rfl
    rw [(hMSpec _ (translatedColumnMatrix p m 0 k (universalWittMatrix p m S ι κ)) I).2 x' Q]
    refine Finset.sum_congr rfl fun I' _ => ?_
    rw [hShiftCoeff I']
    conv_lhs => rw [(M I' I).as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ev_monomial2 k _ hz b, C_mul_monomial, C_mul_monomial]
  refine ⟨fun γ hγ => ?_, fun γ β hNonzero => ?_⟩
  · rw [hsum] at hγ
    obtain ⟨I', -, b, hb, rfl, hr⟩ := exists_term_of_coeff_not_mem 𝔅 _ _ _ _ _ hγ
    have hs : (shift p m x Q).coeff I' ∉ 𝔅 := fun h => hr (by
      rw [mul_comm, ← Algebra.smul_def]; exact 𝔅.smul_mem _ h)
    have hs0 : (shift p m x Q).coeff I' ≠ 0 := fun h => hs (h ▸ 𝔅.zero_mem)
    have hidx : θ * p ^ m ≤ index p m Γ I' := by
      by_contra hlt; exact hs (hRelCond I' (not_le.1 hlt))
    obtain ⟨hMinor, -, hbCoeff⟩ := hM I' I b hb
    have h1 := column_weight_add_off_column_weight k (fun j => j * p ^ j) b
    have h2 := column_weight_add_off_column_weight k (fun j => p ^ j) b
    have h3 := weight_eq_of_row_slot_degree_sums hMinor
    have h4 := weight_le_of_shift_coeff_ne_zero hQ x hs0
    beta_reduce at h1 h2
    constructor
    · have : (θ + 1) * p ^ m = θ * p ^ m + p ^ m := by ring
      omega
    · omega
  · rw [hsum] at hNonzero
    obtain ⟨I', -, b, hb, rfl, rfl, hr⟩ := exists_term_of_nested_coeff_ne_zero _ _ _ _ _ hNonzero
    have hs0 : (shift p m x Q).coeff I' ≠ 0 := left_ne_zero_of_mul hr
    obtain ⟨hMinor, -, -⟩ := hM I' I b hb
    have h2 := column_weight_add_off_column_weight k (fun j => p ^ j) b
    have h3 := weight_eq_of_row_slot_degree_sums hMinor
    have h4 := weight_le_of_shift_coeff_ne_zero hQ x hs0
    beta_reduce at h2
    have hp : (0 : ℝ) < (p : ℝ) ^ m := by
      have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
      positivity
    rw [indexWeight_one_eq_weight_div, indexWeight_one_eq_weight_div, ← add_div, div_le_iff₀ hp]
    exact_mod_cast (h2.trans h3).le.trans h4

end Top

end ArithmeticCore.FixedDegree2
