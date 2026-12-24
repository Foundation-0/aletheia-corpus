/- Reading edition
Defines integer sizes from scaled logarithmic heights, proves arithmetic bounds, and lifts
uniformly bounded polynomial families to the height-controlled ring with explicit
iteration costs.
-/

module
public import P.Arithmetic.S.SparsePolynomialSizeFunction
public import P.Arithmetic.H.HeightControlledCoefficientRing

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration
open ArithmeticCore.V.Vojta NumberField StatementData Polynomial
open scoped Polynomial.Bivariate

section Point
variable {F : Type} [Field F] [NumberField F] {J : ℝ}

def scaledHeight (J : ℝ) (x : F) : ℕ := ⌈ht x / max 1 J⌉₊

omit [NumberField F] in
private theorem max_one_pos (J : ℝ) : (0 : ℝ) < max 1 J := lt_of_lt_of_le one_pos (le_max_left _ _)

omit [NumberField F] in
private theorem log_two_le_max_one (J : ℝ) : Real.log 2 ≤ max 1 J := by
  have h := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
  linarith [le_max_left 1 J]

theorem relation_exponent_le_iff {x : F} {n : ℕ} : scaledHeight J x ≤ n ↔ ht x ≤ n * max 1 J := by
  rw [scaledHeight, Nat.ceil_le, div_le_iff₀ (max_one_pos J)]

theorem relation_exponent_mul_le (x y : F) : scaledHeight J (x * y) ≤ scaledHeight J x + scaledHeight J y := by
  rw [relation_exponent_le_iff]
  have hx := (relation_exponent_le_iff (J := J) (x := x)).mp le_rfl
  have hy := (relation_exponent_le_iff (J := J) (x := y)).mp le_rfl
  push_cast
  linarith [ht_mul_le x y]

theorem relation_exponent_add_le (x y : F) : scaledHeight J (x + y) ≤ scaledHeight J x + scaledHeight J y + 1 := by
  rw [relation_exponent_le_iff]
  have hx := (relation_exponent_le_iff (J := J) (x := x)).mp le_rfl
  have hy := (relation_exponent_le_iff (J := J) (x := y)).mp le_rfl
  push_cast
  linarith [ht_add_le x y, log_two_le_max_one J]

variable (F J) in
def scaledHeightSize : RingSize2 F where
  size := scaledHeight J
  size_zero := by simp [scaledHeight]
  size_one := by simp [scaledHeight]
  bounded_add10 x := by simp [scaledHeight]
  bounded_mul5 := relation_exponent_mul_le
  auxStep5 := relation_exponent_add_le

theorem scaled_height_size_le_iff {x : F} {n : ℕ} : (scaledHeightSize F J).size x ≤ n ↔ ht x ≤ n * max 1 J := relation_exponent_le_iff

@[simp] theorem scaled_height_size_inv (x : F) : (scaledHeightSize F J).size x⁻¹ = (scaledHeightSize F J).size x := by
  simp only [scaledHeightSize, scaledHeight, ht_inv]

theorem scaled_height_size_div_le (x y : F) :
    (scaledHeightSize F J).size (x / y) ≤ (scaledHeightSize F J).size x + (scaledHeightSize F J).size y := by
  rw [div_eq_mul_inv]
  exact ((scaledHeightSize F J).bounded_mul5 x y⁻¹).trans (by rw [scaled_height_size_inv])

theorem scaled_height_size_inv_natCast_le (j : ℕ) : (scaledHeightSize F J).size (algebraMap ℚ F (j : ℚ)⁻¹) ≤ j := by
  rw [map_inv₀, map_natCast, scaled_height_size_inv]
  exact (scaledHeightSize F J).size_natCast_le j

theorem scaled_height_size_natCast_of_log_le {N n : ℕ} (h : Real.log N ≤ n * max 1 J) : (scaledHeightSize F J).size (N : F) ≤ n := by
  rw [scaled_height_size_le_iff]
  exact (ht_nat_cast_le_log4 N).trans h

end Point

variable {Ω : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}

def uniformHeightSize (x : heightControlledRing F H) : ℕ := sInf {n : ℕ | ∀ o, ht (x.1 o) ≤ n * max 1 (H o)}

private theorem height_bound_mono3 {x : heightControlledRing F H} {m n : ℕ} (hmn : m ≤ n)
    (hm : ∀ o, ht (x.1 o) ≤ m * max 1 (H o)) : ∀ o, ht (x.1 o) ≤ n * max 1 (H o) := fun o =>
  (hm o).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) (max_one_pos (H o)).le)

private theorem uniform_height_bounds_nonempty (x : heightControlledRing F H) :
    {n : ℕ | ∀ o, ht (x.1 o) ≤ n * max 1 (H o)}.Nonempty := by
  obtain ⟨C, hC⟩ := heightControlledRing.mem_subsystem_iff.mp x.2
  exact ⟨⌈C⌉₊, fun o => (hC o).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (max_one_pos (H o)).le)⟩

theorem uniform_height_size_le_iff {x : heightControlledRing F H} {n : ℕ} :
    uniformHeightSize x ≤ n ↔ ∀ o, ht (x.1 o) ≤ n * max 1 (H o) :=
  ⟨fun h => height_bound_mono3 h (Nat.sInf_mem (uniform_height_bounds_nonempty x)), fun h => Nat.sInf_le h⟩

theorem uniform_height_size_zero : uniformHeightSize (0 : heightControlledRing F H) = 0 :=
  Nat.le_zero.mp (uniform_height_size_le_iff.mpr fun o => by simp)

theorem uniform_height_size_one : uniformHeightSize (1 : heightControlledRing F H) = 0 :=
  Nat.le_zero.mp (uniform_height_size_le_iff.mpr fun o => by simp)

theorem uniform_height_size_neg (x : heightControlledRing F H) : uniformHeightSize (-x) = uniformHeightSize x := by
  refine le_antisymm (uniform_height_size_le_iff.mpr fun o => ?_) (uniform_height_size_le_iff.mpr fun o => ?_)
  · simpa using uniform_height_size_le_iff.mp (le_refl (uniformHeightSize x)) o
  · simpa using uniform_height_size_le_iff.mp (le_refl (uniformHeightSize (-x))) o

theorem uniform_height_size_mul_le (x y : heightControlledRing F H) : uniformHeightSize (x * y) ≤ uniformHeightSize x + uniformHeightSize y := by
  refine uniform_height_size_le_iff.mpr fun o => ?_
  have hx := uniform_height_size_le_iff.mp (le_refl (uniformHeightSize x)) o
  have hy := uniform_height_size_le_iff.mp (le_refl (uniformHeightSize y)) o
  have h := ht_mul_le (x.1 o) (y.1 o)
  show ht (x.1 o * y.1 o) ≤ ((uniformHeightSize x + uniformHeightSize y : ℕ) : ℝ) * max 1 (H o)
  push_cast
  linarith

theorem uniform_height_size_add_le (x y : heightControlledRing F H) : uniformHeightSize (x + y) ≤ uniformHeightSize x + uniformHeightSize y + 1 := by
  refine uniform_height_size_le_iff.mpr fun o => ?_
  have hx := uniform_height_size_le_iff.mp (le_refl (uniformHeightSize x)) o
  have hy := uniform_height_size_le_iff.mp (le_refl (uniformHeightSize y)) o
  have h := ht_add_le (x.1 o) (y.1 o)
  have h2 := log_two_le_max_one (H o)
  show ht (x.1 o + y.1 o) ≤ ((uniformHeightSize x + uniformHeightSize y + 1 : ℕ) : ℝ) * max 1 (H o)
  push_cast
  linarith

variable (F H) in
def heightControlledSize : RingSize2 (heightControlledRing F H) where
  size := uniformHeightSize
  size_zero := uniform_height_size_zero
  size_one := uniform_height_size_one
  bounded_add10 := uniform_height_size_neg
  bounded_mul5 := uniform_height_size_mul_le
  auxStep5 := uniform_height_size_add_le

namespace heightControlledSize

theorem size_le_iff2 {x : heightControlledRing F H} {n : ℕ} :
    (heightControlledSize F H).size x ≤ n ↔ ∀ o, ht (x.1 o) ≤ n * max 1 (H o) := uniform_height_size_le_iff

theorem size_le_iff_fibre_sizes_le {x : heightControlledRing F H} {n : ℕ} :
    (heightControlledSize F H).size x ≤ n ↔ ∀ o, (scaledHeightSize (F o) (H o)).size (x.1 o) ≤ n := by
  rw [size_le_iff2]
  exact forall_congr' fun o => scaled_height_size_le_iff.symm

private theorem natDegree_le_of_joint_detection {R : Type*} [CommRing R] {S : Ω → Type*} [∀ o, CommRing (S o)]
    (f : ∀ o, R →+* S o) (hf : ∀ r, (∀ o, f o r = 0) → r = 0) {p : R[X]} {d : ℕ}
    (hp : ∀ o, (p.map (f o)).natDegree ≤ d) : p.natDegree ≤ d := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  refine hf _ fun o => ?_
  rw [← coeff_map]
  exact coeff_eq_zero_of_natDegree_lt ((hp o).trans_lt hN)

private theorem eq_zero_of_value_eq_zero {r : heightControlledRing F H} (hr : ∀ o, heightControlledRing.value2 o r = 0) : r = 0 :=
  Subtype.ext (funext fun o => by simpa using hr o)

private theorem polynomial_eq_zero_of_fibres_zero {q : (heightControlledRing F H)[X]}
    (hq : ∀ o, q.map (heightControlledRing.value2 o) = 0) : q = 0 := by
  refine Polynomial.ext fun k => ?_
  rw [coeff_zero]
  refine eq_zero_of_value_eq_zero (F := F) (H := H) fun o => ?_
  rw [← coeff_map, hq o, coeff_zero]

section Level
variable {G : ℕ → ℕ} (hG : Good G) {i b : ℕ}
include hG

theorem polynomial_size_le_of_fibre_bounds {p : (heightControlledRing F H)[X]}
    (hp : ∀ o, (scaledHeightSize (F o) (H o)).doubleCoverPoly.size (p.map (heightControlledRing.value2 o)) ≤ G^[i] b) :
    (heightControlledSize F H).doubleCoverPoly.size p ≤ G^[i + 2] b := by
  have hp' : ∀ o, (p.map (heightControlledRing.value2 o)).natDegree ≤ G^[i] b := fun o =>
    (scaledHeightSize (F o) (H o)).natDegree_le2 hG (hp o)
  have hIndexWeightEq : p.natDegree ≤ G^[i] b :=
    natDegree_le_of_joint_detection (S := F) (fun o => heightControlledRing.value2 o) (fun r hr => eq_zero_of_value_eq_zero hr) hp'
  refine (heightControlledSize F H).polySize_le_of_degree_coeff_bound hG (hG.up hIndexWeightEq (Nat.le_succ i)) fun k => ?_
  refine size_le_iff_fibre_sizes_le.mpr fun o => ?_
  have h := (scaledHeightSize (F o) (H o)).size_coeff_le_iterate hG (hp o) k
  rw [coeff_map] at h
  exact h

theorem bivariate_size_le_of_fibre_bounds {p : (heightControlledRing F H)[X][Y]}
    (hp : ∀ o, (scaledHeightSize (F o) (H o)).bivariatePolySize.size (p.map (mapRingHom (heightControlledRing.value2 o))) ≤ G^[i] b) :
    (heightControlledSize F H).bivariatePolySize.size p ≤ G^[i + 4] b := by
  have hp' : ∀ o, (p.map (mapRingHom (heightControlledRing.value2 o))).natDegree ≤ G^[i] b := fun o =>
    (scaledHeightSize (F o) (H o)).doubleCoverPoly.natDegree_le2 hG (hp o)
  have hIndexWeightEq : p.natDegree ≤ G^[i] b :=
    natDegree_le_of_joint_detection (S := fun o => (F o)[X]) (fun o => mapRingHom (heightControlledRing.value2 o))
      (fun q hq => polynomial_eq_zero_of_fibres_zero hq) hp'
  refine (heightControlledSize F H).doubleCoverPoly.polySize_le_of_degree_coeff_bound hG (i := i + 3) (hG.up hIndexWeightEq (by omega)) fun l => ?_
  refine polynomial_size_le_of_fibre_bounds hG (i := i + 1) fun o => ?_
  have h := (scaledHeightSize (F o) (H o)).doubleCoverPoly.size_coeff_le_iterate hG (hp o) l
  rw [coeff_map] at h
  exact h

theorem exists_renaming_transport (P : ∀ o, (F o)[X][Y]) (hP : ∀ o, (scaledHeightSize (F o) (H o)).bivariatePolySize.size (P o) ≤ G^[i] b) :
    ∃ p : (heightControlledRing F H)[X][Y], (∀ o, p.map (mapRingHom (heightControlledRing.value2 o)) = P o) ∧
      (heightControlledSize F H).bivariatePolySize.size p ≤ G^[i + 4] b := by
  have hc : ∀ o j, (scaledHeightSize (F o) (H o)).doubleCoverPoly.size ((P o).coeff j) ≤ G^[i + 1] b :=
    fun o j => (scaledHeightSize (F o) (H o)).doubleCoverPoly.size_coeff_le_iterate hG (hP o) j
  have hmem : ∀ k j, (fun o => ((P o).coeff j).coeff k) ∈ heightControlledRing F H := fun k j =>
    heightControlledRing.mem_subsystem_iff.mpr ⟨(G^[i + 2] b : ℕ), fun o =>
      scaled_height_size_le_iff.mp ((scaledHeightSize (F o) (H o)).size_coeff_le_iterate hG (hc o j) k)⟩
  obtain ⟨Q, -, -, hQ⟩ := heightControlledRing.exists_bounded_bivariate_polynomial P (G^[i + 1] b)
    (fun o => hG.up ((scaledHeightSize (F o) (H o)).doubleCoverPoly.natDegree_le2 hG (hP o)) (Nat.le_succ i))
    (fun o j => (scaledHeightSize (F o) (H o)).natDegree_le2 hG (hc o j)) hmem
  exact ⟨Q, hQ, bivariate_size_le_of_fibre_bounds hG fun o => by rw [hQ o]; exact hP o⟩

end Level

end heightControlledSize

end ArithmeticCore.FrobeniusProjectiveFiltration
