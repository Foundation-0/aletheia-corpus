/- Reading edition
Constructs a weighted polynomial filtration and uses Witt coordinate bounds to show that
power substitutions preserve weighted degree bounds and coefficient submodules and commute
with evaluation.
-/

module
public import P.Arithmetic.A.AuxiliaryPolynomialChartRequirementsPart2
public import Q.SpecialSubvarieties.S.ShiftedTeichmullerVanishing

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.AuxVar.WeightedFiltration3
open MvPolynomial WittAuxiliary

section Weight

variable {σ R : Type} [CommRing R] (w : σ → ℕ)

def admissible2 (x : ℤ) : AddSubgroup (MvPolynomial σ R) where
  carrier := {P | ∀ b ∈ P.support, (Finsupp.weight w b : ℤ) ≤ x}
  add_mem' := by
    classical
    intro P Q hP hQ b hb
    rcases Finset.mem_union.mp (support_add hb) with h | h
    exacts [hP b h, hQ b h]
  zero_mem' := by
    intro b hb
    simp at hb
  neg_mem' := by
    intro P hP b hb
    exact hP b (by rwa [support_neg] at hb)

theorem mem_weight_bound_subgroup {x : ℤ} {P : MvPolynomial σ R} :
    P ∈ admissible2 w x ↔ ∀ b ∈ P.support, (Finsupp.weight w b : ℤ) ≤ x := Iff.rfl

theorem constant_mem_weight_bound_zero (a : R) : C a ∈ admissible2 (σ := σ) w 0 := (mem_weight_bound_subgroup w).2 fun b hb => by
  rw [C_apply] at hb
  rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
  simp

theorem variable_mem_weight_bound (v : σ) : (X v : MvPolynomial σ R) ∈ admissible2 w (w v) :=
  (mem_weight_bound_subgroup w).2 fun b hb => by
    change b ∈ (monomial (Finsupp.single v 1) (1 : R)).support at hb
    rw [Finset.mem_singleton.mp (support_monomial_subset hb)]
    simp [Finsupp.weight_apply, Finsupp.sum_single_index]

def weightFiltration5 : Filtration2 (MvPolynomial σ R) where
  F := admissible2 w
  one := C_1 (R := R) ▸ constant_mem_weight_bound_zero w 1
  mul := by
    classical
    intro x y P Q hP hQ b hb
    obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.mp (support_mul P Q hb)
    rw [map_add, Nat.cast_add]
    exact add_le_add (hP c hc) (hQ d hd)

theorem weighted_filtration_monotone : Monotone (weightFiltration5 (R := R) w).F := fun _ _ hxy _ hP =>
  (mem_weight_bound_subgroup w).2 fun b hb => ((mem_weight_bound_subgroup w).1 hP b hb).trans hxy

theorem mem_iff_weighted_degree_le {N : ℕ} {P : MvPolynomial σ R} :
    P ∈ admissible2 w (N : ℤ) ↔ WeightedDegeneration w N P := by
  simp only [mem_weight_bound_subgroup, WeightedDegeneration, Nat.cast_le]

theorem pow_mem_filtration2 {S : Type} [CommRing S] (Φ : Filtration2 S) {a : S} {x : ℤ} (h : a ∈ Φ.F x) (k : ℕ) :
    a ^ k ∈ Φ.F (k * x) := by
  induction k with
  | zero => simpa using Φ.one
  | succ k ih =>
    rw [pow_succ]
    convert Φ.mul ih h using 2
    push_cast
    ring

theorem prod_pow_mem_weight_bound {τ : Type} (w' : τ → ℕ) (φ : σ → MvPolynomial τ R)
    (hφ : ∀ v, φ v ∈ admissible2 w' (w v)) (b : σ →₀ ℕ) :
    (b.prod fun v k => φ v ^ k) ∈ admissible2 w' (Finsupp.weight w b) := by
  classical
  have key : ∀ t : Finset σ, (∏ v ∈ t, φ v ^ b v) ∈ admissible2 w' ((∑ v ∈ t, b v * w v : ℕ) : ℤ) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty, Nat.cast_zero]
      exact (weightFiltration5 w').one
    | insert v t hWitness ih =>
      rw [Finset.prod_insert hWitness, Finset.sum_insert hWitness, Nat.cast_add]
      have h1 := pow_mem_filtration2 (weightFiltration5 w') (hφ v) (b v)
      rw [← Nat.cast_mul] at h1
      exact (weightFiltration5 w').mul h1 ih
  have hw : Finsupp.weight w b = ∑ v ∈ b.support, b v * w v := by
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [hw]
  exact key b.support

theorem aeval_mem_weight_bound {τ : Type} (w' : τ → ℕ) (φ : σ → MvPolynomial τ R)
    (hφ : ∀ v, φ v ∈ admissible2 w' (w v)) {x : ℤ} {Q : MvPolynomial σ R} (hQ : Q ∈ admissible2 w x) :
    aeval φ Q ∈ admissible2 w' x := by
  classical
  rw [Q.as_sum, map_sum]
  refine AddSubgroup.sum_mem _ fun b hb => ?_
  rw [aeval_monomial, algebraMap_eq]
  have h := (weightFiltration5 w').mul (constant_mem_weight_bound_zero w' (Q.coeff b)) (prod_pow_mem_weight_bound w w' φ hφ b)
  rw [zero_add] at h
  exact weighted_filtration_monotone w' ((mem_weight_bound_subgroup w).1 hQ b hb) h

end Weight

variable (p : ℕ) [Fact p.Prime]

theorem map_wittOfCoords {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {m : ℕ} (x₀ : A) (y : Fin m → A) :
    WittVector.map g (zeroPaddedWittVector p x₀ y) = zeroPaddedWittVector p (g x₀) (fun j => g (y j)) := by
  ext j
  rw [WittVector.map_coeff]
  rcases j with _ | j
  · simp [zeroPaddedWittVector]
  · simp only [zeroPaddedWittVector, WittVector.coeff_mk]
    split_ifs <;> simp

def substitutionFactor {A : Type} [CommRing A] {s m : ℕ} (y : Fin s × Fin m → A) (n : ℕ) (i₀ i : Fin s) :
    WittVector p A :=
  zeroPaddedWittVector p 1 (fun j => y (i₀, j)) ^ n * (if i = i₀ then 1 else zeroPaddedWittVector p 1 fun j => y (i, j))

theorem map_substitutionFactor {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) {s m : ℕ}
    (y : Fin s × Fin m → A) (n : ℕ) (i₀ i : Fin s) :
    WittVector.map g (substitutionFactor p y n i₀ i) = substitutionFactor p (fun v => g (y v)) n i₀ i := by
  unfold substitutionFactor
  split_ifs <;> simp [map_wittOfCoords]

def substitutionCoords (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s) (v : Fin s × Fin m) :
    ChartPolynomial R s m :=
  (substitutionFactor p (X : Fin s × Fin m → ChartPolynomial R s m) (e v.1 % (p : ℤ) ^ m).toNat i₀ v.1).coeff (v.2 + 1)

theorem wittPowerSubstitution_eq_aeval (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s) :
    wittPowerSubstitution p R m e i₀ = aeval (substitutionCoords p R m e i₀) :=
  rfl

theorem varsWitt_mem_filteredShifted {R : Type} [CommRing R] {s m : ℕ} (i : Fin s) :
    WittFilteredShifted (weightFiltration5 (R := R) (chartVariableWeight p (s := s) (m := m))) 0 m (zeroPaddedWittVector p (A := ChartPolynomial R s m) 1 fun j => X (i, j)) := by
  intro j _
  rcases j with _ | j
  · simpa [zeroPaddedWittVector] using (weightFiltration5 (R := R) (chartVariableWeight p (s := s) (m := m))).one
  · simp only [zeroPaddedWittVector, WittVector.coeff_mk]
    split_ifs with h
    · refine weighted_filtration_monotone _ (le_of_eq ?_) (variable_mem_weight_bound (R := R) (chartVariableWeight p (s := s) (m := m)) (i, ⟨j, h⟩))
      simp only [chartVariableWeight]
      push_cast
      ring
    · exact zero_mem _

theorem coeff_substitutionFactor_mem_weight {R : Type} [CommRing R] {s m : ℕ} [CharP (ChartPolynomial R s m) p] (n : ℕ) (i₀ : Fin s)
    (v : Fin s × Fin m) :
    (substitutionFactor p (X : Fin s × Fin m → ChartPolynomial R s m) n i₀ v.1).coeff (v.2 + 1) ∈
      admissible2 (chartVariableWeight p) (chartVariableWeight p v : ℤ) := by
  have hm := weighted_filtration_monotone (R := R) (chartVariableWeight p (s := s) (m := m))
  have h1 : WittFilteredShifted (weightFiltration5 (R := R) (chartVariableWeight p (s := s) (m := m))) 0 m
      (if v.1 = i₀ then 1 else zeroPaddedWittVector p (A := ChartPolynomial R s m) 1 fun j => X (v.1, j)) := by
    split_ifs
    · exact HasWittDegreeBound.toR hm HasWittDegreeBound.one2
    · exact varsWitt_mem_filteredShifted p v.1
  have h : WittFilteredShifted (weightFiltration5 (R := R) (chartVariableWeight p (s := s) (m := m))) 0 m
      (substitutionFactor p (X : Fin s × Fin m → ChartPolynomial R s m) n i₀ v.1) := by
    unfold substitutionFactor
    simpa only [add_zero] using WittFilteredShifted.mul hm (WittFilteredShifted.pow hm (varsWitt_mem_filteredShifted p i₀) n) h1
  have hWitness := v.2.isLt
  refine hm (le_of_eq ?_) (h ((v.2 : ℕ) + 1) (by omega))
  simp only [chartVariableWeight]
  push_cast
  ring

variable (K : Type) [Field K] [CharP K p]

theorem witt_substitution_preserves_weight {s m : ℕ} {R : Type} [CommRing R] [Algebra K R] (e : Fin s → ℤ) (i₀ : Fin s)
    (Q : ChartPolynomial R s m) (N : ℕ) (hQ : WeightedDegeneration (chartVariableWeight p) N Q) : WeightedDegeneration (chartVariableWeight p) N (wittPowerSubstitution p R m e i₀ Q) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b hb
    exact absurd (Subsingleton.elim _ _) (mem_support_iff.mp hb)
  · haveI : CharP (ChartPolynomial R s m) p :=
      charP_of_injective_algebraMap (algebraMap K (ChartPolynomial R s m)).injective p
    rw [← mem_iff_weighted_degree_le] at hQ ⊢
    rw [wittPowerSubstitution_eq_aeval]
    exact aeval_mem_weight_bound _ _ _ (fun v => coeff_substitutionFactor_mem_weight p _ i₀ v) hQ

theorem witt_substitution_coeff_mem {s m : ℕ} {R : Type} [CommRing R] [Algebra K R] (e : Fin s → ℤ) (i₀ : Fin s)
    (Q : ChartPolynomial R s m) (V : Submodule K R) (hQ : ∀ b, Q.coeff b ∈ V) (b : Fin s × Fin m →₀ ℕ) :
    (wittPowerSubstitution p R m e i₀ Q).coeff b ∈ V := by
  classical
  have hφ : ∀ v : Fin s × Fin m,
      substitutionCoords p R m e i₀ v ∈ (MvPolynomial.map (σ := Fin s × Fin m) (algebraMap K R)).range := fun v =>
    RingHom.mem_range.2 ⟨substitutionCoords p K m e i₀ v, by
      unfold substitutionCoords
      rw [← WittVector.map_coeff, map_substitutionFactor]
      simp [map_X]⟩
  rw [wittPowerSubstitution_eq_aeval, Q.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [aeval_monomial, algebraMap_eq, coeff_C_mul]
  have hProdMem : (c.prod fun v k => substitutionCoords p R m e i₀ v ^ k) ∈
      (MvPolynomial.map (σ := Fin s × Fin m) (algebraMap K R)).range :=
    (prod_mem fun v _ => pow_mem (hφ v) _ : (∏ v ∈ c.support, substitutionCoords p R m e i₀ v ^ c v) ∈ _)
  obtain ⟨P, hP⟩ := RingHom.mem_range.1 hProdMem
  rw [← hP, coeff_map, mul_comm, ← Algebra.smul_def]
  exact V.smul_mem _ (hQ c)

theorem eval_witt_power_substitution {s m : ℕ} {R : Type} [CommRing R] (e : Fin s → ℤ) (i₀ : Fin s) (Q : ChartPolynomial R s m)
    {A : Type} [CommRing A] (f : R →+* A) (v' : Fin s × Fin m → A) :
    eval₂ f v' (wittPowerSubstitution p R m e i₀ Q) =
      eval₂ f (fun v => (substitutionFactor p v' (e v.1 % (p : ℤ) ^ m).toNat i₀ v.1).coeff (v.2 + 1)) Q := by
  have hk : (eval₂Hom f v').comp (algebraMap R (ChartPolynomial R s m)) = f := RingHom.ext fun r => by simp
  show eval₂Hom f v' (wittPowerSubstitution p R m e i₀ Q) = _
  rw [wittPowerSubstitution_eq_aeval, aeval_def, eval₂_comp_left, hk]
  congr 1
  funext v
  simp only [Function.comp_apply, substitutionCoords]
  rw [← WittVector.map_coeff, map_substitutionFactor]
  simp

end ArithmeticCore.UniformSelection.AuxVar.WeightedFiltration3

open ArithmeticCore.UniformSelection.AuxVar.WeightedFiltration3 in
theorem ArithmeticCore.UniformSelection.AuxVar.chartPolynomial : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p],
    ArithmeticCore.UniformSelection.AuxVar.PowerSubstitutionPreservesFiltration p K := by
  intro p _ K _ _ s m R _ _ e i₀ Q
  exact ⟨fun N hN => witt_substitution_preserves_weight p K e i₀ Q N hN, fun V hV b => witt_substitution_coeff_mem p K e i₀ Q V hV b,
    fun A _ f v' => eval_witt_power_substitution p e i₀ Q f v'⟩
