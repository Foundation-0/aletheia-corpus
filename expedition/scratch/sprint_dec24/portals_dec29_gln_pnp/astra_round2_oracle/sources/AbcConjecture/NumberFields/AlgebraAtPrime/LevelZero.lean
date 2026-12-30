import AbcConjecture.NumberFields.AlgebraAtPrime.Statement
import AbcConjecture.Foundations.WittJets.WittPolynomials.DiagonalLocus.BinaryForms

noncomputable section
namespace AbcNumberFields.A
open AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality
open AbcFoundations.WittJets.WittPolynomials.DiagonalLocus (forms_X)

section Level0Aux
variable {K : Type} [Field K]

theorem totalDegree_le_of_isHomogeneous₂ {σ : Type} {φ : MvPolynomial σ K} {n : ℕ} (h : φ.IsHomogeneous n) :
    φ.totalDegree ≤ n := by
  by_cases h0 : φ = 0
  · simp [h0]
  · exact (h.totalDegree h0).le

theorem totalDegree_sum_le_of_forall_le {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ K) (n : ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ n) : (∑ i ∈ s, f i).totalDegree ≤ n :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le h)

theorem totalDegree_natCast₂ {σ : Type} (n : ℕ) : ((n : MvPolynomial σ K)).totalDegree = 0 := by
  rw [← map_natCast (C : K →+* MvPolynomial σ K) n]
  exact totalDegree_C _

def levelZeroShear (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K := aeval ![X 0, X 1 - X 0] h

theorem levelZeroShear_ne {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) : levelZeroShear h ≠ 0 := by
  have hid : (aeval ![X 0, X 0 + X 1] : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K).comp
      (aeval ![X 0, X 1 - X 0]) = AlgHom.id K _ := algHom_ext fun j => by
    fin_cases j <;> simp
  intro e
  apply h0
  have := DFunLike.congr_fun hid h
  simp only [AlgHom.comp_apply, AlgHom.id_apply] at this
  rw [← this]
  unfold levelZeroShear at e
  rw [e, map_zero]

theorem levelZeroShear_hom {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.IsHomogeneous δ) :
    (levelZeroShear h).IsHomogeneous δ := by
  have := hh.aeval (![X 0, X 1 - X 0] : Fin 2 → MvPolynomial (Fin 2) K) (n := 1) fun j => by
    fin_cases j
    · exact isHomogeneous_X K 0
    · exact (isHomogeneous_X K 1).sub (isHomogeneous_X K 0)
  simpa [levelZeroShear] using this

def levelZeroVars {d : ℕ} (r : ℕ) (i : Fin d) : Fin 2 → FieldLetter r × Fin d := ![(FieldLetter.a, i), (FieldLetter.c, i)]

theorem l0_rename_sh {d r : ℕ} (h : MvPolynomial (Fin 2) K) (i : Fin d) :
    rename (levelZeroVars r i) (levelZeroShear h) = binFormAt K d r h i := by
  have : (rename (levelZeroVars r i) : MvPolynomial (Fin 2) K →ₐ[K] _).comp (aeval ![X 0, X 1 - X 0]) =
      aeval ![X (FieldLetter.a, i), X (FieldLetter.c, i) - X (FieldLetter.a, i)] := algHom_ext fun j => by
    fin_cases j <;> simp [levelZeroVars]
  exact DFunLike.congr_fun this h

end Level0Aux

section Level0Defs
variable (K : Type) [Field K] {d : ℕ} (r : ℕ) (i : Fin d)

def levelZeroLinearForm : MvPolynomial (FieldLetter r × Fin d) K :=
  X (FieldLetter.t, i) * X (FieldLetter.a, i) + X (FieldLetter.s, i) * (X (FieldLetter.c, i) - X (FieldLetter.a, i))

def levelZeroBinomialWeight (G k : ℕ) : MvPolynomial (FieldLetter r × Fin d) K :=
  X (FieldLetter.t, i) ^ k * X (FieldLetter.s, i) ^ (G - k) * (G.choose k : MvPolynomial (FieldLetter r × Fin d) K)

def levelZeroGeomCofactor (G : ℕ) : MvPolynomial (FieldLetter r × Fin d) K :=
  ∑ j ∈ Finset.range G, X (FieldLetter.m, i) ^ j * levelZeroLinearForm K r i ^ (G - 1 - j)

theorem totalDegree_levelZeroLinearForm_le : (levelZeroLinearForm K r i).totalDegree ≤ 2 := by
  unfold levelZeroLinearForm
  have h1 := totalDegree_mul (X (FieldLetter.t, i) : MvPolynomial (FieldLetter r × Fin d) K) (X (FieldLetter.a, i))
  have h2 := totalDegree_mul (X (FieldLetter.s, i) : MvPolynomial (FieldLetter r × Fin d) K) (X (FieldLetter.c, i) - X (FieldLetter.a, i))
  have h3 := totalDegree_sub (X (FieldLetter.c, i) : MvPolynomial (FieldLetter r × Fin d) K) (X (FieldLetter.a, i))
  have h4 := totalDegree_add (X (FieldLetter.t, i) * X (FieldLetter.a, i) : MvPolynomial (FieldLetter r × Fin d) K)
    (X (FieldLetter.s, i) * (X (FieldLetter.c, i) - X (FieldLetter.a, i)))
  simp only [totalDegree_X, max_self] at h1 h2 h3
  have h5 : max (X (FieldLetter.t, i) * X (FieldLetter.a, i) : MvPolynomial (FieldLetter r × Fin d) K).totalDegree
      (X (FieldLetter.s, i) * (X (FieldLetter.c, i) - X (FieldLetter.a, i))).totalDegree ≤ 2 := max_le (by omega) (by omega)
  exact h4.trans h5

theorem totalDegree_levelZeroBinomialWeight_le {G k : ℕ} (hk : k ≤ G) : (levelZeroBinomialWeight K r i G k).totalDegree ≤ G := by
  unfold levelZeroBinomialWeight
  have h1 := totalDegree_mul (X (FieldLetter.t, i) ^ k * X (FieldLetter.s, i) ^ (G - k) : MvPolynomial (FieldLetter r × Fin d) K)
    (G.choose k : MvPolynomial (FieldLetter r × Fin d) K)
  have h2 := totalDegree_mul (X (FieldLetter.t, i) ^ k : MvPolynomial (FieldLetter r × Fin d) K) (X (FieldLetter.s, i) ^ (G - k))
  rw [totalDegree_natCast₂] at h1
  simp only [totalDegree_X_pow] at h2
  omega

theorem totalDegree_X_pow_mul_linearForm_pow_le (G j : ℕ) (hj : j < G) :
    (X (FieldLetter.s, i) * (X (FieldLetter.m, i) ^ j * levelZeroLinearForm K r i ^ (G - 1 - j)) : MvPolynomial (FieldLetter r × Fin d) K).totalDegree
      ≤ 2 * G - 1 - j ∧
    (X (FieldLetter.m, i) ^ j * levelZeroLinearForm K r i ^ (G - 1 - j) : MvPolynomial (FieldLetter r × Fin d) K).totalDegree ≤ 2 * G := by
  have h1 := totalDegree_mul (X (FieldLetter.s, i) : MvPolynomial (FieldLetter r × Fin d) K)
    (X (FieldLetter.m, i) ^ j * levelZeroLinearForm K r i ^ (G - 1 - j))
  have h2 := totalDegree_mul (X (FieldLetter.m, i) ^ j : MvPolynomial (FieldLetter r × Fin d) K) (levelZeroLinearForm K r i ^ (G - 1 - j))
  have h3 := totalDegree_pow (levelZeroLinearForm K r i) (G - 1 - j)
  have h4 := Nat.mul_le_mul_left (G - 1 - j) (totalDegree_levelZeroLinearForm_le K r i)
  simp only [totalDegree_X, totalDegree_X_pow] at h1 h2
  constructor <;> omega

theorem totalDegree_levelZeroGeomCofactor_le (G : ℕ) : (levelZeroGeomCofactor K r i G).totalDegree ≤ 2 * G :=
  totalDegree_sum_le_of_forall_le _ _ _ fun j hj => (totalDegree_X_pow_mul_linearForm_pow_le K r i G j (Finset.mem_range.mp hj)).2

theorem totalDegree_X_mul_levelZeroGeomCofactor_le (G : ℕ) : (X (FieldLetter.s, i) * levelZeroGeomCofactor K r i G).totalDegree ≤ 2 * G := by
  unfold levelZeroGeomCofactor
  rw [Finset.mul_sum]
  exact totalDegree_sum_le_of_forall_le _ _ _ fun j hj => (totalDegree_X_pow_mul_linearForm_pow_le K r i G j (Finset.mem_range.mp hj)).1.trans (by omega)

end Level0Defs

section Level0Main
variable {K : Type} [Field K] {d r : ℕ}

theorem relAt_four (i : Fin d) :
    relAt K d r 4 i = X (FieldLetter.c, i) - (X (FieldLetter.a, i) + X (FieldLetter.b, i)) := by
  have : rel r 4 = X FieldLetter.c - (X FieldLetter.a + X FieldLetter.b) := rfl
  simp [relAt, this]

theorem relAt_five (i : Fin d) :
    relAt K d r 5 i = X (FieldLetter.m, i) - (X (FieldLetter.s, i) * X (FieldLetter.b, i) + X (FieldLetter.t, i) * X (FieldLetter.a, i)) := by
  have : rel r 5 = X FieldLetter.m - (X FieldLetter.s * X FieldLetter.b + X FieldLetter.t * X FieldLetter.a) := rfl
  simp [relAt, this]

theorem l0_final (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d) (Q₁ Q₂ : MvPolynomial (FieldLetter r × Fin d) K)
    (hsum : binFormAt K d r h i * Q₁ + X (FieldLetter.c, i) ^ G * Q₂ = X (FieldLetter.c, i) ^ δ * levelZeroLinearForm K r i ^ G) :
    X (FieldLetter.c, i) ^ δ * X (FieldLetter.m, i) ^ G = binFormAt K d r h i * Q₁ + X (FieldLetter.c, i) ^ G * Q₂ +
      relAt K d r 4 i * (-(X (FieldLetter.c, i) ^ δ * (X (FieldLetter.s, i) * levelZeroGeomCofactor K r i G))) +
      relAt K d r 5 i * (X (FieldLetter.c, i) ^ δ * levelZeroGeomCofactor K r i G) := by
  have hg : levelZeroGeomCofactor K r i G * (X (FieldLetter.m, i) - levelZeroLinearForm K r i) = X (FieldLetter.m, i) ^ G - levelZeroLinearForm K r i ^ G :=
    geom_sum₂_mul _ _ _
  rw [relAt_four, relAt_five]
  unfold levelZeroLinearForm at hsum hg
  linear_combination (-1 : MvPolynomial (FieldLetter r × Fin d) K) * hsum - X (FieldLetter.c, i) ^ δ * hg

theorem l0_sum (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d) (h0 : h ≠ 0) (hh : h.IsHomogeneous δ) :
    ∃ Q₁ Q₂ : MvPolynomial (FieldLetter r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
      binFormAt K d r h i * Q₁ + X (FieldLetter.c, i) ^ G * Q₂ = X (FieldLetter.c, i) ^ δ * levelZeroLinearForm K r i ^ G := by
  have key : ∀ k : ℕ, ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous G ∧ q₂.IsHomogeneous δ ∧
      (k ≤ G → X 1 ^ δ * (X 0 ^ k * (X 1 - X 0) ^ (G - k)) = levelZeroShear h * q₁ + X 1 ^ G * q₂) := by
    intro k
    by_cases hk : k ≤ G
    · have hF : (X 0 ^ k * (X 1 - X 0) ^ (G - k) : MvPolynomial (Fin 2) K).IsHomogeneous G := by
        have := (isHomogeneous_X_pow (R := K) (0 : Fin 2) k).mul
          (((isHomogeneous_X K (1 : Fin 2)).sub (isHomogeneous_X K 0)).pow (G - k))
        convert this using 1
        omega
      obtain ⟨q₁, q₂, h₁, h₂, e⟩ := forms_X (levelZeroShear_ne h0) (levelZeroShear_hom hh) hF (G := G) le_rfl
      exact ⟨q₁, q₂, h₁, by convert h₂ using 1; omega, fun _ => e⟩
    · exact ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, fun h' => absurd h' hk⟩
  choose q₁ q₂ h₁ h₂ e using key
  refine ⟨∑ k ∈ Finset.range (G + 1), levelZeroBinomialWeight K r i G k * rename (levelZeroVars r i) (q₁ k),
    ∑ k ∈ Finset.range (G + 1), levelZeroBinomialWeight K r i G k * rename (levelZeroVars r i) (q₂ k), ?_, ?_, ?_⟩
  · refine totalDegree_sum_le_of_forall_le _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (totalDegree_levelZeroBinomialWeight_le K r i hk')
      ((totalDegree_rename_le _ _).trans (totalDegree_le_of_isHomogeneous₂ (h₁ k)))).trans (by omega))
  · refine totalDegree_sum_le_of_forall_le _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (totalDegree_levelZeroBinomialWeight_le K r i hk')
      ((totalDegree_rename_le _ _).trans (totalDegree_le_of_isHomogeneous₂ (h₂ k)))).trans (by omega))
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, levelZeroLinearForm, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have ek := congrArg (rename (levelZeroVars r i)) (e k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    have f0 : levelZeroVars r i 0 = (FieldLetter.a, i) := rfl
    have f1 : levelZeroVars r i 1 = (FieldLetter.c, i) := rfl
    simp only [map_mul, map_add, map_pow, map_sub, rename_X, l0_rename_sh, f0, f1] at ek
    unfold levelZeroBinomialWeight
    simp only [mul_pow]
    linear_combination (-(X (FieldLetter.t, i) ^ k * X (FieldLetter.s, i) ^ (G - k) *
      (G.choose k : MvPolynomial (FieldLetter r × Fin d) K))) * ek

theorem levelZero : LevelZeroForms := by
  intro K _ d r h δ G i h0 hh
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hsum⟩ := l0_sum (r := r) h δ G i h0 hh
  refine ⟨Q₁, Q₂, -(X (FieldLetter.c, i) ^ δ * (X (FieldLetter.s, i) * levelZeroGeomCofactor K r i G)), X (FieldLetter.c, i) ^ δ * levelZeroGeomCofactor K r i G,
    hQ₁, hQ₂.trans (by omega), ?_, ?_, l0_final h δ G i Q₁ Q₂ hsum⟩
  · rw [totalDegree_neg]
    have := totalDegree_mul (X (FieldLetter.c, i) ^ δ : MvPolynomial (FieldLetter r × Fin d) K) (X (FieldLetter.s, i) * levelZeroGeomCofactor K r i G)
    have := totalDegree_X_mul_levelZeroGeomCofactor_le K r i G
    simp only [totalDegree_X_pow] at *
    omega
  · have := totalDegree_mul (X (FieldLetter.c, i) ^ δ : MvPolynomial (FieldLetter r × Fin d) K) (levelZeroGeomCofactor K r i G)
    have := totalDegree_levelZeroGeomCofactor_le K r i G
    simp only [totalDegree_X_pow] at *
    omega

end Level0Main

end AbcNumberFields.A
