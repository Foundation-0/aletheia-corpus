import AbcConjecture.NumberFields.AllDegrees.ScalarExtension

open scoped Kronecker
noncomputable section
namespace AbcNumberFields.DegreeFree.RedLength
open AbcFoundations Matrix

variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq ι]

def rowMat (ι : Type) [DecidableEq ι] (v : n → K) : Matrix ι (ι × n) K :=
  Matrix.of fun k i => if k = i.1 then v i.2 else 0

def Stable (X : M.Sub (ι × n)) (T : Matrix n n K) : Prop :=
  X.map ((1 : Matrix ι ι K) ⊗ₖ T) ≤ X

theorem map_add_le {κ μ : Type} [Fintype κ] [Fintype μ] (t t' : Matrix κ μ K) (X : M.Sub μ) :
    X.map (t + t') ≤ X.map t ⊔ X.map t' := by
  rintro _ ⟨x, hx, rfl⟩
  rw [act_add]
  exact Submodule.add_mem_sup ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩

theorem map_smul_le {κ μ : Type} [Fintype κ] [Fintype μ] (s : K) (t : Matrix κ μ K) (X : M.Sub μ) :
    X.map (s • t) ≤ X.map t := by
  rintro _ ⟨x, hx, rfl⟩
  rw [act_smul]
  exact Submodule.smul_mem _ s ⟨x, hx, rfl⟩

theorem stable_one [DecidableEq n] (X : M.Sub (ι × n)) : Stable X 1 := by
  rw [Stable, one_kronecker_one, PP.Sub.map_one]

theorem Stable.add {X : M.Sub (ι × n)} {T T' : Matrix n n K} (h : Stable X T) (h' : Stable X T') :
    Stable X (T + T') := by
  rw [Stable, kronecker_add]
  exact (map_add_le _ _ X).trans (sup_le h h')

theorem Stable.smul {X : M.Sub (ι × n)} {T : Matrix n n K} (h : Stable X T) (s : K) : Stable X (s • T) := by
  rw [Stable, kronecker_smul]
  exact (map_smul_le s _ X).trans h

theorem one_kronecker_mul {a b c : Type} [Fintype b] (T : Matrix a b K) (T' : Matrix b c K) :
    (1 : Matrix ι ι K) ⊗ₖ (T * T') = ((1 : Matrix ι ι K) ⊗ₖ T) * ((1 : Matrix ι ι K) ⊗ₖ T') := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

theorem Stable.mul {X : M.Sub (ι × n)} {T T' : Matrix n n K} (h : Stable X T) (h' : Stable X T') :
    Stable X (T * T') := by
  rw [Stable, one_kronecker_mul, ← PP.Sub.map_map]
  exact (PP.Sub.map_mono _ h').trans h

section Eigen
variable {f : ℕ} (V : Matrix (Fin f) n K)

theorem eigen_one [DecidableEq n] : V * (1 : Matrix n n K) = diagonal (fun _ : Fin f => (1 : K)) * V := by
  rw [Matrix.mul_one, diagonal_one, Matrix.one_mul]

theorem eigen_mul {A B : Matrix n n K} {a b : Fin f → K} (hA : V * A = diagonal a * V)
    (hB : V * B = diagonal b * V) : V * (A * B) = diagonal (fun k => a k * b k) * V := by
  rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, ← Matrix.mul_assoc, diagonal_mul_diagonal]

theorem eigen_add {A B : Matrix n n K} {a b : Fin f → K} (hA : V * A = diagonal a * V)
    (hB : V * B = diagonal b * V) : V * (A + B) = diagonal (fun k => a k + b k) * V := by
  rw [Matrix.mul_add, hA, hB, ← Matrix.add_mul, diagonal_add]

theorem eigen_smul (s : K) {A : Matrix n n K} {a : Fin f → K} (hA : V * A = diagonal a * V) :
    V * (s • A) = diagonal (fun k => s * a k) * V := by
  rw [Matrix.mul_smul, hA, ← Matrix.smul_mul]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h]

end Eigen

variable {R : Type} (ρ : R → Matrix n n K) {f : ℕ} (V : Matrix (Fin f) n K) (χ : Fin f → R → K)
  (c : Fin f → Fin f → R)

theorem exists_separating [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, Stable X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V) (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j))
    (i : Fin f) : ∃ D, Stable X D ∧ V * D = diagonal (Pi.single i (1 : K)) * V := by
  classical
  let g : Fin f → Fin f → K := fun j k => (χ i (c i j) - χ j (c i j))⁻¹ * (χ k (c i j) + -χ j (c i j) * 1)
  have key : ∀ s : Finset (Fin f), ∃ D, Stable X D ∧ V * D = diagonal (fun k => ∏ j ∈ s, g j k) * V := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, stable_one X, by simp⟩
    | insert j s hj ih =>
      obtain ⟨D, hD, hVD⟩ := ih
      have h1 := eigen_add V (hχ (c i j)) (eigen_smul V (-χ j (c i j)) (eigen_one V))
      have h2 := eigen_mul V (eigen_smul V (χ i (c i j) - χ j (c i j))⁻¹ h1) hVD
      refine ⟨_, (((hX _).add ((stable_one X).smul _)).smul _).mul hD, h2.trans ?_⟩
      congr 2
      funext k
      rw [Finset.prod_insert hj]
  obtain ⟨D, hD, hVD⟩ := key (Finset.univ.erase i)
  refine ⟨D, hD, hVD.trans ?_⟩
  congr 2
  funext k
  by_cases hk : k = i
  · subst hk
    rw [Pi.single_eq_same]
    refine Finset.prod_eq_one fun j hj => ?_
    have hne := sub_ne_zero.2 (hc k j (Finset.ne_of_mem_erase hj).symm)
    simp only [g, mul_one, ← sub_eq_add_neg]
    exact inv_mul_cancel₀ hne
  · rw [Pi.single_eq_of_ne hk]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩) (by simp [g])

theorem act_kronecker_apply (x : ι × n → M.W) (k : ι) (i : Fin f) :
    act M.W ((1 : Matrix ι ι K) ⊗ₖ V) x (k, i) = act M.W (rowMat ι (V i)) x k := by
  simp only [act_apply, kroneckerMap_apply, rowMat, of_apply, one_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

omit [Fintype ι] [Fintype n] in
theorem rowMat_smul (s : K) (v : n → K) : rowMat ι (fun l => s * v l) = s • rowMat ι v := by
  ext k p
  simp only [rowMat, of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem map_kronecker_eq_pi [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, Stable X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V) (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j)) :
    X.map ((1 : Matrix ι ι K) ⊗ₖ V) = PP.Sub.pi fun i => X.map (rowMat ι (V i)) := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine PP.Sub.mem_pi.2 fun i => ⟨x, hx, ?_⟩
    funext k
    exact (act_kronecker_apply V x k i).symm
  · intro z hz
    have hz' := fun i => PP.Sub.mem_pi.1 hz i
    choose y hy hyz using hz'
    choose D hD hVD using exists_separating ρ V χ c X hX hχ hc
    refine ⟨∑ i, act M.W ((1 : Matrix ι ι K) ⊗ₖ D i) (y i),
      Submodule.sum_mem _ fun i _ => hD i ⟨y i, hy i, rfl⟩, ?_⟩
    funext ⟨k, j⟩
    rw [map_sum, Finset.sum_apply]
    have e : ∀ i, act M.W ((1 : Matrix ι ι K) ⊗ₖ V) (act M.W ((1 : Matrix ι ι K) ⊗ₖ D i) (y i)) (k, j) =
        (Pi.single i (1 : K) : Fin f → K) j • act M.W (rowMat ι (V j)) (y i) k := by
      intro i
      have row : (diagonal (Pi.single i (1 : K)) * V) j = fun l => (Pi.single i (1 : K) : Fin f → K) j * V j l :=
        funext fun l => diagonal_mul _ _ _ _
      rw [← act_mul, ← one_kronecker_mul, hVD i, act_kronecker_apply, row, rowMat_smul, act_smul, Pi.smul_apply]
    simp only [e]
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne' hi, zero_smul]) (by simp),
      Pi.single_eq_same, one_smul, hyz j]

theorem length_map_kronecker_eq_sum [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, Stable X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V) (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j)) :
    FiniteLengthSystem.lg (X.map ((1 : Matrix ι ι K) ⊗ₖ V)) = ∑ i, FiniteLengthSystem.lg (X.map (rowMat ι (V i))) := by
  rw [map_kronecker_eq_pi ρ V χ c X hX hχ hc, FiniteLengthSystem.length_pi₂]

theorem length_map_kronecker_add_le (X : M.Sub (ι × n)) {A : Matrix n n K} (hA : V * A = 0) (hAX : Stable X A) :
    FiniteLengthSystem.lg (X.map ((1 : Matrix ι ι K) ⊗ₖ V)) + FiniteLengthSystem.lg (X.map ((1 : Matrix ι ι K) ⊗ₖ A)) ≤ FiniteLengthSystem.lg X := by
  have h := FiniteLengthSystem.length_eq_map_add_ker ((1 : Matrix ι ι K) ⊗ₖ V) X
  have hle : X.map ((1 : Matrix ι ι K) ⊗ₖ A) ≤ X ⊓ PP.Sub.comap ((1 : Matrix ι ι K) ⊗ₖ V) ⊥ := by
    refine le_inf hAX (PP.Sub.map_le_iff.1 ?_)
    rw [PP.Sub.map_map, ← one_kronecker_mul, hA, kronecker_zero, PP.Sub.map_zero_matrix]
  linarith [FiniteLengthSystem.length_strictMono.monotone hle]

theorem length_map_kronecker_le {κ : Type} [Fintype κ] (X : M.Sub (ι × n)) {B : Matrix n n K} (C : Matrix n κ K)
    (W : Matrix κ n K) (hB : B = C * W) :
    FiniteLengthSystem.lg (X.map ((1 : Matrix ι ι K) ⊗ₖ B)) ≤ FiniteLengthSystem.lg (X.map ((1 : Matrix ι ι K) ⊗ₖ W)) := by
  rw [hB, one_kronecker_mul, ← PP.Sub.map_map]
  exact FiniteLengthSystem.length_map_le₆ _ _

end AbcNumberFields.DegreeFree.RedLength
