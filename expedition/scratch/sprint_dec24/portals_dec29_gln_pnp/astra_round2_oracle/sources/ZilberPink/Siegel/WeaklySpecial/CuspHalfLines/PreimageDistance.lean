import Mathlib
import ZilberPink.Siegel.LieAlgebraStatements
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.PreimageDistance
open Matrix

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {g : ℕ}

theorem exists_near_preimage {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (f : E →ₗ[ℝ] F) (U : Submodule ℝ F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e u, u ∈ U → ∃ a, f a ∈ U ∧ ‖e - a‖ ≤ C * ‖f e - u‖ := by
  obtain ⟨A', hA'⟩ := (U.comap f).exists_isCompl
  let T : (A' × U) →ₗ[ℝ] F :=
    f.comp (A'.subtype.comp (LinearMap.fst ℝ A' U)) - U.subtype.comp (LinearMap.snd ℝ A' U)
  have hT : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨a, u⟩ h
    have h1 : f a = u := by simpa [T, sub_eq_zero] using h
    have ha : (a : E) ∈ U.comap f := by simp [Submodule.mem_comap, h1]
    have ha0 : (a : E) = 0 := Submodule.disjoint_def.1 hA'.disjoint _ ha a.2
    have hu0 : (u : F) = 0 := by rw [← h1, ha0, map_zero]
    exact Prod.ext (Subtype.ext ha0) (Subtype.ext hu0)
  obtain ⟨K, -, hK⟩ := T.exists_antilipschitzWith hT
  refine ⟨K, K.2, fun e u hu => ?_⟩
  have he : e ∈ U.comap f ⊔ A' := by rw [hA'.sup_eq_top]; trivial
  obtain ⟨a, ha, a', ha', rfl⟩ := Submodule.mem_sup.1 he
  have hua : u - f a ∈ U := U.sub_mem hu ha
  refine ⟨a, ha, ?_⟩
  have key : ‖(((⟨a', ha'⟩ : A'), (⟨u - f a, hua⟩ : U)) : A' × U)‖ ≤
      K * ‖T ((⟨a', ha'⟩ : A'), (⟨u - f a, hua⟩ : U))‖ := by
    simpa using hK.le_mul_norm_sub ((⟨a', ha'⟩ : A'), (⟨u - f a, hua⟩ : U)) 0
  have h1 : ‖a'‖ ≤ ‖(((⟨a', ha'⟩ : A'), (⟨u - f a, hua⟩ : U)) : A' × U)‖ := by
    refine le_trans ?_ (norm_fst_le _)
    simp
  have h2 : T ((⟨a', ha'⟩ : A'), (⟨u - f a, hua⟩ : U)) = f (a + a') - u := by
    simp [T, map_add]
    abel
  rw [h2] at key
  simpa using h1.trans key

theorem exists_near_block (U : Submodule ℝ (Mat g ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Finset (Fin g)) (Y : Matrix (Fin g) (Fin g) ℝ), Y.IsSymm →
      (∀ i j, i ∉ I ∨ j ∉ I → Y i j = 0) → ∀ u ∈ U, ∃ S : Matrix (Fin g) (Fin g) ℝ, S.IsSymm ∧
        (∀ i j, i ∉ I ∨ j ∉ I → S i j = 0) ∧ nil S ∈ U ∧ ‖Y - S‖ ≤ C * ‖nil Y - u‖ := by
  have hI : ∀ I : Finset (Fin g), ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y : Matrix (Fin g) (Fin g) ℝ), Y.IsSymm →
      (∀ i j, i ∉ I ∨ j ∉ I → Y i j = 0) → ∀ u ∈ U, ∃ S : Matrix (Fin g) (Fin g) ℝ, S.IsSymm ∧
        (∀ i j, i ∉ I ∨ j ∉ I → S i j = 0) ∧ nil S ∈ U ∧ ‖Y - S‖ ≤ C * ‖nil Y - u‖ := by
    intro I
    let P : Matrix (Fin g) (Fin g) ℝ → Matrix (Fin g) (Fin g) ℝ :=
      fun S => Matrix.of fun i j => if i ∈ I ∧ j ∈ I then (S i j + S j i) / 2 else 0
    let f : Matrix (Fin g) (Fin g) ℝ →ₗ[ℝ] Mat g ℝ × Matrix (Fin g) (Fin g) ℝ :=
      { toFun := fun S => (nil S, S - P S)
        map_add' := by
          intro S T
          refine Prod.ext ?_ ?_
          · ext i j
            rcases i with i | i <;> rcases j with j | j <;> simp [nil]
          · ext i j
            simp only [P, Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply, Prod.snd_add]
            split_ifs <;> ring
        map_smul' := by
          intro r S
          refine Prod.ext ?_ ?_
          · ext i j
            rcases i with i | i <;> rcases j with j | j <;> simp [nil]
          · ext i j
            simp only [P, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, Prod.smul_snd,
              smul_eq_mul, RingHom.id_apply]
            split_ifs <;> ring }
    obtain ⟨C, hC0, hC⟩ := exists_near_preimage f (U.prod ⊥)
    refine ⟨C, hC0, fun Y hY hYI u hu => ?_⟩
    obtain ⟨S, hSU, hS⟩ := hC Y (u, 0) (Submodule.mem_prod.2 ⟨hu, Submodule.zero_mem _⟩)
    obtain ⟨hSU1, hSU2⟩ := Submodule.mem_prod.1 hSU
    have hSP : S = P S := by
      have : S - P S = 0 := by simpa [f] using hSU2
      exact sub_eq_zero.1 this
    have hSij : ∀ i j, S i j = if i ∈ I ∧ j ∈ I then (S i j + S j i) / 2 else 0 := by
      intro i j
      exact congrFun (congrFun hSP i) j
    have hYP : Y - P Y = 0 := by
      ext i j
      simp only [P, Matrix.sub_apply, Matrix.of_apply, Matrix.zero_apply]
      have hji : Y j i = Y i j := by
        rw [← Matrix.transpose_apply Y j i, hY]
      split_ifs with h
      · rw [hji]; ring
      · have : i ∉ I ∨ j ∉ I := by tauto
        rw [hYI i j this]; ring
    refine ⟨S, ?_, ?_, hSU1, ?_⟩
    · ext i j
      rw [Matrix.transpose_apply]
      have h1 := hSij i j
      have h2 := hSij j i
      by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;> simp [hi, hj] at h1 h2 <;> linarith
    · intro i j hij
      rw [hSij i j]
      have : ¬ (i ∈ I ∧ j ∈ I) := by tauto
      simp [this]
    · have hfY : f Y - (u, 0) = (nil Y - u, 0) := by
        change (nil Y, Y - P Y) - (u, 0) = (nil Y - u, 0)
        rw [hYP]
        simp
      rw [hfY] at hS
      simpa [Prod.norm_def] using hS
  choose C hC0 hC using hI
  refine ⟨∑ I, C I, Finset.sum_nonneg fun I _ => hC0 I, fun I Y hY hYI u hu => ?_⟩
  obtain ⟨S, h1, h2, h3, h4⟩ := hC I Y hY hYI u hu
  refine ⟨S, h1, h2, h3, h4.trans ?_⟩
  gcongr
  exact Finset.single_le_sum (fun J _ => hC0 J) (Finset.mem_univ I)

end SiegelZilberPink.PreimageDistance
