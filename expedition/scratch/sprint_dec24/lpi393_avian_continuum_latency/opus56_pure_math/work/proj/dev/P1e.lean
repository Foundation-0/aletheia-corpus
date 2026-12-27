import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.PosDef
open scoped Matrix
namespace AvianSync

abbrev V3 := Fin 3 → ℝ

theorem hasDerivAt_dot {f g : ℝ → V3} {f' g' : V3} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun t => f t ⬝ᵥ g t) (f' ⬝ᵥ g t + f t ⬝ᵥ g') t := by
  rw [hasDerivAt_pi] at hf hg
  simp only [dotProduct, Fin.sum_univ_three]
  have h := (((hf 0).mul (hg 0)).add ((hf 1).mul (hg 1))).add ((hf 2).mul (hg 2))
  refine h.congr_deriv ?_
  ring

theorem linear_decay {y : ℝ → ℝ} {a : ℝ} (h : ∀ t, HasDerivAt y (-a * y t) t) (t : ℝ) :
    y t = Real.exp (-a * t) * y 0 := by
  have key : ∀ t, HasDerivAt (fun t => Real.exp (a * t) * y t) 0 t := by
    intro t
    have h1 : HasDerivAt (fun t => Real.exp (a * t)) (Real.exp (a * t) * a) t := by
      simpa using ((hasDerivAt_id t).const_mul a).exp
    refine (h1.mul (h t)).congr_deriv ?_
    ring
  have hc := is_const_of_deriv_eq_zero (fun t => (key t).differentiableAt)
    (fun t => (key t).deriv) t 0
  simp only [mul_zero, Real.exp_zero, one_mul] at hc
  rw [← hc, ← mul_assoc, ← Real.exp_add]
  simp

section ISM
variable {N : Type*} [Fintype N]

def field (J : ℝ) (W : N → N → ℝ) (v : N → V3) (i : N) : V3 := J • ∑ j, W i j • v j

structure IsISM (χ η J : ℝ) (W : N → N → ℝ) (v s : N → ℝ → V3) : Prop where
  dv : ∀ i t, HasDerivAt (v i) (χ⁻¹ • (s i t ⨯₃ v i t)) t
  ds : ∀ i t, HasDerivAt (s i)
    (v i t ⨯₃ field J W (fun j => v j t) i - (η / χ) • s i t) t

noncomputable def energy (χ J : ℝ) (W : N → N → ℝ) (v s : N → V3) : ℝ :=
  1 / (2 * χ) * ∑ i, s i ⬝ᵥ s i + J / 2 * ∑ i, ∑ j, W i j * (1 - v i ⬝ᵥ v j)

variable {χ η J : ℝ} {W : N → N → ℝ} {v s : N → ℝ → V3}

theorem ism_norm_sq_const (h : IsISM χ η J W v s) (i : N) (t : ℝ) :
    v i t ⬝ᵥ v i t = v i 0 ⬝ᵥ v i 0 := by
  have key : ∀ t, HasDerivAt (fun t => v i t ⬝ᵥ v i t) 0 t := by
    intro t
    refine (hasDerivAt_dot (h.dv i t) (h.dv i t)).congr_deriv ?_
    simp [cross_apply, dotProduct, Fin.sum_univ_three]
    ring
  exact is_const_of_deriv_eq_zero (fun t => (key t).differentiableAt)
    (fun t => (key t).deriv) t 0

theorem ism_spin_dot_heading (h : IsISM χ η J W v s) (i : N) (t : ℝ) :
    s i t ⬝ᵥ v i t = Real.exp (-(η / χ) * t) * (s i 0 ⬝ᵥ v i 0) := by
  refine linear_decay (y := fun t => s i t ⬝ᵥ v i t) (fun t => ?_) t
  refine (hasDerivAt_dot (h.ds i t) (h.dv i t)).congr_deriv ?_
  simp [cross_apply, dotProduct, Fin.sum_univ_three]
  ring

theorem ism_orthogonality_preserved (h : IsISM χ η J W v s) (i : N)
    (h0 : s i 0 ⬝ᵥ v i 0 = 0) (t : ℝ) : s i t ⬝ᵥ v i t = 0 := by
  rw [ism_spin_dot_heading h i t, h0, mul_zero]

theorem exchange_torque_sum_zero (J : ℝ) (hW : ∀ i j, W i j = W j i) (v : N → V3) :
    ∑ i, v i ⨯₃ field J W v i = 0 := by
  have h1 : ∑ i, v i ⨯₃ field J W v i = J • ∑ i, ∑ j, W i j • (v i ⨯₃ v j) := by
    simp only [field, map_smul, map_sum, Finset.smul_sum]
  have h2 : ∑ i, ∑ j, W i j • (v i ⨯₃ v j) = -∑ i, ∑ j, W i j • (v i ⨯₃ v j) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hW j i, ← smul_neg, cross_anticomm]
  have h3 : ∑ i, ∑ j, W i j • (v i ⨯₃ v j) = 0 := by
    have := h2
    ext k
    have hk := congrFun h2 k
    simp only [Pi.neg_apply, Pi.zero_apply] at hk ⊢
    linarith
  rw [h1, h3, smul_zero]

theorem ism_total_spin (h : IsISM χ η J W v s) (hW : ∀ i j, W i j = W j i) (t : ℝ) :
    ∑ i, s i t = Real.exp (-(η / χ) * t) • ∑ i, s i 0 := by
  ext k
  have hd : ∀ t, HasDerivAt (fun t => (∑ i, s i t) k)
      (-(η / χ) * (∑ i, s i t) k) t := by
    intro t
    have h1 : HasDerivAt (fun t => ∑ i, s i t)
        (∑ i, (v i t ⨯₃ field J W (fun j => v j t) i - (η / χ) • s i t)) t :=
      HasDerivAt.fun_sum fun i _ => h.ds i t
    rw [Finset.sum_sub_distrib, exchange_torque_sum_zero J hW, zero_sub,
      ← Finset.smul_sum] at h1
    refine ((hasDerivAt_pi.1 h1) k).congr_deriv ?_
    simp
  simpa using linear_decay hd t

theorem ism_total_spin_conserved (h : IsISM χ 0 J W v s) (hW : ∀ i j, W i j = W j i)
    (t : ℝ) : ∑ i, s i t = ∑ i, s i 0 := by
  simpa using ism_total_spin h hW t

theorem ism_energy_dissipation (hχ : χ ≠ 0) (h : IsISM χ η J W v s)
    (hW : ∀ i j, W i j = W j i) (t : ℝ) :
    HasDerivAt (fun t => energy χ J W (fun i => v i t) (fun i => s i t))
      (-(η / χ ^ 2) * ∑ i, s i t ⬝ᵥ s i t) t := by
  have hK : HasDerivAt (fun t => ∑ i, s i t ⬝ᵥ s i t)
      (∑ i, 2 * (s i t ⬝ᵥ (v i t ⨯₃ field J W (fun j => v j t) i - (η / χ) • s i t))) t := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    refine (hasDerivAt_dot (h.ds i t) (h.ds i t)).congr_deriv ?_
    rw [dotProduct_comm (_ - _) (s i t)]; ring
  have hE : HasDerivAt (fun t => ∑ i, ∑ j, W i j * (1 - v i t ⬝ᵥ v j t))
      (∑ i, ∑ j, W i j * (-(χ⁻¹ • (s i t ⨯₃ v i t) ⬝ᵥ v j t
        + v i t ⬝ᵥ χ⁻¹ • (s j t ⨯₃ v j t)))) t := by
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    refine HasDerivAt.const_mul _ ?_
    simpa using (hasDerivAt_dot (h.dv i t) (h.dv j t)).const_sub 1
  refine ((hK.const_mul (1 / (2 * χ))).add (hE.const_mul (J / 2))).congr_deriv ?_
  have hsw : ∑ i, ∑ j, W i j * (v i t ⬝ᵥ χ⁻¹ • (s j t ⨯₃ v j t))
      = ∑ i, ∑ j, W i j * (χ⁻¹ • (s i t ⨯₃ v i t) ⬝ᵥ v j t) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hW j i, dotProduct_comm]
  have hE' : ∑ i, ∑ j, W i j * (-(χ⁻¹ • (s i t ⨯₃ v i t) ⬝ᵥ v j t
        + v i t ⬝ᵥ χ⁻¹ • (s j t ⨯₃ v j t)))
      = -2 * χ⁻¹ * ∑ i, ∑ j, W i j * ((s i t ⨯₃ v i t) ⬝ᵥ v j t) := by
    have : ∀ i j, W i j * (-(χ⁻¹ • (s i t ⨯₃ v i t) ⬝ᵥ v j t
        + v i t ⬝ᵥ χ⁻¹ • (s j t ⨯₃ v j t))) =
        -(W i j * (χ⁻¹ • (s i t ⨯₃ v i t) ⬝ᵥ v j t))
        - W i j * (v i t ⬝ᵥ χ⁻¹ • (s j t ⨯₃ v j t)) := fun i j => by ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_neg_distrib, hsw]
    simp only [smul_dotProduct, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hf : ∀ i, s i t ⬝ᵥ (v i t ⨯₃ field J W (fun j => v j t) i - (η / χ) • s i t)
      = J * ∑ j, W i j * ((s i t ⨯₃ v i t) ⬝ᵥ v j t) - η / χ * (s i t ⬝ᵥ s i t) := by
    intro i
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, field, map_smul, map_sum,
      dotProduct_smul, smul_eq_mul, dotProduct_sum]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, dotProduct_smul, smul_eq_mul, triple_product_permutation,
      triple_product_permutation, dotProduct_comm]
  rw [hE']
  simp only [hf]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp
  ring

theorem ism_energy_antitone (hχ : χ ≠ 0) (hη : 0 ≤ η) (h : IsISM χ η J W v s)
    (hW : ∀ i j, W i j = W j i) :
    Antitone (fun t => energy χ J W (fun i => v i t) (fun i => s i t)) := by
  refine antitone_of_deriv_nonpos
    (fun t => (ism_energy_dissipation hχ h hW t).differentiableAt) fun t => ?_
  rw [(ism_energy_dissipation hχ h hW t).deriv]
  have : 0 ≤ ∑ i, s i t ⬝ᵥ s i t := Finset.sum_nonneg fun i _ => by
    simp only [dotProduct, Fin.sum_univ_three]; nlinarith [mul_self_nonneg (s i t 0),
      mul_self_nonneg (s i t 1), mul_self_nonneg (s i t 2)]
  have h2 : 0 ≤ η / χ ^ 2 := by positivity
  nlinarith

/-- iff over unit headings -/
theorem spin_conservation_iff_symmetric (hJ : J ≠ 0) :
    (∀ v : N → V3, (∀ i, v i ⬝ᵥ v i = 1) → ∑ i, v i ⨯₃ field J W v i = 0)
      ↔ ∀ i j, W i j = W j i := by
  classical
  constructor
  · intro H i j
    by_cases hij : i = j
    · rw [hij]
    let v : N → V3 := fun a => if a = j then ![0, 1, 0] else if a = i then ![0, 0, 1]
      else ![1, 0, 0]
    have hv : ∀ a, v a ⬝ᵥ v a = 1 := by
      intro a
      by_cases h1 : a = j
      · simp [v, h1]
      · by_cases h2 : a = i
        · simp [v, h2, hij]
        · simp [v, h1, h2]
    have h0 := congrFun (H v hv) 0
    have hexp : (∑ a, v a ⨯₃ field J W v a) 0
        = J * ∑ a, ∑ b, W a b * ((v a ⨯₃ v b) 0) := by
      simp only [field, map_smul, map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
    rw [hexp] at h0
    have hent : ∀ a b, W a b * ((v a ⨯₃ v b) 0)
        = (if a = j then (if b = i then W a b else 0) else 0)
          - (if a = i then (if b = j then W a b else 0) else 0) := by
      intro a b
      have hji : ¬ j = i := fun h => hij h.symm
      by_cases h1 : a = j <;> by_cases h2 : a = i <;> by_cases h3 : b = j <;>
        by_cases h4 : b = i <;> simp_all [v, cross_apply]
    simp only [hent, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero] at h0
    have := (mul_eq_zero.1 h0).resolve_left hJ
    linarith
  · intro hW v _
    exact exchange_torque_sum_zero J hW v

end ISM

theorem heading_deriv {θ : ℝ → ℝ} {ω t : ℝ} (h : HasDerivAt θ ω t) :
    HasDerivAt (fun t => (![Real.cos (θ t), Real.sin (θ t), 0] : V3))
      (![0, 0, ω] ⨯₃ ![Real.cos (θ t), Real.sin (θ t), 0]) t := by
  rw [hasDerivAt_pi]
  intro k
  fin_cases k
  · simpa [cross_apply, mul_comm] using h.cos
  · simpa [cross_apply, mul_comm] using h.sin
  · simpa [cross_apply] using hasDerivAt_const t (0 : ℝ)

--BEGIN
/-- Headings confined to a plane: the graph system is exactly the second-order phase
oscillator network `chi th'' + eta th' = J sum W sin(th_j - th_i)`. -/
theorem planar_graph_reduction {N : Type*} [Fintype N] {χ η J : ℝ} {W : N → N → ℝ}
    (hχ : χ ≠ 0) {θ ω : N → ℝ → ℝ} (h1 : ∀ i t, HasDerivAt (θ i) (ω i t) t)
    (h2 : ∀ i t, HasDerivAt (ω i)
      ((J * ∑ j, W i j * Real.sin (θ j t - θ i t) - η * ω i t) / χ) t) :
    IsISM χ η J W (fun i t => ![Real.cos (θ i t), Real.sin (θ i t), 0])
      (fun i t => ![0, 0, χ * ω i t]) := by
  refine ⟨fun i t => ?_, fun i t => ?_⟩
  · refine (heading_deriv (h1 i t)).congr_deriv ?_
    ext k; fin_cases k <;> simp [cross_apply] <;> field_simp
  · rw [hasDerivAt_pi]
    intro k
    fin_cases k
    · simpa [cross_apply, field] using hasDerivAt_const t (0 : ℝ)
    · simpa [cross_apply, field] using hasDerivAt_const t (0 : ℝ)
    · refine ((h2 i t).const_mul χ).congr_deriv ?_
      have hA : ∑ j, W i j * Real.sin (θ j t - θ i t)
          = Real.cos (θ i t) * ∑ j, W i j * Real.sin (θ j t)
            - Real.sin (θ i t) * ∑ j, W i j * Real.cos (θ j t) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Real.sin_sub]; ring
      rw [hA]
      simp [cross_apply, field]
      field_simp
      simp only [Finset.mul_sum, mul_assoc]

/-- Continuum energy balance with exchange flux `Q = -J v_x . v_t`. The two mixed
derivatives are supplied as one function. -/
theorem continuum_energy_balance {χ η J : ℝ} (hχ : χ ≠ 0) {v s vx vt : ℝ → ℝ → V3}
    {vxx vxt : V3} {x t : ℝ}
    (hvt' : ∀ x, vt x t = χ⁻¹ • (s x t ⨯₃ v x t))
    (hs : HasDerivAt (fun t => s x t) (v x t ⨯₃ (J • vxx) - (η / χ) • s x t) t)
    (hxx : HasDerivAt (fun x => vx x t) vxx x)
    (hxt : HasDerivAt (fun t => vx x t) vxt t)
    (htx : HasDerivAt (fun x => vt x t) vxt x) :
    ∃ ht Qx : ℝ,
      HasDerivAt (fun t => 1 / (2 * χ) * (s x t ⬝ᵥ s x t) + J / 2 * (vx x t ⬝ᵥ vx x t)) ht t ∧
      HasDerivAt (fun x => -J * (vx x t ⬝ᵥ vt x t)) Qx x ∧
      ht + Qx = -(η / χ ^ 2) * (s x t ⬝ᵥ s x t) := by
  refine ⟨_, _, ((hasDerivAt_dot hs hs).const_mul _).add ((hasDerivAt_dot hxt hxt).const_mul _),
    (hasDerivAt_dot hxx htx).const_mul _, ?_⟩
  rw [hvt' x]
  simp [cross_apply, dotProduct, Fin.sum_univ_three]
  field_simp
  ring
--END
end AvianSync
