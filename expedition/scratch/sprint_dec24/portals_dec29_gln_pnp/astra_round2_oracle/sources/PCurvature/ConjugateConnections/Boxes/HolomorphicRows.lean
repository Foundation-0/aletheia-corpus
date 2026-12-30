import PCurvature.ConjugateConnections.Boxes.CauchyEstimates
import PCurvature.Hull.Use.Calculus

noncomputable section
namespace PCurvatureTheory.Conjugate.Boxes
open Polynomial Matrix Filter Topology Real Metric Finset
open scoped PowerSeries

variable {F μ ι I : Type} [Field F] [NumberField F] [Fintype μ] [Fintype ι] [Fintype I]

structure Ineq (F μ ι : Type) where
  (i j : ι)
  (v v' : μ → F)
  (t b : ℝ)

def Ineq.form (E : Ineq F μ ι) (σ : F → ℂ) : (ι → μ → ℂ) →ₗ[ℂ] ℂ where
  toFun u := u E.i ⬝ᵥ σ ∘ E.v - u E.j ⬝ᵥ σ ∘ E.v'
  map_add' u v := by simp only [Pi.add_apply, add_dotProduct]; ring
  map_smul' c u := by simp [mul_sub]

def Ineq.Holds (E : Ineq F μ ι) (a : ι → ℂ) (R : ι → ℝ) (σ : F → ℂ) (s d : ℝ) (N : ℕ) (u : ℂ → ι → μ → ℂ) : Prop :=
  ∀ x, dist x (a E.i) ≤ s * E.t * R E.i → dist x (a E.j) ≤ s * E.t * R E.j → ‖E.form σ (u x)‖ ≤ exp ((E.b + d) * N)

variable (e : F →+* ℂ) (a : ι → ℂ) {R : ι → ℝ} (hR : ∀ i, 0 < R i) (E : I → Ineq F μ ι)
include hR

theorem exists_between (ht : ∀ l, 0 < (E l).t) (D : ℕ) (C : ℝ) :
    ∃ S : _ → Set (ι × μ → ℂ[X]), Hull.Boxed₁ (.conj e) S ∧ ∀ τ N f,
      ((∀ j, Size (D * N) (exp (C * N)) (f j)) → (∀ l, (E l).Holds a R (fun x => e (τ x)) 2 1 N fun x i k => (f (i, k)).eval x) → f ∈ S (τ, N)) ∧
      (f ∈ S (τ, N) → ∀ l, (E l).Holds a R (fun x => e (τ x)) 1 1 N fun x i k => (f (i, k)).eval x) := by
  classical
  let r l := min ((E l).t * R (E l).i) ((E l).t * R (E l).j)
  have hr l : 0 < r l := lt_min (mul_pos (ht l) (hR _)) (mul_pos (ht l) (hR _))
  choose s mem cover using fun l => ((isCompact_closedBall (a (E l).i) ((E l).t * R (E l).i)).inter
    (isCompact_closedBall (a (E l).j) ((E l).t * R (E l).j))).elim_nhds_subcover (closedBall · (r l)) fun z _ => closedBall_mem_nhds z (hr l)
  let A l (j : ι × μ) : F := (if j.1 = (E l).i then (E l).v j.2 else 0) - if j.1 = (E l).j then (E l).v' j.2 else 0
  have hA (τ : F ≃ₐ[ℚ] F) l (u : ι × μ → ℂ) : ∑ j, e (τ (A l j)) * u j = (E l).form (fun x => e (τ x)) fun i k => u (i, k) := by
    simp [A, Ineq.form, Fintype.sum_prod_type, apply_ite τ, apply_ite e, mul_comm _ (u _), mul_sub, dotProduct]
  refine ⟨_, Hull.Boxed₁.box (I := Σ l, s l) (fun t l j => e (t.1 (A l.1 j))) (fun _ _ => Hull.Scale.mem_conj e _) D.cast_nonneg C
    (·.2.1) (hr ·.1) (fun l => (E l.1).b + 1), fun τ N f => ⟨fun size h => ⟨fun j => ?_, fun j => (size j).2, ?_⟩, fun h l x hi hj => ?_⟩⟩
  · exact_mod_cast (size j).1
  · rintro ⟨l, z, hz⟩ x hx
    obtain ⟨hi, hj⟩ := le_min_iff.1 hx
    rw [hA]
    exact h l x (by linarith [dist_triangle x z (a (E l).i), mem_closedBall.1 (mem l z hz).1])
      (by linarith [dist_triangle x z (a (E l).j), mem_closedBall.1 (mem l z hz).2])
  · obtain ⟨z, hz, hx⟩ := Set.mem_iUnion₂.1 (cover l (a := x) ⟨by simpa using hi, by simpa using hj⟩)
    simpa only [hA] using h.2.2 ⟨l, z, hz⟩ x hx

theorem exists_box (ht : ∀ l, 0 < (E l).t ∧ (E l).t ≤ 1 / 4) (B : ι → ℝ) (w : ℕ) :
    ∃ S : _ → Set (ι × μ → ℂ[X]), Hull.Boxed₁ (.conj e) S ∧ ∀ τ : F ≃ₐ[ℚ] F, ∀ᶠ N : ℕ in atTop,
      (∀ u : ℂ → ι → μ → ℂ, (∀ i k, AnalyticOnNhd ℂ (u · i k) (closedBall (a i) (R i))) →
        (∀ i k, ∀ x ∈ closedBall (a i) (R i), ‖u x i k‖ ≤ exp (B i * N)) → (∀ l, (E l).Holds a R (fun x => e (τ x)) 2 0 N u) →
        ∃ n ≥ w * N, (fun j => part (u · j.1 j.2) (a j.1) n) ∈ S (τ, N)) ∧
      ∀ f ∈ S (τ, N), ∀ l, (E l).Holds a R (fun x => e (τ x)) 1 1 N fun x i k => (f (i, k)).eval x := by
  obtain ⟨C, hC⟩ := Finite.exists_le B
  obtain ⟨b, hb⟩ := Finite.exists_ge fun l => (E l).b
  obtain ⟨t, big⟩ := Finite.exists_le fun i => (1 + ‖a i‖) / R i
  obtain ⟨D, hw, hD⟩ := ((eventually_ge_atTop w).and ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).eventually_le_const (exp_pos (b - C)))).exists
  obtain ⟨S, boxed, hS⟩ := exists_between e a hR E (ht · |>.1) D (C + t * D)
  refine ⟨S, boxed, fun τ => ?_⟩
  let φ l := ((E l).form fun x => e (τ x)).toContinuousLinearMap
  filter_upwards [eventually_all.2 fun l => const_le (1 + ‖φ l‖ * 2)] with N hN
  refine ⟨fun u hu le h => ?_, fun f => (hS τ N f).2⟩
  replace le i k x hx : ‖u x i k‖ ≤ exp (C * N) := (le i k x hx).trans (by gcongr; exact hC i)
  refine ⟨D * N, by gcongr, (hS τ N _).1 (fun j => ⟨natDegree_part _, fun k => ?_⟩) fun l x hi hj => ?_⟩
  · refine (norm_coeff_part_le (hR _) (hu _ _) (le _ _) ((div_le_iff₀ (hR _)).1 (big _)) _ k).trans (le_of_eq ?_)
    rw [← exp_nat_mul, ← exp_add]; push_cast; ring_nf
  let v i k := if dist x (a i) ≤ 1 / 2 * R i then (part (u · i k) (a i) (D * N)).eval x - u x i k else 0
  have hv : ‖v‖ ≤ 2 * exp ((E l).b * N) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    simp only [v]
    split_ifs with hx
    · grw [norm_part_sub_le (hR i) (hu i k) (le i k) hx le_rfl, pow_mul, hD, ← hb l, ← exp_nat_mul, ← exp_add]
      exact le_of_eq (by ring_nf)
    · simp [exp_nonneg]
  have hi' : dist x (a (E l).i) ≤ 1 / 2 * R (E l).i := by nlinarith [(ht l).2, hR (E l).i]
  have hj' : dist x (a (E l).j) ≤ 1 / 2 * R (E l).j := by nlinarith [(ht l).2, hR (E l).j]
  convert (norm_add_le_of_le (h l x hi hj) ((φ l).le_opNorm_of_le hv)).trans (le_trans (le_of_eq (by ring_nf)) (hN l (E l).b)) using 2
  simp only [φ, LinearMap.coe_toContinuousLinearMap', ← map_add]
  simp only [Ineq.form, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Pi.add_apply, v, hi', hj', ite_true, add_sub_cancel]

end PCurvatureTheory.Conjugate.Boxes
