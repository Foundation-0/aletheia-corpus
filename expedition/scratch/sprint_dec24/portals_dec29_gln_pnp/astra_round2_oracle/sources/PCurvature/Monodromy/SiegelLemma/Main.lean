import PCurvature.Monodromy.SiegelLemma.PigeonholeCount
import Mathlib.Analysis.Complex.ExponentialBounds
namespace PCurvatureTheory.Monodromy
open Module Hull Filter Real
variable {F : Type} [Field F] [NumberField F] (ι : F →+* ℂ)

theorem Siegel.exists_frame {κ : Type} [Fintype κ] (Z E : Submodule ℂ (κ → ℂ)) : ∃ n ≤ finrank ℂ E, ∃ e : Fin n → κ → ℂ, (∀ i, ‖e i‖ ≤ 1) ∧
    ∀ x ∈ Z ⊔ E, ∃ c : Fin n → ℂ, (∀ i, ‖c i‖ ≤ Fintype.card κ * ‖x‖) ∧ x - ∑ i, c i • e i ∈ Z := by
  let l := WithLp.linearEquiv 2 ℂ (κ → ℂ)
  let Z' : Submodule ℂ (EuclideanSpace ℂ κ) := Z.comap l.toLinearMap
  let P := Z'ᗮ.starProjection.toLinearMap ∘ₗ l.symm.toLinearMap
  let b := stdOrthonormalBasis ℂ (E.map P)
  have le i k : ‖(b i).1 k‖ ≤ 1 := (PiLp.norm_apply_le _ k).trans (b.orthonormal.1 i).le
  have sub : Z ⊔ E ≤ (E.map P).comap P := sup_le (fun x h => LinearMap.ker_le_comap _ (Z'.starProjection_orthogonal_apply_eq_zero (v := l.symm x) h)) (E.le_comap_map P)
  refine ⟨_, E.finrank_map_le P, fun i => l (b i), fun i => (pi_norm_le_iff_of_nonneg zero_le_one).2 (le i), fun x h => ⟨b.repr ⟨P x, sub h⟩, fun i => ?_, ?_⟩⟩
  · obtain ⟨y, -, hy⟩ := (b i).2
    have : b.repr ⟨P x, sub h⟩ i = inner ℂ (b i).1 (Z'ᗮ.starProjection (l.symm x)) := b.repr_apply_apply ..
    rw [this, ← Submodule.inner_starProjection_left_eq_right, Z'ᗮ.starProjection_eq_self_iff.2 (hy ▸ Z'ᗮ.starProjection_apply_mem (l.symm y))]
    exact (norm_sum_le_of_le _ fun k _ => norm_mul_le_of_le (norm_le_pi_norm x k) ((norm_star _).trans_le (le i k))).trans (by simp)
  have : ∑ i, b.repr ⟨P x, sub h⟩ i • l (b i) = l (P x) := by simpa using congr(l $(b.sum_repr ⟨P x, sub h⟩).1)
  rw [this]
  change l.symm x - Z'ᗮ.starProjection (l.symm x) ∈ Z'
  simp

theorem Siegel.three_pow (N n : ℕ) : ((3 ^ N : ℕ) : ℝ) ^ n = exp (n * log 3 * N) := by
  rw [mul_assoc, exp_nat_mul, mul_comm, exp_nat_mul, exp_log three_pos]; simp

theorem Siegel.exists_pow (a : ℝ) : ∃ n, ∀ N : ℕ, exp (a * N) ≤ ((3 ^ N : ℕ) : ℝ) ^ n :=
  ⟨⌈a / log 3⌉₊, fun N => by rw [three_pow]; gcongr; exact (div_le_iff₀ (by positivity)).1 (Nat.le_ceil _)⟩

open Siegel in
theorem exists_forms (a : ℝ) : ∃ H : ℝ, ∀ C : ℝ, ∃ R : ℝ, ∀ B : ℝ, ∃ D : ℝ, ∀ᶠ N : ℕ in atTop, ∀ (κ : Type) [Fintype κ], Fintype.card κ ≤ exp N →
    ∀ V : Set (κ → F), (∀ v ∈ V, Low (exp (a * N)) v) → ∀ (S : Set (κ → ℂ)) (d : ℝ), (∀ x ∈ S, ‖x‖ ≤ exp (B * N)) → Near ι S (.span F V) (exp (-R * N)) d →
    ∃ Φ : Set (κ → F), (∀ ℓ ∈ Φ, Low (exp (H * N)) ℓ ∧ ∀ x ∈ S, ‖∑ k, ι (ℓ k) * x k‖ ≤ exp (-C * N)) ∧
      Fintype.card κ ≤ finrank F (Submodule.span F Φ) + 2 * finrank F (Submodule.span F V) + D * d := by
  obtain ⟨n, hn⟩ := exists_pow a
  refine ⟨(n + 5 : ℕ) * log 3, fun C => ?_⟩
  obtain ⟨c, hc⟩ := exists_pow C
  refine ⟨(c + n + 7 : ℕ) * log 3, fun B => ?_⟩
  obtain ⟨b, hb⟩ := exists_pow B
  refine ⟨(2 * (b + c + 3 + n + 7) : ℕ), ?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by simp : 1 < 3)).eventually ((count ι).and (eventually_ge_atTop 5))]
  rintro N ⟨count, big⟩ κ _ hκ V low S d bound ⟨E, dim, near⟩
  replace hκ : Fintype.card κ ≤ 3 ^ N := by grw [← exp_one_pow, exp_one_lt_three.le] at hκ; exact mod_cast hκ
  simp only [neg_mul, exp_neg, ← three_pow] at near ⊢
  specialize hn N; specialize hb N; specialize hc N
  generalize 3 ^ N = T at *
  obtain ⟨Y, sub, span, li⟩ := exists_linearIndependent F V
  have := li.setFinite.fintype
  obtain ⟨ν, hν, e, unit, frame⟩ := exists_frame (Steps.extend ι (.span F V)) E
  have key := count n (b + c + 3) ((↑) : Y → κ → F) e hκ (fun y => Steps.low_mono (low y (sub y.2)) hn) unit
  rw [← finrank_span_eq_card li, Subtype.range_coe, span, Fintype.card_fin] at key
  refine ⟨_, fun ℓ hℓ => ?_, (Nat.cast_le.2 key).trans (by rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul _ ν]; exact add_le_add le_rfl (by grw [hν, dim]))⟩
  obtain ⟨low, kill, small⟩ := hℓ
  refine ⟨low, fun x hx => ?_⟩
  obtain ⟨z, mem, close⟩ := near x hx
  obtain ⟨w, hw, mem⟩ := frame z mem
  let φ := dotProductBilin ℂ ℂ (ι ∘ ℓ)
  have ker : Steps.extend ι (.span F V) ≤ LinearMap.ker φ := by
    rw [← span, Steps.extend_span, Submodule.span_le, Set.image_subset_iff]
    exact fun y hy => (ι.map_dotProduct ℓ y).symm.trans (by rw [dotProduct_comm, kill ⟨y, hy⟩, map_zero])
  have big : (5 : ℝ) ≤ T := mod_cast big
  have one m : (1 : ℝ) ≤ T ^ m := one_le_pow₀ (by linarith)
  have hz : ‖z‖ ≤ 2 * T ^ b := by linarith [norm_le_insert x z, bound x hx, inv_le_one_of_one_le₀ (one (c + n + 7)), one b]
  have term i : ‖w i * φ (e i)‖ ≤ T * (2 * T ^ b) * (2 / T ^ (b + c + 3)) :=
    norm_mul_le_of_le (by grw [hw, hκ, hz]) ((le_div_iff₀' (by positivity)).2 (small i))
  have far : ‖φ (x - z)‖ ≤ _ := norm_dot_le ι hκ low (x - z)
  have split : φ x = φ (z - ∑ i, w i • e i) + φ (x - z) + ∑ i, w i * φ (e i) := by simp only [map_sub, map_sum, map_smul, smul_eq_mul]; ring
  change ‖φ x‖ ≤ _
  grw [split, LinearMap.mem_ker.1 (ker mem), zero_add, norm_add_le, far, close, norm_sum_le_of_le _ fun i _ => term i, Fin.sum_const, nsmul_eq_mul,
    hν, E.finrank_le, finrank_pi, hκ, hc]
  calc _ = 5 / (T : ℝ) * ((T : ℝ) ^ c)⁻¹ := by field_simp; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ big T.cast_nonneg)

end PCurvatureTheory.Monodromy
