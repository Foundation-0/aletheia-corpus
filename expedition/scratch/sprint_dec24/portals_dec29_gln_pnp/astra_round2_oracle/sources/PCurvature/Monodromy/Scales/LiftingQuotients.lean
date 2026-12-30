import PCurvature.Hull.Use.Field
import PCurvature.Monodromy.Scales.Defs

noncomputable section
namespace PCurvatureTheory.Monodromy.Scales
open Hull Filter Real Module
variable {𝒰 : Ultrafilter ℕ} [top : Fact ((𝒰 : Filter ℕ) ≤ atTop)] {X Λ κ R : Type} [Fintype X] [Fintype Λ] [Fintype κ]
  [NormedCommRing R] [NormedAlgebra ℂ R]

theorem controls_ker [DecidableEq κ] {φ : κ → R →ₗ[ℂ] ℂ} {r : κ → R} (dual : ∀ i j, φ i (r j) = if j = i then 1 else 0) {p : X → R} {Q : Λ → X → ℂ} {β η : ℝ}
    (h : ∀ o, ∃ v : κ → Λ → ℂ, ∑ q : κ × Λ, ‖r q.1‖ * ‖v q.1 q.2‖ ≤ β * ‖o‖ ∧
      ∑ q : κ × X, ‖r q.1‖ * ‖φ q.1 (o * p q.2) - ∑ l, Q l q.2 * v q.1 l‖ ≤ η * ‖o‖) : Controls p (LinearMap.pi φ).ker β η Q := fun o a => by
  obtain ⟨v, hβ, hη⟩ := h o
  set y := o * ∑ x, a x • p x
  set b := fun l => ∑ x, Q l x * a x
  refine ⟨y - ∑ i, φ i y • r i, by ext i; simp [dual], ?_⟩
  have (i : κ) : φ i y = ∑ l, v i l * b l + ∑ x, (φ i (o * p x) - ∑ l, Q l x * v i l) * a x := by
    simp only [y, b, Finset.mul_sum, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [mul_comm, mul_left_comm]
  calc _ ≤ ∑ i, ‖r i‖ * (∑ l, ‖v i l‖ * ‖b‖ + ∑ x, ‖φ i (o * p x) - ∑ l, Q l x * v i l‖ * ‖a‖) := by
        rw [sub_sub_cancel]
        refine norm_sum_le_of_le _ fun i _ => ?_
        rw [norm_smul, mul_comm, this]
        gcongr
        exact norm_add_le_of_le (norm_sum_le_of_le _ fun l _ => norm_mul_le_of_le le_rfl (norm_le_pi_norm b l))
          (norm_sum_le_of_le _ fun x _ => norm_mul_le_of_le le_rfl (norm_le_pi_norm a x))
    _ ≤ β * ‖o‖ * ‖b‖ + η * ‖o‖ * ‖a‖ := by
        grw [← hβ, ← hη]
        simp only [Fintype.sum_prod_type, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc, le_rfl]
    _ = _ := by ring

variable (𝒰) in
theorem exists_section : ∃ σ : CN 𝒰 →ₗ[ℂ] moderate 𝒰, σ 1 = 1 ∧ ∀ x, CN.mk (σ x) = x := by
  let cl : moderate 𝒰 →ₐ[ℂ] CN 𝒰 := ⟨CN.mk, fun _ => rfl⟩
  obtain ⟨σ, h⟩ := cl.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 CN.mk_surjective)
  have h (x) : cl (σ x) = x := congr($h x)
  obtain ⟨f, hf⟩ := Projective.exists_dual_eq_one ℂ (one_ne_zero (α := CN 𝒰))
  exact ⟨σ + f.smulRight (1 - σ 1), by simp [hf], fun x => show cl _ = x by simp [h]⟩

variable [FiniteDimensional ℂ R]

theorem sum_le (f : κ → R →ₗ[ℂ] moderate 𝒰) (r : κ → R) {C : ℝ} (h : ∀ q j, Below 𝒰 (f q (finBasis ℂ R j)) (C - 1)) :
    ∀ᶠ N : ℕ in 𝒰, ∀ o, ∑ q, ‖r q‖ * ‖(f q o).1 N‖ ≤ exp (C * N) * ‖o‖ := by
  obtain ⟨K, -, hK⟩ := (finBasis ℂ R).exists_opNorm_le (F := ℂ)
  filter_upwards [eventually_all.2 fun q => eventually_all.2 (h q), const_le_exp 𝒰 ((∑ q, ‖r q‖) * K) one_pos] with N h le o
  calc _ ≤ ∑ q, ‖r q‖ * (K * exp ((C - 1) * N) * ‖o‖) := by
        gcongr with q
        exact (LinearMap.proj N ∘ₗ (moderate 𝒰).val.toLinearMap ∘ₗ f q).toContinuousLinearMap.le_of_opNorm_le (hK (exp_nonneg _) (h q)) o
    _ = (∑ q, ‖r q‖) * K * exp ((C - 1) * N) * ‖o‖ := by rw [← Finset.sum_mul]; ring
    _ ≤ _ := by grw [le, ← exp_add]; ring_nf; rfl

theorem exists_controls {A : Type} [CommRing A] [Algebra ℂ A] [Algebra (CN 𝒰) A] [IsScalarTower ℂ (CN 𝒰) A] (g : R →ₐ[ℂ] A)
    (span : Submodule.span (CN 𝒰) (.range g) = ⊤) (p : X → R) (Q : Λ → X → moderate 𝒰) (v : Λ → A) (hv : ∀ x, g (p x) = ∑ l, CN.mk (Q l x) • v l) :
    ∀ᶠ C : ℝ in atTop, ∀ L : ℝ, ∀ᶠ N : ℕ in 𝒰, ∃ I : Submodule ℂ R, (∀ y, g y = 0 → y ∈ I) ∧ finrank ℂ I + finrank (CN 𝒰) A = finrank ℂ R ∧
      Controls p I (exp (C * N)) (exp (-L * N)) fun l x => (Q l x).1 N := by
  classical
  obtain ⟨κ, e, inj, eq, ind⟩ := exists_linearIndependent' (CN 𝒰) (g ∘ finBasis ℂ R)
  have := Fintype.ofInjective e inj
  let b := Basis.mk ind (by
    rw [eq, ← span, Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    rw [← (finBasis ℂ R).sum_repr y, map_sum]
    exact sum_mem fun j _ => map_smul g _ _ ▸ Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  let r i := finBasis ℂ R (e i)
  obtain ⟨σ, one, hσ⟩ := exists_section 𝒰
  let f i (a : A) : R →ₗ[ℂ] moderate 𝒰 := σ ∘ₗ (b.coord i).restrictScalars ℂ ∘ₗ LinearMap.mulRight ℂ a ∘ₗ g.toLinearMap
  have hf (i a o) : f i a o = σ (b.repr (g o * a) i) := rfl
  let φ N i : R →ₗ[ℂ] ℂ := LinearMap.proj N ∘ₗ (moderate 𝒰).val.toLinearMap ∘ₗ f i 1
  have hφ (N i o) : φ N i o = (σ (b.repr (g o) i)).1 N := by simp [φ, hf]
  have dual (N i j) : φ N i (r j) = if j = i then 1 else 0 := by
    rw [hφ, show g (r j) = b j from (Basis.mk_apply ind _ j).symm, b.repr_self_apply]
    split_ifs <;> simp [one]
  have big (c : moderate 𝒰) : ∀ᶠ C in atTop, Below 𝒰 c (C - 1) :=
    c.2.elim fun C h => (eventually_ge_atTop (C + 1)).mono fun _ _ => h.mono (by linarith)
  filter_upwards [eventually_all.2 fun q : κ × Λ => eventually_all.2 fun j => big (f q.1 (v q.2) (finBasis ℂ R j))] with C hC L
  filter_upwards [sum_le _ (r ·.1) hC, sum_le (C := -L) (fun q : κ × X => f q.1 (g (p q.2)) - ∑ l, Q l q.2 • f q.1 (v l)) (r ·.1)
    fun q j => CN.mk_eq_zero.1 (by simp [hf, hσ, hv, Finset.mul_sum]) _] with N hβ hη
  refine ⟨(LinearMap.pi (φ N)).ker, fun y h => by ext; simp [hφ, h], ?_,
    controls_ker (dual N) fun o => ⟨fun i l => (f i (v l) o).1 N, hβ o, by simpa [hφ, hf] using hη o⟩⟩
  rw [← (LinearMap.pi (φ N)).finrank_range_add_finrank_ker, LinearMap.range_eq_top.2 fun a => ⟨∑ i, a i • r i, by ext; simp [dual]⟩]
  simp [finrank_eq_card_basis b, add_comm]

end PCurvatureTheory.Monodromy.Scales
