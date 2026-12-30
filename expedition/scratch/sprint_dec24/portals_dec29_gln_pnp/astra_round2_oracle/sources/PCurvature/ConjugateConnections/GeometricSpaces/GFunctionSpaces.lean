import PCurvature.ConjugateConnections.GeometricSpaces.Comparison
import PCurvature.ConjugateConnections.Boxes.Main

noncomputable section
namespace PCurvatureTheory.Conjugate.Geometric
open Polynomial Matrix Filter Real Hull Module
open scoped PowerSeries

variable {F μ m κ : Type} [Field F] [NumberField F] [Fintype μ] [DecidableEq μ] [Fintype m] [Fintype κ] [DecidableEq κ] {e : F →+* ℂ} {q : ℂ[X]}

def Presented (e : F →+* ℂ) (q : ℂ[X]) (α : ℂ) (E : (F ≃ₐ[ℚ] F) → Matrix μ m ℂ⟦X⟧) (J : (F ≃ₐ[ℚ] F) → Matrix μ κ ℂ⟦X⟧) : Prop :=
  q.eval 0 ≠ 0 ∧ q.eval α ≠ 0 ∧ ∃ (c : _) (o : Matrix μ m F) (b : Matrix μ κ F), ∀ τ, 
    ∃ (Y : ℂ → ℂ → Matrix μ μ ℂ) (G : Matrix κ κ ℂ), Realises q (conj e τ c) Y ∧ IsUnit G ∧
    expansion (Y 0) 0 * o.map (β := ℂ⟦X⟧) (fun x => PowerSeries.C (e (τ x))) = E τ ∧
    expansion (Y α) α * b.map (fun x => PowerSeries.C (e (τ x))) = J τ * G.map (PowerSeries.C (R := ℂ))

theorem close_const (A : Matrix μ m ℂ) (L : ℝ) : ∀ᶠ N : ℕ in atTop, ∀ W (y z : μ → ℂ⟦X⟧), (∀ j, Close (exp (-(L + 1) * N)) W (y j) (z j)) →
    ‖cut W (y ᵥ* A.map (PowerSeries.C (R := ℂ))) - cut W (z ᵥ* A.map (PowerSeries.C (R := ℂ)))‖ ≤ exp (-L * N) := by
  filter_upwards [eventually_all.2 fun j => poly_le_exp (∑ i, ‖A i j‖) 0 one_pos] with N le W y z h
  refine (pi_norm_le_iff_of_nonneg (exp_nonneg _)).2 fun k => ?_
  simp only [Pi.sub_apply, cut_apply, vecMul, dotProduct, map_sum, map_apply, PowerSeries.coeff_mul_C, ← Finset.sum_sub_distrib, ← sub_mul]
  refine (norm_sum_le_of_le _ fun i _ => norm_mul_le_of_le (h i _ k.2.2) le_rfl).trans ?_
  simp only [pow_zero, mul_one] at le
  grw [← Finset.mul_sum, le, ← exp_add]
  exact exp_le_exp.2 (by linarith)

theorem Presented.exists_body {α E J} (h : Presented (μ := μ) (m := m) (κ := κ) e q α E J) {η : ℝ} (hη : 0 < η) (w : ℕ) (L : ℝ) :
    ∃ S, Boxed₁ (.conj e) S ∧ ∀ τ, ∀ᶠ N : ℕ in atTop, Inside α (E τ) (J τ) N (w * N) (exp (-L * N)) (jet₁ (w * N) '' S (τ, N)) ∧
      Outside q α (E τ) (J τ) N ⌊η * N⌋₊ (w * N) (exp (-L * N)) (jet₁ (w * N) '' S (τ, N)) := by
  obtain ⟨h0, hα, c, o, b, h⟩ := h
  choose Y G hY hG hE hJ using h
  obtain ⟨S, box, hS⟩ := Conjugate.exists_body e h0 hα hY b hη w (L + 1)
  refine ⟨_, box.image (fun t j i => e (t.1 (o i j))) fun _ _ => Scale.mem_conj .., fun τ => ?_⟩
  obtain ⟨G', inv⟩ := (hG τ).exists_right_inv
  filter_upwards [hS τ, close_const (o.map fun x => e (τ x)) L, close_const G' L] with N ⟨inside, n, hn, outside⟩ out cond
  simp only [hJ, ← rowAt_eq, rowAt_mul] at inside outside
  have jet (f h : μ → ℂ[X]) (u : ℂ⟦X⟧)
      (near : ∀ j, Close (exp (-(L + 1) * N)) (w * N) (f j) (u * ((fun i => (h i : ℂ⟦X⟧)) ᵥ* expansion (Y τ 0) 0) j)) :
      ‖jet₁ (w * N) (fun j => ∑ i, e (τ (o i j)) • f i) - cut (w * N) (u • rowAt 0 (E τ) h)‖ ≤ exp (-L * N) := by
    refine le_of_eq_of_le (congrArg _ (congrArg₂ _ ?_ ?_)) (out (w * N) (f ·) (u • ((fun i => (h i : ℂ⟦X⟧)) ᵥ* expansion (Y τ 0) 0)) near)
    · ext; simp [jet₁, vecMul, dotProduct, mul_comm]
    · simp [← hE, rowAt_eq, Function.comp_def, smul_vecMul]
  refine ⟨fun h size van => ?_, n, Nat.le_floor hn, ?_⟩
  · obtain ⟨f, mem, near⟩ := inside h size (cut_eq_zero.1 (cut_vecMul van _))
    exact ⟨_, ⟨_, ⟨f, mem, rfl⟩, rfl⟩, by rw [← one_smul ℂ⟦X⟧ (rowAt 0 _ h)]; exact jet f h 1 fun j => by rw [one_mul]; exact near j⟩
  rintro _ ⟨_, ⟨f, mem, rfl⟩, rfl⟩
  obtain ⟨h, deg, near, tiny⟩ := outside f mem
  refine ⟨h, fun i => ?_, jet f h _ near, ?_⟩
  · rw [add_comm, ← Nat.floor_add_natCast (by positivity)]
    exact Nat.le_floor (by linarith [deg i])
  simpa [← Matrix.map_mul, inv] using cond (N - ⌊η * N⌋₊) _ 0 fun j k hk => tiny j k (by have := Nat.le_floor hn; omega)

theorem Presented.geometric {α : F} {E : _ → Matrix μ m F⟦X⟧} {J : _ → Matrix μ κ F⟦X⟧}
    (h : Presented e q (e α) (fun τ => (E τ).map (PowerSeries.map e)) fun τ => (J τ).map (PowerSeries.map e)) (good : ∀ τ, Good (E τ) (J τ)) (w : ℕ) :
    Geometric₁ e w fun τ N => space α (E τ) (J τ) N (w * N) := by
  obtain ⟨a, ha⟩ := (eventually_all.2 fun τ => (good τ).le_hull e α w).exists
  choose B hB near using fun τ => (good τ).near e h.1 h.2.1 w
  obtain ⟨C, hC, le⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun τ => (hB τ).le)).exists
  generalize Fintype.card μ * q.natDegree + Fintype.card μ + Fintype.card κ = k at near
  refine .of_near a fun ε hε => .of_forall fun L => ?_
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt (lt_min hε one_pos) (2 * k + 1)
  rw [lt_min_iff] at small
  refine (h.exists_body hη w (L + C)).imp fun S ⟨box, hS⟩ => ⟨box, fun τ => ?_⟩
  filter_upwards [hS τ, ha τ, le τ, (tendsto_natCast_atTop_atTop.const_mul_atTop hη).eventually_ge_atTop 1] with N ⟨inside, outside⟩ ha le big
  have hd : ⌊η * N⌋₊ ≤ N := Nat.floor_le_of_le (mul_le_of_le_one_left N.cast_nonneg (by nlinarith [k.cast_nonneg (α := ℝ)]))
  refine ⟨.of_le (ha L _ fun h size van => (inside h size van).imp fun x hx => ⟨hx.1, hx.2.trans (by gcongr; linarith)⟩) (by positivity),
    (near τ N _ hd _ _ outside).mono le_rfl le_rfl (by grw [le, ← exp_add]; exact exp_le_exp.2 (by linarith)) ?_⟩
  push_cast
  grw [Nat.floor_le (by positivity), ← small.1]
  nlinarith [k.cast_nonneg (α := ℝ)]

end PCurvatureTheory.Conjugate.Geometric
