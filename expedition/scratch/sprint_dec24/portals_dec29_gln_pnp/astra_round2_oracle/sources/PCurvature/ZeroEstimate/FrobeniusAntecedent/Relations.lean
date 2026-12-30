import PCurvature.ZeroEstimate.Basic
import PCurvature.ZeroEstimate.FrobeniusAntecedent.FrameChanges

noncomputable section
namespace PCurvatureTheory.Zero.Antecedent
open Polynomial Matrix
open scoped PowerSeries
variable {κ R ι : Type*} [Field κ] [CommRing R] [Algebra κ R] [Fintype ι] [DecidableEq ι] {p d D W : ℕ} {hp : p ≠ 0}

theorem independent_iff {Z : Matrix ι ι κ⟦X⟧} : Independent Z D W ↔ ∀ h, Deg h D → PowerSeries.X ^ W ∣ (up h * Z).trace → h = 0 := by
  have e (h : Matrix ι ι κ[X]) : (up h * Z).trace = ∑ a, ∑ b, (hᵀ a b : κ⟦X⟧) * Z a b := Finset.sum_comm
  exact ⟨fun H h hd k => transpose_eq_zero.1 (H hᵀ (fun a b => hd b a) (e h ▸ k)),
    fun H h hd k => transpose_eq_zero.1 (H hᵀ (fun a b => hd b a) (by rwa [e]))⟩

theorem independent_of {Y Z E : Matrix ι ι κ⟦X⟧} {H : Matrix ι ι κ[X]} (hH : Deg H (d * p)) (H0 : H.det ≠ 0)
    (e : ex hp Z = up H * Y + (PowerSeries.X ^ (W * p) : κ⟦X⟧) • E) {D' : ℕ} (le : D + d ≤ D') (hY : Independent Y (D' * p) (W * p)) : Independent Z D W := by
  rw [independent_iff] at hY ⊢
  intro h hd k
  replace k : PowerSeries.X ^ (W * p) ∣ (ex hp (up h * Z)).trace := by
    simpa only [map_pow, PowerSeries.expand_X, ← pow_mul', trace, diag, map_sum, ex_apply] using _root_.map_dvd (PowerSeries.expand p hp) k
  rw [map_mul, ex_up, e, mul_add, ← mul_assoc, ← map_mul, Matrix.mul_smul, trace_add, trace_smul] at k
  have := congrArg (· * H.adjugate) (hY _ (((hd.expand p).mul hH).mono (by nlinarith)) ((dvd_add_left (dvd_mul_right _ _)).1 k))
  simp only [mul_assoc, mul_adjugate, Matrix.mul_smul, mul_one, zero_mul] at this
  ext a b : 1
  simpa [H0, expand_eq_zero (Nat.pos_of_ne_zero hp)] using congrFun₂ this a b

theorem moves_iff {Z Z' : Matrix ι ι κ⟦X⟧} :
    Moves Z Z' D W ↔ ∀ (g : κ[X]) (c : Matrix ι ι κ), g.natDegree ≤ D → Over Z D W ((g : κ⟦X⟧) • (Z' - Z * c.map (PowerSeries.C (R := κ)))) → g = 0 := by
  simp only [over_iff]
  exact ⟨fun H g c hg ⟨f, hf, e⟩ => H g f c hg hf e, fun H g f c hg hf e => H g c hg ⟨f, hf, e⟩⟩

theorem moves_of {Y Y' Z Z' E : Matrix ι ι κ⟦X⟧} {H : Matrix ι ι κ[X]} (hH : Deg H (d * p)) (H0 : H.det ≠ 0)
    (e : ex hp Z = up H * Y + (PowerSeries.X ^ (W * p) : κ⟦X⟧) • E) (e' : Over Y (d * p) (W * p) (ex hp Z' - up H * Y'))
    (hY : Moves Y Y' ((D + d + Fintype.card ι * d) * p) (W * p)) : Moves Z Z' D W := by
  rw [moves_iff] at hY ⊢
  obtain ⟨H', E', hH', e'⟩ := e'
  rintro g c hg ⟨f, G, hf, k⟩
  have hc : ex hp (c.map (PowerSeries.C (R := κ))) = c.map (PowerSeries.C (R := κ)) := by ext a b : 2; simp [PowerSeries.expand_C]
  replace k := congrArg (ex hp) k
  simp only [ex_smul, map_sub, map_add, map_mul, hc, ex_up, e, eq_add_of_sub_eq e', map_pow, PowerSeries.expand_X, ← pow_mul', ← Fund.coe_expand] at k
  replace hg : (expand κ p g).natDegree ≤ D * p := (natDegree_expand p _).trans_le (Nat.mul_le_mul_right p hg)
  rw [← expand_eq_zero (Nat.pos_of_ne_zero hp)]
  generalize expand κ p g = g at *
  have : Over Y (D * p + d * p) (W * p) ((g : κ⟦X⟧) • (up H * (Y' - Y * c.map (PowerSeries.C (R := κ))))) := by
    refine ⟨f.map (expand κ p) * H + (-g) • H', ex hp G + up (f.map (expand κ p)) * E - (g : κ⟦X⟧) • (E' - E * c.map (PowerSeries.C (R := κ))),
      ((hf.expand p).mul hH).add (hH'.smul (by simpa using hg)), ?_⟩
    simp only [map_add, map_mul, up_smul, Polynomial.coe_neg, mul_add, add_mul, mul_sub, mul_assoc, Matrix.mul_smul, Matrix.smul_mul,
      smul_add, smul_sub, neg_smul, map_neg, neg_mul, smul_comm (g : κ⟦X⟧) (PowerSeries.X ^ (W * p) : κ⟦X⟧)] at k ⊢
    linear_combination (norm := abel) k
  refine (mul_eq_zero.1 (hY (g * H.det) c ((natDegree_mul_le_of_le hg hH.det).trans (by nlinarith)) ?_)).resolve_right H0
  convert this.mul hH.adjugate using 1
  · ring
  · rw [Matrix.mul_smul, ← mul_assoc, ← map_mul, adjugate_mul, up_smul, map_one, Matrix.smul_mul, one_mul, smul_smul, Polynomial.coe_mul]

theorem good_of {C : ℕ} (V : Frame κ R ι C) {Y : Matrix ι ι R⟦X⟧} (Y0 : Y.map (PowerSeries.constantCoeff (R := R)) = 1) (hW : W ≠ 0)
    (h : Over Y (d * p) (W * p) (ex hp V.Z)) (ind : Independent (Y.map (termwise V.point)) ((D + d + Fintype.card ι * d) * p) (W * p))
    (moves : ∀ t : R →ₗ[κ] κ, t ≠ 0 → (∀ x y, t (x * y) = V.point x * t y + t x * V.point y) →
      Moves (Y.map (termwise V.point)) (Y.map (termwise t)) ((D + d + Fintype.card ι * d) * p) (W * p)) : V.Good D W := by
  obtain ⟨H, E, hH, e⟩ := h
  have H0 : (H.map (Polynomial.map V.point.toRingHom)).det ≠ 0 := fun h => by
    have := det_zero e (mul_ne_zero hW hp) Y0 (by rw [← V.Z_zero]; ext a b; simp)
    simpa [this] using congrArg (·.coeff 0) (((mapRingHom V.point.toRingHom).map_det H).trans h)
  have e₁ (t : R →ₗ[κ] κ) (a b n) : PowerSeries.coeff n (ex hp (V.Z.map (termwise t)) a b) =
      ∑ c, ∑ x ∈ Finset.antidiagonal n, t ((H a c).coeff x.1 * PowerSeries.coeff x.2 (Y c b)) +
        PowerSeries.coeff n (((PowerSeries.X ^ (W * p) : κ⟦X⟧) • E.map (termwise t)) a b) := by
    convert congrArg (fun Z => t (PowerSeries.coeff n (Z a b))) e using 1
    · simp [PowerSeries.coeff_expand, termwise, apply_ite t]
    · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, PowerSeries.coeff_X_pow_mul']
      simp [mul_apply, PowerSeries.coeff_mul, termwise, apply_ite t]
  have e₀ : ex hp (V.Z.map (termwise V.point)) = up (H.map (Polynomial.map V.point.toRingHom)) * Y.map (termwise V.point) +
      (PowerSeries.X ^ (W * p) : κ⟦X⟧) • E.map (termwise V.point) := by
    ext a b n
    rw [Matrix.add_apply, map_add]
    exact (e₁ V.point.toLinearMap a b n).trans (congrArg₂ _ (by simp [mul_apply, PowerSeries.coeff_mul, termwise]) rfl)
  refine ⟨independent_of (hH.map _) H0 e₀ (Nat.le_add_right _ _) ind, fun t t0 ht => moves_of (hH.map _) H0 e₀ ?_ (moves t t0 ht)⟩
  have (a b : ι) : ∃ g : κ[X], g.natDegree ≤ d * p ∧ ∀ n, g.coeff n = t ((H a b).coeff n) := by
    refine ⟨PowerSeries.trunc (d * p + 1) (termwise t (H a b)), Nat.lt_succ_iff.1 (PowerSeries.natDegree_trunc_lt _ _), fun n => ?_⟩
    rw [PowerSeries.coeff_trunc]
    split_ifs with h
    · simp [termwise]
    · rw [coeff_eq_zero_of_natDegree_lt ((hH a b).trans_lt (by omega)), map_zero]
  choose H' hH' e' using this
  refine ⟨.of H', E.map (termwise t), hH', ?_⟩
  ext a b n
  rw [Matrix.sub_apply, map_sub, e₁, Matrix.add_apply, map_add, add_sub_right_comm, add_left_inj]
  simp [mul_apply, PowerSeries.coeff_mul, termwise, e', ht, Finset.sum_add_distrib]

end PCurvatureTheory.Zero.Antecedent
