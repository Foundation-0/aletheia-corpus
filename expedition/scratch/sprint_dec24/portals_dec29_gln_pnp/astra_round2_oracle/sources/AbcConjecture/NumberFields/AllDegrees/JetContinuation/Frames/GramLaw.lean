import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.LawsStatement

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Frames
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree
open AbcFoundations.WittJets (Normal Near homFiltration)

namespace GramOf

variable {p : ℕ} [Fact p.Prime]

theorem isFrame_one (σ : Type) [Fintype σ] [DecidableEq σ] : IsFrame (1 : Matrix σ σ (Witt p)) := by
  have key : (fun α l => ((1 : Matrix σ σ (Witt p)) α l).coeff 0) = fun α => Pi.single α (1 : JetTheory.Kb p) := by
    funext α l
    by_cases h : α = l
    · subst h; simp
    · simp [Matrix.one_apply_ne h, Ne.symm h]
  unfold IsFrame
  rw [key]
  convert (Pi.basisFun (JetTheory.Kb p) σ).linearIndependent using 1
  funext α
  rw [Pi.basisFun_apply]

theorem nonpos_of_forall_le {t c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (h : ∀ ε > 0, ε ≤ 1 → t ≤ c * ε + d * ε * ε) :
    t ≤ 0 := by
  refine le_of_forall_pos_le_add fun e he => ?_
  set ε := min 1 (e / (c + d + 1))
  have hpos : 0 < ε := lt_min one_pos (div_pos he (by linarith))
  have h1 : ε ≤ 1 := min_le_left _ _
  have h2 : ε ≤ e / (c + d + 1) := min_le_right _ _
  have h3 : ε * (c + d + 1) ≤ e := (le_div_iff₀ (by linarith)).1 h2
  have h4 : d * ε * ε ≤ d * ε := by
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hd hpos.le)
    linarith
  have := h ε hpos h1
  nlinarith

theorem abs_inner_sub_le_of_dist {X : Type*} [MetricSpace X] [HCone X] [Hadamard X] (x y x' y' : X) {ε : ℝ} (hx : dist x' x ≤ ε) (hy : dist y' y ≤ ε) :
    |ip x y - ip x' y'| ≤ nrm x * ε + (nrm y + ε) * ε := by
  have first : |ip x y - ip x y'| ≤ nrm x * ε :=
    (abs_coneInner_sub_le x y y').trans (mul_le_mul_of_nonneg_left (by rwa [dist_comm]) (nrm_nonneg x))
  have hny : nrm y' ≤ nrm y + ε := by
    have := dist_triangle y' y 0
    simp only [HCone.nrm] at *
    linarith
  have second : |ip x y' - ip x' y'| ≤ (nrm y + ε) * ε := by
    rw [coneInner_comm x y', coneInner_comm x' y']
    exact (abs_coneInner_sub_le y' x x').trans
      (mul_le_mul hny (by rwa [dist_comm]) dist_nonneg ((nrm_nonneg y').trans hny))
  calc |ip x y - ip x' y'| = |(ip x y - ip x y') + (ip x y' - ip x' y')| := by ring_nf
    _ ≤ |ip x y - ip x y'| + |ip x y' - ip x' y'| := abs_add_le _ _
    _ ≤ nrm x * ε + (nrm y + ε) * ε := add_le_add first second

end GramOf

open GramOf in
theorem gramOf : GramOf := by
  intro hNL p _ _ W n ζ ξ κ _ _ hex hrule htr A σ _ _ _ _ Z w a b hZ hw
  obtain ⟨κ₁, l, hzeta⟩ := hex.zeta
  obtain ⟨E, hE, hnear⟩ := htr (I := Bool) (τ := fun _ => σ) Z w (fun _ => (1 : Matrix σ σ (Witt p)))
    (fun i => if i then a else b) hZ hw fun _ => isFrame_one σ
  have hG := hzeta.gram E a b hE
  set G := ∑ x, ∑ y, (a x : ℝ) * Heights.gram σ n κ x y * b y
  have key : ∀ ε > 0, ε ≤ 1 → |ip (ξ Z w a) (ξ Z w b) - G| ≤
      (nrm (ξ Z w a) + nrm (ξ Z w b)) * ε + 1 * ε * ε := by
    intro ε hε _
    obtain ⟨Φ, Ψ, hΦ, hΨ, _, hN⟩ := hnear ε hε
    have dist_of : ∀ c : σ × Fin n → ℝ≥0, Near (homFiltration hΦ (ξ E 1 c)) (ξ Z w c) ε →
        dist (homFiltration hΦ (ζ E c)) (ξ Z w c) ≤ ε := fun c h => by
      rw [hrule.base E c hE] at h
      exact (hNL p W.M fun _ => homFiltration hΦ (ζ E c)).2.2 _ _ ε W.mass hε.le h
    have da := dist_of a (by simpa using hN true)
    have db := dist_of b (by simpa using hN false)
    have hip : ip (homFiltration hΦ (ζ E a)) (homFiltration hΦ (ζ E b)) = G := by
      rw [FiniteLengthSystem.product_mapF]; exact hG
    have := abs_inner_sub_le_of_dist (ξ Z w a) (ξ Z w b) _ _ da db
    rw [hip] at this
    nlinarith
  have h0 := nonpos_of_forall_le (add_nonneg (nrm_nonneg _) (nrm_nonneg _)) zero_le_one key
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)

end AbcNumberFields.DegreeFree.Continued.Frames
