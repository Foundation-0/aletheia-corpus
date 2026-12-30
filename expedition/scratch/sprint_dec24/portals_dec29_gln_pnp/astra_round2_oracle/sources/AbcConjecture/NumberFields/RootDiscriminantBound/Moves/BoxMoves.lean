import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights
open AbcNumberFields.E (IVar IsConfiguration₂ Off mvF)
open AbcNumberFields.E.Scale (app Sep)

namespace BoxMoves

variable {A : Host} {n : ℕ}

theorem fam_mono {S : Window A n} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {Z : 𝒜 → IVar}
    {p p' : ℝ} (h : S.Fam Z p) (hp : p ≤ p') : S.Fam Z p' := fun P hP =>
  (h P hP).imp fun _ hE => ⟨hE.1, hE.2.trans hp⟩

theorem offset_nonneg {r : ℕ} {x : ℝ} (hx : 0 ≤ x) (I : Finset (Fin r)) : 0 ≤ offset x I := by
  have hI : (I.card : ℝ) ≤ r := by exact_mod_cast I.card_le_univ.trans (by simp)
  unfold offset
  exact mul_nonneg (by positivity) (sub_nonneg.2 hI)

theorem offset_empty {r : ℕ} (x : ℝ) : offset x (∅ : Finset (Fin r)) = 2 * x * r := by
  simp [offset]

theorem card_prod (K : Ctx A n) (σ : Type) [Fintype σ] :
    Fintype.card (σ × K.C) = Fintype.card σ * 2 ^ K.r := by
  simp [Fintype.card_prod, Fintype.card_finset]

theorem hat_bound {K : Ctx A n} (h : K.Nums) {c : ℝ} (hc : c ≤ (K.Q : ℝ) ^ 60 * 2 ^ K.r) :
    2 * c * Real.exp (n * K.S.lP - K.zX) ≤ K.π / 4 := by
  have he := (Real.exp_pos (n * K.S.lP - K.zX)).le
  have hQ : 8 * (K.Q : ℝ) ^ 60 ≤ (K.Q : ℝ) ^ 80 := by
    linarith [h.mul_pow_le (i := 60) (j := 80) (by norm_num), h.pow_pos' 60]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  calc 2 * c * Real.exp (n * K.S.lP - K.zX) * 4 = 8 * c * Real.exp (n * K.S.lP - K.zX) := by ring
    _ ≤ 8 * ((K.Q : ℝ) ^ 60 * 2 ^ K.r) * Real.exp (n * K.S.lP - K.zX) := by gcongr
    _ = 8 * (K.Q : ℝ) ^ 60 * (2 ^ K.r * Real.exp (n * K.S.lP - K.zX)) := by ring
    _ ≤ (K.Q : ℝ) ^ 80 * (2 ^ K.r * Real.exp (n * K.S.lP - K.zX)) := by gcongr
    _ = (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.lP - K.zX) := by ring
    _ ≤ K.π := h.prob.2

theorem move_bound {K : Ctx A n} (h : K.Nums) {c : ℝ} (hc : c ≤ (K.Q : ℝ) ^ 15 * 2 ^ K.r) :
    2 * c * Real.exp (-K.zX) ≤ K.π / (K.Q : ℝ) ^ 20 := by
  have hl : (0 : ℝ) ≤ n * K.S.lP := mul_nonneg (Nat.cast_nonneg n) h.zs.2.1
  have he : Real.exp (-K.zX) ≤ Real.exp (n * K.S.lP - K.zX) := Real.exp_le_exp.2 (by linarith)
  have he0 := (Real.exp_pos (-K.zX)).le
  have hQ : 2 * (K.Q : ℝ) ^ 35 ≤ (K.Q : ℝ) ^ 80 := by
    linarith [h.mul_pow_le (i := 35) (j := 80) (by norm_num), h.pow_pos' 35]
  rw [le_div_iff₀ (h.pow_pos' 20)]
  calc 2 * c * Real.exp (-K.zX) * (K.Q : ℝ) ^ 20
        ≤ 2 * ((K.Q : ℝ) ^ 15 * 2 ^ K.r) * Real.exp (n * K.S.lP - K.zX) * (K.Q : ℝ) ^ 20 := by
          have := h.pow_pos' 20
          gcongr
    _ = 2 * (K.Q : ℝ) ^ 35 * (2 ^ K.r * Real.exp (n * K.S.lP - K.zX)) := by ring
    _ ≤ (K.Q : ℝ) ^ 80 * (2 ^ K.r * Real.exp (n * K.S.lP - K.zX)) := by gcongr
    _ = (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.lP - K.zX) := by ring
    _ ≤ K.π := h.prob.2

theorem div_pow_le {K : Ctx A n} (h : K.Nums) : K.π / (K.Q : ℝ) ^ 20 ≤ K.π / 4 :=
  div_le_div_of_nonneg_left h.prob.1.le (by norm_num)
    (by linarith [h.mul_pow_le (i := 0) (j := 20) (by norm_num)])

end BoxMoves

open BoxMoves in
theorem boxMovesOf : BoxMovesOf := by
  intro hB A n K hK
  have hfam : ∀ {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (Z : 𝒜 → IVar) (z : 𝒜 → ℝ) (i : ℕ),
      IsConfiguration₂ Z z 0 → (∀ α, K.zX ≤ z α) → Fintype.card 𝒜 ≤ K.Q ^ 60 * 2 ^ K.r → 1 ≤ i →
        K.S.Fam Z (i * K.π) ∧ K.S.Fam Z (K.π / 4) := by
    intro 𝒜 _ _ Z z i hZ hz hc hi
    have hc' : (Fintype.card 𝒜 : ℝ) ≤ (K.Q : ℝ) ^ 60 * 2 ^ K.r := by exact_mod_cast hc
    have h4 := fam_mono ((hB Z z K.zX hZ).1 K.S hz) (hat_bound hK hc')
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    refine ⟨fam_mono h4 ?_, h4⟩
    nlinarith [hK.prob.1]
  refine ⟨hfam, ?_⟩
  intro σ _ _ Z z hZ hσ
  have hx := hK.zs.2.2.2.2.2
  have hcard : ((Fintype.card (σ × K.C) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 * 2 ^ K.r := by
    rw [card_prod]
    push_cast
    gcongr
    exact_mod_cast hσ
  refine ⟨fun hz i hi => (hfam Z (K.fl z) i hZ (fun l => ?_) ?_ hi).1, ?_, ?_⟩
  · exact (hz l.1).trans (le_add_of_nonneg_right (offset_nonneg hx l.2))
  · rw [card_prod]
    exact Nat.mul_le_mul_right _
      (hσ.trans (Nat.pow_le_pow_right (by linarith [hK.Q_ge]) (by norm_num)))
  · intro α γ u hαγ hu
    have hdep : ∀ l : σ × K.C,
        DependsOn (fun v : σ × K.C → ℤ => if l.1 = α then u * v (γ, l.2) else 0)
          {l : σ × K.C | l.1 = α}ᶜ := by
      intro l v w hvw
      by_cases hl : l.1 = α
      · simp only [hl, ite_true]
        rw [hvw (γ, l.2) (by simpa using fun h => hαγ h.symm)]
      · simp [hl]
    have hzero : ∀ (v : σ × K.C → ℤ), ∀ l ∉ {l : σ × K.C | l.1 = α},
        (if l.1 = α then u * v (γ, l.2) else 0) = 0 := fun _ _ hl => ite_eq_right hl
    have hbd : ∀ v : σ × K.C → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (K.fl z β)) → ∀ l : σ × K.C,
        |((if l.1 = α then u * v (γ, l.2) else 0 : ℤ) : ℝ)| ≤ Real.exp (K.fl z l - K.zX) := by
      intro v hv l
      by_cases hl : l.1 = α
      · simp only [hl, ite_true]
        have hb := hv (γ, l.2)
        calc |((u * v (γ, l.2) : ℤ) : ℝ)| = |(u : ℝ)| * |(v (γ, l.2) : ℝ)| := by
              push_cast; exact abs_mul _ _
          _ ≤ |(u : ℝ)| * Real.exp (K.fl z (γ, l.2)) := by gcongr
          _ = |(u : ℝ)| * Real.exp (z γ + K.zX) * Real.exp (offset K.x l.2 - K.zX) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; simp only [Ctx.fl]; ring
          _ ≤ Real.exp (z α) * Real.exp (offset K.x l.2 - K.zX) := by gcongr
          _ = Real.exp (K.fl z l - K.zX) := by
              rw [← Real.exp_add]; congr 1; simp only [Ctx.fl, hl]; ring
      · simpa [hl] using (Real.exp_pos _).le
    obtain ⟨g, hg⟩ := (hB Z (K.fl z) K.zX hZ).2 {l | l.1 = α}
      (fun v l => if l.1 = α then u * v (γ, l.2) else 0) hdep hzero hbd
    refine ⟨g, ?_⟩
    have he : (fun v => v + fun l : σ × K.C => if l.1 = α then u * v (γ, l.2) else 0) =
        each (addTo α γ u) := by
      funext v ⟨a, I⟩
      by_cases hl : a = α
      · subst hl
        simp [each, addTo]
      · simp [each, addTo, hl]
    rw [he] at hg
    exact hg.trans (move_bound hK hcard)
  · intro B _ top bot c hs hc
    have hsum : ∀ (v : σ × K.C → ℤ) (l : σ × K.C) (β₀ : B), top β₀ = l.1 →
        (∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) = c β₀ l.2 * v (bot β₀, ∅) := by
      intro v l β₀ h₀
      rw [Finset.sum_eq_single β₀ (fun β _ hβ => ite_eq_right fun h => hβ (hs.1 (h.trans h₀.symm)))
        (by simp)]
      exact ite_eq_left h₀
    have hnone : ∀ (v : σ × K.C → ℤ) (l : σ × K.C), (¬∃ β, top β = l.1) →
        (∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) = 0 := fun v l h =>
      Finset.sum_eq_zero fun β _ => ite_eq_right fun hβ => h ⟨β, hβ⟩
    have hdep : ∀ l : σ × K.C, DependsOn (fun v : σ × K.C → ℤ =>
        ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0)
          {l : σ × K.C | ∃ β, top β = l.1}ᶜ := by
      intro l v w hvw
      refine Finset.sum_congr rfl fun β _ => ?_
      split_ifs
      · rw [hvw (bot β, ∅) (by simpa using fun β' => hs.2 β' β)]
      · rfl
    have hbd : ∀ v : σ × K.C → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (K.fl z β)) → ∀ l : σ × K.C,
        |((∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0 : ℤ) : ℝ)| ≤
          Real.exp (K.fl z l - K.zX) := by
      intro v hv l
      by_cases hl : ∃ β, top β = l.1
      · obtain ⟨β₀, h₀⟩ := hl
        rw [hsum v l β₀ h₀]
        have hb := hv (bot β₀, ∅)
        have hcb := hc β₀ l.2
        have hoff : offset K.x (∅ : K.C) ≤ 2 * K.x * K.r + offset K.x l.2 := by
          rw [offset_empty]; linarith [offset_nonneg hx l.2]
        calc |((c β₀ l.2 * v (bot β₀, ∅) : ℤ) : ℝ)|
              = |(c β₀ l.2 : ℝ)| * |(v (bot β₀, ∅) : ℝ)| := by push_cast; exact abs_mul _ _
          _ ≤ |(c β₀ l.2 : ℝ)| * Real.exp (K.fl z (bot β₀, ∅)) := by gcongr
          _ ≤ |(c β₀ l.2 : ℝ)| * Real.exp (z (bot β₀) + 2 * K.x * K.r + K.zX +
                (offset K.x l.2 - K.zX)) := by
              gcongr; simp only [Ctx.fl]; linarith
          _ = |(c β₀ l.2 : ℝ)| * Real.exp (z (bot β₀) + 2 * K.x * K.r + K.zX) *
                Real.exp (offset K.x l.2 - K.zX) := by rw [Real.exp_add]; ring
          _ ≤ Real.exp (z (top β₀)) * Real.exp (offset K.x l.2 - K.zX) := by gcongr
          _ = Real.exp (K.fl z l - K.zX) := by
              rw [← Real.exp_add]; congr 1; simp only [Ctx.fl, h₀]; ring
      · rw [hnone v l hl]; simpa using (Real.exp_pos _).le
    obtain ⟨g, hg⟩ := (hB Z (K.fl z) K.zX hZ).2 {l | ∃ β, top β = l.1}
      (fun v l => ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0) hdep
      (fun v l hl => hnone v l hl) hbd
    exact ⟨g, hg.trans ((move_bound hK hcard).trans (div_pow_le hK))⟩

end AbcNumberFields.DegreeFree.Layer.Bounded
