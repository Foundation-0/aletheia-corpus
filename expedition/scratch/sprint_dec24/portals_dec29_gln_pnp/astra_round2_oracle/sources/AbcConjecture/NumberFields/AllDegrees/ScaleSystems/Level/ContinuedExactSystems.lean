import AbcConjecture.NumberFields.AllDegrees.SlopeLawStatements

open scoped NNReal
namespace AbcNumberFields.DegreeFree
open AbcFoundations AbcFoundations.Heights AbcFoundations.WittJets AbcFoundations.WittJets.ExactSetup
open AbcNumberFields.E.FreeScale (eta lamOf Tiled)
open AbcFoundations.Heights.LiftSum (windows)

theorem exists_beside_continued {p : ℕ} [Fact p.Prime] [NeZero p] {W : JetTheory.ResData p} {n : ℕ}
    {η : ℝ} {Λ : Finset ℝ} {𝒥 : JetTheory.Jets W n η Λ} (h : HasContinued 𝒥) (hη : 0 ≤ η)
    (ne : Λ.Nonempty) (sub : ∀ l ∈ Λ, JetTheory.win η l ⊆ WittJets.WindowInterval p)
    (card : Λ.card * JetTheory.wd η ≤ 2) {lam : ℝ≥0} (hl : ∀ l ∈ Λ, JetTheory.hi η l ≤ lam) :
    ∃ (ζ' : Comb W n) (ξ : CombOver W n),
      Beside η Λ lam ζ' (tile 𝒥) ∧ Continued ζ' ξ (windowFirstMoment η Λ) lam := by
  obtain ⟨ζ', ξ, isZeta, cont, near⟩ := h ne sub lam hl
  refine ⟨ζ', ξ, ⟨isZeta, cont.exact, fun E a hE =>
    le_of_sq_le_sq ((near E a hE).trans ?_) (by positivity)⟩, cont⟩
  calc _ ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * 2) := by gcongr
    _ = _ := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring

private theorem Continued.congr {p : ℕ} [Fact p.Prime] [NeZero p] {W : JetTheory.ResData p} {n : ℕ}
    {κ : ℝ} {lam : ℝ≥0} {ζ ζ' : Comb W n} {ξ ξ' : CombOver W n} (h : Continued ζ ξ κ lam)
    (hζ : @ζ' = @ζ) (hξ : @ξ' = @ξ) : Continued ζ' ξ' κ lam := by
  subst hζ hξ
  exact h

theorem exists_tiled_continued {A : Arith} {d : Degree A} {n : ℕ} {J t : ℝ} {b C : ℕ} {θ : ℝ}
    (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hb : 3 ≤ b) (ht : 3 ≤ t) (small : 3 * eta t < 1 - θ)
    (range : t ^ b ≤ J) (hJ : 2 ≤ J)
    (jets : AbcNumberFields.LiftsT.LiftsAt d (fun p _ _ _ 𝒥 => HasContinued (p := p) 𝒥) n 10 2 b C J t) :
    ∃ (ζ ζ' : ∀ P : Nat.Primes, Comb (p := P) (A.res P) n)
      (ξ : ∀ P : Nat.Primes, CombOver (p := P) (A.res P) n),
      Tiled d b C J t (windows θ (eta t) (t ^ b)) ζ ∧
      ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        Beside (eta t) (windows θ (eta t) (t ^ b)) (lamOf b t) (ζ' P) (ζ P) ∧
        Continued (ζ' P) (ξ P) (windowFirstMoment (eta t) (windows θ (eta t) (t ^ b))) (lamOf b t) := by
  set Λ := windows θ (eta t) (t ^ b)
  obtain ⟨hη, hη'⟩ := AbcNumberFields.E.FreeScale.eta_mem ht
  have hL : 0 < t ^ b := by positivity
  have hmem := LiftSum.windows_mem h0 h1 hη hη' hL
  have hpos : ∀ l ∈ Λ, 0 < l := fun l hl => (half_pos hL).trans_le (hmem l hl).1
  obtain ⟨𝒥, hKN, lifts⟩ := jets Λ
    (fun l hl => ⟨(hmem l hl).1,
      le_trans (le_mul_of_one_le_right (hpos l hl).le (by linarith)) (hmem l hl).2⟩)
    (LiftSum.windows_disjoint h0 hη hη' hL)
  have hlow : 27 ≤ t ^ b :=
    le_trans (by norm_num)
      ((pow_le_pow_left₀ (by norm_num) ht 3).trans (pow_le_pow_right₀ (by linarith) hb))
  have hhigh : 2 * t ^ b ≤ J ^ 10 := by
    nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ J) (by norm_num : 2 ≤ 10)]
  let InRange (P : Nat.Primes) : Prop := J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10
  choose ζ' ξ hbeside hcont using fun (P : Nat.Primes) (h : InRange P) =>
    exists_beside_continued (hKN P h.1 h.2).2 hη.le (windows_nonempty h0 h1 hη hη' hL small)
      (windows_subset h0 h1 hη hη' hlow (hhigh.trans h.1)) (windows_card_wd h0 h1 hη hη')
      (lam := lamOf b t) fun l hl => (hmem l hl).2.trans AbcNumberFields.E.FreeScale.le_lamOf
  refine ⟨fun P => if h : InRange P then tile (𝒥 P h.1 h.2) else fun _ _ => 0,
    fun P => if h : InRange P then ζ' P h else fun _ _ => 0,
    fun P => if h : InRange P then ξ P h else fun _ _ _ => 0,
    ⟨ht, fun l hl => ⟨hpos l hl, (hmem l hl).2⟩,
      (LiftSum.windows_card h0 h1 hη hη').trans_eq ?_, 𝒥,
      fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩, fun P h h' => ⟨?_, ?_⟩⟩
  · rw [eta, inv_pow, div_inv_eq_mul]
  · funext σ _
    exact dite_eq_left ⟨h, h'⟩
  · refine (hbeside P ⟨h, h'⟩).congr ?_ ?_ <;> funext σ _ <;> exact dite_eq_left ⟨h, h'⟩
  · refine (hcont P ⟨h, h'⟩).congr ?_ ?_
    · funext σ _
      exact dite_eq_left ⟨h, h'⟩
    · funext A σ _ _
      exact dite_eq_left ⟨h, h'⟩

end AbcNumberFields.DegreeFree
