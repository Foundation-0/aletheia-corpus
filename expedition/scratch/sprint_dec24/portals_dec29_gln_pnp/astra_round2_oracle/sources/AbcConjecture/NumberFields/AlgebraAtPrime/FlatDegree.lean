import AbcConjecture.NumberFields.AlgebraAtPrime.KoszulMembership

noncomputable section
namespace AbcNumberFields.A
open AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality

theorem flatDeg_deg_add {p : ℕ} {ι : Type} {dep : ι → ℕ} (ω₁ ω₂ : ι → ℝ) (a : Mon dep) :
    deg p (fun l => ω₁ l + ω₂ l) a = deg p ω₁ a + deg p ω₂ a := by
  simp only [deg, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem towerIndicator_apply_nonneg {ι : Type} [DecidableEq ι] (T : Finset ι) (l : ι) : 0 ≤ towerIndicator T l := by
  unfold towerIndicator; split_ifs <;> norm_num

theorem flatDeg_le {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {Q : O K dep} {ω : ι → ℝ} {γ : ℝ}
    (h : Q ∈ weightedDegreeLE p dep K ω γ) {a : Mon dep} (ha : a ∈ Q.support) : deg p ω a ≤ γ := h ha

theorem flatDeg_arith (r s l T : ℕ) (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l) :
    T * (l + s) + T * (l + s) + T * (l + 2 * s * r) + T * (l + 2 * s * r) ≤ (r + 1) * (2 * T * (l + s)) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le hl
  have key : (2 * s + 1 + l') + 2 * s * (2 + r') ≤ (2 + r') * (2 * s + 1 + l') + (2 + r') * s := by
    ring_nf; nlinarith [Nat.zero_le (r' * s), Nat.zero_le (r' * l'), Nat.zero_le r', Nat.zero_le l']
  nlinarith [Nat.zero_le T, Nat.mul_le_mul_left (2 * T) key]

theorem flatDegree : FlatDegree := by
  intro p _ r s l m Pt hr hl h1 h2 h3 h4 h5
  constructor
  · rw [mem_dLe]
    intro a ha
    have e1 := flatDeg_le h1 ha
    have e2 := flatDeg_le h2 ha
    have e3 := flatDeg_le h3 ha
    have e4 := flatDeg_le h4 ha
    have e5 := flatDeg_le h5 ha
    have hw : ∀ y : FieldLetter r, (1 : FieldLetter r → ℝ) y ≤
        towerIndicator {FieldLetter.a0} y + towerIndicator {FieldLetter.b0} y + towerIndicator {FieldLetter.al} y + towerIndicator {FieldLetter.be} y +
          towerIndicator ({FieldLetter.a0, FieldLetter.b0, FieldLetter.al, FieldLetter.be}ᶜ) y := by
      intro y
      have n1 := towerIndicator_apply_nonneg ({FieldLetter.a0} : Finset (FieldLetter r)) y
      have n2 := towerIndicator_apply_nonneg ({FieldLetter.b0} : Finset (FieldLetter r)) y
      have n3 := towerIndicator_apply_nonneg ({FieldLetter.al} : Finset (FieldLetter r)) y
      have n4 := towerIndicator_apply_nonneg ({FieldLetter.be} : Finset (FieldLetter r)) y
      have n5 := towerIndicator_apply_nonneg ({FieldLetter.a0, FieldLetter.b0, FieldLetter.al, FieldLetter.be}ᶜ : Finset (FieldLetter r)) y
      simp only [Pi.one_apply]
      by_cases hy : y ∈ ({FieldLetter.a0, FieldLetter.b0, FieldLetter.al, FieldLetter.be} : Finset (FieldLetter r))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · have : towerIndicator ({FieldLetter.a0} : Finset (FieldLetter r)) FieldLetter.a0 = 1 := by simp [towerIndicator]
          linarith
        · have : towerIndicator ({FieldLetter.b0} : Finset (FieldLetter r)) FieldLetter.b0 = 1 := by simp [towerIndicator]
          linarith
        · have : towerIndicator ({FieldLetter.al} : Finset (FieldLetter r)) FieldLetter.al = 1 := by simp [towerIndicator]
          linarith
        · have : towerIndicator ({FieldLetter.be} : Finset (FieldLetter r)) FieldLetter.be = 1 := by simp [towerIndicator]
          linarith
      · have : towerIndicator ({FieldLetter.a0, FieldLetter.b0, FieldLetter.al, FieldLetter.be}ᶜ : Finset (FieldLetter r)) y = 1 := by
          unfold towerIndicator; rw [if_pos (Finset.mem_compl.2 hy)]
        linarith
    have hm := deg_mono (p := p) hw a
    rw [flatDeg_deg_add, flatDeg_deg_add, flatDeg_deg_add, flatDeg_deg_add] at hm
    have hA := flatDeg_arith r s l (TT m) hr hl
    have hA' : ((TT m * (l + s) : ℕ) : ℝ) + ((TT m * (l + s) : ℕ) : ℝ) + ((TT m * (l + 2 * s * r) : ℕ) : ℝ) +
        ((TT m * (l + 2 * s * r) : ℕ) : ℝ) ≤ (((r + 1) * (2 * TT m * (l + s)) : ℕ) : ℝ) := by
      exact_mod_cast hA
    linarith
  · rw [mem_dLe]
    intro a ha
    have e1 := flatDeg_le h1 ha
    have e2 := flatDeg_le h2 ha
    have hw : ∀ y : FieldLetter r, towerIndicator ({FieldLetter.a0, FieldLetter.b0} : Finset (FieldLetter r)) y ≤ towerIndicator {FieldLetter.a0} y + towerIndicator {FieldLetter.b0} y := by
      intro y
      have n1 := towerIndicator_apply_nonneg ({FieldLetter.a0} : Finset (FieldLetter r)) y
      have n2 := towerIndicator_apply_nonneg ({FieldLetter.b0} : Finset (FieldLetter r)) y
      by_cases hy : y ∈ ({FieldLetter.a0, FieldLetter.b0} : Finset (FieldLetter r))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · have : towerIndicator ({FieldLetter.a0} : Finset (FieldLetter r)) FieldLetter.a0 = 1 := by simp [towerIndicator]
          have : towerIndicator ({FieldLetter.a0, FieldLetter.b0} : Finset (FieldLetter r)) FieldLetter.a0 = 1 := by simp [towerIndicator]
          linarith
        · have : towerIndicator ({FieldLetter.b0} : Finset (FieldLetter r)) FieldLetter.b0 = 1 := by simp [towerIndicator]
          have : towerIndicator ({FieldLetter.a0, FieldLetter.b0} : Finset (FieldLetter r)) FieldLetter.b0 = 1 := by simp [towerIndicator]
          linarith
      · have : towerIndicator ({FieldLetter.a0, FieldLetter.b0} : Finset (FieldLetter r)) y = 0 := by
          unfold towerIndicator; rw [if_neg hy]
        linarith
    have hm := deg_mono (p := p) hw a
    rw [flatDeg_deg_add] at hm
    have hA' : ((TT m * (l + s) : ℕ) : ℝ) + ((TT m * (l + s) : ℕ) : ℝ) = ((2 * TT m * (l + s) : ℕ) : ℝ) := by
      push_cast; ring
    linarith

end AbcNumberFields.A
