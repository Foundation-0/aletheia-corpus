import ZilberPink.Siegel.PointCounting.Statement

set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.Count.RankOneSimplicialCones
open Matrix

variable {g : ℕ}

def r1 (z : Fin g → ℤ) : Matrix (Fin g) (Fin g) ℝ := Matrix.of fun a b => (z a : ℝ) * (z b : ℝ)

def cone (g : ℕ) (B : ℝ) : AddSubmonoid (Matrix (Fin g) (Fin g) ℝ) :=
  AddSubmonoid.closure {Y | ∃ (t : ℝ) (z : Fin g → ℤ), 0 ≤ t ∧ (∀ a, |(z a : ℝ)| ≤ B) ∧ Y = t • r1 z}

theorem cone_mono {B B' : ℝ} (h : B ≤ B') : cone g B ≤ cone g B' :=
  AddSubmonoid.closure_mono fun _ ⟨t, z, h1, h2, h3⟩ => ⟨t, z, h1, fun a => (h2 a).trans h, h3⟩

theorem q_vec (l m : Fin g → ℝ) : m ⬝ᵥ vecMulVec l l *ᵥ m = (l ⬝ᵥ m) ^ 2 := by
  simp only [dotProduct, mulVec, vecMulVec_apply, sq, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem ident (A : ℝ) (ν : ℕ) (hν0 : (0 : ℝ) < ν) (l e : Fin g → ℝ) (z : Fin g → ℤ)
    (hz : ∀ a, (z a : ℝ) = ν * (l a - e a)) (Y Y' : Matrix (Fin g) (Fin g) ℝ)
    (hY' : ∀ a b, Y' a b = Y a b - A * (l a * l b) + A * (e a * e b) -
      A * (if a = b then e a else 0)) :
    Y = (A * (1 - ∑ a, e a) / ν ^ 2) • r1 z +
      ∑ j, (A * e j / ν ^ 2) • r1 (z + Pi.single j (ν : ℤ)) + Y' := by
  ext a b
  have h1 : ∀ j, ((A * e j / ν ^ 2) • r1 (z + Pi.single j (ν : ℤ))) a b =
      A * (l a - e a) * (l b - e b) * e j + (if a = j then A * e j * (l b - e b) else 0) +
        (if b = j then A * e j * (l a - e a) else 0) +
        (if a = j then A * (if a = b then e a else 0) else 0) := by
    intro j
    simp only [r1, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Pi.add_apply, Int.cast_add,
      hz, Pi.single_apply]
    by_cases h1 : a = j <;> by_cases h2 : b = j
    · subst h1
      subst h2
      simp only [if_true, Int.cast_natCast]
      field_simp
      ring
    · subst h1
      simp only [if_true, if_neg h2, if_neg (Ne.symm h2), Int.cast_natCast, Int.cast_zero]
      field_simp
      ring
    · subst h2
      simp only [if_true, if_neg h1, Int.cast_natCast, Int.cast_zero]
      field_simp
      ring
    · simp only [if_neg h1, if_neg h2, Int.cast_zero]
      field_simp
      ring
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.sum_apply, hY']
  simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    ← Finset.mul_sum]
  simp only [r1, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hz]
  field_simp
  ring

theorem cone_main (n : ℕ) : ∀ c C : ℝ, 0 < c → ∃ B : ℝ, ∀ (I : Finset (Fin g)) (y : Fin g → ℝ)
    (Y : Matrix (Fin g) (Fin g) ℝ), I.card = n → (∀ a, 0 < y a) → (∀ a b, Y a b = Y b a) →
    (∀ a b, a ∉ I → Y a b = 0) → (∀ a ∈ I, ∀ b, |Y a b| ≤ C * y a) →
    (∀ m : Fin g → ℝ, c * ∑ a ∈ I, y a * m a ^ 2 ≤ m ⬝ᵥ Y *ᵥ m) → Y ∈ cone g B := by
  induction n with
  | zero =>
    intro c C _
    refine ⟨0, fun I y Y hI _ _ h0 _ _ => ?_⟩
    rw [Finset.card_eq_zero] at hI
    have : Y = 0 := by
      ext a b
      exact h0 a b (by simp [hI])
    rw [this]
    exact zero_mem _
  | succ n ih =>
    intro c C hc
    obtain ⟨B, hB⟩ := ih (c / 2) (C + C * (C / c) ^ 2 + 2 * C) (by linarith)
    obtain ⟨ν, hν⟩ := exists_nat_gt (g + 2 * |C| / c + 1)
    have hq0 : 0 ≤ 2 * |C| / c := by positivity
    have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    have hν1 : (1 : ℝ) ≤ ν := by linarith
    have hν0 : (0 : ℝ) < ν := by linarith
    refine ⟨max B (ν * (C / c + 2)), fun I y Y hI hy hs h0 hb hq => ?_⟩
    obtain ⟨i, hi, hmin⟩ := I.exists_min_image y (Finset.card_pos.1 (by omega))
    set A := Y i i with hA
    have hA1 : c * y i ≤ A := by
      have h1 := hq (Pi.single i 1)
      rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (fun h => absurd hi h)] at h1
      simpa using h1
    have hA0 : 0 < A := lt_of_lt_of_le (mul_pos hc (hy i)) hA1
    have hA2 : A ≤ C * y i := (le_abs_self _).trans (hb i hi i)
    have hC : 0 < C := by
      by_contra h
      nlinarith [hy i]
    let l : Fin g → ℝ := fun a => Y i a / A
    have hl : ∀ a, |l a| ≤ C / c := fun a => by
      rw [abs_div, abs_of_pos hA0, div_le_div_iff₀ hA0 hc]
      nlinarith [hb i hi a]
    have hlA : ∀ a, Y i a = A * l a := fun a => by simp only [l]; field_simp
    have hli : l i = 1 := div_self hA0.ne'
    have hl0 : ∀ a, a ∉ I → l a = 0 := fun a ha => by simp [l, hs i a, h0 a i ha]
    let z : Fin g → ℤ := fun a => ⌊ν * l a⌋
    let e : Fin g → ℝ := fun a => l a - z a / ν
    have hz : ∀ a, (z a : ℝ) = ν * (l a - e a) := fun a => by simp only [e]; field_simp; ring
    have he0 : ∀ a, 0 ≤ e a := fun a => by
      have h1 : (z a : ℝ) ≤ ν * l a := Int.floor_le _
      rw [hz] at h1
      nlinarith
    have he1 : ∀ a, ν * e a ≤ 1 := fun a => by
      have h1 : ν * l a < (z a : ℝ) + 1 := Int.lt_floor_add_one _
      rw [hz] at h1
      nlinarith
    have he2 : ∀ a, e a ≤ 1 := fun a => by nlinarith [he1 a, he0 a]
    have heI : ∀ a, a ∉ I.erase i → e a = 0 := by
      intro a ha
      by_cases h : a = i
      · subst h
        simp [e, z, hli, hν0.ne']
      · have : a ∉ I := fun h' => ha (Finset.mem_erase.2 ⟨h, h'⟩)
        simp [e, z, hl0 a this]
    have hes : ∑ a, e a ≤ 1 := by
      have h1 : ν * ∑ a, e a ≤ g := by
        rw [Finset.mul_sum]
        calc ∑ a, ν * e a ≤ ∑ _a : Fin g, (1 : ℝ) := Finset.sum_le_sum fun a _ => he1 a
          _ = g := by simp
      by_contra h
      nlinarith
    have hzb : ∀ a, |(z a : ℝ)| ≤ ν * (C / c + 1) := fun a => by
      rw [hz, abs_mul, abs_of_pos hν0]
      refine mul_le_mul_of_nonneg_left ?_ hν0.le
      have := abs_le.1 (hl a)
      rw [abs_le]
      constructor <;> linarith [he0 a, he2 a]
    clear_value l z e
    let Y' : Matrix (Fin g) (Fin g) ℝ := Y - A • vecMulVec l l + A • vecMulVec e e - A • diagonal e
    have hY' : ∀ a b, Y' a b = Y a b - A * (l a * l b) + A * (e a * e b) -
        A * (if a = b then e a else 0) := fun a b => by
      simp [Y', vecMulVec_apply, diagonal_apply]
    have hid : Y = (A * (1 - ∑ a, e a) / ν ^ 2) • r1 z +
        ∑ j, (A * e j / ν ^ 2) • r1 (z + Pi.single j (ν : ℤ)) + Y' := by
      exact ident A ν hν0 l e z hz Y Y' hY'
    have hmem : Y' ∈ cone g B := by
      refine hB (I.erase i) y Y' (by rw [Finset.card_erase_of_mem hi]; omega) hy ?_ ?_ ?_ ?_
      · intro a b
        rw [hY', hY', hs a b]
        by_cases h : a = b
        · subst h
          rfl
        · rw [if_neg h, if_neg (Ne.symm h)]
          ring
      · intro a b ha
        rw [hY', heI a ha]
        by_cases h : a = i
        · subst h
          simp [hlA b, hli]
        · have : a ∉ I := fun h' => ha (Finset.mem_erase.2 ⟨h, h'⟩)
          simp [h0 a b this, hl0 a this]
      · intro a ha b
        have haI := Finset.mem_of_mem_erase ha
        have h1 : A ≤ C * y a := hA2.trans (mul_le_mul_of_nonneg_left (hmin a haI) hC.le)
        have h2 : |l a * l b| ≤ (C / c) ^ 2 := by
          rw [abs_mul, sq]
          exact mul_le_mul (hl a) (hl b) (abs_nonneg _) (by positivity)
        have h3 : |A * (l a * l b)| ≤ C * y a * (C / c) ^ 2 := by
          rw [abs_mul, abs_of_pos hA0]
          exact mul_le_mul h1 h2 (abs_nonneg _) (by linarith)
        have h4 : 0 ≤ A * (e a * e b) := mul_nonneg hA0.le (mul_nonneg (he0 a) (he0 b))
        have h5 : A * (e a * e b) ≤ A :=
          mul_le_of_le_one_right hA0.le (mul_le_one₀ (he2 a) (he0 b) (he2 b))
        have h6 : 0 ≤ A * (if a = b then e a else 0) ∧ A * (if a = b then e a else 0) ≤ A := by
          split_ifs
          · exact ⟨mul_nonneg hA0.le (he0 a), mul_le_of_le_one_right hA0.le (he2 a)⟩
          · simp [hA0.le]
        have h7 := abs_le.1 (hb a haI b)
        have h8 := abs_le.1 h3
        rw [hY', abs_le]
        constructor <;> linarith [h6.1, h6.2, h7.1, h7.2, h8.1, h8.2]
      · intro m
        set s := l ⬝ᵥ m with hsd
        have h1 := hq (m - s • Pi.single i 1)
        have r1' : (Pi.single i (1 : ℝ) : Fin g → ℝ) ⬝ᵥ Y *ᵥ m = A * s := by
          rw [single_dotProduct, one_mul]
          simp only [hsd, mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by rw [hlA b]; ring
        have r2 : m ⬝ᵥ Y *ᵥ (Pi.single i (1 : ℝ) : Fin g → ℝ) = A * s := by
          have : Y *ᵥ (Pi.single i (1 : ℝ) : Fin g → ℝ) = fun a => A * l a := by
            funext a
            simp [hs a i, hlA a]
          simp only [this, hsd, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
        have r3 : (Pi.single i (1 : ℝ) : Fin g → ℝ) ⬝ᵥ Y *ᵥ (Pi.single i (1 : ℝ) : Fin g → ℝ) = A := by
          simp [hA]
        simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
          dotProduct_smul, smul_eq_mul, r1', r2, r3] at h1
        have h2 : ∑ a ∈ I.erase i, y a * m a ^ 2 ≤
            ∑ a ∈ I, y a * (m - s • (Pi.single i (1 : ℝ) : Fin g → ℝ)) a ^ 2 := by
          rw [← Finset.add_sum_erase I _ hi]
          refine le_add_of_nonneg_of_le (mul_nonneg (hy i).le (sq_nonneg _)) (le_of_eq ?_)
          refine Finset.sum_congr rfl fun a ha => ?_
          simp [Finset.ne_of_mem_erase ha]
        have h3 : A * (m ⬝ᵥ diagonal e *ᵥ m) ≤ c / 2 * ∑ a ∈ I.erase i, y a * m a ^ 2 := by
          have : m ⬝ᵥ diagonal e *ᵥ m = ∑ a ∈ I.erase i, e a * m a ^ 2 := by
            rw [Finset.sum_subset (Finset.subset_univ _) (fun a _ ha => by simp [heI a ha])]
            simp only [dotProduct, mulVec_diagonal]
            exact Finset.sum_congr rfl fun a _ => by ring
          rw [this, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun a ha => ?_
          have h4 : A ≤ C * y a :=
            hA2.trans (mul_le_mul_of_nonneg_left (hmin a (Finset.mem_of_mem_erase ha)) hC.le)
          have h5 : 2 * C ≤ ν * c := by
            rw [abs_of_pos hC] at hν
            have : 2 * C / c ≤ ν := by linarith
            rwa [div_le_iff₀ hc] at this
          have h6 : C * e a ≤ c / 2 := by nlinarith [he1 a, he0 a]
          have h7 : A * e a ≤ c / 2 * y a := by nlinarith [he0 a, hy a]
          nlinarith [sq_nonneg (m a)]
        simp only [Y', sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub, dotProduct_add,
          dotProduct_smul, smul_eq_mul, q_vec, ← hsd]
        nlinarith [mul_le_mul_of_nonneg_left h2 hc.le, mul_nonneg hA0.le (sq_nonneg (e ⬝ᵥ m))]
    rw [hid]
    refine add_mem (add_mem ?_ (sum_mem fun j _ => ?_)) (cone_mono (le_max_left _ _) hmem)
    · refine AddSubmonoid.subset_closure ⟨_, _, ?_, fun a => ?_, rfl⟩
      · exact div_nonneg (mul_nonneg hA0.le (by linarith)) (sq_nonneg _)
      · exact (hzb a).trans (le_max_of_le_right (by linarith))
    · refine AddSubmonoid.subset_closure ⟨_, _, ?_, fun a => le_max_of_le_right ?_, rfl⟩
      · exact div_nonneg (mul_nonneg hA0.le (he0 j)) (sq_nonneg _)
      · have h1 := abs_le.1 (hzb a)
        simp only [Pi.add_apply, Int.cast_add, Pi.single_apply]
        rw [abs_le]
        split_ifs <;> push_cast <;> constructor <;> linarith [h1.1, h1.2]

theorem caratheodory_cone {ι V : Type} [DecidableEq ι] [AddCommGroup V] [Module ℝ V] (v : ι → V) (s : Finset ι) :
    ∀ y : ι → ℝ, (∀ i ∈ s, 0 ≤ y i) → ∃ (s' : Finset ι) (y' : ι → ℝ), s' ⊆ s ∧
      LinearIndepOn ℝ v s' ∧ (∀ i ∈ s', 0 ≤ y' i) ∧ ∑ i ∈ s', y' i • v i = ∑ i ∈ s, y i • v i := by
  induction s using Finset.strongInduction with
  | H s ih =>
    intro y hy
    by_cases h : LinearIndepOn ℝ v s
    · exact ⟨s, y, subset_rfl, h, hy, rfl⟩
    obtain ⟨f, hf, i, hi, hfi⟩ : ∃ f : ι → ℝ, ∑ i ∈ s, f i • v i = 0 ∧ ∃ i ∈ s, 0 < f i := by
      obtain ⟨f, hf, i, hi, hfi⟩ := not_linearIndepOn_finset_iff.1 h
      rcases lt_or_gt_of_ne hfi with h' | h'
      · exact ⟨fun i => -f i, by simp [hf], i, hi, by linarith⟩
      · exact ⟨f, hf, i, hi, h'⟩
    obtain ⟨j, hj, hmin⟩ := (s.filter fun i => 0 < f i).exists_min_image (fun i => y i / f i)
      ⟨i, Finset.mem_filter.2 ⟨hi, hfi⟩⟩
    obtain ⟨hjs, hfj⟩ := Finset.mem_filter.1 hj
    have ht : 0 ≤ y j / f j := div_nonneg (hy j hjs) hfj.le
    obtain ⟨s', y', h1, h2, h3, h4⟩ := ih (s.erase j) (Finset.erase_ssubset hjs)
      (fun i => y i - y j / f j * f i) (fun k hk => by
        have hks := Finset.mem_of_mem_erase hk
        by_cases hk0 : 0 < f k
        · have := hmin k (Finset.mem_filter.2 ⟨hks, hk0⟩)
          rw [le_div_iff₀ hk0] at this
          linarith
        · nlinarith [hy k hks])
    refine ⟨s', y', h1.trans (Finset.erase_subset _ _), h2, h3, ?_⟩
    rw [h4, Finset.sum_erase s (by rw [div_mul_cancel₀ _ hfj.ne', sub_self, zero_smul])]
    simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hf, smul_zero, sub_zero]

theorem cone_sum {B : ℝ} (W : Finset (Fin g → ℤ)) (hW : ∀ z : Fin g → ℤ, (∀ a, |(z a : ℝ)| ≤ B) → z ∈ W)
    {Y : Matrix (Fin g) (Fin g) ℝ} (h : Y ∈ cone g B) :
    ∃ y : (Fin g → ℤ) → ℝ, (∀ z, 0 ≤ y z) ∧ ∑ z ∈ W, y z • r1 z = Y := by
  induction h using AddSubmonoid.closure_induction with
  | mem Y hY =>
    obtain ⟨t, z, h1, h2, rfl⟩ := hY
    refine ⟨fun z' => if z = z' then t else 0, fun z' => by dsimp only; split_ifs <;> simp [h1], ?_⟩
    simp [ite_smul, hW z h2]
  | zero => exact ⟨0, fun _ => le_rfl, by simp⟩
  | add Y Y' _ _ h1 h2 =>
    obtain ⟨y, a1, rfl⟩ := h1
    obtain ⟨y', a2, rfl⟩ := h2
    exact ⟨y + y', fun z => add_nonneg (a1 z) (a2 z), by simp [add_smul, Finset.sum_add_distrib]⟩

theorem tau_re {K : ℕ} (w : Fin K → Fin g → ℤ) (ζ : Fin K → ℂ) (a b : Fin g) :
    (tau w ζ a b).re = (∑ j, (ζ j).re • r1 (w j)) a b := by
  simp [tau, r1, Matrix.sum_apply]

theorem tau_im {K : ℕ} (w : Fin K → Fin g → ℤ) (ζ : Fin K → ℂ) (a b : Fin g) :
    (tau w ζ a b).im = (∑ j, (ζ j).im • r1 (w j)) a b := by
  simp [tau, r1, Matrix.sum_apply]

theorem tau_inj {K : ℕ} (w : Fin K → Fin g → ℤ) (h : LinearIndependent ℝ fun j => r1 (w j)) :
    Function.Injective (tau w) := by
  intro ζ ζ' e
  have h1 := Fintype.linearIndependent_iffₛ.1 h (fun j => (ζ j).re) (fun j => (ζ' j).re) (by
    ext a b
    rw [← tau_re, ← tau_re, e])
  have h2 := Fintype.linearIndependent_iffₛ.1 h (fun j => (ζ j).im) (fun j => (ζ' j).im) (by
    ext a b
    rw [← tau_im, ← tau_im, e])
  funext j
  exact Complex.ext (h1 j) (h2 j)

def sy (a b : Fin g) : Matrix (Fin g) (Fin g) ℝ :=
  r1 (Pi.single a 1 + Pi.single b 1) - r1 (Pi.single a 1) - r1 (Pi.single b 1)

theorem sum_smul_sy (X : Matrix (Fin g) (Fin g) ℝ) (hX : ∀ a b, X a b = X b a) :
    ∑ a, ∑ b, (X a b / 2) • sy a b = X := by
  ext p q
  have : ∀ a b, ((X a b / 2) • sy a b) p q = (if q = b then if p = a then X a b / 2 else 0 else 0) +
      (if p = b then if q = a then X a b / 2 else 0 else 0) := by
    intro a b
    simp only [sy, r1, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, Pi.add_apply,
      Pi.single_apply, smul_eq_mul]
    split_ifs <;> push_cast <;> ring
  simp only [Matrix.sum_apply, this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  rw [hX q p]
  ring

end SiegelZilberPink.Count.RankOneSimplicialCones

namespace SiegelZilberPink.Count
open Matrix RankOneSimplicialCones

theorem simplicialConeCover_holds : RankOneConesCoverForms := by
  intro g N c C hN hc
  classical
  obtain ⟨B, hB⟩ := cone_main (g := g) g c C hc
  obtain ⟨k, hk⟩ := exists_nat_gt (max B 2)
  let W : Finset (Fin g → ℤ) := Finset.Icc (fun _ => -(k : ℤ)) (fun _ => (k : ℤ))
  have hW : ∀ z : Fin g → ℤ, (∀ a, |(z a : ℝ)| ≤ max B 2) → z ∈ W := by
    intro z hz
    have h1 : ∀ a, |z a| ≤ k := fun a => by exact_mod_cast (hz a).trans hk.le
    exact Finset.mem_Icc.2 ⟨fun a => (abs_le.1 (h1 a)).1, fun a => (abs_le.1 (h1 a)).2⟩
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  let v : (Fin g → ℤ) → Matrix (Fin g) (Fin g) ℝ := fun z => r1 ((N : ℤ) • z)
  have hv : ∀ z, r1 z = ((N : ℝ) ^ 2)⁻¹ • v z := by
    intro z
    ext a b
    simp only [v, r1, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Int.cast_mul,
      Int.cast_natCast]
    field_simp
  let 𝒞 : Finset (Finset (Fin g → ℤ)) := W.powerset.filter fun s : Finset (Fin g → ℤ) =>
    LinearIndepOn ℝ v (s : Set (Fin g → ℤ)) ∧
    v '' W ⊆ Submodule.span ℝ (v '' s)
  let e := 𝒞.equivFin
  let u : ∀ i : Fin 𝒞.card, Fin (e.symm i).1.card → Fin g → ℤ :=
    fun i j => ((e.symm i).1.equivFin.symm j).1
  have hsum : ∀ i (y : (Fin g → ℤ) → ℝ), ∑ j, y (u i j) • v (u i j) = ∑ z ∈ (e.symm i).1, y z • v z := by
    intro i y
    rw [← Finset.sum_coe_sort (e.symm i).1]
    exact Equiv.sum_comp (e.symm i).1.equivFin.symm (fun z => y z.1 • v z.1)
  have hx : ∀ i a b, ∃ x : (Fin g → ℤ) → ℝ, ∑ j, x (u i j) • v (u i j) = sy a b := by
    intro i a b
    have hsp := (Finset.mem_filter.1 (e.symm i).2).2.2
    have hm : ∀ z : Fin g → ℤ, (∀ a, |(z a : ℝ)| ≤ 2) →
        r1 z ∈ Submodule.span ℝ (v '' (e.symm i).1) := by
      intro z hz
      rw [hv]
      exact Submodule.smul_mem _ _ (hsp ⟨z, hW z fun a => le_max_of_le_right (hz a), rfl⟩)
    have : sy a b ∈ Submodule.span ℝ (v '' (e.symm i).1) := by
      refine sub_mem (sub_mem (hm _ fun p => ?_) (hm _ fun p => ?_)) (hm _ fun p => ?_) <;>
        simp only [Pi.add_apply, Pi.single_apply] <;> split_ifs <;> norm_num
    obtain ⟨x, hx⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).1 this
    exact ⟨x, by rw [hsum, hx]⟩
  choose x hx using hx
  refine ⟨𝒞.card, fun i => (e.symm i).1.card, fun i j => (N : ℤ) • u i j,
    ∑ i, ∑ j, ∑ a, ∑ b, |x i a b (u i j)|, fun i j a => ⟨u i j a, rfl⟩, fun i => tau_inj _ ?_, ?_⟩
  · have h1 : LinearIndependent ℝ fun z : (e.symm i).1 => v z.1 :=
      (Finset.mem_filter.1 (e.symm i).2).2.1
    exact h1.comp _ (e.symm i).1.equivFin.symm.injective
  intro τ y hτ hy h1 h2 h3
  have hsym : ∀ a b, τ a b = τ b a := fun a b => (hτ.apply a b).symm
  obtain ⟨t, ht, hY⟩ := cone_sum W hW (cone_mono (le_max_left B 2) (hB Finset.univ y (τ.map Complex.im)
    (by simp) hy (fun a b => by simp [hsym a b]) (fun a b h => absurd (Finset.mem_univ a) h)
    (fun a _ b => h1 a b) (fun m => (h3 m).trans_eq (by
      simp only [dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum, mul_assoc]))))
  obtain ⟨s, t', a1, a2, a3, a4⟩ := caratheodory_cone v W (fun z => t z * ((N : ℝ) ^ 2)⁻¹)
    (fun z _ => mul_nonneg (ht z) (by positivity))
  obtain ⟨b, b1, b2, b3, b4⟩ := exists_linearIndepOn_extension a2 (Finset.coe_subset.2 a1)
  obtain ⟨b, rfl⟩ := (W.finite_toSet.subset b1).exists_finset_coe
  have hb : b ∈ 𝒞 := Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.coe_subset.1 b1), b4, b3⟩
  obtain ⟨i, hi⟩ : ∃ i, (e.symm i).1 = b := ⟨e ⟨b, hb⟩, by simp⟩
  let t'' : (Fin g → ℤ) → ℝ := fun z => if z ∈ s then t' z else 0
  refine ⟨i, fun j => ⟨∑ a, ∑ b, (τ a b).re / 2 * x i a b (u i j), t'' (u i j)⟩, ?_, fun j => ⟨?_, ?_⟩⟩
  · ext p q
    apply Complex.ext
    · rw [tau_re]
      have := sum_smul_sy (τ.map Complex.re) (fun a b => by simp [hsym a b])
      refine Eq.trans (congrFun (congrFun ?_ p) q) (congrFun (congrFun this p) q)
      simp only [← hx i, Finset.smul_sum, Finset.sum_smul, smul_smul, Matrix.map_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    · rw [tau_im]
      refine Eq.trans (congrFun (congrFun ?_ p) q) (congrFun (congrFun hY p) q)
      refine (hsum i t'').trans ?_
      rw [hi, ← Finset.sum_subset (Finset.coe_subset.1 b2) (fun z _ hz => by simp [t'', hz]),
        Finset.sum_congr rfl (fun z hz => by simp only [t'', if_pos hz]; rfl), a4]
      exact Finset.sum_congr rfl fun z _ => by rw [hv z, smul_smul]
  · show 0 ≤ t'' (u i j)
    simp only [t'']
    split_ifs with h
    · exact a3 _ h
    · exact le_rfl
  · show |∑ a, ∑ b, (τ a b).re / 2 * x i a b (u i j)| ≤ _
    calc _ ≤ ∑ a, ∑ b, |x i a b (u i j)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
          rw [abs_mul, abs_div, abs_two]
          exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [h2 a b])
      _ ≤ ∑ j, ∑ a, ∑ b, |x i a b (u i j)| := Finset.single_le_sum
          (f := fun j => ∑ a, ∑ b, |x i a b (u i j)|) (fun _ _ => by positivity) (Finset.mem_univ j)
      _ ≤ _ := Finset.single_le_sum (f := fun i => ∑ j, ∑ a, ∑ b, |x i a b (u i j)|)
          (fun _ _ => by positivity) (Finset.mem_univ i)

end SiegelZilberPink.Count
