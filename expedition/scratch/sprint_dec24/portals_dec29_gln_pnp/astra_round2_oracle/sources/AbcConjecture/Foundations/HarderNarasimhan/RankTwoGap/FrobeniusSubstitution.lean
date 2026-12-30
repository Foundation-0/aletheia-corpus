module

public import AbcConjecture.Foundations.JetTheory.RankTwo.Splitting

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.RankTwoGap

section Best
variable {k : Type} [Field k] {a : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g f' g' : k[X]}

theorem two_mul_half {ι : Type} {a : ι → ℕ} (ha : ∀ v, Even (a v)) : (fun v => 2 * (a v / 2)) = a :=
  funext fun v => Nat.two_mul_div_two_of_even (ha v)

theorem exists_gap_cases (ha : ∀ v, Even (a v)) (N : Finset (OnePoint k)) :
    ∃ G : ℕ, ∀ f g : k[X], IsCoprime f g → lineGap a N f g = 2 * G ∨ lineGap a N f g ≤ -(2 * G) := by
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ := exists_splitting (fun v => a v / 2) N id id (Set.injOn_id _)
  refine ⟨G, fun f g hfg => ?_⟩
  have key := gapAt_of_split (Set.injOn_id _) hG h h' hd hfg
  rw [two_mul_half ha] at key
  by_cases e : f * y = g * x
  · exact Or.inl (key.1 e)
  · exact Or.inr (key.2 e)

theorem best_nonneg (ha : ∀ v, Even (a v)) (h : IsBest a N f g) : 0 ≤ lineGap a N f g := by
  obtain ⟨f₀, g₀, h₀, h0⟩ := exists_best a ha N
  exact h0.trans (h.2 f₀ g₀ h₀.1)

theorem isBest_of_pos (ha : ∀ v, Even (a v)) (h : IsCoprime f g) (hp : 0 < lineGap a N f g) : IsBest a N f g := by
  obtain ⟨G, hG⟩ := exists_gap_cases ha N
  refine ⟨h, fun f' g' h' => ?_⟩
  have h1 := hG f g h
  have h2 := hG f' g' h'
  omega

theorem lineVal_eq_or_le (ha : ∀ v, Even (a v)) (h : IsBest a N f g) (h' : IsCoprime f' g') :
    lineVal f g = lineVal f' g' ∨ lineGap a N f' g' ≤ -lineGap a N f g := by
  obtain ⟨G, hG⟩ := exists_gap_cases ha N
  have h0 := best_nonneg ha h
  have h1 := hG f g h.1
  have h2 := hG f' g' h'
  have h3 := h.2 f' g' h'
  by_cases hp : 0 < lineGap a N f' g'
  · exact Or.inl (lineVal_congr h.1 h' (best_unique ha h.1 h' (by omega) hp))
  · right
    omega

theorem lineVal_eq_of_pos (ha : ∀ v, Even (a v)) (h : IsBest a N f g) (h' : IsCoprime f' g')
    (hp : 0 < lineGap a N f' g') : lineVal f g = lineVal f' g' := by
  have h0 := best_nonneg ha h
  exact (lineVal_eq_or_le ha h h').resolve_right (by omega)

def topGap (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) : ℤ :=
  sSup {x | ∃ f g : k[X], IsCoprime f g ∧ lineGap a N f g = x}

theorem topGap_eq (h : IsBest a N f g) : topGap a N = lineGap a N f g := by
  refine IsGreatest.csSup_eq ⟨⟨f, g, h.1, rfl⟩, ?_⟩
  rintro _ ⟨f', g', h', rfl⟩
  exact h.2 f' g' h'

theorem topGap_lip {a' : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) (ha' : ∀ v, Even (a' v)) :
    |topGap a N - topGap a' N| ≤ ∑ v ∈ N, |(a v : ℤ) - a' v| := by
  obtain ⟨f, g, h, -⟩ := exists_best a ha N
  obtain ⟨f', g', h', -⟩ := exists_best a' ha' N
  have h1 := abs_le.1 (lineGap_lip a a' N f g)
  have h2 := abs_le.1 (lineGap_lip a a' N f' g')
  have h3 := h.2 f' g' h'.1
  have h4 := h'.2 f g h.1
  rw [topGap_eq h, topGap_eq h', abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem lineGap_le (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) :
    lineGap a N f g ≤ ∑ v ∈ N, (a v : ℤ) := by
  have h : ∑ v ∈ N, contact (a v) (id v) (id v) f g ≤ ∑ v ∈ N, (a v : ℤ) := by
    refine Finset.sum_le_sum fun v _ => ?_
    unfold contact
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  unfold lineGap gapAt
  omega
end Best

section Expand
variable {k : Type} [Field k]

theorem lineDegree_expand (q : ℕ) (f g : k[X]) : lineDegree₂ (expand k q f) (expand k q g) = q * lineDegree₂ f g := by
  simp only [lineDegree₂, natDegree_expand, mul_comm _ q, mul_max]

theorem lineVanishingForm_expand (q : ℕ) (l : OnePoint k) (f g : k[X]) :
    lineVanishingForm l (expand k q f) (expand k q g) = expand k q (lineVanishingForm l f g) := by
  induction l using OnePoint.rec with
  | infty => rfl
  | coe v => simp [lineVanishingForm]

theorem rootMultiplicity_pow' (v : k) (q : k[X]) {n : ℕ} (hn : n ≠ 0) :
    rootMultiplicity v (q ^ n) = n * rootMultiplicity v q := by
  classical
  by_cases hq : q = 0
  · simp [hq, hn]
  rw [← count_roots, roots_pow, Multiset.count_nsmul, count_roots]

variable {p : ℕ} [Fact p.Prime]

theorem ordAt_expand (b : OnePoint (ZMod p)) (D : ℕ) (q : (ZMod p)[X]) :
    ordAt b (p * D) (expand _ p q) = p * ordAt b D q := by
  induction b using OnePoint.rec with
  | infty => simp [ordAt, natDegree_expand, Nat.mul_sub, mul_comm p q.natDegree]
  | coe v =>
    change rootMultiplicity v _ = p * rootMultiplicity v q
    rw [ZMod.expand_card, rootMultiplicity_pow' v q (Fact.out : p.Prime).ne_zero]

theorem contact_expand (a : ℕ) (b l : OnePoint (ZMod p)) (f g : (ZMod p)[X]) :
    contact (p * a) b l (expand _ p f) (expand _ p g) = p * contact a b l f g := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold contact
  rw [lineVanishingForm_expand, lineDegree_expand, ordAt_expand]
  simp only [expand_eq_zero hp]
  split_ifs
  · push_cast
    rfl
  · rw [mul_min_of_nonneg _ _ (Int.natCast_nonneg p)]
    push_cast
    congr 1
    ring

theorem lineGap_expand (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (f g : (ZMod p)[X]) :
    lineGap (fun v => p * a v) N (expand _ p f) (expand _ p g) = p * lineGap a N f g := by
  simp only [lineGap, gapAt, contact_expand, lineDegree_expand, mul_sub, Finset.mul_sum]
  push_cast
  ring

theorem lineVal_expand (f g : (ZMod p)[X]) : lineVal (expand _ p f) (expand _ p g) = lineVal f g := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  funext s
  induction s using OnePoint.rec with
  | infty => simp [lineVal, lineDegree_expand, coeff_expand_mul' hp]
  | coe v => simp [lineVal, expand_eval, ZMod.pow_card]

theorem isSec_expand {ι : Type} {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint (ZMod p)} {D : ℕ}
    {x y : (ZMod p)[X]} (h : IsSec n N b l D x y) :
    IsSec (fun v => p * n v) N b l (p * D) (expand _ p x) (expand _ p y) := by
  obtain ⟨hx, hy, h⟩ := h
  refine ⟨?_, ?_, fun v hv => ?_⟩
  · rw [natDegree_expand, mul_comm]
    exact Nat.mul_le_mul_left p hx
  · rw [natDegree_expand, mul_comm]
    exact Nat.mul_le_mul_left p hy
  · rw [lineVanishingForm_expand, ordAt_expand]
    rcases h v hv with h | h
    · left
      rw [h, map_zero]
    · right
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left p h

theorem nodePoly_expand {ι : Type} (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint (ZMod p)) :
    nodePoly (fun v => p * n v) N b = expand _ p (nodePoly n N b) := by
  rw [ZMod.expand_card, nodePoly, nodePoly, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  induction b v using OnePoint.rec with
  | infty => simp
  | coe c =>
    simp only [OnePoint.elim_some, ← pow_mul]
    congr 1
    ring

theorem isBest_expand {a : OnePoint (ZMod p) → ℕ} (ha : ∀ v, Even (a v)) {N : Finset (OnePoint (ZMod p))}
    {f g : (ZMod p)[X]} (h : IsBest a N f g) : IsBest (fun v => p * a v) N (expand _ p f) (expand _ p g) := by
  have hp : (0 : ℤ) < p := Int.natCast_pos.2 (Fact.out : p.Prime).pos
  have hfg : IsCoprime (expand _ p f) (expand _ p g) := h.1.map (expand (ZMod p) p).toRingHom
  rcases (best_nonneg ha h).lt_or_eq with h0 | h0
  · refine isBest_of_pos (fun v => (ha v).mul_left p) hfg ?_
    rw [lineGap_expand]
    exact mul_pos hp h0
  refine ⟨hfg, fun f' g' h' => ?_⟩
  rw [lineGap_expand, ← h0, mul_zero]
  obtain ⟨G, x, y, x', y', hG, hs, hs', hd⟩ := exists_splitting (fun v => a v / 2) N id id (Set.injOn_id _)
  have hG0 : G = 0 := by
    have key := gapAt_of_split (Set.injOn_id _) hG hs hs' hd h.1
    rw [two_mul_half ha] at key
    unfold lineGap at h0
    by_cases e : f * y = g * x
    · have := key.1 e
      omega
    · have := key.2 e
      omega
  subst hG0
  have he := isSec_expand hs
  have he' := isSec_expand hs'
  simp only [Nat.sub_zero, Nat.add_zero, Finset.mul_sum] at he he'
  have hd' : expand _ p x * expand _ p y' - expand _ p y * expand _ p x' =
      nodePoly (fun v => p * (a v / 2)) N id := by
    rw [nodePoly_expand, ← hd, map_sub, map_mul, map_mul]
  have key := gapAt_of_split (G := 0) (Set.injOn_id _) (Nat.zero_le _) he he' hd' h'
  have ha2 : (fun v => 2 * (p * (a v / 2))) = fun v => p * a v := funext fun v => by
    rw [mul_left_comm, Nat.two_mul_div_two_of_even (ha v)]
  rw [ha2] at key
  by_cases e : f' * expand _ p y = g' * expand _ p x
  · exact (key.1 e).le.trans (by simp)
  · exact (key.2 e).trans (by simp)
end Expand

end AbcFoundations.JetTheory.RankTwoGap
