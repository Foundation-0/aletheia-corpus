module

public import AbcConjecture.Foundations.JetTheory.RankTwo.Defs
import AbcConjecture.Foundations.HarderNarasimhan.RankTwoSections.LineDegree

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory

section Split
variable {k : Type} [Field k] {ι : Type}
theorem exists_splitting (n : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (hb : Set.InjOn b N) :
    ∃ (G : ℕ) (x y x' y' : k[X]), G ≤ ∑ v ∈ N, n v ∧ IsSec n N b l (∑ v ∈ N, n v - G) x y ∧
      IsSec n N b l (∑ v ∈ N, n v + G) x' y' ∧ x * y' - y * x' = nodePoly n N b := by
  obtain ⟨D, D', x, y, x', y', hD, hsum, h, h', hd⟩ := RankTwoSections.exists_basis (fun v => 2 * n v) N b l hb
  rw [← Finset.mul_sum] at hsum
  refine ⟨∑ v ∈ N, n v - D, x, y, x', y', Nat.sub_le _ _, RankTwoSections.isSec_iff.2 ?_, RankTwoSections.isSec_iff.2 ?_,
    hd.trans (RankTwoSections.nodeForm_two_mul n N b)⟩
  · rwa [show ∑ v ∈ N, n v - (∑ v ∈ N, n v - D) = D by omega]
  · rwa [show ∑ v ∈ N, n v + (∑ v ∈ N, n v - D) = D' by omega]
theorem gapAt_of_split {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} (hb : Set.InjOn b N) {G : ℕ}
    {x y x' y' : k[X]} (hG : G ≤ ∑ v ∈ N, n v) (h : IsSec n N b l (∑ v ∈ N, n v - G) x y)
    (h' : IsSec n N b l (∑ v ∈ N, n v + G) x' y') (hd : x * y' - y * x' = nodePoly n N b) {f g : k[X]}
    (hfg : IsCoprime f g) : (f * y = g * x → gapAt (fun v => 2 * n v) N b l f g = 2 * G) ∧
      (f * y ≠ g * x → gapAt (fun v => 2 * n v) N b l f g ≤ -(2 * G)) := by
  rw [RankTwoSections.isSec_iff] at h h'
  have hsum : ∑ v ∈ N, 2 * n v = 2 * ∑ v ∈ N, n v := (Finset.mul_sum _ _ _).symm
  have hd0 : x * y' - y * x' ≠ 0 := by
    rw [hd, ← RankTwoSections.nodeForm_two_mul]
    exact RankTwoSections.nodeForm_ne_zero _ N b
  rw [RankTwoSections.gapAt_eq]
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have := RankTwoSections.secDeg_of_parallel hb h h' (by omega) hd0 hfg e
    omega
  · have := RankTwoSections.sum_le_secDeg_add hb h e
    omega
private theorem exists_axis {a : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) (N : Finset (OnePoint k)) :
    ∃ (G : ℕ) (x y : k[X]), (x ≠ 0 ∨ y ≠ 0) ∧ ∀ f g, IsCoprime f g →
      (f * y = g * x → lineGap a N f g = 2 * G) ∧ (f * y ≠ g * x → lineGap a N f g ≤ -(2 * G)) := by
  obtain ⟨n, rfl⟩ : ∃ n : OnePoint k → ℕ, a = fun v => 2 * n v :=
    ⟨fun v => a v / 2, funext fun v => (Nat.two_mul_div_two_of_even (ha v)).symm⟩
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ := exists_splitting n N id id (Set.injOn_id _)
  refine ⟨G, x, y, ?_, fun f g hfg => gapAt_of_split (Set.injOn_id _) hG h h' hd hfg⟩
  by_contra! h0
  rw [h0.1, h0.2, zero_mul, zero_mul, sub_zero, ← RankTwoSections.nodeForm_two_mul] at hd
  exact RankTwoSections.nodeForm_ne_zero _ _ _ hd.symm
theorem exists_best (a : OnePoint k → ℕ) (ha : ∀ v, Even (a v)) (N : Finset (OnePoint k)) :
    ∃ f g, IsBest a N f g ∧ 0 ≤ lineGap a N f g := by
  obtain ⟨G, x, y, -, gap⟩ := exists_axis ha N
  obtain ⟨f, g, hfg, e⟩ := RankTwoSections.exists_line x y
  have hG := (gap f g hfg).1 e
  refine ⟨f, g, ⟨hfg, fun f' g' h' => ?_⟩, by omega⟩
  by_cases e' : f' * y = g' * x
  · rw [hG, (gap f' g' h').1 e']
  · have := (gap f' g' h').2 e'
    omega
theorem best_unique {a : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) {N : Finset (OnePoint k)} {f g f' g' : k[X]}
    (h : IsCoprime f g) (h' : IsCoprime f' g') (hp : 0 < lineGap a N f g) (hp' : 0 < lineGap a N f' g') :
    f * g' = f' * g := by
  obtain ⟨G, x, y, hxy, gap⟩ := exists_axis ha N
  have par : ∀ {f g : k[X]}, IsCoprime f g → 0 < lineGap a N f g → f * y = g * x := fun {f g} h hp => by
    by_contra e
    have := (gap f g h).2 e
    omega
  have e := par h hp
  have e' := par h' hp'
  rcases hxy with hx | hy
  · exact mul_right_cancel₀ hx (by linear_combination f' * e - f * e')
  · exact mul_right_cancel₀ hy (by linear_combination g' * e - g * e')
theorem lineVal_congr {f g f' g' : k[X]} (h : IsCoprime f g) (h' : IsCoprime f' g') (e : f * g' = f' * g) :
    lineVal f g = lineVal f' g' := by
  obtain ⟨c, rfl, rfl⟩ := RankTwoSections.exists_eq_mul_of_parallel h (e.trans (mul_comm _ _))
  obtain ⟨u, hu, rfl⟩ := isUnit_iff.1 (h'.isUnit_of_dvd' (dvd_mul_right c f) (dvd_mul_right c g))
  exact (RankTwoSections.lineVal_C_mul hu.ne_zero f g).symm
theorem lineGap_lip (a a' : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) :
    |lineGap a N f g - lineGap a' N f g| ≤ ∑ v ∈ N, |(a v : ℤ) - a' v| := by
  rw [lineGap, lineGap, gapAt, gapAt, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => RankTwoSections.contact_lip _ _ _ _ f g)
end Split

end AbcFoundations.JetTheory
