module

public import AbcConjecture.Foundations.HarderNarasimhan.SectionTransport.Equivariance
public import AbcConjecture.Foundations.JetTheory.GradedStructure.Defs
public import AbcConjecture.Foundations.JetTheory.RankTwo.Splitting

@[expose] public section

open Polynomial Matrix
noncomputable section
namespace AbcFoundations.JetTheory.SectionTransport
variable {K : Type} [Field K] {k : ℕ} {b : Fin k → K} {l : Fin k → OnePoint K} {n : Fin k → ℕ}

section Entries
variable {A : Type} [CommRing A] (g g' : SpecialLinearGroup (Fin 2) A) (t : Aˣ)
theorem sl_mul (i j : Fin 2) : (g * g') i j = g i 0 * g' 0 j + g i 1 * g' 1 j :=
  (Matrix.mul_apply (M := g.1) (N := g'.1)).trans (Fin.sum_univ_two _)
theorem sl_inv : g⁻¹ 0 0 = g 1 1 ∧ g⁻¹ 0 1 = -g 0 1 ∧ g⁻¹ 1 0 = -g 1 0 ∧ g⁻¹ 1 1 = g 0 0 := by
  rw [SpecialLinearGroup.SL2_inv_expl]
  exact ⟨rfl, rfl, rfl, rfl⟩
theorem diagonal_inv_mul_apply (j : Fin 2) :
    ((diagonalSL2 t)⁻¹ * g) 0 j = t * g 0 j ∧ ((diagonalSL2 t)⁻¹ * g) 1 j = (t⁻¹ : Aˣ) * g 1 j := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := sl_inv (diagonalSL2 t)
  rw [sl_mul, sl_mul, h₀, h₁, h₂, h₃]
  simp [diagonalSL2]
theorem mul_diagonal_inv_apply (i : Fin 2) :
    (g * (diagonalSL2 t)⁻¹) i 0 = t * g i 0 ∧ (g * (diagonalSL2 t)⁻¹) i 1 = (t⁻¹ : Aˣ) * g i 1 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := sl_inv (diagonalSL2 t)
  rw [sl_mul, sl_mul, h₀, h₁, h₂, h₃]
  simp [diagonalSL2, mul_comm]
end Entries

theorem nodePoly_eq : nodePoly n Finset.univ (fun v => (b v : OnePoint K)) = nodePolynomial b n * nodePolynomial b n := by
  rw [nodePoly, nodePolynomial, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ => by simp [two_mul, pow_add]

theorem dvd_snd_row {D : ℕ} {x y : K[X]} (h : IsSec n Finset.univ (fun v => (b v : OnePoint K)) l D x y) (v : Fin k) :
    (X - C (b v)) ^ (2 * n v) ∣ C ((lineTransportMatrix (l v))⁻¹ 1 0) * x + C ((lineTransportMatrix (l v))⁻¹ 1 1) * y := by
  have hd : (X - C (b v)) ^ (2 * n v) ∣ lineVanishingForm (l v) x y := by
    rcases eq_or_ne (lineVanishingForm (l v) x y) 0 with h₀ | h₀
    · simp [h₀]
    · exact (le_rootMultiplicity_iff h₀).1 ((h.2.2 v (Finset.mem_univ v)).resolve_left h₀)
  rw [(sl_inv _).2.2.1, (sl_inv _).2.2.2]
  generalize l v = s at hd
  induction s using OnePoint.rec with
  | infty =>
    change _ ∣ C (-1) * x + C 0 * y
    simpa [lineVanishingForm] using hd
  | coe c =>
    change _ ∣ C (-c) * x + C 1 * y
    convert hd using 1
    simp [lineVanishingForm, sub_eq_neg_add]

theorem hasLocalRingEntries_at_node (hb : Function.Injective b) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) {D : Fin 2 → ℕ}
    {x y : Fin 2 → K[X]} (h : ∀ j, IsSec n Finset.univ (fun v => (b v : OnePoint K)) l (D j) (x j) (y j))
    (h₀ : ∀ j, g 0 j = pol (x j) / pol (nodePolynomial b n)) (h₁ : ∀ j, g 1 j = pol (y j) / pol (nodePolynomial b n)) (v : Fin k) :
    HasLocalRingEntries (b v : OnePoint K) ((cst (lineTransportMatrix (l v)) * diagonalSL2 (uniU (b v) (n v)))⁻¹ * g) := by
  obtain ⟨q, hq, e⟩ := exists_nodePolynomial_eq_pow_mul n hb v
  have hu := pow_ne_zero (n v) (uni_ne_zero (b v))
  have hq₀ : pol q ≠ 0 := pol_ne_zero (by rintro rfl; simp at hq)
  have row (i j) : ((cst (lineTransportMatrix (l v)))⁻¹ * g) i j =
      pol (C ((lineTransportMatrix (l v))⁻¹ i 0) * x j + C ((lineTransportMatrix (l v))⁻¹ i 1) * y j) / (uni (b v) ^ n v * pol q) := by
    rw [← map_inv, sl_mul, h₀, h₁, e]
    simp only [map_add, map_mul, map_pow, pol_uni, RatFunc.algebraMap_C, add_div, mul_div_assoc]
    rfl
  rw [_root_.mul_inv_rev, mul_assoc]
  refine Fin.forall_fin_two.2 ⟨fun j => ?_, fun j => ?_⟩
  · rw [(diagonal_inv_mul_apply _ _ j).1, row, uniU, Units.val_mk0, ← mul_div_assoc, mul_div_mul_left _ _ hu]
    exact div_mem _ hq
  · obtain ⟨p, hp⟩ := dvd_snd_row (h j) v
    rw [(diagonal_inv_mul_apply _ _ j).2, row, hp, uniU, Units.val_inv_eq_inv_val, Units.val_mk0, map_mul, map_pow, pol_uni]
    convert div_mem p hq using 1
    field_simp
    ring

theorem exists_carries (hb : Function.Injective b) {G : ℕ} {x y x' y' : K[X]} (hG : G ≤ ∑ v, n v)
    (h : IsSec n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v - G) x y)
    (h' : IsSec n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v + G) x' y')
    (hd : x * y' - y * x' = nodePoly n Finset.univ fun v => (b v : OnePoint K)) :
    ∃ g, Carries b (fun v => lineTransportMatrix (l v)) n G g ∧ g 0 0 = pol x / pol (nodePolynomial b n) ∧ g 1 0 = pol y / pol (nodePolynomial b n) := by
  have hQ := pol_ne_zero (nodePolynomial_ne_zero b n)
  let g : SpecialLinearGroup (Fin 2) (RatFunc K) :=
    ⟨!![pol x / pol (nodePolynomial b n), pol x' / pol (nodePolynomial b n); pol y / pol (nodePolynomial b n), pol y' / pol (nodePolynomial b n)], by
      have := congrArg pol hd
      rw [nodePoly_eq, map_sub, map_mul, map_mul, map_mul] at this
      rw [det_fin_two_of]
      field_simp
      linear_combination this⟩
  refine ⟨g, ⟨fun v => ⟨_, hasLocalRingEntries_at_node (l := l) (n := n) hb g (D := ![∑ v, n v - G, ∑ v, n v + G])
    (x := ![x, x']) (y := ![y, y']) ?_ ?_ ?_ v, ?_⟩,
    fun s hs i j => ?_, g * (diagonalSL2 (XPowUnit K G))⁻¹, ?_, ?_⟩, rfl, rfl⟩
  · exact Fin.forall_fin_two.2 ⟨h, h'⟩
  · exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  · exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  · rw [mul_inv_cancel_left]
  · fin_cases i <;> fin_cases j <;> exact div_mem _ (eval_nodePolynomial_ne_zero n hs)
  · have up {p : K[X]} (hp : p.natDegree ≤ ∑ v, n v - G) := mem_infty (G : ℤ) (p := p) (nodePolynomial_ne_zero b n)
      (by rw [natDegree_nodePolynomial]; omega)
    have down {p : K[X]} (hp : p.natDegree ≤ ∑ v, n v + G) := mem_infty (-G : ℤ) (p := p) (nodePolynomial_ne_zero b n)
      (by rw [natDegree_nodePolynomial]; omega)
    have hX : ((XPowUnit K G)⁻¹ : (RatFunc K)ˣ) = (RatFunc.X : RatFunc K) ^ (-G : ℤ) := by simp [XPowUnit]
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · exact (mul_diagonal_inv_apply g _ 0).1 ▸ up h.1
    · rw [(mul_diagonal_inv_apply g _ 0).2, hX]; exact down h'.1
    · exact (mul_diagonal_inv_apply g _ 1).1 ▸ up h.2.1
    · rw [(mul_diagonal_inv_apply g _ 1).2, hX]; exact down h'.2.1
  · rw [inv_mul_cancel_right]

theorem exists_line {x y : K[X]} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ f f' : K[X], IsCoprime f f' ∧ f * y = f' * x := by
  classical
  have hd : gcd x y ≠ 0 := fun h₀ => by simp [gcd_eq_zero_iff] at h₀; tauto
  obtain ⟨f, hf⟩ := gcd_dvd_left x y
  obtain ⟨f', hf'⟩ := gcd_dvd_right x y
  refine ⟨f, f', ?_, by linear_combination f * hf' - f' * hf⟩
  obtain ⟨u, u', e⟩ := exists_gcd_eq_mul_add_mul x y
  exact ⟨u, u', mul_left_cancel₀ hd (by linear_combination -e - u * hf - u' * hf')⟩

theorem exists_factor {g : SpecialLinearGroup (Fin 2) (RatFunc K)} {f f' : K[X]} (hf : IsCoprime f f')
    (h : pol f * g 1 0 = pol f' * g 0 0) (s : K) :
    ∃ (t : (RatFunc K)ˣ) (β : RatFunc K) (g₀ : SpecialLinearGroup (Fin 2) K), g₀ 0 0 = f.eval s ∧ g₀ 1 0 = f'.eval s ∧
      ∀ i j, RegAt (s : OnePoint K) ((g * (diagonalSL2 t * upperM β)) i j) ∧
        g₀ i j = RatFunc.eval (RingHom.id K) s ((g * (diagonalSL2 t * upperM β)) i j) := by
  obtain ⟨u, u', e⟩ := hf
  let κ : SpecialLinearGroup (Fin 2) K[X] := ⟨!![f, -u'; f', u], by rw [det_fin_two_of]; linear_combination e⟩
  obtain ⟨t, β, ht⟩ := borel_eq (g⁻¹ * SpecialLinearGroup.map pol κ) <| by
    rw [sl_mul, (sl_inv g).2.2.1, (sl_inv g).2.2.2]
    change _ * pol f + _ * pol f' = 0
    linear_combination -h
  refine ⟨t, β, SpecialLinearGroup.map (evalRingHom s) κ, rfl, rfl, fun i j => ?_⟩
  rw [← ht, mul_inv_cancel_left]
  exact ⟨pol_mem s (κ i j), by simp [RatFunc.eval_algebraMap]⟩

end AbcFoundations.JetTheory.SectionTransport
