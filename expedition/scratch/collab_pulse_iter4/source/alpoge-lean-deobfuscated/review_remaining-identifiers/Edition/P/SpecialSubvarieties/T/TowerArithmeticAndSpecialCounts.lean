/- Reading edition
Develops closure rules for tower-function bounds on sums, products and powers, shows a
root of unity is algebraic, and assembles special-count and degree bounds.
-/

import P.SpecialSubvarieties.L.LowDegreeVanishingPolynomial
import P.MixedShimura.F.FiberEquationsAndDeformationCounting
import P.SpecialSubvarieties.F.FactorialLevelDivisibility

set_option autoImplicit false
noncomputable section
namespace ZilberPink3.S
open Siegel2 MixedShimura2 MixedShimura2.SymmetricOrbitExtensions
open GrowthBounds (ScaleAtLeast65536 E slotDegree Le)
attribute [local irreducible] GrowthBounds.E GrowthBounds.slotDegree

section
variable {i j R a b : ℕ}
theorem ad (h : Le i R a) (h' : Le j R b) : Le (max i j + 1) R (a + b) :=
  (h.mono (le_max_left _ _)).add (h'.mono (le_max_right _ _))
theorem segmentProfile (h : Le i R a) (h' : Le j R b) : Le (max i j + 1) R (a * b) :=
  (h.mono (le_max_left _ _)).mul (h'.mono (le_max_right _ _))
theorem pow_le_of_le_max (h : Le i R a) (h' : Le j R b) : Le (max i j + 2) R (a ^ b) :=
  (h.mono (le_max_left _ _)).pow (h'.mono (le_max_right _ _))
theorem tower_le_of_le (k : ℕ) (h : Le i R a) : Le (k + i) R (slotDegree k a) := fun hR => (GrowthBounds.tower_mono_base k (h hR)).trans (GrowthBounds.tower_comp _ _ _).le
theorem scale2 (a N x : ℕ) : a * (N + 2) ^ x + 1 ≤ (N + 2) ^ (a + x) := by
  have h1 : a + 1 ≤ (N + 2) ^ a := Nat.lt_pow_self (by omega)
  have h2 : 1 ≤ (N + 2) ^ x := Nat.one_le_pow _ _ (by omega)
  rw [pow_add]
  nlinarith
theorem card_box_pow_le (n N e : ℕ) : (box n ((N + 2) ^ e)).card ≤ (N + 2) ^ ((2 + e) * ((n + n) * (n + n) * ((n + n) * (n + n)))) := by
  have := scale2 2 N e
  rw [box, Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, pow_mul]
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  exact Nat.pow_le_pow_left (by omega) _
end

def extensionDegreeBound2 : Prop := ∀ g M, logT 6 g M → ∀ r R, layeredSizeAtMost g r M R → ∃ e ≤ E 29 R, HasSmallLieGenerators g r e
def specialStructureSpec : Prop := ∀ g M, logT 6 g M → ∀ r 𝔲 (D : AsympMonotone g r M 𝔲), D.Spec

theorem complexity_bound_of_level (cn : CountingToAnalyticCurve) {g r M R : ℕ} (hLevel21 : logT 6 g M) (hDegree15 : layeredSizeAtMost g r M R) (δ : ℕ) :
    PointsDeformStatement g r M δ (slotDegree (Fintype.card Empty + 40) (δ + 1 + Fintype.card Empty + E 9 R)) := fun L β S f Q a1 a2 a3 hAck2 => by
  obtain ⟨p, hScaled, -, -, T, d, hTag, -, hCard, -, -, hCost, hSize⟩ := cn g M hLevel21 r R hDegree15 δ 1 Empty L β 1 S (fun _ => Empty.elim) f Q one_pos
    le_rfl a1 a2 (fun p hp => ⟨⟨(a3 p hp).1.1, p, (a3 p hp).1, fun i j => by simp⟩, (a3 p hp).2.1, (a3 p hp).2.2 _,
      fun i => i.elim⟩) (by rw [Real.one_rpow, mul_one]; exact Nat.cast_lt.2 hAck2)
  exact ⟨p, hScaled, T, hTag, hCard, hCost, fun t ht => ⟨(hSize t ht).1, _, (hSize t ht).2⟩⟩

theorem root_of_unity_mem_algebraic {M : ℕ} (h : 0 < M) : ex (1 / (2 * M ^ 2)) ∈ F.AlgNumbers := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  have hζ : ex (1 / (2 * M ^ 2)) ^ (2 * M ^ 2) = 1 := by
    rw [MixedShimura2.B.ex_pow_eq_ex_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_one_div_cancel (mul_ne_zero two_ne_zero (pow_ne_zero 2 hM)), ex, mul_one, Complex.exp_two_pi_mul_I]
  exact mem_algebraicClosure_iff.2 ⟨_, (Polynomial.monic_X_pow_sub_C (1 : ℚ) (n := 2 * M ^ 2) (by positivity)).ne_zero, by
    rw [map_sub, map_pow, Polynomial.aeval_X, hζ, map_one, map_one, sub_self]⟩

theorem composed_coordinate_bound_le_ack {R R' Q n M i x r w e c z N B : ℕ} (hR : ScaleAtLeast65536 R') (h : R ≤ R') (hQ : Q ≤ R') (hn : n ≤ R) (hM : M ≤ R) (hi : i ≤ R)
    (hr : r ≤ R) (hx : x ≤ r * r + 1) (he : e ≤ R') (hc : c ≤ i.factorial * (4 * M) ^ (x * i)) (hz : z = 0) (hw : w ≤ R)
    (hB : B ≤ (N + 2) ^ ((2 + e) * ((n + n) * (n + n) * ((n + n) * (n + n))))) : c * B + 1 ≤ (N + 2) ^ slotDegree 99 R' ∧
      (w + 1) * (slotDegree (z + 40) (R + (4 * (n * n) + 1) * 2 + 1 + z + Q) * (i ^ x * (c * B))) + 1 ≤ (N + 2) ^ slotDegree 99 R' := by
  subst hz
  have A : ∀ {a}, a ≤ R → Le 0 R' a := fun a => .pairSub (a.trans h)
  have n0 : Le 0 R' 0 := .discriminant_estimates_le_bound
  have n1 : Le 0 R' 1 := .discriminant_estimates_le_bound
  have hLeTwo : Le 0 R' 2 := .discriminant_estimates_le_bound
  have hLeFour : Le 0 R' 4 := .discriminant_estimates_le_bound
  have hLeX : Le 2 R' x := (ad (segmentProfile (A hr) (A hr)) n1).of_le2 hx
  have cg : Le 6 R' c := ((segmentProfile (A hi).factorial3 (pow_le_of_le_max (segmentProfile hLeFour (A hM)) (segmentProfile hLeX (A hi)))).of_le2 hc).mono (by norm_num)
  have c2 := ad (A hn) (A hn)
  have ce : Le 98 R' _ := (segmentProfile (ad hLeTwo (Le.pairSub (j := 0) he)) (segmentProfile (segmentProfile c2 c2) (segmentProfile c2 c2))).mono (by norm_num)
  have fin : ∀ a, Le 98 R' a → a * B + 1 ≤ (N + 2) ^ slotDegree 99 R' := fun a h =>
    (Nat.succ_le_succ (Nat.mul_le_mul_left _ hB)).trans ((scale2 _ _ _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (h.add ce hR)))
  have hLeSixty : Le 60 R' _ := (tower_le_of_le (0 + 40) (ad (ad (ad (ad (A le_rfl) (segmentProfile (ad (segmentProfile hLeFour (segmentProfile (A hn) (A hn))) n1) hLeTwo)) n1) n0)
    (Le.pairSub (j := 0) hQ))).mono (by norm_num)
  generalize slotDegree (0 + 40) _ = K at hLeSixty ⊢
  refine ⟨fin _ (cg.mono (by norm_num)), le_of_eq_of_le ?_
    (fin _ ((segmentProfile (ad (A hw) n1) (segmentProfile hLeSixty (segmentProfile (pow_le_of_le_max (A hi) hLeX) cg))).mono (by norm_num)))⟩
  ring

theorem special_count_and_degree_bounds (f : GrowthBounds.IsTrivialOn) (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (b : factorization3) (prod_pow_bounds : Siegel2.N.SiegelReductionBound2) (hgZero2 : UniformThetaBoundsAndRelations) (cn : CountingToAnalyticCurve) (al : specialStructureSpec) (ms : extensionDegreeBound2) :
    SpecialCountAndDegreeBounds := fun g M lv r 𝔲 D R hDegree15 N => by
  have hLevel21 : logT 6 g M := lv.mono (by norm_num) le_rfl
  obtain ⟨hDegree15, f1, f2, -⟩ := hDegree15
  have hg := (hgZero2 g M hLevel21).good
  obtain ⟨m1, hPureUpper⟩ := (hgZero2 g M hLevel21).pure.1.1.le
  have hR : ScaleAtLeast65536 R := lv.large_level.mono (m1.trans hDegree15.1)
  obtain ⟨e, e1, ms⟩ := ms g M hLevel21 r R hDegree15
  obtain ⟨Γ, g1, hΓ⟩ := (toValueContext2 G l b).exists_bounded_level_representatives (g := g) (r := r) lv.1 (dvd_trans ⟨2, rfl⟩ hg.grading_rep.2.1)
  have hs := al g M hLevel21 r 𝔲 D
  have nu := fun w (hw : w ≤ R) => composed_coordinate_bound_le_ack (i := Fintype.card (LayeredIndex g M)) (x := Fintype.card (UpperIndex r)) (hR.E 29) (GrowthBounds.le_E 29 R)
    (GrowthBounds.E_mono_index (show 9 ≤ 29 by norm_num) R) hDegree15.2 (m1.trans hDegree15.1) (by simpa [two_mul] using hPureUpper.trans hDegree15.1)
    ((Nat.le_add_left _ _).trans hDegree15.2) (by
      rw [Fintype.card_option]; exact Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp))) e1
    (g1.trans_eq (by rw [Fintype.card_prod])) Fintype.card_empty hw (card_box_pow_le (g + r) N e)
  have up : (N + 2) ^ slotDegree 99 (E 29 R) ≤ (N + 2) ^ E 30 R :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (GrowthBounds.le_E_succ_of_Le (k := 29) hR fun _ => le_rfl)
  refine ⟨(card_special_sets_le G l b prod_pow_bounds hg ms hΓ D N).trans ((Nat.le_succ _).trans ((nu 0 R.zero_le).1.trans up)), fun S h1 h2 c => ?_⟩
  have hSub := (hs.sub S h1).1
  obtain ⟨P, p1, ⟨⟨k, p2, hAck⟩, -⟩, hEval⟩ := exists_low_degree_vanishing_poly f D.model hs (root_of_unity_mem_algebraic lv.1) h1 rfl
    (special_count_bound G l b prod_pow_bounds hg ms hΓ D (complexity_bound_of_level cn hLevel21 hDegree15 _) (fun i => (f2 i).trans le_self_add) le_add_self hSub.1 h2) c
  rw [Fintype.card_fun (α := UpperIndex r)] at p2
  exact ⟨P, p1, ⟨⟨k, p2.trans ((nu _ ((GrowthBounds.negStep.ring_krull_dim_le_of_trdeg_le f D.model hSub).trans ((Fintype.card_fin _).trans_le f1))).2.trans up),
    hAck⟩, fun _ => trivial⟩, hEval⟩

end ZilberPink3.S
