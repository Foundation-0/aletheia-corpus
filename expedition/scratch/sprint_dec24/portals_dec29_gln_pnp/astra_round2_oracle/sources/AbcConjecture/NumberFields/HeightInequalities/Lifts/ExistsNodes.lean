import AbcConjecture.NumberFields.Effective.PolynomialLifts.StatementRational

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.LiftsP
open AbcFoundations AbcFoundations.JetTheory HCone Finset

namespace ExistsNodes

variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {k : ℕ}

theorem dist_fib_le_of_agree [Infinite K] (D D' : HarderNarasimhan.Data M k) (b : Fin k) (hg : ∀ a ≠ b, D.g a = D'.g a)
    (hz : ∀ a ≠ b, D.z a = D'.z a) {p : K × K} (hp : p ≠ 0) :
    dist (D.hn.fib p) (D'.hn.fib p) ≤ nrm (D.z b) + nrm (D'.z b) := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := b.pos; omega⟩
  let drop : HarderNarasimhan.Data M (j + 1) → HarderNarasimhan.Data M (j + 1) := fun E =>
    { E with z := Function.update E.z b 0, R := Function.update E.R b 0,
             int := fun a => by
               by_cases h : a = b
               · subst h; simpa using LeaveOne.intLab_zero
               · simpa [Function.update_of_ne h] using E.int a }
  let rest : HarderNarasimhan.Data M j :=
    { g := D.g ∘ b.succAbove, det := fun v => D.det _,
      apart := fun v w h => D.apart (b.succAbove_right_injective.ne h),
      z := D.z ∘ b.succAbove, R := D.R ∘ b.succAbove, int := fun v => D.int _ }
  have near : ∀ E : HarderNarasimhan.Data M (j + 1), dist (E.hn.fib p) ((drop E).hn.fib p) ≤ nrm (E.z b) := fun E => by
    refine (HarderNarasimhan.dist_harderNarasimhan_fiber_le E (drop E) rfl p hp).trans_eq ?_
    rw [Finset.sum_eq_single b (fun a _ ha => by simp [drop, Function.update_of_ne ha]) (by simp)]
    simp [drop, nrm]
  have left : ∀ E : HarderNarasimhan.Data M (j + 1), (∀ a ≠ b, E.g a = D.g a) → (∀ a ≠ b, E.z a = D.z a) →
      (drop E).hn.fib p = rest.hn.fib p := fun E hE hE' => by
    have := HarderNarasimhan.hnCurve_fiber_congr rest (drop E) b.succAboveEmb 0
      (fun v => ⟨1, by simp [drop, rest, hE _ (b.succAbove_ne v)]⟩)
      (fun v => by simp [drop, rest, hE' _ (b.succAbove_ne v)])
      (fun w hw => by
        obtain rfl : w = b := by simpa using hw
        simp [drop]) p 1 one_ne_zero
    simpa using this
  have e₁ := left D (fun _ _ => rfl) (fun _ _ => rfl)
  have e₂ := left D' (fun a ha => (hg a ha).symm) (fun a ha => (hz a ha).symm)
  have n₁ := near D
  have n₂ := near D'
  rw [e₁] at n₁
  rw [e₂] at n₂
  linarith [dist_triangle_right (D.hn.fib p) (D'.hn.fib p) (rest.hn.fib p)]


def node {m' : ℕ} (σ : Fin k → Fin m') (a : Fin k) : ℕ := (finProdFinEquiv (a, σ a) : ℕ) + 1

theorem node_injective {m' : ℕ} (σ : Fin k → Fin m') : Function.Injective (node σ) := fun _ _ h =>
  (Prod.mk.inj (finProdFinEquiv.injective (Fin.ext (Nat.succ_injective h)))).1

theorem node_mem {m' : ℕ} (σ : Fin k → Fin m') (a : Fin k) : 1 ≤ node σ a ∧ node σ a ≤ k * m' :=
  ⟨Nat.le_add_left 1 _, (finProdFinEquiv (a, σ a)).2⟩

theorem node_update_self {m' : ℕ} (σ : Fin k → Fin m') (b : Fin k) (i : Fin m') :
    node (Function.update σ b i) b = (finProdFinEquiv (b, i) : ℕ) + 1 := by
  simp [node]

theorem node_update_of_ne {m' : ℕ} (σ : Fin k → Fin m') {a b : Fin k} (h : a ≠ b) (i : Fin m') :
    node (Function.update σ b i) a = node σ a := by
  simp [node, Function.update_of_ne h]

variable [CharZero K]

def nodeData (z : ℕ → M.F) {R : ℕ} (hz : ∀ s, HarderNarasimhan.IsIntegerLabel (z s) R) (x : Fin k → ℕ) (hx : Function.Injective x) :
    HarderNarasimhan.Data M k where
  g a := intCastMatrix₂ K !![1, -(x a : ℤ); 0, 1]
  det a := by simp [Matrix.det_fin_two]
  apart a b h := by simpa [intCastMatrix₂] using (hx.ne h).symm
  z a := z (x a)
  R _ := R
  int a := hz _

theorem hn_degree_le_sum_inner (z : ℕ → M.F) {R : ℕ} (hz : ∀ s, HarderNarasimhan.IsIntegerLabel (z s) R) (x : Fin k → ℕ)
    (hx : Function.Injective x) :
    (nodeData z hz x hx).hn.genericProduct (nodeData z hz x hx).hn ≤
      ∑ a, ip (z (x a)) ((nodeData z hz x hx).hn.fib ((x a : K), 1)) := by
  rw [← HarderNarasimhan.Data.degree_harderNarasimhan, HarderNarasimhan.Data.Deg]
  have dg := LeaveOne.curve_degree_nonneg (nodeData z hz x hx).hn
  have each : ∀ a, (nodeData z hz x hx).hn.conInt ((nodeData z hz x hx).g a) ((nodeData z hz x hx).z a)
      ((nodeData z hz x hx).R a) ≤ ip (z (x a)) ((nodeData z hz x hx).hn.fib ((x a : K), 1)) := fun a => by
    have := (HarderNarasimhan.conInt_bounds ((nodeData z hz x hx).det a) (nodeData z hz x hx).hn _ _
      ((nodeData z hz x hx).int a)).2
    have e : (-(nodeData z hz x hx).g a 0 1, (nodeData z hz x hx).g a 0 0) = ((x a : K), 1) := by
      simp [nodeData, intCastMatrix₂]
    rwa [e] at this
  linarith [Finset.sum_le_sum fun a (_ : a ∈ univ) => each a]

theorem average_bound {k G E r : ℝ} (hk : 0 < k) (h : G - k * E ≤ k * (2 * r ^ 2)) :
    r ^ 2 + k⁻¹ ^ 2 * G - 2 * k⁻¹ * E ≤ r ^ 2 - k⁻¹ ^ 2 * G + 4 * r ^ 2 * k⁻¹ := by
  have scaled := mul_le_mul_of_nonneg_left h (sq_nonneg k⁻¹)
  have e₁ : k⁻¹ ^ 2 * (G - k * E) = k⁻¹ ^ 2 * G - k⁻¹ * E := by field_simp
  have e₂ : k⁻¹ ^ 2 * (k * (2 * r ^ 2)) = 2 * r ^ 2 * k⁻¹ := by field_simp
  linarith

end ExistsNodes

open ExistsNodes in
theorem existsNodes : ExistsNodes := by
  intro K _ _ M k m' R z r hk hm hz hr
  classical
  have : NeZero m' := ⟨by omega⟩
  let D : (Fin k → Fin m') → HarderNarasimhan.Data M k := fun σ => nodeData z hz (node σ) (node_injective σ)
  let h : (Fin k → Fin m') → ℕ → M.F := fun σ x => (D σ).hn.fib ((x : K), 1)
  let G : (Fin k → Fin m') → ℝ := fun σ => (D σ).hn.genericProduct (D σ).hn
  let f : Fin k → (Fin k → Fin m') → ℝ := fun b σ => ip (z (node σ b)) (h σ (node σ b))
  let q : (Fin k → Fin m') → Fin k → Fin m' → ℝ := fun σ b i =>
    ip (z (node (Function.update σ b i) b)) (h σ (node (Function.update σ b i) b))
  have r0 : 0 ≤ r := hr 0 ▸ dist_nonneg
  have deg : ∀ σ, G σ ≤ ∑ b, f b σ := fun σ => hn_degree_le_sum_inner z hz (node σ) (node_injective σ)
  have move : ∀ σ b i, f b (Function.update σ b i) - q σ b i ≤ 2 * r ^ 2 := fun σ b i => by
    refine (product_sub_product_le _ _ _).trans ?_
    have near : dist (h (Function.update σ b i) (node (Function.update σ b i) b))
        (h σ (node (Function.update σ b i) b)) ≤ r + r :=
      (dist_fib_le_of_agree (D (Function.update σ b i)) (D σ) b
        (fun a ha => by simp [D, nodeData, node_update_of_ne σ ha])
        (fun a ha => by simp [D, nodeData, node_update_of_ne σ ha]) (LeaveOne.pt_ne_zero (K := K) _)).trans_eq
        (congrArg₂ (· + ·) (hr _) (hr _))
    rw [hr]
    nlinarith
  have avg : ∀ σ, (k : ℝ) * (𝔼 s : Fin (k * m'), ip (z (s + 1)) (h σ (s + 1))) = ∑ b, 𝔼 i, q σ b i := fun σ => by
    rw [← Fintype.expect_equiv finProdFinEquiv (fun p => ip (z (finProdFinEquiv p + 1)) (h σ (finProdFinEquiv p + 1)))
      _ (fun _ => rfl), ← univ_product_univ, expect_product]
    have := Fintype.card_mul_expect fun b : Fin k => 𝔼 i, q σ b i
    rw [Fintype.card_fin] at this
    rw [← this]
    simp only [q, node_update_self]
  have swap : 𝔼 σ, ∑ b, 𝔼 i, f b (Function.update σ b i) = 𝔼 σ, ∑ b, f b σ := by
    rw [expect_sum_comm, expect_sum_comm]
    exact sum_congr rfl fun b _ => LeaveOne.expect_update (f b) b
  have bound : ∀ σ, ∑ b, 𝔼 i, f b (Function.update σ b i) - ∑ b, 𝔼 i, q σ b i ≤ k * (2 * r ^ 2) := fun σ => by
    rw [← sum_sub_distrib]
    calc _ ≤ ∑ _b : Fin k, 2 * r ^ 2 := sum_le_sum fun b _ => by
          rw [← expect_sub_distrib]
          exact expect_le univ_nonempty fun i _ => move σ b i
      _ = k * (2 * r ^ 2) := by simp
  have mean : 𝔼 σ, (G σ - k * 𝔼 s : Fin (k * m'), ip (z (s + 1)) (h σ (s + 1))) ≤ k * (2 * r ^ 2) := by
    have le : 𝔼 σ, (G σ - k * 𝔼 s : Fin (k * m'), ip (z (s + 1)) (h σ (s + 1))) ≤
        𝔼 σ, ((∑ b, f b σ - ∑ b, 𝔼 i, f b (Function.update σ b i)) +
          (∑ b, 𝔼 i, f b (Function.update σ b i) - ∑ b, 𝔼 i, q σ b i)) :=
      expect_le_expect fun σ _ => by rw [avg]; linarith [deg σ]
    have e : 𝔼 σ, (∑ b, f b σ - ∑ b, 𝔼 i, f b (Function.update σ b i)) = 0 := by
      rw [expect_sub_distrib, swap, sub_self]
    rw [expect_add_distrib, e, zero_add] at le
    exact le.trans (expect_le univ_nonempty fun σ _ => bound σ)
  obtain ⟨σ, -, hσ⟩ := exists_le_of_expect_le univ_nonempty mean
  refine ⟨node σ, D σ, node_mem σ, fun a => rfl, fun a => rfl, fun a => rfl, ?_⟩
  have norm : ∀ x : ℕ, nrm (h σ x) ^ 2 = G σ := fun x => ((D σ).hn.genericProduct_self (LeaveOne.pt_ne_zero _)).symm
  have term : ∀ s : Fin (k * m'), dist (z (s + 1)) ((k : ℝ≥0)⁻¹ • h σ (s + 1)) ^ 2 =
      r ^ 2 + (k : ℝ)⁻¹ ^ 2 * G σ - 2 * (k : ℝ)⁻¹ * ip (z (s + 1)) (h σ (s + 1)) := fun s => by
    rw [dist_sq_eq, nrm_smul, coneInner_smul_right, hr, mul_pow, norm]
    push_cast
    ring
  have zero : nrm ((k : ℝ≥0)⁻¹ • (D σ).hn.fib (0, 1)) ^ 2 = (k : ℝ)⁻¹ ^ 2 * G σ := by
    rw [nrm_smul, mul_pow, ← (D σ).hn.genericProduct_self (LeaveOne.pt_ne_zero _)]
    push_cast
    rfl
  have : NeZero (k * m') := ⟨Nat.mul_ne_zero hk.ne' hm.ne'⟩
  change 𝔼 s : Fin (k * m'), dist (z (s + 1)) ((k : ℝ≥0)⁻¹ • h σ (s + 1)) ^ 2 ≤ _
  rw [expect_congr rfl fun s _ => term s, zero, expect_sub_distrib, expect_add_distrib, ← mul_expect,
    ← mul_expect, Fintype.expect_const, Fintype.expect_const, div_eq_mul_inv]
  exact average_bound (by exact_mod_cast hk) hσ

end AbcNumberFields.E.LiftsP
