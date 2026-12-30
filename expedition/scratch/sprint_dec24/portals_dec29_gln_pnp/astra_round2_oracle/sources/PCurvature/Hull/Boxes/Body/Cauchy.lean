import PCurvature.Hull.Boxes.Defs
import Mathlib.RingTheory.RootsOfUnity.Complex

noncomputable section
namespace PCurvatureTheory.Hull.Boxes.Body
open Finset
open Fintype (card)

variable {m σ : Type} [Fintype σ] [DecidableEq σ] {M : ℕ}

def value (z : σ → ℂ) (x : (σ → Fin M) → ℂ) : ℂ := ∑ k, x k * ∏ s, z s ^ (k s : ℕ)

def discNorm (c : σ → ℂ) (r : σ → ℝ) (M : ℕ) : Seminorm ℂ ((σ → Fin M) → ℂ) :=
  (normSeminorm ℂ C(∀ s, Metric.closedBall (c s) (r s), ℂ)).comp <|
    Fintype.linearCombination ℂ fun k : σ → Fin M => ⟨fun z => ∏ s, (z s : ℂ) ^ (k s : ℕ), by fun_prop⟩

variable {c z : σ → ℂ} {r : σ → ℝ} {x : (σ → Fin M) → ℂ} {u : ℝ}

theorem discNorm_le (hu : 0 ≤ u) : discNorm c r M x ≤ u ↔ ∀ z, (∀ s, dist (z s) (c s) ≤ r s) → ‖value z x‖ ≤ u := by
  simp only [discNorm, Seminorm.comp_apply, coe_normSeminorm, ContinuousMap.norm_le _ hu, Fintype.linearCombination_apply,
    ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.coe_mk]
  exact ⟨fun h z hz => h fun s => ⟨z s, hz s⟩, fun h z => h (z ·) fun s => (z s).2⟩

theorem le_discNorm (h : ∀ s, dist (z s) (c s) ≤ r s) : ‖value z x‖ ≤ discNorm c r M x := (discNorm_le (apply_nonneg _ _)).1 le_rfl z h

theorem norm_le_of_value (hM : 0 < M) (h : ∀ z : σ → ℂ, (∀ s, ‖z s‖ = 1) → ‖value z x‖ ≤ u) : ‖x‖ ≤ u := by
  have : Nonempty (Fin M) := ⟨0, hM⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ M := ⟨_, Complex.isPrimitiveRoot_exp M hM.ne'⟩
  have h1 := hζ.norm'_eq_one hM.ne'
  have h0 := hζ.ne_zero hM.ne'
  have orth (p q : Fin M) : ∑ l : Fin M, (ζ ^ p.1 / ζ ^ q.1) ^ l.1 = if p = q then (M : ℂ) else 0 := by
    split_ifs with e
    · simp [e, h0]
    · rw [Fin.sum_univ_eq_sum_range ((ζ ^ p.1 / ζ ^ q.1) ^ ·), geom_sum_eq fun h => e (Fin.ext (hζ.pow_inj p.2 q.2 (eq_of_div_eq_one h)))]
      simp [div_pow, pow_right_comm ζ _ M, hζ.pow_eq_one]
  refine (pi_norm_le_iff_of_nonempty _).2 fun q => ?_
  have e : (M : ℂ) ^ card σ * x q = ∑ l : σ → Fin M, value (fun s => ζ ^ (l s).1) x / ∏ s, (ζ ^ (l s).1) ^ (q s).1 := calc
    _ = ∑ p, x p * ∏ s, ∑ l : Fin M, (ζ ^ (p s).1 / ζ ^ (q s).1) ^ l.1 := by
      simp [orth, Fintype.prod_ite_zero, ← funext_iff, mul_comm]
    _ = _ := by
      simp only [Fintype.prod_sum, mul_sum, value, sum_div]
      rw [sum_comm]
      congr! 2 with l _ p
      simp only [mul_div_assoc, ← prod_div_distrib, div_pow, ← pow_mul, mul_comm (l _).1]
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < M ^ card σ)
  have := norm_sum_le_of_le (f := fun l : σ → Fin M => value (fun s => ζ ^ (l s).1) x / ∏ s, (ζ ^ (l s).1) ^ (q s).1) univ
    (n := fun _ => u) fun l _ => by simpa [h1] using h (fun s => ζ ^ (l s).1) (by simp [h1])
  simpa [← e] using this

theorem norm_value_le (hu : 0 ≤ u) (h : ∀ s, ‖z s‖ ≤ Real.exp u) : ‖value z x‖ ≤ M ^ card σ * Real.exp (card σ * u * M) * ‖x‖ := calc
  _ ≤ ∑ _k : σ → Fin M, ‖x‖ * ∏ _s : σ, Real.exp u ^ M := norm_sum_le_of_le _ fun k _ => by
    rw [norm_mul, norm_prod]
    gcongr with s
    · exact norm_le_pi_norm x k
    · grw [norm_pow, h s]
      exact pow_le_pow_right₀ (Real.one_le_exp hu) (k s).2.le
  _ = _ := by simp [← Real.exp_nat_mul]; ring_nf

def expo (k : σ → Fin M) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun s => k s

def poly (x : (σ → Fin M) → ℂ) : MvPolynomial σ ℂ := ∑ k, .monomial (expo k) (x k)

theorem coeff_poly (k : σ → Fin M) : (poly x).coeff (expo k) = x k := by
  have (l : σ → Fin M) : expo l = expo k ↔ l = k := by simp [expo, funext_iff, Fin.ext_iff]
  simp [poly, MvPolynomial.coeff_sum, this]

theorem exists_expo {k : σ →₀ ℕ} (h : (poly x).coeff k ≠ 0) : ∃ l : σ → Fin M, expo l = k := by
  contrapose! h
  simp [poly, MvPolynomial.coeff_sum, h]

theorem eval_poly : (poly x).eval z = value z x := by simp [poly, value, MvPolynomial.eval_monomial, expo]

theorem exists_poly {f : MvPolynomial σ ℂ} (h : ∀ s, f.degreeOf s < M) : ∃ x : (σ → Fin M) → ℂ, f = poly x := by
  refine ⟨fun k => f.coeff (expo k), MvPolynomial.ext _ _ fun k => by_contra fun hk => ?_⟩
  obtain ⟨l, rfl⟩ : ∃ l : σ → Fin M, expo l = k := by
    obtain h0 | h0 := eq_or_ne (f.coeff k) 0
    · exact exists_expo fun e => hk (h0.trans e.symm)
    · exact ⟨fun s => ⟨k s, (MvPolynomial.monomial_le_degreeOf s (MvPolynomial.mem_support_iff.2 h0)).trans_lt (h s)⟩, by simp [expo]⟩
  exact hk (by rw [coeff_poly])

theorem mem_body {B : Box m σ} {A : B.I → B.J → ℂ} {W N : ℕ} (hM : ∀ j s, (B.degree j s : ℝ) * N < M) (hW : W ≤ M) {x : Jet m σ W ℂ} :
    x ∈ B.body A W N ↔ ∃ f : B.J → (σ → Fin M) → ℂ, (∀ j k, f j k ≠ 0 → ∀ s, (k s : ℕ) ≤ (B.degree j s : ℝ) * N) ∧ (∀ j, ‖f j‖ ≤ (B.size : ℝ) ^ N) ∧
      (∀ i, discNorm (B.centre i) (B.radius i) M (∑ j, A i j • f j) ≤ (B.bound i : ℝ) ^ N) ∧ x = resize W fun k => f (B.out k.1) k.2 := by
  have hv (f : B.J → (σ → Fin M) → ℂ) (i z) : value z (∑ j, A i j • f j) = ∑ j, A i j * (poly (f j)).eval z := by
    simp only [eval_poly, value, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_sum, mul_assoc]
    exact sum_comm
  have ho (f : B.J → (σ → Fin M) → ℂ) (μ k) : resize W (fun k : m × _ => f (B.out k.1) k.2) (μ, k) = (poly (f (B.out μ))).coeff (expo k) := by
    rw [resize_apply, dite_eq_left fun s => (k s).2.trans_le hW]
    exact (coeff_poly _).symm
  constructor
  · rintro ⟨g, hd, hs, hb, hx⟩
    choose f hf using fun j => exists_poly (f := g j) (M := M) fun s => mod_cast (hd j s).trans_lt (hM j s)
    simp only [hf] at hd hs hb hx
    refine ⟨f, fun j k h s => le_trans ?_ (hd j s), fun j => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_,
      fun i => (discNorm_le (by positivity)).2 fun z hz => hv f i z ▸ hb i z hz, funext fun k => (hx _ _).trans (ho ..).symm⟩
    · exact Nat.cast_le.2 (MvPolynomial.monomial_le_degreeOf s (m := expo k) (by simpa [coeff_poly]))
    · simpa only [coeff_poly] using hs j (expo k)
  · rintro ⟨f, hd, hs, hb, rfl⟩
    refine ⟨fun j => poly (f j), fun j s => (Nat.le_floor_iff (by positivity)).1 (MvPolynomial.degreeOf_le_iff.2 fun k hk => ?_),
      fun j k => ?_, fun i z hz => hv f i z ▸ (le_discNorm hz).trans (hb i), ho f⟩
    · rw [MvPolynomial.mem_support_iff] at hk
      obtain ⟨l, rfl⟩ := exists_expo hk
      exact Nat.le_floor (hd j l (by rwa [coeff_poly] at hk) s)
    · obtain h | h := eq_or_ne ((poly (f j)).coeff k) 0
      · simp [h]
      · obtain ⟨l, rfl⟩ := exists_expo h
        exact coeff_poly l ▸ (norm_le_pi_norm _ l).trans (hs j)

end PCurvatureTheory.Hull.Boxes.Body
