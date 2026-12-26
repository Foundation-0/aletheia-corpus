/- Reading edition
Gathers basic facts about Witt vector initial segments and shifted tails, diagonal
rescaling of polynomial variables, Laurent polynomials with bounded top degree, and
subgroups of polynomials defined coefficientwise.
-/

import P.Arithmetic.W.WittDirectionalAndRescalingReductions

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial)

namespace DirectionalSlotDegreeBound

section PrimeCoefficients
variable {p : ℕ} [hp : Fact p.Prime] {B : Type} [CommRing B]

omit hp in
theorem init_coeff_eq_ite (x : WittVector p B) (n i : ℕ) :
    (WittVector.init n x).coeff i = if i < n then x.coeff i else 0 := by
  simp [WittVector.init, WittVector.select, WittVector.coeff_mk]

def wittTail (n : ℕ) (x : WittVector p B) : WittVector p B :=
  WittVector.mk p fun i => x.coeff (i + n)

theorem eq_init_add_iterate_verschiebung_tail2 (x : WittVector p B) (n : ℕ) :
    x = WittVector.init n x + WittVector.verschiebung^[n] (wittTail n x) := by
  ext i
  rw [WittVector.coeff_add_of_disjoint]
  · rw [init_coeff_eq_ite]
    split_ifs with h
    · rw [WittVector.iterate_verschiebung_coeff_eq_zero _ h, add_zero]
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + n := ⟨i - n, by omega⟩
      rw [WittVector.iterate_verschiebung_coeff, zero_add, wittTail, WittVector.coeff_mk]
  · intro k
    rw [init_coeff_eq_ite]
    split_ifs with h
    · exact Or.inr (WittVector.iterate_verschiebung_coeff_eq_zero _ h)
    · exact Or.inl rfl

theorem teichmuller_mul_coeff [CharP B p] (t : B) (g : WittVector p B) (n : ℕ) :
    (WittVector.teichmuller p t * g).coeff n = t ^ p ^ n * g.coeff n := by
  induction n generalizing t g with
  | zero => simp [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
  | succ n ih =>
    have hg := eq_init_add_iterate_verschiebung_tail2 g 1
    have h1 : WittVector.init 1 g = WittVector.teichmuller p (g.coeff 0) := by
      ext i
      rw [init_coeff_eq_ite]
      rcases i with _ | i
      · simp [WittVector.teichmuller_coeff_zero]
      · simp only [show ¬ (i + 1 < 1) by omega, ↓reduceIte]
        rw [WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega)]
    have hF : WittVector.frobenius (WittVector.teichmuller p t) =
        WittVector.teichmuller p (t ^ p) := by
      ext i
      rw [WittVector.coeff_frobenius_charP]
      rcases i with _ | i
      · rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero]
      · rw [WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega),
          WittVector.teichmuller_coeff_pos p _ (i + 1) (by omega), zero_pow hp.out.ne_zero]
    have key : WittVector.teichmuller p t * g = WittVector.teichmuller p (t * g.coeff 0) +
        WittVector.verschiebung (WittVector.teichmuller p (t ^ p) * wittTail 1 g) := by
      conv_lhs => rw [hg, h1]
      rw [mul_add, ← map_mul, Function.iterate_one, mul_comm (WittVector.teichmuller p t),
        ← WittVector.verschiebung_mul_frobenius, hF, mul_comm (wittTail 1 g)]
    rw [key, WittVector.coeff_add_of_disjoint, WittVector.teichmuller_coeff_pos p _ (n + 1)
      (by omega), zero_add, WittVector.verschiebung_coeff_succ, ih, wittTail,
      WittVector.coeff_mk, ← pow_mul, ← pow_succ']
    intro k
    rcases k with _ | k
    · exact Or.inr (WittVector.verschiebung_coeff_zero _)
    · exact Or.inl (WittVector.teichmuller_coeff_pos p _ (k + 1) (by omega))

theorem init_add_coeff_of_lt {x y : WittVector p B} {n j : ℕ} (hj : j < n) :
    (WittVector.init n x + y).coeff j = (x + y).coeff j := by
  have h := congrArg (fun z => WittVector.coeff z j) (WittVector.init_add (WittVector.init n x) y n)
  have h' := congrArg (fun z => WittVector.coeff z j) (WittVector.init_add x y n)
  simp only [init_coeff_eq_ite, hj, ↓reduceIte, WittVector.init_init] at h h'
  rw [h, h']

theorem mem_witt_map_range_iff {G : Subring B} {x : WittVector p B} :
    x ∈ (WittVector.map (p := p) G.subtype).range ↔ ∀ j, x.coeff j ∈ G := by
  constructor
  · rintro ⟨y, rfl⟩ j
    rw [WittVector.map_coeff]
    exact (y.coeff j).2
  · intro h
    exact ⟨WittVector.mk p fun j => ⟨x.coeff j, h j⟩, by ext j; simp [WittVector.map_coeff]⟩

end PrimeCoefficients

section MvPolynomialCoeffs
variable {σ B : Type} [CommRing B]

def scaleVariables (u : σ → B) : MvPolynomial σ B →+* MvPolynomial σ B :=
  eval₂Hom C fun v => C (u v) * X v

theorem torusRescaleHom_monomial (u : σ → B) (I : σ →₀ ℕ) (b : B) :
    scaleVariables u (monomial I b) = monomial I ((I.prod fun v e => u v ^ e) * b) := by
  rw [scaleVariables, coe_eval₂Hom, eval₂_monomial]
  simp only [mul_pow, Finsupp.prod_mul, ← map_pow, ← map_finsuppProd]
  rw [monomial_eq, ← mul_assoc, ← map_mul, mul_comm b]

theorem coeff_torusRescaleHom (u : σ → B) (g : MvPolynomial σ B) (I : σ →₀ ℕ) :
    (scaleVariables u g).coeff I = (I.prod fun v e => u v ^ e) * g.coeff I := by
  classical
  induction g using MvPolynomial.induction_on' with
  | monomial J b =>
    rw [torusRescaleHom_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  | add g h hg hh => simp [hg, hh, mul_add]

theorem finsupp_prod_pow_eq_pow_weight {α M : Type} [CommMonoid M] (I : α →₀ ℕ) (w : α → ℕ) (a : M) :
    (I.prod fun v e => (a ^ w v) ^ e) = a ^ Finsupp.weight w I := by
  simp only [← pow_mul, Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply,
    Finsupp.sum, smul_eq_mul, mul_comm]

end MvPolynomialCoeffs

section Filtration
variable {R : Type} [CommRing R]

def laurentDegreeAtMost (R : Type) [CommRing R] (D : ℤ) : AddSubgroup (LaurentPolynomial R) where
  carrier := {x | ∀ n, D < n → x.coeff n = 0}
  add_mem' {x y} hx hy n hn := by
    have h1 : x.coeff n = 0 := hx n hn
    have h2 : y.coeff n = 0 := hy n hn
    simp [AddMonoidAlgebra.coeff_add, h1, h2]
  zero_mem' n _ := by simp
  neg_mem' {x} hx n hn := by
    have h1 : x.coeff n = 0 := hx n hn
    simp [AddMonoidAlgebra.coeff_neg, h1]

theorem laurent_degree_bound_mul_mem {D E : ℤ} {x y : LaurentPolynomial R} (hx : x ∈ laurentDegreeAtMost R D)
    (hy : y ∈ laurentDegreeAtMost R E) : x * y ∈ laurentDegreeAtMost R (D + E) := by
  classical
  intro n hn
  by_contra h
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1
    (AddMonoidAlgebra.support_coeff_mul_subset x y (Finsupp.mem_support_iff.2 h))
  have ha' : a ≤ D := not_lt.1 fun h' => Finsupp.mem_support_iff.1 ha (hx a h')
  have hb' : b ≤ E := not_lt.1 fun h' => Finsupp.mem_support_iff.1 hb (hy b h')
  omega

theorem laurent_degree_bound_mono2 {D E : ℤ} (h : D ≤ E) : laurentDegreeAtMost R D ≤ laurentDegreeAtMost R E :=
  fun _ hx n hn => hx n (lt_of_le_of_lt h hn)

theorem laurent_C_mem_degree_zero (r : R) : LaurentPolynomial.C r ∈ laurentDegreeAtMost R 0 := by
  intro n hn
  rw [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_of_ne (by omega)]

theorem laurent_T_mem_degree (n : ℤ) : (LaurentPolynomial.T n : LaurentPolynomial R) ∈
    laurentDegreeAtMost R n := by
  intro j hj
  rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (by omega)]

def coeffwiseSubgroup {σ B : Type} [CommRing B] (F : AddSubgroup B) :
    AddSubgroup (MvPolynomial σ B) where
  carrier := {g | ∀ I, g.coeff I ∈ F}
  add_mem' hg hh I := by simpa using F.add_mem (hg I) (hh I)
  zero_mem' I := by simp
  neg_mem' hg I := by simpa using F.neg_mem (hg I)

variable {σ B : Type} [CommRing B]

theorem mul_mem_of_coeff_mul_mem {F₁ F₂ F₃ : AddSubgroup B}
    (hF : ∀ x ∈ F₁, ∀ y ∈ F₂, x * y ∈ F₃) {g h : MvPolynomial σ B} (hg : g ∈ coeffwiseSubgroup F₁)
    (hh : h ∈ coeffwiseSubgroup F₂) : g * h ∈ coeffwiseSubgroup F₃ := fun I => by
  classical
  rw [coeff_mul]
  exact sum_mem fun q _ => hF _ (hg _) _ (hh _)

theorem coeffwiseSubgroup_mono {F₁ F₂ : AddSubgroup B} (h : F₁ ≤ F₂) :
    (coeffwiseSubgroup F₁ : AddSubgroup (MvPolynomial σ B)) ≤ coeffwiseSubgroup F₂ :=
  fun _ hg I => h (hg I)

theorem C_mem_coeffwiseSubgroup {F : AddSubgroup B} {b : B} (hb : b ∈ F) :
    (C b : MvPolynomial σ B) ∈ coeffwiseSubgroup F := fun I => by
  classical
  rw [coeff_C]
  split_ifs
  · exact hb
  · exact F.zero_mem

theorem X_mem_coeffwiseSubgroup {F : AddSubgroup B} (h1 : (1 : B) ∈ F) (v : σ) :
    (X v : MvPolynomial σ B) ∈ coeffwiseSubgroup F := fun I => by
  classical
  rw [coeff_X]
  split_ifs
  · exact h1
  · exact F.zero_mem

end Filtration

section Evaluation
variable {p : ℕ} [Fact p.Prime]

theorem ev_map_eq {K A B ι : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A]
    [Algebra K B] {dep : ι → ℕ} (φ : A →+* B) (hφ : ∀ r, φ (algebraMap K A r) = algebraMap K B r)
    (z : CoordinateFamily p ι A) (Q : CoordPolynomial K dep) : φ (ev K dep z Q) = ev K dep (CoordinateFamily.map φ z) Q := by
  simp only [ev, aeval_def, eval₂_comp_left]
  have h : φ.comp (algebraMap K A) = algebraMap K B := RingHom.ext hφ
  rw [h]
  congr 1

omit [Fact p.Prime] in
theorem ev_eq_of_truncate_eq {K S ι : Type} [Field K] [CommRing S] [Algebra K S] {n : ℕ}
    {z z' : CoordinateFamily p ι S} (h : ∀ l j, j < n + 1 → (z l).coeff j = (z' l).coeff j)
    (Q : CoordPolynomial K fun _ : ι => n + 1) : ev K _ z Q = ev K _ z' Q := by
  simp only [ev]
  congr 2
  funext v
  exact h _ _ v.2

def wittIndex {ι : Type} (n : ℕ) (l : ι) (j : ℕ) (h : j < n + 1) :
    CoordIndex fun _ : ι => n + 1 :=
  ⟨(l, j), h⟩

@[simp] theorem wittIndex_fst {ι : Type} (n : ℕ) (l : ι) (j : ℕ) (h : j < n + 1) :
    (wittIndex n l j h).1.1 = l := rfl

@[simp] theorem wittIndex_snd {ι : Type} (n : ℕ) (l : ι) (j : ℕ) (h : j < n + 1) :
    (wittIndex n l j h).1.2 = j := rfl

omit [Fact p.Prime] in
theorem witt_variable_coeff_of_lt {K ι : Type} [CommRing K] (n : ℕ) (l : ι) (j : ℕ) :
    (wittVariables p (fun _ : ι => n + 1) K l).coeff j =
      if h : j < n + 1 then X (wittIndex n l j h) else 0 := by
  unfold wittVariables
  rw [WittVector.coeff_mk]
  rfl

theorem witt_map_map_comp {A B D : Type} [CommRing A] [CommRing B] [CommRing D] (f : B →+* D)
    (g : A →+* B) (w : WittVector p A) :
    WittVector.map f (WittVector.map g w) = WittVector.map (f.comp g) w := by
  ext j
  simp [WittVector.map_coeff]

end Evaluation

end DirectionalSlotDegreeBound
end ArithmeticCore.FixedDegree2
