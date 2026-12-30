import PCurvature.ZeroEstimate.Basic

noncomputable section

namespace PCurvatureTheory.Zero.Tangent

open Polynomial

variable {R L ι : Type} [CommRing R] [CommRing L] [Fintype ι] [DecidableEq ι]

theorem map_smul' (φ : R →+* L) (c : R) (M : Matrix ι ι R) : (c • M).map φ = φ c • M.map φ := by ext; simp

theorem map_sub' (φ : R →+* L) (M N : Matrix ι ι R) : (M - N).map φ = M.map φ - N.map φ := by ext; simp

theorem exists_quotient (I : Ideal R) : ∃ (L : Type) (_ : CommRing L) (φ : R →+* L), ∀ y, φ y = 0 ↔ y ∈ I :=
  ⟨R ⧸ I, inferInstance, Ideal.Quotient.mk I, fun _ => Ideal.Quotient.eq_zero_iff_mem⟩

def shift (q : R[X]) : R[X] →+* R[X][X] := eval₂RingHom (C.comp C) (C q * X + C X)

theorem coeff_shift (q f : R[X]) (i : ℕ) : (shift q f).coeff i = q ^ i * hasseDeriv i f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg, mul_add]
  | monomial n c =>
    have : (C q * X + C X : R[X][X]) ^ n = ((X + C X) ^ n).comp (C q * X) := by simp
    rw [shift, coe_eval₂RingHom, eval₂_monomial, this, RingHom.comp_apply, coeff_C_mul, comp_C_mul_X_coeff, coeff_X_add_C_pow,
      hasseDeriv_monomial, ← C_mul_X_pow_eq_monomial]
    simp; ring

def transport (p : ℕ) (G : ℕ → Matrix ι ι R) : Matrix ι ι R[X] := .of fun a b => ∑ i ∈ Finset.range (p + 1), monomial i (G i a b)

theorem coeff_transport (p i : ℕ) (G : ℕ → Matrix ι ι R) (a b : ι) : (transport p G a b).coeff i = if i ≤ p then G i a b else 0 := by
  simp [transport, coeff_monomial]

variable (p : ℕ) (q : R[X]) (G G' : ℕ → Matrix ι ι R[X]) (f : Matrix ι ι R[X]) (g : R[X])

def defect : Matrix ι ι R[X][X] :=
  C g • (f.map (shift q) * transport p G) - shift q g • (transport p G * f.map C) - (C g * shift q g) • transport p G'

def Exact : Prop := ∀ a b, X ^ (p + 1) ∣ defect p q G G' f g a b

variable {p q G G' f g}

theorem exact_smul [IsDomain R] {k : R[X]} (hk : k ≠ 0) : Exact p q G G' (k • f) (k * g) ↔ Exact p q G G' f g := by
  have : defect p q G G' (k • f) (k * g) = (C k * shift q k) • defect p q G G' f g := by
    simp only [defect, map_smul', map_mul, Matrix.smul_mul, Matrix.mul_smul]
    module
  refine forall₂_congr fun a b => ?_
  rw [this]
  exact ⟨prime_X.pow_dvd_of_dvd_mul_left _ (by simp [X_dvd_iff, coeff_shift, hk]), fun h => h.mul_left _⟩

theorem Exact.scalar {c : R} (h : Exact p q G G' (C c • 1) 1) : G' p = 0 := by
  refine Matrix.ext fun a b => ?_
  have hc : shift q (C c) = C (C c) := by simp [shift]
  simpa [defect, map_smul', hc, coeff_transport] using X_pow_dvd_iff.1 (h a b) p p.lt_succ_self

theorem Exact.first (h : Exact p q G G' f g) (hp : 1 ≤ p) (h0 : G 0 = 1) (h0' : G' 0 = 0) :
    g ^ 2 • G' 1 = q • (g • f.map derivative - derivative g • f) + g • (f * G 1 - G 1 * f) := by
  refine Matrix.ext fun a b => ?_
  have := X_pow_dvd_iff.1 (h a b) 1 (by omega)
  simp [defect, Matrix.mul_apply, mul_coeff_one, coeff_transport, coeff_shift, hp, h0, h0', Matrix.one_apply, Finset.sum_add_distrib] at this ⊢
  linear_combination -this

def Deg (d m : ℕ) (P : R[X][X]) : Prop := ∀ i, (P.coeff i).natDegree ≤ m + i * d

theorem Deg.mul {d m n : ℕ} {P Q : R[X][X]} (h : Deg d m P) (h' : Deg d n Q) : Deg d (m + n) (P * Q) := fun i => by
  rw [coeff_mul]
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => (natDegree_mul_le_of_le (h _) (h' _)).trans ?_
  rw [← Finset.mem_antidiagonal.1 hj]; linarith

theorem Deg.sum {d m : ℕ} {P : ι → R[X][X]} (h : ∀ a, Deg d m (P a)) : Deg d m (∑ a, P a) := fun i => by
  simpa using natDegree_sum_le_of_forall_le Finset.univ _ fun a _ => h a i

theorem Deg.sub {d m : ℕ} {P Q : R[X][X]} (h : Deg d m P) (h' : Deg d m Q) : Deg d m (P - Q) := fun i => by
  simpa using natDegree_sub_le_of_le (h i) (h' i)

theorem deg_defect {d D : ℕ} (hq : q.natDegree ≤ d) (hG : ∀ i ≤ p, ∀ a b, (G i a b).natDegree ≤ i * d)
    (hG' : ∀ i ≤ p, ∀ a b, (G' i a b).natDegree ≤ i * d) (hf : ∀ a b, (f a b).natDegree ≤ D) (hg : g.natDegree ≤ D) (a b : ι) :
    Deg d (D + D) (defect p q G G' f g a b) := by
  have hC {k : R[X]} (h : k.natDegree ≤ D) : Deg d D (C k) := fun i => by rw [coeff_C]; split_ifs <;> simp [*]
  have hs {k : R[X]} (h : k.natDegree ≤ D) : Deg d D (shift q k) := fun i => by
    rw [coeff_shift, add_comm]
    exact natDegree_mul_le_of_le (natDegree_pow_le_of_le i hq) ((natDegree_hasseDeriv_le _ _).trans (by omega))
  have hT {G : ℕ → Matrix ι ι R[X]} (h : ∀ i ≤ p, ∀ a b, (G i a b).natDegree ≤ i * d) (a b) : Deg d 0 (transport p G a b) := fun i => by
    rw [coeff_transport]; split_ifs with hi <;> simp [h i, hi]
  exact (((hC hg).mul (Deg.sum fun k => (hs (hf a k)).mul (hT hG k b))).sub
    ((hs hg).mul (Deg.sum fun k => by simpa using (hT hG a k).mul (hC (hf k b))))).sub (((hC hg).mul (hs hg)).mul (hT hG' a b))

theorem map_shift (φ : R[X][X] →+* L) (hz : φ X ^ (p + 1) = 0) {n : ℕ} (hx : φ (C X) ^ n = 0) {Z : Matrix ι ι R[X]}
    (h : ∀ i ≤ p, ∀ a b, X ^ n ∣ q ^ i * hasseDeriv i (Z a b) - G i a b) : Z.map (φ.comp (shift q)) = (transport p G).map φ := by
  refine Matrix.ext fun a b => ?_
  obtain ⟨u, hu⟩ : X ^ (p + 1) ∣ shift q (Z a b) - transport p (fun i => Z.map fun y => q ^ i * hasseDeriv i y) a b :=
    X_pow_dvd_iff.2 fun i hi => by simp [coeff_shift, coeff_transport, Nat.le_of_lt_succ hi]
  rw [Matrix.map_apply, RingHom.comp_apply, sub_eq_iff_eq_add.1 hu, map_add, map_mul, map_pow, hz, zero_mul, zero_add]
  simp only [transport, Matrix.map_apply, Matrix.of_apply, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨v, hv⟩ := h i (Finset.mem_range_succ_iff.1 hi) a b
  simp [sub_eq_iff_eq_add.1 hv, ← C_mul_X_pow_eq_monomial, hx]

theorem exact_of_congr {d D n : ℕ} (deg : ∀ a b, Deg d D (defect p q G G' f g a b)) (hn : D + p * d < n) {Z Z' : Matrix ι ι R[X]}
    {c : Matrix ι ι R} (h0 : Z.map constantCoeff = 1) (hZ : ∀ i ≤ p, ∀ a b, X ^ n ∣ q ^ i * hasseDeriv i (Z a b) - (G i * Z) a b)
    (hZ' : ∀ i ≤ p, ∀ a b, X ^ n ∣ q ^ i * hasseDeriv i (Z' a b) - (G' i * Z + G i * Z') a b)
    (h : ∀ a b, X ^ (n + p) ∣ (g • (Z' - Z * c.map C) - f * Z) a b) : Exact p q G G' f g := by
  let I : Ideal R[X][X] := .span {X ^ (p + 1), C (X ^ n)}
  suffices key : ∀ {L : Type} [CommRing L] (φ : R[X][X] →+* L), φ X ^ (p + 1) = 0 → φ (C X) ^ n = 0 → (defect p q G G' f g).map φ = 0 by
    intro a b
    obtain ⟨L, _, φ, hφ⟩ := exists_quotient I
    have := key φ (by rw [← map_pow, hφ]; exact Ideal.subset_span (by simp)) (by rw [← map_pow, hφ]; exact Ideal.subset_span (by simp))
    obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.1 ((hφ _).1 (congr_fun₂ this a b))
    refine X_pow_dvd_iff.2 fun i hi => Polynomial.ext fun j => ?_
    rcases lt_or_ge j n with hj | hj
    · rw [← huv, coeff_add, coeff_mul_C]
      simp [coeff_mul_X_pow', hj.not_ge, Nat.le_of_lt_succ hi |>.not_gt]
    · exact coeff_eq_zero_of_natDegree_lt ((deg a b i).trans_lt (by nlinarith))
  intro L _ φ hz hx
  have mul (G : ℕ → Matrix ι ι R[X]) (Z : Matrix ι ι R[X]) : transport p (fun i => G i * Z) = transport p G * Z.map C :=
    Matrix.ext fun a b => Polynomial.ext fun i => by simp [coeff_transport, Matrix.mul_apply]
  have add (G G' : ℕ → Matrix ι ι R[X]) : transport p (fun i => G i + G' i) = transport p G + transport p G' :=
    Matrix.ext fun a b => by simp [transport, Finset.sum_add_distrib]
  have e1 := map_shift φ hz hx hZ
  have e2 := map_shift φ hz hx hZ'
  have e (ψ : R[X] →+* L) (hψ : ψ X ^ (n + p) = 0) : f.map ψ * Z.map ψ = ψ g • (Z'.map ψ - Z.map ψ * (c.map C).map ψ) := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← map_sub', ← map_smul', eq_comm, ← sub_eq_zero, ← map_sub']
    refine Matrix.ext fun a b => ?_
    obtain ⟨u, hu⟩ := h a b
    rw [Matrix.map_apply, hu]; simp [hψ]
  have e3 := e (φ.comp C) (by simp [pow_add, hx])
  have e4 := e (φ.comp (shift q)) (by
    simpa [shift] using (Commute.all _ _).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero (k := n + p)
      (show (φ (C q) * φ X) ^ (p + 1) = 0 by rw [mul_pow, hz, mul_zero]) hx (by omega))
  have unit : IsUnit (Z.map (φ.comp C)) := by
    obtain ⟨u, hu⟩ : X ∣ Z.det - 1 := X_dvd_iff.2 (by rw [← constantCoeff_apply, map_sub, RingHom.map_det, RingHom.mapMatrix_apply, h0]; simp)
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det, sub_eq_iff_eq_add.1 hu, map_add, map_one]
    exact IsNilpotent.isUnit_add_one ⟨n, by simp [mul_pow, hx]⟩
  have comp (ψ : R[X] →+* R[X][X]) (M : Matrix ι ι R[X]) : (M.map ψ).map φ = M.map (φ.comp ψ) := rfl
  rw [e1, e2, add, mul, mul, mul, Matrix.map_add _ (map_add φ),
    show (c.map C).map (φ.comp (shift q)) = (c.map C).map (φ.comp C) by ext; simp [shift]] at e4
  simp only [Matrix.map_mul, comp] at e4
  rw [← unit.mul_left_eq_zero]
  simp only [defect, map_sub', map_smul', Matrix.map_mul, comp, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, e3, e4,
    Matrix.mul_smul, Matrix.mul_sub, map_mul, RingHom.comp_apply]
  module

end PCurvatureTheory.Zero.Tangent
