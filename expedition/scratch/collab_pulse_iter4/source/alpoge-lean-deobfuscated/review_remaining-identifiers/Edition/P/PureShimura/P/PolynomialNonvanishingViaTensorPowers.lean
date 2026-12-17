/- Reading edition
Linearizes polynomial functions of matrix entries through tensor powers of an augmented
matrix, then uses unipotent-type hypotheses to find bounded-index open subgroups where
given polynomials in an l-adic representation stay nonzero.
-/

import Mathlib
import P.PureShimura.L.LAdicRepresentationStatementLibrary
import P.PureShimura.A.AdicNonvanishingOnNormalSubgroups
import P.PureShimura.T.TorsionFreeSpectraOfCongruentMatrices

set_option autoImplicit false
noncomputable section
namespace PureShimura2.EffectiveLieBound
open Matrix NumberField Module
open L (harm)
open Transfer4 (RulePiece queryKey Lower2 logT ForwardStep)
open E (ComplexSubfield IsMinimalFlat toPadicSquareMatrix IsConjugateAtLevel BoundedFrobeniusPrime)
open GeometricPointStabilizers hiding Place2 GeneralPosition2 IteratedContraction
open PadicLevelBounds (Val RationalPeriodMap Place2 Condition productCoeff RootDecomposition)

section
variable {R : Type} [CommRing R] {κ : Type} [Fintype κ] [DecidableEq κ]

def augmentMatrix (y : Matrix κ κ R) : Matrix (Option κ) (Option κ) R := fun a b =>
  match a, b with
  | some a, some b => y a b
  | none, none => 1
  | _, _ => 0

lemma augmentMatrix_mul (y z : Matrix κ κ R) : augmentMatrix (y * z) = augmentMatrix y * augmentMatrix z := by
  ext a b
  cases a <;> cases b <;> simp [augmentMatrix, Matrix.mul_apply, Fintype.sum_option]

lemma augmentMatrix_one : augmentMatrix (1 : Matrix κ κ R) = 1 := by
  ext a b
  cases a <;> cases b <;> simp [augmentMatrix, Matrix.one_apply]

lemma augmentMatrix_map {S : Type} [CommRing S] (f : R →+* S) (y : Matrix κ κ R) :
    augmentMatrix (y.map f) = (augmentMatrix y).map f := by
  ext a b
  cases a <;> cases b <;> simp [augmentMatrix]

end

section
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

def tensorPowerMatrix (k : ℕ) (Y : Matrix ι ι R) : Matrix (Fin k → ι) (Fin k → ι) R := fun a b => ∏ t, Y (a t) (b t)

lemma tensorPowerMatrix_mul (k : ℕ) (Y Z : Matrix ι ι R) : tensorPowerMatrix k (Y * Z) = tensorPowerMatrix k Y * tensorPowerMatrix k Z := by
  ext a b
  simp only [tensorPowerMatrix, Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.prod_mul_distrib]

lemma tensorPowerMatrix_one (k : ℕ) : tensorPowerMatrix k (1 : Matrix ι ι R) = 1 := by
  ext a b
  by_cases h : a = b
  · subst h; simp [tensorPowerMatrix, Matrix.one_apply]
  · obtain ⟨t, ht⟩ := Function.ne_iff.mp h
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [Matrix.one_apply, ht])

lemma tensorPowerMatrix_map {S : Type} [CommRing S] (f : R →+* S) (k : ℕ) (Y : Matrix ι ι R) :
    tensorPowerMatrix k (Y.map f) = (tensorPowerMatrix k Y).map f := by
  ext a b
  simp [tensorPowerMatrix, map_prod]

lemma tensorPowerMatrix_cons (k : ℕ) (Y : Matrix ι ι R) (x x' : ι) (p q : Fin k → ι) :
    tensorPowerMatrix (k + 1) Y (Fin.cons x p) (Fin.cons x' q) = Y x x' * tensorPowerMatrix k Y p q := by
  simp [tensorPowerMatrix, Fin.prod_univ_succ]

end

section
variable {R : Type} [CommRing R] {κ : Type} [Fintype κ] [DecidableEq κ]

def isTensorLinearOfDegree (k : ℕ) (f : Matrix κ κ R → R) : Prop :=
  ∃ w : (Fin k → Option κ) → (Fin k → Option κ) → R, ∀ y, f y = ∑ p, ∑ q, w p q * tensorPowerMatrix k (augmentMatrix y) p q

lemma isTensorLinear_zero (k : ℕ) : isTensorLinearOfDegree k (fun _ : Matrix κ κ R => 0) :=
  ⟨fun _ _ => 0, fun y => by simp⟩

lemma isTensorLinear_add {k : ℕ} {f g : Matrix κ κ R → R} (hf : isTensorLinearOfDegree k f) (hg : isTensorLinearOfDegree k g) :
    isTensorLinearOfDegree k (fun y => f y + g y) := by
  obtain ⟨w, hw⟩ := hf
  obtain ⟨w', hw'⟩ := hg
  refine ⟨fun p q => w p q + w' p q, fun y => ?_⟩
  dsimp only
  rw [hw y, hw' y, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ => by ring

lemma isTensorLinear_const_mul {k : ℕ} (c : R) {f : Matrix κ κ R → R} (hf : isTensorLinearOfDegree k f) :
    isTensorLinearOfDegree k (fun y => c * f y) := by
  obtain ⟨w, hw⟩ := hf
  refine ⟨fun p q => c * w p q, fun y => ?_⟩
  dsimp only
  rw [hw y, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by ring

lemma isTensorLinear_one (k : ℕ) : isTensorLinearOfDegree k (fun _ : Matrix κ κ R => 1) := by
  refine ⟨fun p q => if p = (fun _ => none) ∧ q = (fun _ => none) then 1 else 0, fun y => ?_⟩
  simp only [ite_and, ite_mul, one_mul, zero_mul]
  simp [Finset.sum_ite_eq', tensorPowerMatrix, augmentMatrix]

omit [Fintype κ] in
lemma sum_fin_cons_split {M : Type} [AddCommMonoid M] [Fintype κ] {k : ℕ} (F : (Fin (k + 1) → Option κ) → M) :
    ∑ P, F P = ∑ x, ∑ p : Fin k → Option κ, F (Fin.cons x p) := by
  rw [← (Fin.consEquiv fun _ => Option κ).sum_comp, Fintype.sum_prod_type]
  rfl

lemma isTensorLinear_entry_mul {k : ℕ} (u v : Option κ) {f : Matrix κ κ R → R} (hf : isTensorLinearOfDegree k f) :
    isTensorLinearOfDegree (k + 1) (fun y => augmentMatrix y u v * f y) := by
  obtain ⟨w, hw⟩ := hf
  refine ⟨fun P Q => if P 0 = u ∧ Q 0 = v then w (Fin.tail P) (Fin.tail Q) else 0, fun y => ?_⟩
  dsimp only
  rw [hw y, Finset.mul_sum]
  symm
  rw [sum_fin_cons_split]
  have : ∀ (x : Option κ) (p : Fin k → Option κ), (∑ Q, (if (Fin.cons x p : Fin (k + 1) → Option κ) 0 = u ∧ Q 0 = v
      then w (Fin.tail (Fin.cons x p : Fin (k + 1) → Option κ)) (Fin.tail Q) else 0) *
      tensorPowerMatrix (k + 1) (augmentMatrix y) (Fin.cons x p) Q) =
      if x = u then ∑ q, w p q * (augmentMatrix y u v * tensorPowerMatrix k (augmentMatrix y) p q) else 0 := by
    intro x p
    rw [sum_fin_cons_split]
    simp only [Fin.cons_zero, Fin.tail_cons, tensorPowerMatrix_cons]
    by_cases hx : x = u
    · subst hx
      simp only [true_and, if_true]
      rw [Finset.sum_eq_single v]
      · simp only [if_true]
        try exact Finset.sum_congr rfl fun q _ => by ring
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ v) h
    · simp [hx]
  simp only [this]
  rw [Finset.sum_eq_single u]
  · simp only [if_true]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ u) h

lemma isTensorLinear_mono {j k : ℕ} (hjk : j ≤ k) {f : Matrix κ κ R → R} (hf : isTensorLinearOfDegree j f) : isTensorLinearOfDegree k f := by
  induction k, hjk using Nat.le_induction with
  | base => exact hf
  | succ k _ ih =>
    have := isTensorLinear_entry_mul (none : Option κ) none ih
    simpa [augmentMatrix] using this

lemma isTensorLinear_entry_pow_mul {j : ℕ} (a : κ × κ) (b : ℕ) {f : Matrix κ κ R → R} (hf : isTensorLinearOfDegree j f) :
    isTensorLinearOfDegree (j + b) (fun y => y a.1 a.2 ^ b * f y) := by
  induction b with
  | zero => simpa using hf
  | succ b ih =>
    have := isTensorLinear_entry_mul (some a.1) (some a.2) ih
    rw [← add_assoc]
    convert this using 2 with y
    simp [augmentMatrix, pow_succ]
    ring

lemma isTensorLinear_monomial (α : κ × κ →₀ ℕ) :
    isTensorLinearOfDegree (α.sum fun _ e => e) (fun y : Matrix κ κ R => α.prod fun x e => y x.1 x.2 ^ e) := by
  induction α using Finsupp.induction with
  | zero => simpa using isTensorLinear_one (R := R) (κ := κ) 0
  | single_add a b f ha hb ih =>
    have h := isTensorLinear_entry_pow_mul (R := R) a b ih
    have hs : ((Finsupp.single a b + f).sum fun _ e => e) = (f.sum fun _ e => e) + b := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl, add_comm]
    rw [hs]
    convert h using 2 with y
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    simp [Finsupp.prod_single_index]

lemma isTensorLinear_polynomial_eval (k : ℕ) (P : MvPolynomial (κ × κ) R) (hP : P.totalDegree ≤ k) :
    isTensorLinearOfDegree k (fun y : Matrix κ κ R => MvPolynomial.eval (fun x => y x.1 x.2) P) := by
  have key : ∀ s : Finset (κ × κ →₀ ℕ), s ⊆ P.support →
      isTensorLinearOfDegree k (fun y : Matrix κ κ R => ∑ α ∈ s, P.coeff α * α.prod fun x e => y x.1 x.2 ^ e) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simpa using isTensorLinear_zero (R := R) (κ := κ) k
    | insert a s ha ih =>
      intro hs
      have h1 := ih (fun x hx => hs (Finset.mem_insert_of_mem hx))
      have hDegLe35 : (a.sum fun _ e => e) ≤ k :=
        (MvPolynomial.le_totalDegree (hs (Finset.mem_insert_self a s))).trans hP
      have h2 := isTensorLinear_const_mul (P.coeff a) (isTensorLinear_mono hDegLe35 (isTensorLinear_monomial (R := R) a))
      have := isTensorLinear_add h2 h1
      convert this using 2 with y
      rw [Finset.sum_insert ha]
  convert key P.support subset_rfl using 2 with y
  rw [MvPolynomial.eval_eq]
  rfl

end

section
variable {l : ℕ} [Fact l.Prime]

lemma norm_one_entry_le_one {ι : Type} [DecidableEq ι] (a b : ι) : ‖(1 : Matrix ι ι ℚ_[l]) a b‖ ≤ 1 := by
  by_cases h : a = b <;> simp [Matrix.one_apply, h]

lemma tensorPowerMatrix_close_to_one {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ 1)
    (Y : Matrix ι ι ℚ_[l]) (hY : ∀ p q, ‖Y p q - (1 : Matrix ι ι ℚ_[l]) p q‖ ≤ r) (k : ℕ) :
    ∀ a b, ‖tensorPowerMatrix k Y a b - (1 : Matrix (Fin k → ι) (Fin k → ι) ℚ_[l]) a b‖ ≤ r := by
  induction k with
  | zero =>
    intro a b
    have : a = b := Subsingleton.elim a b
    subst this
    simp [tensorPowerMatrix, hr0]
  | succ k ih =>
    intro a b
    rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail b, tensorPowerMatrix_cons]
    have hOneApply : (1 : Matrix (Fin (k + 1) → ι) (Fin (k + 1) → ι) ℚ_[l]) (Fin.cons (a 0) (Fin.tail a))
        (Fin.cons (b 0) (Fin.tail b)) =
        (1 : Matrix ι ι ℚ_[l]) (a 0) (b 0) * (1 : Matrix (Fin k → ι) (Fin k → ι) ℚ_[l]) (Fin.tail a) (Fin.tail b) := by
      simp only [Matrix.one_apply, Fin.cons_inj]
      by_cases h1 : a 0 = b 0 <;> by_cases h2 : Fin.tail a = Fin.tail b <;> simp [h1, h2]
    rw [hOneApply]
    have hx := hY (a 0) (b 0)
    have hT := ih (Fin.tail a) (Fin.tail b)
    set x := Y (a 0) (b 0)
    set T := tensorPowerMatrix k Y (Fin.tail a) (Fin.tail b)
    set u := (1 : Matrix ι ι ℚ_[l]) (a 0) (b 0)
    set v := (1 : Matrix (Fin k → ι) (Fin k → ι) ℚ_[l]) (Fin.tail a) (Fin.tail b)
    have hu : ‖u‖ ≤ 1 := norm_one_entry_le_one _ _
    have hVNormLe : ‖v‖ ≤ 1 := norm_one_entry_le_one _ _
    have hTNormLe : ‖T‖ ≤ 1 := by
      have : T = (T - v) + v := by ring
      rw [this]
      exact (Padic.nonarchimedean _ _).trans (max_le (hT.trans hr) hVNormLe)
    have : x * T - u * v = (x - u) * T + u * (T - v) := by ring
    rw [this]
    refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]; nlinarith [norm_nonneg (x - u), norm_nonneg T]
    · rw [norm_mul]; nlinarith [norm_nonneg u, norm_nonneg (T - v)]

lemma augmentMatrix_close_to_one {κ : Type} [Fintype κ] [DecidableEq κ] (r : ℝ) (hr0 : 0 ≤ r) (y : Matrix κ κ ℚ_[l])
    (hy : ∀ a b, ‖y a b - (1 : Matrix κ κ ℚ_[l]) a b‖ ≤ r) :
    ∀ p q, ‖augmentMatrix y p q - (1 : Matrix (Option κ) (Option κ) ℚ_[l]) p q‖ ≤ r := by
  intro p q
  cases p <;> cases q
  · simp [augmentMatrix, hr0]
  · simp [augmentMatrix, hr0]
  · simp [augmentMatrix, hr0]
  · simpa [augmentMatrix, Matrix.one_apply] using hy _ _

end

def pairingSum {n : ℕ} {R : Type} [CommRing R] (W : Fin n → Fin n → R) (Z : Matrix (Fin n) (Fin n) R) : R :=
  ∑ P, ∑ Q, W P Q * Z P Q

def pairingLinearMap {n : ℕ} {R : Type} [CommRing R] (W : Fin n → Fin n → R) : Matrix (Fin n) (Fin n) R →ₗ[R] R where
  toFun := pairingSum W
  map_add' Z Z' := by simp only [pairingSum, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r Z := by
    simp only [pairingSum, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => by ring

section
variable {l : ℕ} [Fact l.Prime]

lemma pairing_nonvanishing_complex_transfer {n c : ℕ}
    (hc : ∀ (G : Type) [Group G] (ϱ : G →* Matrix (Fin n) (Fin n) ℤ_[l])
      (ξ : Matrix (Fin n) (Fin n) ℤ_[l] →ₗ[ℤ_[l]] ℤ_[l]) (G₂ : Subgroup G) (s : G), G₂.Normal → (∃ g ∈ G₂, ξ (ϱ (s * g)) ≠ 0) →
      ∃ g₁ ∈ G₂, ∃ (N : Subgroup G) (M : ℕ), N.Normal ∧ N ≤ G₂ ∧ N.relIndex G₂ ≠ 0 ∧ N.relIndex G₂ ≤ c ∧
        (∀ g ∈ G₂, (∀ i j, (l : ℤ_[l]) ^ M ∣ (ϱ g - 1) i j) → g ∈ N) ∧ ∀ g ∈ N, ξ (ϱ (s * g₁ * g)) ≠ 0)
    {G : Type} [Group G] (ϱ : G →* Matrix (Fin n) (Fin n) ℤ_[l]) (i : ℚ_[l] →+* ℂ) (W : Fin n → Fin n → ℂ)
    (G₂ : Subgroup G) (s : G) (hG₂ : G₂.Normal)
    (hw : ∃ g ∈ G₂, pairingSum W ((ϱ (s * g)).map (i.comp PadicInt.Coe.ringHom)) ≠ 0) :
    ∃ g₁ ∈ G₂, ∃ (N : Subgroup G) (M : ℕ), N.Normal ∧ N ≤ G₂ ∧ N.relIndex G₂ ≠ 0 ∧ N.relIndex G₂ ≤ c ∧
      (∀ g ∈ G₂, (∀ i j, (l : ℤ_[l]) ^ M ∣ (ϱ g - 1) i j) → g ∈ N) ∧
      ∀ g ∈ N, pairingSum W ((ϱ (s * g₁ * g)).map (i.comp PadicInt.Coe.ringHom)) ≠ 0 := by
  obtain ⟨g, hg, hz⟩ := hw
  letI : Module ℚ_[l] ℂ := Module.compHom ℂ i
  have hSmulEq : ∀ (a : ℚ_[l]) (z : ℂ), a • z = i a * z := fun a z => rfl
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ_[l] ℂ,
      φ (pairingSum W ((ϱ (s * g)).map (i.comp PadicInt.Coe.ringHom))) ≠ 0 := by
    by_contra h
    push_neg at h
    exact hz ((Module.forall_dual_apply_eq_zero_iff ℚ_[l] _).1 h)
  set a : Fin n → Fin n → ℚ_[l] := fun P Q => φ (W P Q) with ha
  have hMatInt : ∀ Z : Matrix (Fin n) (Fin n) ℤ_[l],
      φ (pairingSum W (Z.map (i.comp PadicInt.Coe.ringHom))) = ∑ P, ∑ Q, (Z P Q : ℚ_[l]) * a P Q := by
    intro Z
    simp only [pairingSum, map_sum]
    refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
    rw [Matrix.map_apply, mul_comm]
    have : (i.comp PadicInt.Coe.ringHom) (Z P Q) * W P Q = (Z P Q : ℚ_[l]) • W P Q := (hSmulEq _ _).symm
    rw [this, map_smul, smul_eq_mul]
  have hPNorm : ‖(l : ℚ_[l])‖ < 1 := by
    rw [Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt)
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ P Q, ‖(l : ℚ_[l]) ^ K * a P Q‖ ≤ 1 := by
    set A : ℝ := ∑ P, ∑ Q, ‖a P Q‖ + 1 with hADef
    have hSumNonneg : 0 ≤ ∑ P, ∑ Q, ‖a P Q‖ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hA : 0 < A := by rw [hADef]; linarith
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hA) hPNorm
    refine ⟨K, fun P Q => ?_⟩
    have hNormLeA : ‖a P Q‖ ≤ A := by
      have h1 : ‖a P Q‖ ≤ ∑ Q', ‖a P Q'‖ :=
        Finset.single_le_sum (f := fun Q' => ‖a P Q'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ Q)
      have h2 : ∑ Q', ‖a P Q'‖ ≤ ∑ P', ∑ Q', ‖a P' Q'‖ :=
        Finset.single_le_sum (f := fun P' => ∑ Q', ‖a P' Q'‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ P)
      rw [hADef]; linarith
    rw [norm_mul, norm_pow]
    calc ‖(l : ℚ_[l])‖ ^ K * ‖a P Q‖ ≤ (1 / A) * A := mul_le_mul hK.le hNormLeA (norm_nonneg _) (by positivity)
      _ = 1 := by field_simp
  let cf : Fin n → Fin n → ℤ_[l] := fun P Q => ⟨(l : ℚ_[l]) ^ K * a P Q, hK P Q⟩
  let ξ : Matrix (Fin n) (Fin n) ℤ_[l] →ₗ[ℤ_[l]] ℤ_[l] :=
    { toFun := fun Z => ∑ P, ∑ Q, Z P Q * cf P Q
      map_add' := fun Z Z' => by simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r Z => by
        simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hξ : ∀ Z, ((ξ Z : ℤ_[l]) : ℚ_[l]) =
      (l : ℚ_[l]) ^ K * φ (pairingSum W (Z.map (i.comp PadicInt.Coe.ringHom))) := by
    intro Z
    rw [hMatInt, Finset.mul_sum]
    show PadicInt.Coe.ringHom (∑ P, ∑ Q, Z P Q * cf P Q) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [map_mul]
    show (Z P Q : ℚ_[l]) * ((l : ℚ_[l]) ^ K * a P Q) = _
    ring
  have hPowNeZero : (l : ℚ_[l]) ^ K ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : l.Prime).ne_zero)
  have hXiIff : ∀ Z, ξ Z ≠ 0 ↔ φ (pairingSum W (Z.map (i.comp PadicInt.Coe.ringHom))) ≠ 0 := by
    intro Z
    constructor
    · intro h h'
      apply h
      have : ((ξ Z : ℤ_[l]) : ℚ_[l]) = 0 := by rw [hξ, h', mul_zero]
      exact Subtype.ext (this.trans PadicInt.coe_zero.symm)
    · intro h h'
      apply h
      have := hξ Z
      rw [h'] at this
      simp only [PadicInt.coe_zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_left hPowNeZero
  obtain ⟨g₁, hg₁, N, M, h1, h2, h3, h4, h5, h6⟩ := hc G ϱ ξ G₂ s hG₂ ⟨g, hg, (hXiIff _).2 hφ⟩
  refine ⟨g₁, hg₁, N, M, h1, h2, h3, h4, h5, fun g' hg' hΨ => ?_⟩
  exact (hXiIff _).1 (h6 g' hg') (by rw [hΨ, map_zero])

end

lemma pairing_vanishes_of_vanishes_on_subgroup {n : ℕ} {G : Type} [Group G] (ρ : G →* Matrix (Fin n) (Fin n) ℂ)
    (hadj : ∀ g (m : ℕ), 0 < m → ρ g ∈ Algebra.adjoin ℂ {ρ g ^ m}) (W : Fin n → Fin n → ℂ)
    (H : Subgroup G) [H.Normal] (hH : H.index ≠ 0) (x : G)
    (h0 : ∀ h ∈ H, pairingSum W (ρ (x * h)) = 0) : ∀ g, pairingSum W (ρ (x * g)) = 0 := by
  intro g
  let Φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ := pairingLinearMap W ∘ₗ LinearMap.mulLeft ℂ (ρ x)
  have hΦ : ∀ Y, Φ Y = pairingSum W (ρ x * Y) := fun Y => rfl
  have hm : 0 < H.index := Nat.pos_of_ne_zero hH
  have hPhiPowZero : ∀ t : ℕ, Φ ((ρ g ^ H.index) ^ t) = 0 := by
    intro t
    rw [hΦ, ← map_pow, ← map_pow, ← map_mul]
    exact h0 _ (H.pow_mem (H.pow_index_mem g) t)
  have hmem := hadj g H.index hm
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, hp0⟩ := hmem
  have hp : Polynomial.aeval (ρ g ^ H.index) p = ρ g := hp0
  have : Φ (ρ g) = 0 := by
    rw [← hp, Polynomial.aeval_eq_sum_range, map_sum]
    exact Finset.sum_eq_zero fun t _ => by rw [map_smul, hPhiPowZero, smul_zero]
  rwa [hΦ, ← map_mul] at this

section
variable (κ : Type) [Fintype κ] [DecidableEq κ] (D : ℕ)

def tensorRepresentation (R : Type) [CommRing R] :
    Matrix κ κ R →* Matrix (Fin (Fintype.card (Fin D → Option κ))) (Fin (Fintype.card (Fin D → Option κ))) R where
  toFun y := (tensorPowerMatrix D (augmentMatrix y)).submatrix (Fintype.equivFin _).symm (Fintype.equivFin _).symm
  map_one' := by
    rw [augmentMatrix_one, tensorPowerMatrix_one, Matrix.submatrix_one_equiv]
  map_mul' y z := by
    rw [augmentMatrix_mul, tensorPowerMatrix_mul]
    exact (Matrix.submatrix_mul_equiv (tensorPowerMatrix D (augmentMatrix y)) (tensorPowerMatrix D (augmentMatrix z))
      (Fintype.equivFin _).symm (Fintype.equivFin _).symm (Fintype.equivFin _).symm).symm

variable {κ D}

lemma tensorRepresentation_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (y : Matrix κ κ R) :
    (tensorRepresentation κ D R y).map f = tensorRepresentation κ D S (y.map f) := by
  simp only [tensorRepresentation, MonoidHom.coe_mk, OneHom.coe_mk, augmentMatrix_map, tensorPowerMatrix_map, Matrix.submatrix_map]

lemma tensorRepresentation_close_to_one {l : ℕ} [Fact l.Prime] (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (y : Matrix κ κ ℚ_[l])
    (hy : ∀ a b, ‖(y - 1) a b‖ ≤ r) : ∀ P Q, ‖(tensorRepresentation κ D ℚ_[l] y - 1) P Q‖ ≤ r := by
  intro P Q
  have h1 : (1 : Matrix (Fin (Fintype.card (Fin D → Option κ))) (Fin (Fintype.card (Fin D → Option κ))) ℚ_[l]) P Q =
      (1 : Matrix (Fin D → Option κ) (Fin D → Option κ) ℚ_[l]) ((Fintype.equivFin _).symm P)
        ((Fintype.equivFin _).symm Q) := by
    rw [← Matrix.submatrix_one_equiv (Fintype.equivFin (Fin D → Option κ)).symm]
    rfl
  rw [Matrix.sub_apply, h1]
  exact tensorPowerMatrix_close_to_one r hr0 hr1 _ (augmentMatrix_close_to_one r hr0 y (fun a b => by rw [← Matrix.sub_apply]; exact hy a b)) D _ _

end

theorem polynomial_nonvanishing_on_open_subgroup (hD : E.AdicNormalSubgroupNonvanishing)
    (hLocalBound28 : ∀ (n l : ℕ) [Fact l.Prime] (i : ℚ_[l] →+* ℂ) (g : Matrix (Fin n) (Fin n) ℚ_[l]),
      (∀ a b, ‖(g - 1) a b‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) → IsUnit g → ∀ m : ℕ, 0 < m →
        g.map i ∈ Algebra.adjoin ℂ {g.map i ^ m}) :
    ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (l : ℕ) [Fact l.Prime] (d s : ℕ), ∃ c : ℕ, ∀ (G : Type) [Group G]
    (ϱ : G →* Matrix κ κ ℚ_[l]) (i : ℚ_[l] →+* ℂ) (Q : Fin s → MvPolynomial (κ × κ) ℂ) (G₂ : Subgroup G) (g₀ : G),
    (∀ g a b, ‖(ϱ g - 1) a b‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) → G₂.Normal → G₂.index ≠ 0 →
    (∀ j, (Q j).totalDegree ≤ d ∧ ∃ g, MvPolynomial.eval (fun a => i (ϱ g a.1 a.2)) (Q j) ≠ 0) →
    ∃ g₁ ∈ G₂, ∃ (N : Subgroup G) (ε : ℝ), N.Normal ∧ N ≤ G₂ ∧ N.relIndex G₂ ≠ 0 ∧ N.relIndex G₂ ≤ c ∧ 0 < ε ∧
      (∀ g ∈ G₂, (∀ a b, ‖(ϱ g - 1) a b‖ < ε) → g ∈ N) ∧
      ∀ g ∈ N, ∀ j, MvPolynomial.eval (fun a => i (ϱ (g₀ * g₁ * g) a.1 a.2)) (Q j) ≠ 0 := by
  intro κ _ _ l _ d s
  obtain ⟨c, hc⟩ := hD (Fintype.card (Fin (s * d) → Option κ)) l
  refine ⟨c, ?_⟩
  intro G _ ϱ i Q G₂ g₀ hρ hG₂ hidx hQ
  have hPNorm : ‖(l : ℚ_[l])‖ ≤ 1 := by
    rw [Padic.norm_p]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt.le)
  have hNormPos : 0 < ‖(l : ℚ_[l])‖ := by
    rw [Padic.norm_p]
    have : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
    positivity
  have hNormSqLeOne : ‖(l : ℚ_[l])‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hPNorm
  have hEntryNormLe : ∀ g a b, ‖ϱ g a b‖ ≤ 1 := by
    intro g a b
    have : ϱ g a b = (ϱ g - 1) a b + (1 : Matrix κ κ ℚ_[l]) a b := by simp
    rw [this]
    exact (Padic.nonarchimedean _ _).trans (max_le ((hρ g a b).trans hNormSqLeOne) (norm_one_entry_le_one a b))
  let integralMatrix : G → Matrix κ κ ℤ_[l] := fun g => Matrix.of fun a b => (⟨ϱ g a b, hEntryNormLe g a b⟩ : ℤ_[l])
  have hIntegralMap : ∀ g, (integralMatrix g).map PadicInt.Coe.ringHom = ϱ g := fun g => by ext a b; rfl
  have hinj : Function.Injective (fun M : Matrix κ κ ℤ_[l] => M.map PadicInt.Coe.ringHom) :=
    Matrix.map_injective (fun x y h => Subtype.ext h)
  let integralRep : G →* Matrix κ κ ℤ_[l] :=
    { toFun := integralMatrix
      map_one' := hinj (by
        show (integralMatrix 1).map _ = (1 : Matrix κ κ ℤ_[l]).map _
        rw [hIntegralMap, map_one, Matrix.map_one _ (map_zero _) (map_one _)])
      map_mul' := fun g h => hinj (by
        show (integralMatrix (g * h)).map _ = (integralMatrix g * integralMatrix h).map _
        rw [hIntegralMap, map_mul, Matrix.map_mul, hIntegralMap, hIntegralMap]) }
  have hIntegralRepMap : ∀ g, (integralRep g).map PadicInt.Coe.ringHom = ϱ g := hIntegralMap
  let rhoPrime : G →* _ := (tensorRepresentation κ (s * d) ℤ_[l]).comp integralRep
  let rhoComplex : G →* Matrix _ _ ℂ := (i.comp PadicInt.Coe.ringHom).mapMatrix.toMonoidHom.comp rhoPrime
  have hRhoPrimeMap : ∀ g, (rhoPrime g).map PadicInt.Coe.ringHom = tensorRepresentation κ (s * d) ℚ_[l] (ϱ g) := by
    intro g
    show (tensorRepresentation κ (s * d) ℤ_[l] (integralRep g)).map _ = _
    rw [tensorRepresentation_map, hIntegralRepMap]
  have hRhoNormEq : ∀ g, rhoComplex g = (tensorRepresentation κ (s * d) ℚ_[l] (ϱ g)).map i := by
    intro g
    show (rhoPrime g).map (i.comp PadicInt.Coe.ringHom) = _
    rw [← hRhoPrimeMap, Matrix.map_map]
    rfl
  have hadj : ∀ g (m : ℕ), 0 < m → rhoComplex g ∈ Algebra.adjoin ℂ {rhoComplex g ^ m} := by
    intro g m hm
    rw [hRhoNormEq]
    refine hLocalBound28 _ l i _ (tensorRepresentation_close_to_one _ (by positivity) hNormSqLeOne (ϱ g) (hρ g)) ?_ m hm
    exact (Group.isUnit g).map ((tensorRepresentation κ (s * d) ℚ_[l]).comp ϱ)
  have hInterpolation : ∀ P : MvPolynomial (κ × κ) ℂ, P.totalDegree ≤ s * d → ∃ W : Fin _ → Fin _ → ℂ,
      ∀ g, MvPolynomial.eval (fun a => i (ϱ g a.1 a.2)) P = pairingSum W (rhoComplex g) := by
    intro P hP
    obtain ⟨w, hw⟩ := isTensorLinear_polynomial_eval (s * d) P hP
    refine ⟨fun P' Q' => w ((Fintype.equivFin _).symm P') ((Fintype.equivFin _).symm Q'), fun g => ?_⟩
    have h1 := hw ((ϱ g).map i)
    rw [hRhoNormEq, tensorRepresentation_map]
    refine h1.trans ?_
    simp only [pairingSum]
    refine (Fintype.sum_equiv (Fintype.equivFin _) _ _ (fun p => ?_))
    refine (Fintype.sum_equiv (Fintype.equivFin _) _ _ (fun q => ?_))
    simp [tensorRepresentation]
  have hDegLe35 : ∀ S : Finset (Fin s), (∏ j ∈ S, Q j).totalDegree ≤ s * d := by
    intro S
    refine (MvPolynomial.totalDegree_finsetProd S Q).trans ?_
    refine (Finset.sum_le_card_nsmul S _ d (fun j _ => (hQ j).1)).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right d ((Finset.card_le_univ S).trans (by simp))
  have hExistsNonvanish : ∀ S : Finset (Fin s), ∃ g : G, ∀ j ∈ S, MvPolynomial.eval (fun a => i (ϱ g a.1 a.2)) (Q j) ≠ 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | insert j S hj ih =>
      obtain ⟨g, hg⟩ := ih
      obtain ⟨WF, hWF⟩ := hInterpolation _ (hDegLe35 S)
      have hFg : pairingSum WF (rhoComplex g) ≠ 0 := by
        rw [← hWF, map_prod]
        exact Finset.prod_ne_zero_iff.mpr hg
      obtain ⟨g₁, -, N, M, hN1, -, hIndexBound, -, -, hNormalSub⟩ := pairing_nonvanishing_complex_transfer hc rhoPrime i WF ⊤ g (by infer_instance)
        ⟨1, Subgroup.mem_top _, by rw [mul_one]; exact hFg⟩
      haveI := hN1
      have hIndexNeZero : N.index ≠ 0 := by rwa [Subgroup.relIndex_top_right] at hIndexBound
      obtain ⟨g', hg'⟩ := (hQ j).2
      obtain ⟨weightCoeffs, hWeightEval⟩ := hInterpolation (Q j) ((hQ j).1.trans (Nat.le_mul_of_pos_left d j.pos))
      have hex : ∃ h ∈ N, pairingSum weightCoeffs (rhoComplex (g * g₁ * h)) ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        have := pairing_vanishes_of_vanishes_on_subgroup rhoComplex hadj weightCoeffs N hIndexNeZero (g * g₁) hcon ((g * g₁)⁻¹ * g')
        rw [mul_inv_cancel_left, ← hWeightEval] at this
        exact hg' this
      obtain ⟨h, hh, hNonvanish⟩ := hex
      refine ⟨g * g₁ * h, fun j' hj' => ?_⟩
      rcases Finset.mem_insert.mp hj' with rfl | hjMemS
      · rwa [hWeightEval]
      · have h2 : MvPolynomial.eval (fun a => i (ϱ (g * g₁ * h) a.1 a.2)) (∏ j ∈ S, Q j) ≠ 0 := by
          rw [hWF]
          exact hNormalSub h hh
        rw [map_prod] at h2
        exact Finset.prod_ne_zero_iff.mp h2 j' hjMemS
  obtain ⟨gStar, hgs⟩ := hExistsNonvanish Finset.univ
  obtain ⟨WF, hWF⟩ := hInterpolation _ (hDegLe35 Finset.univ)
  haveI := hG₂
  have hExistsH0 : ∃ h₀ ∈ G₂, pairingSum WF (rhoComplex (g₀ * h₀)) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have := pairing_vanishes_of_vanishes_on_subgroup rhoComplex hadj WF G₂ hidx g₀ hcon (g₀⁻¹ * gStar)
    rw [mul_inv_cancel_left, ← hWF, map_prod] at this
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => hgs j (Finset.mem_univ j)) this
  obtain ⟨g₁, hg₁, N, M, h1, h2, h3, h4, h5, h6⟩ := pairing_nonvanishing_complex_transfer hc rhoPrime i WF G₂ g₀ hG₂ hExistsH0
  refine ⟨g₁, hg₁, N, ‖(l : ℚ_[l])‖ ^ M, h1, h2, h3, h4, by positivity, ?_, ?_⟩
  · intro g hg hMem
    apply h5 g hg
    intro P Q'
    have hBoundApp := tensorRepresentation_close_to_one (D := s * d) (‖(l : ℚ_[l])‖ ^ M) (by positivity) (pow_le_one₀ (norm_nonneg _) hPNorm)
      (ϱ g) (fun a b => (hMem a b).le) P Q'
    have hcoe : (((rhoPrime g - 1) P Q' : ℤ_[l]) : ℚ_[l]) = (tensorRepresentation κ (s * d) ℚ_[l] (ϱ g) - 1) P Q' := by
      rw [← hRhoPrimeMap]
      by_cases h : P = Q' <;> simp [Matrix.one_apply, h] <;> rfl
    have key : ‖((rhoPrime g - 1) P Q' : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(M : ℤ)) := by
      rw [PadicInt.norm_def, hcoe, _root_.zpow_neg, zpow_natCast, ← inv_pow, ← Padic.norm_p]
      exact hBoundApp
    exact Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow _ M).mp key)
  · intro g hg j
    have h' : MvPolynomial.eval (fun a => i (ϱ (g₀ * g₁ * g) a.1 a.2)) (∏ j ∈ Finset.univ, Q j) ≠ 0 := by
      rw [hWF]
      exact h6 g hg
    rw [map_prod] at h'
    exact Finset.prod_ne_zero_iff.mp h' j (Finset.mem_univ j)

theorem polynomialNonvanishing_of_unipotent (hN : UnipotentCriterion) : BoundedIndexNonvanishingSubgroup :=
  polynomial_nonvanishing_on_open_subgroup E.adic_normal_subgroup_nonvanishing (fun n l _ i g hg hu m hm =>
    (hN n).2.2 (g.map i) m (hu.map (RingHom.mapMatrix i)) ((hN n).1 l i g hg) hm)

theorem polynomialNonvanishing_holds : BoundedIndexNonvanishingSubgroup := polynomialNonvanishing_of_unipotent unipotent_criterion_holds
