import AbcConjecture.NumberFields.AlgebraAtPrime.Statement
import AbcConjecture.Foundations.WittJets.WittPolynomials.PowerLocus.MonomialFactors

noncomputable section
namespace AbcNumberFields.A
open AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality

namespace FlatProd

section gen
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem deg_eq_sum_support (ω : ι → ℝ) (a : Mon dep) :
    deg p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * dv p v) := by
  simp only [deg, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

theorem mem_dLe_of_le {x y : ℝ} {Q : O K dep} (hQ : Q ∈ weightedDegreeLE p dep K ω x) (h : x ≤ y) : Q ∈ weightedDegreeLE p dep K ω y :=
  mem_dLe.2 fun a ha => (mem_dLe.1 hQ a ha).trans h

theorem one_mem_dLe : (1 : O K dep) ∈ weightedDegreeLE p dep K ω 0 := by
  simpa using dLe_pow (Submodule.zero_mem (weightedDegreeLE p dep K ω 0)) 0

theorem dLe_mul_dLe_le (x y : ℝ) : weightedDegreeLE p dep K ω x * weightedDegreeLE p dep K ω y ≤ weightedDegreeLE p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => dLe_mul ha hb

theorem mem_mul_of_le {M M' N N' : Submodule K (O K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : O K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx

theorem dLe_mono {x y : ℝ} (h : x ≤ y) : weightedDegreeLE p dep K ω x ≤ weightedDegreeLE p dep K ω y := fun _ hQ => mem_dLe_of_le hQ h

theorem mul_mem_mul_dLe_right (M : Submodule K (O K dep)) {x y : ℝ} {P Q : O K dep}
    (hP : P ∈ M * weightedDegreeLE p dep K ω x) (hQ : Q ∈ weightedDegreeLE p dep K ω y) : P * Q ∈ M * weightedDegreeLE p dep K ω (x + y) := by
  have h1 : P * Q ∈ M * weightedDegreeLE p dep K ω x * weightedDegreeLE p dep K ω y := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h1
  exact mem_mul_of_le le_rfl (dLe_mul_dLe_le x y) h1

theorem mul_mem_mul_dLe_left (M : Submodule K (O K dep)) {x y : ℝ} {P Q : O K dep}
    (hP : P ∈ weightedDegreeLE p dep K ω x) (hQ : Q ∈ M * weightedDegreeLE p dep K ω y) : P * Q ∈ M * weightedDegreeLE p dep K ω (y + x) := by
  rw [mul_comm P Q]; exact mul_mem_mul_dLe_right M hQ hP

theorem mul_mem_mul_mul_dLe (A B : Submodule K (O K dep)) {x y : ℝ} {P Q : O K dep}
    (hP : P ∈ A * weightedDegreeLE p dep K ω x) (hQ : Q ∈ B * weightedDegreeLE p dep K ω y) : P * Q ∈ (A * B) * weightedDegreeLE p dep K ω (x + y) := by
  have h1 : P * Q ∈ A * weightedDegreeLE p dep K ω x * (B * weightedDegreeLE p dep K ω y) := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h1
  exact mem_mul_of_le le_rfl (dLe_mul_dLe_le x y) h1

theorem mem_mul_dLe_mono (M : Submodule K (O K dep)) {x y : ℝ} {P : O K dep} (hP : P ∈ M * weightedDegreeLE p dep K ω x) (h : x ≤ y) :
    P ∈ M * weightedDegreeLE p dep K ω y :=
  mem_mul_of_le le_rfl (dLe_mono h) hP

theorem mem_mul_dLe_zero (M : Submodule K (O K dep)) {P : O K dep} (hP : P ∈ M) : P ∈ M * weightedDegreeLE p dep K ω 0 := by
  simpa using Submodule.mul_mem_mul hP (one_mem_dLe (p := p) (ω := ω))

theorem prod_mem_dLe {α : Type} (S : Finset α) (f : α → O K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ weightedDegreeLE p dep K ω (c i)) : ∏ i ∈ S, f i ∈ weightedDegreeLE p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one_mem_dLe
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact dLe_mul (h j (Finset.mem_insert_self _ _)) (ih fun i binFormAt => h i (Finset.mem_insert_of_mem binFormAt))

end gen

section gen2
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem prod_mem_mul_dLe_sup {α : Type} [DecidableEq α] (M : Submodule K (O K dep)) (A : α → Submodule K (O K dep))
    (y : α → O K dep) {a b c e β : ℝ} (hβ1 : e + a ≤ β) (hβ2 : b ≤ β) (hβ3 : c ≤ β)
    (hA : ∀ i, A i ≤ weightedDegreeLE p dep K ω e)
    (hy : ∀ i, y i ∈ A i * weightedDegreeLE p dep K ω a ⊔ M * weightedDegreeLE p dep K ω b) (hc : ∀ i, y i ∈ weightedDegreeLE p dep K ω c)
    (S : Finset α) :
    (∏ i ∈ S, A i ≤ weightedDegreeLE p dep K ω (S.card * e)) ∧
    ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * weightedDegreeLE p dep K ω (S.card * a) ⊔ M * weightedDegreeLE p dep K ω (S.card * β) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    refine ⟨?_, Submodule.mem_sup_left ?_⟩
    · rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
      exact one_mem_dLe
    · have h1 : (1 : O K dep) ∈ (1 : Submodule K (O K dep)) := Submodule.one_le.mp le_rfl
      simpa using Submodule.mul_mem_mul h1 (one_mem_dLe (p := p) (ω := ω))
  | insert j S hj ih =>
    obtain ⟨ihA, ihy⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    refine ⟨Submodule.mul_le.2 fun x hx z hz => mem_dLe_of_le (dLe_mul (hA j hx) (ihA hz)) (by push_cast; linarith), ?_⟩
    obtain ⟨x1, hx1, x2, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨y1, hy1, y2, hy2, hyy⟩ := Submodule.mem_sup.1 (hy j)
    have hx1d : x1 ∈ weightedDegreeLE p dep K ω (S.card * e + S.card * a) :=
      Submodule.mul_le.2 (fun u hu v hv => dLe_mul (ihA hu) hv) hx1
    have e1 : y j * (x1 + x2) = y1 * x1 + y2 * x1 + y j * x2 := by rw [← hyy]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)) (Submodule.mem_sup_right ?_)
    · exact mem_mul_dLe_mono _ (mul_mem_mul_mul_dLe _ _ hy1 hx1) (by push_cast; linarith)
    · exact mem_mul_dLe_mono _ (mul_mem_mul_dLe_right M hy2 hx1d) (by push_cast; nlinarith [mul_le_mul_of_nonneg_left hβ1 hn])
    · exact mem_mul_dLe_mono _ (mul_mem_mul_dLe_left M (hc j) hx2) (by push_cast; nlinarith)

theorem aeval_monomial_fin_two (U : Fin 2 → O K dep) (s : Fin 2 →₀ ℕ) (c : K) :
    aeval U (monomial s c) = c • (U 0 ^ s 0 * U 1 ^ s 1) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two, Algebra.smul_def]

theorem add_le_of_mem_support {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.totalDegree ≤ δ) {s : Fin 2 →₀ ℕ}
    (hs : s ∈ h.support) : s 0 + s 1 ≤ δ := by
  have := le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
  omega

theorem aeval_mem_dLe {e : ℝ} (he : 0 ≤ e) (U : Fin 2 → O K dep) (hU : ∀ i, U i ∈ weightedDegreeLE p dep K ω e)
    (h : MvPolynomial (Fin 2) K) (δ : ℕ) (hh : h.totalDegree ≤ δ) :
    aeval U h ∈ weightedDegreeLE p dep K ω (δ * e) := by
  have hsum := h.as_sum
  rw [hsum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial_fin_two]
  refine Submodule.smul_mem _ _ (mem_dLe_of_le (dLe_mul (dLe_pow (hU 0) _) (dLe_pow (hU 1) _)) ?_)
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast add_le_of_mem_support hh hs
  nlinarith [mul_le_mul_of_nonneg_right h2 he]

theorem pow_sub_pow_mem (M : Submodule K (O K dep)) {e : ℝ} (he : 0 ≤ e) {u u' : O K dep}
    (hu : u ∈ weightedDegreeLE p dep K ω e) (hu' : u' ∈ weightedDegreeLE p dep K ω e) (hd : u - u' ∈ M * weightedDegreeLE p dep K ω 0) (n : ℕ) :
    u ^ n - u' ^ n ∈ M * weightedDegreeLE p dep K ω (n * e) := by
  rw [← geom_sum₂_mul, mul_comm (∑ i ∈ Finset.range n, u ^ i * u' ^ (n - 1 - i)) (u - u')]
  have hs : ∑ i ∈ Finset.range n, u ^ i * u' ^ (n - 1 - i) ∈ weightedDegreeLE p dep K ω (n * e) := by
    refine Submodule.sum_mem _ fun i binFormAt => mem_dLe_of_le (dLe_mul (dLe_pow hu i) (dLe_pow hu' (n - 1 - i))) ?_
    have hi' := Finset.mem_range.1 binFormAt
    have h1 : i + (n - 1 - i) ≤ n := by omega
    have h2 : ((i : ℕ) : ℝ) + ((n - 1 - i : ℕ) : ℝ) ≤ n := by exact_mod_cast h1
    nlinarith [mul_le_mul_of_nonneg_right h2 he]
  simpa using mul_mem_mul_dLe_right M hd hs

theorem aeval_sub_aeval_mem (M : Submodule K (O K dep)) {e : ℝ} (he : 0 ≤ e) (U U' : Fin 2 → O K dep)
    (hU : ∀ i, U i ∈ weightedDegreeLE p dep K ω e) (hU' : ∀ i, U' i ∈ weightedDegreeLE p dep K ω e)
    (hd : ∀ i, U i - U' i ∈ M * weightedDegreeLE p dep K ω 0) (h : MvPolynomial (Fin 2) K) (δ : ℕ) (hh : h.totalDegree ≤ δ) :
    aeval U h - aeval U' h ∈ M * weightedDegreeLE p dep K ω (δ * e) := by
  have hsum := h.as_sum
  rw [hsum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial_fin_two, aeval_monomial_fin_two, ← smul_sub]
  refine Submodule.smul_mem _ _ ?_
  have e1 : U 0 ^ s 0 * U 1 ^ s 1 - U' 0 ^ s 0 * U' 1 ^ s 1 =
      (U 0 ^ s 0 - U' 0 ^ s 0) * U 1 ^ s 1 + U' 0 ^ s 0 * (U 1 ^ s 1 - U' 1 ^ s 1) := by ring
  rw [e1]
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast add_le_of_mem_support hh hs
  refine add_mem (mem_mul_dLe_mono M (mul_mem_mul_dLe_right M (pow_sub_pow_mem M he (hU 0) (hU' 0) (hd 0) _) (dLe_pow (hU 1) _)) ?_)
    (mem_mul_dLe_mono M (mul_mem_mul_dLe_left M (dLe_pow (hU' 0) _) (pow_sub_pow_mem M he (hU 1) (hU' 1) (hd 1) _)) ?_) <;>
    nlinarith [mul_le_mul_of_nonneg_right h2 he]

end gen2

section copy
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem bar_mem_dLe_of_isHomogeneous {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (h0 : ∀ l, 1 ≤ dep l)
    {f : MvPolynomial ι K} {δ : ℕ} (hf : f.IsHomogeneous δ) : bar p dep K f ∈ weightedDegreeLE p dep K 1 δ :=
  PowerLocus.dLe_of_dEq (bar_mem_dEq h0 hf)

theorem map_aeval_eq {σ τ B : Type} [CommRing B] [Algebra K B] (φ : MvPolynomial σ K →ₐ[K] B)
    (x : τ → MvPolynomial σ K) (h : MvPolynomial τ K) : φ (aeval x h) = aeval (fun i => φ (x i)) h := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem coeff_zero_eq_constantCoeff {S : Type} [CommRing S] (x : WittVector p S) : x.coeff 0 = WittVector.constantCoeff x := rfl

theorem ev_bar_X_eq {ι : Type} {m : ℕ} {S : Type} [CommRing S] [Algebra K S] (ζ : Pt p ι S) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (bar p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (uni p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [uni, WittVector.coeff_mk]
  rw [bar, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (ev_X (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

theorem bar_X_eq_coeff {r m : ℕ} (l : FieldLetter r) : bar p (depOne r m) K (X l) = (uni p (depOne r m) K l).coeff 0 ^ p ^ m := by
  rw [bar, aeval_X]
  show (uni p (depOne r m) K l).coeff 0 ^ p ^ (m + 1 - 1) = _
  rw [Nat.add_sub_cancel]

variable (K) in
def shearedPoint (r : ℕ) : Fin 2 → MvPolynomial (FieldLetter r) K := ![X FieldLetter.a, X FieldLetter.c - X FieldLetter.a]
variable (K) in
def pointStar (r : ℕ) : Fin 2 → MvPolynomial (FieldLetter r) K := ![X FieldLetter.al ^ r * X FieldLetter.a0, X FieldLetter.be ^ r * X FieldLetter.b0]

theorem ev_star_bar_eq {r m : ℕ} (h : MvPolynomial (Fin 2) K) :
    ev K (constDepth 2 (m + 1)) (powPoint p K r m) (bar p (constDepth 2 (m + 1)) K h) = bar p (depOne r m) K (aeval (pointStar K r) h) := by
  have key : (ev K (constDepth 2 (m + 1)) (powPoint p K r m)).comp (bar p (constDepth 2 (m + 1)) K) =
      (bar p (depOne r m) K).comp (aeval (pointStar K r)) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, aeval_X, ev_bar_X_eq]
    fin_cases i
    · simp only [powPoint, pointStar, Fin.zero_eta, Matrix.cons_val_zero]
      rw [coeff_zero_eq_constantCoeff, map_mul, map_pow, ← coeff_zero_eq_constantCoeff, ← coeff_zero_eq_constantCoeff, map_mul, map_pow, bar_X_eq_coeff, bar_X_eq_coeff]
      ring
    · simp only [powPoint, pointStar, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [coeff_zero_eq_constantCoeff, map_mul, map_pow, ← coeff_zero_eq_constantCoeff, ← coeff_zero_eq_constantCoeff, map_mul, map_pow, bar_X_eq_coeff, bar_X_eq_coeff]
      ring
  exact DFunLike.congr_fun key h

theorem map_rel_two (r : ℕ) : (map (Int.castRingHom K) (rel r 2) : MvPolynomial (FieldLetter r) K) = shearedPoint K r 0 - pointStar K r 0 := by
  simp [rel, shearedPoint, pointStar]

theorem map_rel_four_add_three (r : ℕ) : (map (Int.castRingHom K) (rel r 4) + map (Int.castRingHom K) (rel r 3) :
    MvPolynomial (FieldLetter r) K) = shearedPoint K r 1 - pointStar K r 1 := by
  simp [rel, shearedPoint, pointStar]
  ring

theorem hi_eq_rename {r : ℕ} (d : ℕ) (h : MvPolynomial (Fin 2) K) (i : Fin d) :
    binFormAt K d r h i = rename (fun y => (y, i)) (aeval (shearedPoint K r) h) := by
  rw [map_aeval_eq, binFormAt]
  refine congrArg (fun f => aeval f h) (funext fun j => ?_)
  fin_cases j <;> simp [shearedPoint]

theorem shearedPoint_isHomogeneous {r : ℕ} (j : Fin 2) : (shearedPoint K r j).IsHomogeneous 1 := by
  fin_cases j
  · exact isHomogeneous_X K _
  · exact (isHomogeneous_X K _).sub (isHomogeneous_X K _)

theorem pointStar_isHomogeneous {r : ℕ} (j : Fin 2) : (pointStar K r j).IsHomogeneous (1 * r + 1) := by
  fin_cases j
  · exact ((isHomogeneous_X K _).pow r).mul (isHomogeneous_X K _)
  · exact ((isHomogeneous_X K _).pow r).mul (isHomogeneous_X K _)

theorem bar_shearedPoint_mem {r m : ℕ} (j : Fin 2) : bar p (depOne r m) K (shearedPoint K r j) ∈ weightedDegreeLE p (depOne r m) K 1 1 := by
  simpa using bar_mem_dLe_of_isHomogeneous (p := p) (dep := depOne r m) (fun _ => Nat.le_add_left 1 m) (shearedPoint_isHomogeneous (K := K) (r := r) j)

theorem bar_pointStar_mem {r m : ℕ} (j : Fin 2) : bar p (depOne r m) K (pointStar K r j) ∈ weightedDegreeLE p (depOne r m) K 1 ((r : ℝ) + 1) := by
  simpa using bar_mem_dLe_of_isHomogeneous (p := p) (dep := depOne r m) (fun _ => Nat.le_add_left 1 m) (pointStar_isHomogeneous (K := K) (r := r) j)

end copy

section kb
variable {p : ℕ} [Fact p.Prime]

theorem bar_shearedPoint_sub_pointStar_mem (hR : BarRelMem) (r m k : ℕ) (hk : 1 ≤ k) (h : MvPolynomial (Fin 2) (AbcFoundations.JetTheory.Kb p)) (δ : ℕ)
    (hh : h.totalDegree ≤ δ) :
    bar p (depOne r m) _ (aeval (shearedPoint _ r) h) - bar p (depOne r m) _ (aeval (pointStar _ r) h) ∈
      relIdealOne p (AbcFoundations.JetTheory.Kb p) r m k * weightedDegreeLE p (depOne r m) _ 1 (δ * ((r : ℝ) + 1)) := by
  rw [map_aeval_eq, map_aeval_eq]
  refine aeval_sub_aeval_mem _ (by positivity) _ _ (fun i => mem_dLe_of_le (bar_shearedPoint_mem i) (by linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]))
    (fun i => bar_pointStar_mem i) (fun i => ?_) h δ hh
  rw [← map_sub]
  fin_cases i
  · rw [show shearedPoint (AbcFoundations.JetTheory.Kb p) r ((fun i => i) ⟨0, by omega⟩) - pointStar _ r ((fun i => i) ⟨0, by omega⟩) =
      shearedPoint _ r 0 - pointStar _ r 0 from rfl, ← map_rel_two]
    exact mem_mul_dLe_zero _ (hR p r m k 2 hk)
  · rw [show shearedPoint (AbcFoundations.JetTheory.Kb p) r ((fun i => i) ⟨1, by omega⟩) - pointStar _ r ((fun i => i) ⟨1, by omega⟩) =
      shearedPoint _ r 1 - pointStar _ r 1 from rfl, ← map_rel_four_add_three, map_add]
    exact mem_mul_dLe_zero _ (add_mem (hR p r m k 4 hk) (hR p r m k 3 hk))

end kb

section mem_dLe_of_flat_degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem mem_dLe_of_flat_degrees {Q : O K (depOne r m)} (ω : FieldLetter r → ℝ) (hω : ∀ x, 0 ≤ ω x) {A B : ℝ}
    (h1 : Q ∈ weightedDegreeLE p (depOne r m) K (towerIndicator {FieldLetter.a0}) A) (h2 : Q ∈ weightedDegreeLE p (depOne r m) K (towerIndicator {FieldLetter.b0}) A)
    (h3 : Q ∈ weightedDegreeLE p (depOne r m) K (towerIndicator {FieldLetter.al}) B) (h4 : Q ∈ weightedDegreeLE p (depOne r m) K (towerIndicator {FieldLetter.be}) B)
    (h5 : Q ∈ weightedDegreeLE p (depOne r m) K (towerIndicator ({FieldLetter.a0, FieldLetter.b0, FieldLetter.al, FieldLetter.be}ᶜ)) 0) :
    Q ∈ weightedDegreeLE p (depOne r m) K ω (ω FieldLetter.a0 * A + ω FieldLetter.b0 * A + ω FieldLetter.al * B + ω FieldLetter.be * B) := by
  classical
  have hS : 0 ≤ ∑ y, ω y := Finset.sum_nonneg fun y _ => hω y
  have hle : ∀ x, ω x ≤ ω FieldLetter.a0 * towerIndicator {FieldLetter.a0} x + ω FieldLetter.b0 * towerIndicator {FieldLetter.b0} x + ω FieldLetter.al * towerIndicator {FieldLetter.al} x +
      ω FieldLetter.be * towerIndicator {FieldLetter.be} x + (∑ y, ω y) * towerIndicator ({FieldLetter.a0, FieldLetter.b0, FieldLetter.al, FieldLetter.be}ᶜ) x := by
    intro x
    have n1 := mul_nonneg (hω FieldLetter.a0) (PowerLocus.zero_le_towerIndicator {FieldLetter.a0} x)
    have n2 := mul_nonneg (hω FieldLetter.b0) (PowerLocus.zero_le_towerIndicator {FieldLetter.b0} x)
    have n3 := mul_nonneg (hω FieldLetter.al) (PowerLocus.zero_le_towerIndicator {FieldLetter.al} x)
    have n4 := mul_nonneg (hω FieldLetter.be) (PowerLocus.zero_le_towerIndicator {FieldLetter.be} x)
    have n5 := mul_nonneg hS (PowerLocus.zero_le_towerIndicator ({FieldLetter.a0, FieldLetter.b0, FieldLetter.al, FieldLetter.be}ᶜ) x)
    by_cases hx : x ∈ ({FieldLetter.a0, FieldLetter.b0, FieldLetter.al, FieldLetter.be} : Finset (FieldLetter r))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · have : towerIndicator {FieldLetter.a0} (FieldLetter.a0 : FieldLetter r) = 1 := by simp [towerIndicator]
        rw [this] at n1 ⊢; linarith
      · have : towerIndicator {FieldLetter.b0} (FieldLetter.b0 : FieldLetter r) = 1 := by simp [towerIndicator]
        rw [this] at n2 ⊢; linarith
      · have : towerIndicator {FieldLetter.al} (FieldLetter.al : FieldLetter r) = 1 := by simp [towerIndicator]
        rw [this] at n3 ⊢; linarith
      · have : towerIndicator {FieldLetter.be} (FieldLetter.be : FieldLetter r) = 1 := by simp [towerIndicator]
        rw [this] at n4 ⊢; linarith
    · have : towerIndicator ({FieldLetter.a0, FieldLetter.b0, FieldLetter.al, FieldLetter.be}ᶜ) x = 1 := by
        show (if x ∈ ({FieldLetter.a0, FieldLetter.b0, FieldLetter.al, FieldLetter.be}ᶜ : Finset (FieldLetter r)) then (1 : ℝ) else 0) = 1
        exact if_pos (Finset.mem_compl.2 hx)
      rw [this] at n5 ⊢
      have := Finset.single_le_sum (fun y _ => hω y) (Finset.mem_univ x)
      linarith
  refine mem_dLe.2 fun a ha => ?_
  have e : deg p (fun x => ω FieldLetter.a0 * towerIndicator {FieldLetter.a0} x + ω FieldLetter.b0 * towerIndicator {FieldLetter.b0} x + ω FieldLetter.al * towerIndicator {FieldLetter.al} x +
      ω FieldLetter.be * towerIndicator {FieldLetter.be} x + (∑ y, ω y) * towerIndicator ({FieldLetter.a0, FieldLetter.b0, FieldLetter.al, FieldLetter.be}ᶜ) x) a =
      ω FieldLetter.a0 * deg p (towerIndicator {FieldLetter.a0}) a + ω FieldLetter.b0 * deg p (towerIndicator {FieldLetter.b0}) a + ω FieldLetter.al * deg p (towerIndicator {FieldLetter.al}) a +
      ω FieldLetter.be * deg p (towerIndicator {FieldLetter.be}) a + (∑ y, ω y) * deg p (towerIndicator ({FieldLetter.a0, FieldLetter.b0, FieldLetter.al, FieldLetter.be}ᶜ)) a := by
    simp only [deg_eq_sum_support, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have k1 := mul_le_mul_of_nonneg_left (mem_dLe.1 h1 a ha) (hω FieldLetter.a0)
  have k2 := mul_le_mul_of_nonneg_left (mem_dLe.1 h2 a ha) (hω FieldLetter.b0)
  have k3 := mul_le_mul_of_nonneg_left (mem_dLe.1 h3 a ha) (hω FieldLetter.al)
  have k4 := mul_le_mul_of_nonneg_left (mem_dLe.1 h4 a ha) (hω FieldLetter.be)
  have k5 := mul_le_mul_of_nonneg_left (mem_dLe.1 h5 a ha) hS
  have := deg_mono (p := p) hle a
  rw [e] at this
  linarith

end mem_dLe_of_flat_degrees

theorem flat_total_le_koszulDeg {r : ℕ} (s l m : ℕ) (hr : 2 ≤ r) :
    2 * (TT m * (l + s)) + 2 * (TT m * (l + 2 * s * r)) ≤ koszulDeg r s l m := by
  have h1 : l + 2 * s * r ≤ 2 * r * (l + s) := by nlinarith
  have h2 : TT m * (l + 2 * s * r) ≤ TT m * (2 * r * (l + s)) := Nat.mul_le_mul_left _ h1
  have hR : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have h3 : 2 + 4 * r ≤ 36 * r ^ 4 := by omega
  calc 2 * (TT m * (l + s)) + 2 * (TT m * (l + 2 * s * r))
      ≤ 2 * (TT m * (l + s)) + 2 * (TT m * (2 * r * (l + s))) := by omega
    _ = (2 + 4 * r) * (TT m * (l + s)) := by ring
    _ ≤ (36 * r ^ 4) * (TT m * (l + s)) := Nat.mul_le_mul_right _ h3
    _ = koszulDeg r s l m := by unfold koszulDeg; ring

def gamFlat (r s l m : ℕ) (τ : FieldLetter r → ℝ) : ℝ :=
  τ FieldLetter.a0 * ((TT m * (l + s) : ℕ) : ℝ) + τ FieldLetter.b0 * ((TT m * (l + s) : ℕ) : ℝ) +
    τ FieldLetter.al * ((TT m * (l + 2 * s * r) : ℕ) : ℝ) + τ FieldLetter.be * ((TT m * (l + 2 * s * r) : ℕ) : ℝ)

def flatParts (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (τ : FieldLetter r → ℝ) : Set (O (AbcFoundations.JetTheory.Kb p) (depOne r m)) :=
  {Q | Q ∈ (Submodule.span (AbcFoundations.JetTheory.Kb p) {barVar p _ r m FieldLetter.psi ^ (TT m * (l - (2 * s + 1)))} ⊔
      relIdealOne p (AbcFoundations.JetTheory.Kb p) r m k) * weightedDegreeLE p (depOne r m) _ 1 (koszulDeg r s l m) ∧
    Q ∈ weightedDegreeLE p (depOne r m) _ 1 (koszulDeg r s l m) ∧ Q ∈ weightedDegreeLE p (depOne r m) _ τ (gamFlat r s l m τ)}

section evpc
variable {p : ℕ} [Fact p.Prime]

theorem powPoint_isobaric_degFil (r m : ℕ) (j : Fin 2) :
    WittJetsTheory.ComponentsInFiltration (degFil p (depOne r m) (AbcFoundations.JetTheory.Kb p) (m + 1) Finset.univ) ((r + 1 : ℕ) : ℤ) m
      (powPoint p (AbcFoundations.JetTheory.Kb p) r m j) := by
  have hu : ∀ y : FieldLetter r, WittJetsTheory.ComponentsInFiltration (degFil p (depOne r m) (AbcFoundations.JetTheory.Kb p) (m + 1) Finset.univ) 1 m
      (uni p (depOne r m) (AbcFoundations.JetTheory.Kb p) y) := fun y =>
    (uni_isobaric_degFil (n := m + 1) Finset.univ y m).of_eq (by simp)
  fin_cases j
  · exact (((hu FieldLetter.al).pow r).mul (hu FieldLetter.a0)).of_eq (by push_cast; ring)
  · exact (((hu FieldLetter.be).pow r).mul (hu FieldLetter.b0)).of_eq (by push_cast; ring)

theorem ev_star_mem_of_mem_polyClassMulDegLe (hFl : FlatDiv) (hKo : KoszulMem) {r s l m k : ℕ} (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p)
    (hk : koszulDeg r s l m ≤ k) (τ : FieldLetter r → ℝ) (hτ : ∀ x, 0 ≤ τ x) (δ : ℕ) {x : O (AbcFoundations.JetTheory.Kb p) (constDepth 2 (m + 1))}
    (hx : x ∈ PolyClassMulDegLe p (AbcFoundations.JetTheory.Kb p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ) :
    ev (AbcFoundations.JetTheory.Kb p) (constDepth 2 (m + 1)) (powPoint p _ r m) x ∈
      Submodule.span (AbcFoundations.JetTheory.Kb p) (flatParts p r s l m k τ) *
        weightedDegreeLE p (depOne r m) _ 1 (2 * flatExp r s l m + ((r : ℝ) + 1) * δ) := by
  have hsp : PolyClassMulDegLe p (AbcFoundations.JetTheory.Kb p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ ≤
      (Submodule.span (AbcFoundations.JetTheory.Kb p) (flatParts p r s l m k τ) *
        weightedDegreeLE p (depOne r m) _ 1 (2 * flatExp r s l m + ((r : ℝ) + 1) * δ)).comap
        (ev (AbcFoundations.JetTheory.Kb p) (constDepth 2 (m + 1)) (powPoint p _ r m)).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨P, hP, A, hA, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul]
    obtain ⟨Pt, hE, b1, b2, b3, b4, b5⟩ := hFl p r s l m P hr hl hp hP
    have hK := hKo p r s l m k P Pt hr hl hp hk hP hE
    have htot := mem_dLe_of_flat_degrees (p := p) 1 (fun _ => zero_le_one) b1 b2 b3 b4 b5
    have hkK := flat_total_le_koszulDeg s l m hr
    have hPt : Pt ∈ flatParts p r s l m k τ := by
      refine ⟨hK, mem_dLe_of_le htot ?_, mem_dLe_of_flat_degrees τ hτ b1 b2 b3 b4 b5⟩
      simp only [Pi.one_apply, one_mul]
      have : ((2 * (TT m * (l + s)) + 2 * (TT m * (l + 2 * s * r)) : ℕ) : ℝ) ≤ (koszulDeg r s l m : ℝ) := by
        exact_mod_cast hkK
      push_cast at this ⊢
      linarith
    rw [hE]
    have hX : ∀ y : FieldLetter r, barVar p _ r m y ∈ weightedDegreeLE p (depOne r m) (AbcFoundations.JetTheory.Kb p) 1 1 := fun y => by
      show bar p (depOne r m) _ (X y) ∈ _
      simpa using bar_mem_dLe_of_isHomogeneous (p := p) (dep := depOne r m) (fun _ => Nat.le_add_left 1 m) (isHomogeneous_X (AbcFoundations.JetTheory.Kb p) y)
    have hab : barVar p _ r m FieldLetter.al * barVar p _ r m FieldLetter.be ∈ weightedDegreeLE p (depOne r m) (AbcFoundations.JetTheory.Kb p) 1 (1 + 1) :=
      dLe_mul (hX FieldLetter.al) (hX FieldLetter.be)
    have hevA := PowerLocus.ev_dLe (p := p) (dep := depOne r m) (K := AbcFoundations.JetTheory.Kb p) (m := m)
      (fun _ => le_rfl) (c := r + 1) (z := powPoint p _ r m) (powPoint_isobaric_degFil r m) hA
    rw [show (barVar p _ r m FieldLetter.al * barVar p _ r m FieldLetter.be) ^ flatExp r s l m * Pt *
        ev (AbcFoundations.JetTheory.Kb p) (constDepth 2 (m + 1)) (powPoint p _ r m) A =
        Pt * ((barVar p _ r m FieldLetter.al * barVar p _ r m FieldLetter.be) ^ flatExp r s l m *
          ev (AbcFoundations.JetTheory.Kb p) (constDepth 2 (m + 1)) (powPoint p _ r m) A) by ring]
    refine Submodule.mul_mem_mul (Submodule.subset_span hPt) (mem_dLe_of_le (dLe_mul (dLe_pow hab _) hevA) ?_)
    push_cast; linarith
  exact hsp hx

end evpc

section copies
variable {p : ℕ} [Fact p.Prime]

theorem map_mem_map_mul {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) {M N : Submodule K A} {x : A} (hx : x ∈ M * N) :
    f x ∈ M.map f.toLinearMap * N.map f.toLinearMap := by
  rw [← Submodule.map_mul]; exact Submodule.mem_map_of_mem hx

theorem mem_null_succ {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ} {rr : Pt p κ (O K fun _ : ι => n)}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → O K fun _ : ι => n} {j : ℕ} {x : O K fun _ : ι => n}
    (h1 : x ∈ weightedDegreeLE p (fun _ : ι => n) K 1 k) (h2 : x ∈ weightedDegreeLE p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ null₀ p K n k rr ⊔ AbcNumberFields.null p K n k rr τ γ U j) *
      weightedDegreeLE p (fun _ : ι => n) K 1 k) :
    x ∈ AbcNumberFields.null p K n k rr τ γ U (j + 1) := by
  rw [AbcNumberFields.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem map_copyMap_weightedDegreeLE_le (hRen : CopyMapFacts) (d r m k : ℕ) (i : Fin d) (x : ℝ) :
    (weightedDegreeLE p (depOne r m) (AbcFoundations.JetTheory.Kb p) 1 x).map (copyMap p _ d r m i).toLinearMap ≤
      weightedDegreeLE p (depEmb d r m) (AbcFoundations.JetTheory.Kb p) 1 x :=
  Submodule.map_le_iff_le_comap.2 fun Q hQ => (hRen p d r m k i).2.2 1 x Q hQ

theorem copyMap_mem_sup (hRen : CopyMapFacts) (d r m k : ℕ) (i : Fin d) (S : Set (O (AbcFoundations.JetTheory.Kb p) (depOne r m)))
    (a b : ℝ) {x : O (AbcFoundations.JetTheory.Kb p) (depOne r m)}
    (hx : x ∈ Submodule.span _ S * weightedDegreeLE p (depOne r m) _ 1 a ⊔ relIdealOne p (AbcFoundations.JetTheory.Kb p) r m k * weightedDegreeLE p (depOne r m) _ 1 b) :
    copyMap p _ d r m i x ∈ Submodule.span _ ((copyMap p _ d r m i).toLinearMap '' S) * weightedDegreeLE p (depEmb d r m) _ 1 a ⊔
      relIdealConj p (AbcFoundations.JetTheory.Kb p) d r m k * weightedDegreeLE p (depEmb d r m) _ 1 b := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · have := map_mem_map_mul (copyMap p _ d r m i) hu
    rw [Submodule.map_span] at this
    exact mem_mul_of_le le_rfl (map_copyMap_weightedDegreeLE_le hRen d r m k i a) this
  · exact mem_mul_of_le (hRen p d r m k i).1 (map_copyMap_weightedDegreeLE_le hRen d r m k i b) (map_mem_map_mul _ hv)

theorem copyMap_mem_koszul (hRen : CopyMapFacts) (d r m k : ℕ) (i : Fin d) (G : ℕ) (x : ℝ) {Q : O (AbcFoundations.JetTheory.Kb p) (depOne r m)}
    (hQ : Q ∈ (Submodule.span (AbcFoundations.JetTheory.Kb p) {barVar p _ r m FieldLetter.psi ^ G} ⊔ relIdealOne p (AbcFoundations.JetTheory.Kb p) r m k) *
      weightedDegreeLE p (depOne r m) _ 1 x) :
    copyMap p _ d r m i Q ∈ (Submodule.span (AbcFoundations.JetTheory.Kb p) {bar p (depEmb d r m) _ (X (FieldLetter.psi, i)) ^ G} ⊔
      relIdealConj p (AbcFoundations.JetTheory.Kb p) d r m k) * weightedDegreeLE p (depEmb d r m) _ 1 x := by
  refine mem_mul_of_le ?_ (map_copyMap_weightedDegreeLE_le hRen d r m k i x) (map_mem_map_mul (copyMap p _ d r m i) hQ)
  rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  refine sup_le_sup (le_of_eq ?_) (hRen p d r m k i).1
  rw [AlgHom.toLinearMap_apply, map_pow, barVar, (hRen p d r m k i).2.1, rename_X]

theorem bar_X_mem_dLe (d r m : ℕ) (y : FieldLetter r × Fin d) :
    bar p (depEmb d r m) (AbcFoundations.JetTheory.Kb p) (X y) ∈ weightedDegreeLE p (depEmb d r m) (AbcFoundations.JetTheory.Kb p) 1 1 := by
  simpa using bar_mem_dLe_of_isHomogeneous (p := p) (dep := depEmb d r m) (fun _ => Nat.le_add_left 1 m)
    (isHomogeneous_X (AbcFoundations.JetTheory.Kb p) y)

theorem prod_mem_nullSpace_one {d r s l m κ k : ℕ} (τ : FieldLetter r → ℝ)
    (hk : d * (koszulDeg r s l m + TT m * (l - (2 * s + 1))) ≤ k)
    (g : Fin d → O (AbcFoundations.JetTheory.Kb p) (depEmb d r m))
    (hg : ∀ i, g i ∈ weightedDegreeLE p (depEmb d r m) _ 1 (koszulDeg r s l m) ∧
      g i ∈ weightedDegreeLE p (depEmb d r m) _ (fun x => τ x.1) (gamFlat r s l m τ) ∧
      g i ∈ (Submodule.span _ {bar p (depEmb d r m) (AbcFoundations.JetTheory.Kb p) (X (FieldLetter.psi, i)) ^ (TT m * (l - (2 * s + 1)))} ⊔
        relIdealConj p _ d r m k) * weightedDegreeLE p (depEmb d r m) _ 1 (koszulDeg r s l m)) :
    ∏ i, g i ∈ conjugateCoordStage p (AbcFoundations.JetTheory.Kb p) d r m k τ (gam d r s l m κ τ) (gg d s l m κ) 1 := by
  classical
  have hG : (0 : ℝ) ≤ ((TT m * (l - (2 * s + 1)) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ (koszulDeg r s l m : ℝ) := Nat.cast_nonneg _
  have hkR : (d : ℝ) * ((koszulDeg r s l m : ℝ) + ((TT m * (l - (2 * s + 1)) : ℕ) : ℝ)) ≤ k := by exact_mod_cast hk
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA : ∀ i : Fin d, Submodule.span (AbcFoundations.JetTheory.Kb p)
      {bar p (depEmb d r m) (AbcFoundations.JetTheory.Kb p) (X (FieldLetter.psi, i)) ^ (TT m * (l - (2 * s + 1)))} ≤
      weightedDegreeLE p (depEmb d r m) _ 1 ((TT m * (l - (2 * s + 1)) : ℕ) : ℝ) := fun i =>
    (Submodule.span_singleton_le_iff_mem _ _).2 (mem_dLe_of_le (dLe_pow (bar_X_mem_dLe d r m (FieldLetter.psi, i)) _) (by simp))
  have hy : ∀ i, g i ∈ Submodule.span (AbcFoundations.JetTheory.Kb p)
      {bar p (depEmb d r m) (AbcFoundations.JetTheory.Kb p) (X (FieldLetter.psi, i)) ^ (TT m * (l - (2 * s + 1)))} *
        weightedDegreeLE p (depEmb d r m) _ 1 (koszulDeg r s l m) ⊔ relIdealConj p _ d r m k * weightedDegreeLE p (depEmb d r m) _ 1 (koszulDeg r s l m) := fun i => by
    rw [← Submodule.sup_mul]; exact (hg i).2.2
  have hP := (prod_mem_mul_dLe_sup (relIdealConj p _ d r m k) _ g (β := ((TT m * (l - (2 * s + 1)) : ℕ) : ℝ) + koszulDeg r s l m)
    le_rfl (by linarith) (by linarith) hA hy (fun i => (hg i).1) Finset.univ).2
  simp only [Finset.card_univ, Fintype.card_fin] at hP
  have hU : ∏ i : Fin d, bar p (depEmb d r m) (AbcFoundations.JetTheory.Kb p) (X (FieldLetter.psi, i)) ^ (TT m * (l - (2 * s + 1))) =
      (∏ i, bar p (depEmb d r m) (AbcFoundations.JetTheory.Kb p) (X (placeLetter r 0, i))) ^ gg d s l m κ 0 := by
    rw [Finset.prod_pow]; rfl
  refine mem_null_succ (rr := relPointConj p _ d r m) (τ := fun x => τ x.1) (γ := gam d r s l m κ τ)
    (U := fun j (_ : Unit) => (∏ i, bar p (depEmb d r m) (AbcFoundations.JetTheory.Kb p) (X (placeLetter r j, i))) ^ gg d s l m κ j)
    (j := 0) ?_ ?_ fun f => ?_
  · refine mem_dLe_of_le (prod_mem_dLe _ g _ fun i _ => (hg i).1) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [mul_nonneg hd0 hG]
  · refine mem_dLe_of_le (prod_mem_dLe _ g _ fun i _ => (hg i).2.1) (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, gam, gamFlat]
    push_cast; ring
  · obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 hP
    rw [← huv]
    refine add_mem (mem_mul_of_le ?_ (dLe_mono (by nlinarith [mul_nonneg hd0 hG])) hu)
      (mem_mul_of_le (le_sup_right.trans le_sup_left) (dLe_mono (by linarith)) hv)
    rw [Submodule.prod_span_singleton, hU]
    exact le_sup_left.trans le_sup_left

end copies

theorem mul_koszulDeg_add_flatExp_le_kA_half {d r : ℕ} (s l m κ δ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) (hδ : δ ≤ κ) :
    d * (koszulDeg r s l m + 2 * flatExp r s l m + (r + 1) * δ) ≤ kA d r s l m κ / 2 := by
  have hR : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have e1 : koszulDeg r s l m = 36 * (r ^ 4 * (TT m * (l + s))) := by unfold koszulDeg; ring
  have hg : flatExp r s l m ≤ r ^ 4 * (TT m * l) := by
    unfold flatExp
    calc TT m * ((r - 1) * l - s * r) ≤ TT m * (r * l) :=
          Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right l (Nat.sub_le r 1)))
      _ = r * (TT m * l) := by ring
      _ ≤ r ^ 4 * (TT m * l) := Nat.mul_le_mul_right _ hR
  have h1 : r ^ 4 * (TT m * l) ≤ r ^ 4 * (TT m * (l + s + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have h2 : r ^ 4 * (TT m * (l + s)) ≤ r ^ 4 * (TT m * (l + s + 1)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have hGG : κ + 1 ≤ GG d κ (d + 1) := by
    unfold GG
    exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega : 0 < 8 * d))
  have h3 : (r + 1) * δ ≤ (50 * r ^ 4) * GG d κ (d + 1) :=
    (Nat.mul_le_mul_left _ (by omega : δ ≤ κ + 1)).trans (Nat.mul_le_mul (by omega) hGG)
  have e2 : kA d r s l m κ / 2 = d * (50 * (r ^ 4 * (TT m * (l + s + 1))) + 50 * r ^ 4 * GG d κ (d + 1)) := by
    unfold kA
    rw [show 100 * d * r ^ 4 * (TT m * (l + s + 1) + GG d κ (d + 1)) =
      2 * (d * (50 * (r ^ 4 * (TT m * (l + s + 1))) + 50 * r ^ 4 * GG d κ (d + 1))) by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  rw [e2, e1]
  exact Nat.mul_le_mul_left _ (by omega)

theorem mul_koszulDeg_add_TT_mul_le_kA {d r : ℕ} (s l m κ : ℕ) (hr : 2 ≤ r) :
    d * (koszulDeg r s l m + TT m * (l - (2 * s + 1))) ≤ kA d r s l m κ := by
  have hR : 1 ≤ r ^ 4 := Nat.one_le_pow _ _ (by omega)
  have e1 : koszulDeg r s l m = 36 * (r ^ 4 * (TT m * (l + s))) := by unfold koszulDeg; ring
  have h0 : TT m * (l - (2 * s + 1)) ≤ r ^ 4 * (TT m * (l + s + 1)) :=
    (Nat.mul_le_mul_left _ (by omega : l - (2 * s + 1) ≤ l + s + 1)).trans (Nat.le_mul_of_pos_left _ hR)
  have h2 : r ^ 4 * (TT m * (l + s)) ≤ r ^ 4 * (TT m * (l + s + 1)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have e2 : kA d r s l m κ = d * (100 * (r ^ 4 * (TT m * (l + s + 1))) + 100 * (r ^ 4 * GG d κ (d + 1))) := by
    unfold kA; ring
  rw [e2, e1]
  exact Nat.mul_le_mul_left _ (by omega)

end FlatProd

open FlatProd in
theorem firstStage : FirstStage := by
  intro hKB hR hRen hFl hKo s l m κ d r k hd hr hl hk p _ hp h δ h0 hh hδ hcert τ hτ
  obtain ⟨hr2, -, hkKA⟩ := hKB s l m κ d r hd hr
  have hrp : r ^ 2 < p := by omega
  have hkK : koszulDeg r s l m ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  have htd : h.totalDegree ≤ δ := (hh.totalDegree h0).le
  have hone : bar p (depOne r m) _ (aeval (shearedPoint _ r) h) ∈
      Submodule.span _ (flatParts p r s l m k τ) * weightedDegreeLE p (depOne r m) _ 1 (2 * flatExp r s l m + ((r : ℝ) + 1) * δ) ⊔
        relIdealOne p _ r m k * weightedDegreeLE p (depOne r m) _ 1 (δ * ((r : ℝ) + 1)) := by
    have hE := ev_star_mem_of_mem_polyClassMulDegLe hFl hKo hr hl hrp hkK τ hτ δ hcert
    rw [ev_star_bar_eq] at hE
    rw [← sub_add_cancel (bar p (depOne r m) _ (aeval (shearedPoint _ r) h)) (bar p (depOne r m) _ (aeval (pointStar _ r) h))]
    exact add_mem (Submodule.mem_sup_right (bar_shearedPoint_sub_pointStar_mem hR r m k hk1 h δ htd)) (Submodule.mem_sup_left hE)
  have hdeg1 : bar p (depOne r m) _ (aeval (shearedPoint _ r) h) ∈ weightedDegreeLE p (depOne r m) (AbcFoundations.JetTheory.Kb p) 1 (δ * 1) := by
    rw [map_aeval_eq]; exact aeval_mem_dLe zero_le_one _ (fun j => bar_shearedPoint_mem j) h δ htd
  have hyi : ∀ i, bar p (depEmb d r m) _ (binFormAt _ d r h i) =
      copyMap p _ d r m i (bar p (depOne r m) _ (aeval (shearedPoint _ r) h)) := fun i => by
    rw [hi_eq_rename]; exact ((hRen p d r m k i).2.1 _).symm
  have hFF : bar p (depEmb d r m) _ (stageForm (AbcFoundations.JetTheory.Kb p) d r h κ δ 0) =
      ∏ i, copyMap p _ d r m i (bar p (depOne r m) _ (aeval (shearedPoint _ r) h)) := by
    rw [← Finset.prod_congr rfl (fun i _ => hyi i), ← map_prod]
    congr 1
    simp [stageForm]
  rw [hFF]
  have hg0 : (0 : ℝ) ≤ flatExp r s l m := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ koszulDeg r s l m := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hδ0 : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hrδ := mul_nonneg hr0 hδ0
  have hAi : ∀ i, Submodule.span (AbcFoundations.JetTheory.Kb p) ((copyMap p _ d r m i).toLinearMap '' flatParts p r s l m k τ) ≤
      weightedDegreeLE p (depEmb d r m) _ 1 (koszulDeg r s l m) := fun i =>
    Submodule.span_le.2 (by rintro _ ⟨Q, hQ, rfl⟩; exact (hRen p d r m k i).2.2 1 _ Q hQ.2.1)
  have hP := (prod_mem_mul_dLe_sup (relIdealConj p _ d r m k) (fun i => Submodule.span _ ((copyMap p _ d r m i).toLinearMap '' flatParts p r s l m k τ))
    (fun i => copyMap p _ d r m i (bar p (depOne r m) _ (aeval (shearedPoint _ r) h)))
    (β := (koszulDeg r s l m : ℝ) + (2 * flatExp r s l m + ((r : ℝ) + 1) * δ)) le_rfl (by nlinarith) (by nlinarith) hAi
    (fun i => copyMap_mem_sup hRen d r m k i _ _ _ hone) (fun i => (hRen p d r m k i).2.2 1 _ _ hdeg1) Finset.univ).2
  simp only [Finset.card_univ, Fintype.card_fin] at hP
  have hb := (Nat.cast_le (α := ℝ)).2 (mul_koszulDeg_add_flatExp_le_kA_half s l m κ δ hd hr hδ)
  push_cast at hb
  have hAll : ∏ i, Submodule.span (AbcFoundations.JetTheory.Kb p) ((copyMap p _ d r m i).toLinearMap '' flatParts p r s l m k τ) ≤
      conjugateCoordStage p (AbcFoundations.JetTheory.Kb p) d r m k τ (gam d r s l m κ τ) (gg d s l m κ) 1 := by
    rw [Submodule.prod_span]
    refine Submodule.span_le.2 fun z hz => ?_
    rw [Set.mem_finset_prod] at hz
    obtain ⟨g, hg, rfl⟩ := hz
    refine prod_mem_nullSpace_one τ ((mul_koszulDeg_add_TT_mul_le_kA s l m κ hr).trans hk) g fun i => ?_
    obtain ⟨Q, hQ, hQg⟩ := hg (Finset.mem_univ i)
    rw [← hQg]
    exact ⟨(hRen p d r m k i).2.2 1 _ Q hQ.2.1, (hRen p d r m k i).2.2 τ _ Q hQ.2.2, copyMap_mem_koszul hRen d r m k i _ _ hQ.1⟩
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 hP
  rw [← huv]
  refine add_mem (mem_mul_of_le (hAll.trans le_sup_left) (dLe_mono ?_) hu) (mem_mul_of_le le_sup_right (dLe_mono ?_) hv)
  · nlinarith [mul_nonneg hd0 hK0]
  · nlinarith

end AbcNumberFields.A
