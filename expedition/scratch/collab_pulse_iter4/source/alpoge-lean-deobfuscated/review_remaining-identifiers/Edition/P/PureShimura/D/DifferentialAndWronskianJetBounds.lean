/- Reading edition
Establishes closure of weighted jet bounds under ring operations, substitutions, and
determinants to prove the differential and Wronskian jet size bounds.
-/

import P.PureShimura.D.DifferentialRingAndWronskianSpecs
import P.PureShimura.B.BoundedAlgebraicCoefficientArithmetic

set_option autoImplicit false
noncomputable section
namespace PureShimura2.heightSubmodule.ExpansionCoefficientBounds
open Matrix PureShimura2.N PureShimura2.N.PowerSeriesHeightBounds Siegel2.FrobeniusProjectiveFiltration
open Finsupp (degree single)

theorem graded_det_bound {A : Type} [CommRing A] {Φ : ℕ → A → Prop} {n e : ℕ} (one : Φ 0 1)
    (mul : ∀ {e e' f g}, Φ e f → Φ e' g → Φ (e + e' + 1) (f * g)) (neg : ∀ {e f}, Φ e f → Φ e (-f))
    (sum : ∀ {e} {f : Equiv.Perm (Fin n) → A}, (∀ σ, Φ e (f σ)) → Φ (e + 1) (∑ σ, f σ)) {M : Matrix (Fin n) (Fin n) A}
    (h : ∀ i j, Φ e (M i j)) : Φ ((e + 1) * n + 1) M.det := by
  have : ∀ (f : Fin n → Fin n) (s : Finset (Fin n)), Φ ((e + 1) * s.card) (∏ i ∈ s, M (f i) i) := fun f s => by
    induction s using Finset.induction_on with
    | empty => exact one
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, mul_comm (M _ _)]; exact mul ih (h _ _)
  rw [det_apply]
  refine sum fun σ => ?_
  have := this σ Finset.univ
  rw [Finset.card_fin] at this
  rcases Int.units_eq_one_or σ.sign with c | c <;> rw [c]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]
    exact neg this
variable {k : IntermediateField ℚ ℂ} {D E e e' m n : ℕ}
theorem card_perm_le_of_factorial_le (h : n.factorial ≤ D) : (Finset.univ : Finset (Equiv.Perm (Fin n))).card ≤ D := by
  rwa [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
theorem isBoundedDatum_det (hD : n.factorial ≤ D) {M : Matrix (Fin n) (Fin n) ℂ} (h : ∀ i j, isBoundedDatum k (D ^ e) (M i j)) :
    isBoundedDatum k (D ^ ((e + 1) * n + 1)) M.det :=
  graded_det_bound (Φ := fun e => isBoundedDatum k (D ^ e)) (isBoundedDatum_one one_pos) (fun h h' => isBoundedDatum.le (pow_add D _ _ ▸ h.mul h')
    (n.factorial_pos.trans_le hD) (Nat.le_succ _)) isBoundedDatum.neg2 (fun h => isBoundedDatum_finset_sum (fun σ _ => h σ) (card_perm_le_of_factorial_le hD)) h
theorem exists_common_isBoundedDatum {S : Set ℂ} (hS : S.Finite) (h : ∀ a ∈ S, flagWeightsSatisfy a) : ∃ (k : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ k) (D : ℕ),
    0 < D ∧ ∀ a ∈ S, isBoundedDatum k D a := by
  haveI := hS.to_subtype
  haveI fd := IntermediateField.finiteDimensional_adjoin fun a ha => (h a ha).isIntegral
  obtain ⟨D, h0, h1⟩ := exists_isBoundedDatum_of_mem hS.toFinset fun a ha => IntermediateField.subset_adjoin ℚ S (hS.mem_toFinset.1 ha)
  exact ⟨_, fd, D, h0, fun a ha => h1 a (hS.mem_toFinset.2 ha)⟩

variable {A : Type} [CommRing A] [Algebra ℂ A] {N : ℕ} {R : PointedDifferentialAlgebra A N} {f g : A}
theorem jets_isLinearMap (R : PointedDifferentialAlgebra A N) (w : List (Fin N)) : IsLinearMap ℂ (R.jets w) := by
  induction w with
  | nil => exact R.ev.toLinearMap.isLinear
  | cons a w ih => exact ((ih.mk' _).comp (R.d a).toLinearMap).isLinear
theorem jets_sum {J : Type} (w : List (Fin N)) (s : Finset J) (f : J → A) : R.jets w (∑ j ∈ s, f j) = ∑ j ∈ s, R.jets w (f j) :=
  map_sum ((jets_isLinearMap R w).mk' _) f s
theorem jets_mul_bound (w : List (Fin N)) : ∀ {f g : A}, (∀ u v, u.length + v.length = w.length → isBoundedDatum k E (R.jets u f * R.jets v g)) →
    isBoundedDatum k (E * 2 ^ w.length) (R.jets w (f * g)) := by
  induction w with
  | nil => exact fun h => by simpa [PointedDifferentialAlgebra.jets] using h [] [] rfl
  | cons a w ih =>
    intro f g h
    rw [PointedDifferentialAlgebra.jets, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm g, (jets_isLinearMap R w).map_add, List.length_cons, pow_succ, ← mul_assoc]
    exact (ih fun u v c => h u (a :: v) (congrArg (· + 1) c)).add
      (ih fun u v c => h (a :: u) v ((Nat.succ_add _ _).trans (congrArg (· + 1) c))) le_rfl
theorem flat_mul (h : R.Flat m f) (g : A) : R.Flat m (f * g) := fun w hw => by
  have := (jets_mul_bound (R := R) (k := ⊤) (E := 0) (g := g) w fun u v c => by rw [h u (by omega), zero_mul]; exact isBoundedDatum_zero).2.2 (.refl ℂ)
  simpa using this
def LaurentPoly (k : IntermediateField ℚ ℂ) (R : PointedDifferentialAlgebra A N) (δ m D : ℕ) (f : A) : Prop :=
  ∀ w, w.length ≤ m → isBoundedDatum k (D * δ ^ (2 * w.length - 1)) (R.jets w f)
variable {δ : ℕ}
theorem LaurentPoly.le (h : LaurentPoly k R δ m (D ^ e) f) (h0 : 0 < D) (h1 : 0 < δ) (he : e ≤ e') : LaurentPoly k R δ m (D ^ e') f :=
  fun w hw => (h w hw).up (mul_dvd_mul_right (pow_dvd_pow D he) _) (by positivity)
theorem LaurentPoly.mul (h : LaurentPoly k R δ m (D ^ e) f) (h' : LaurentPoly k R δ m (D ^ e') g) (h0 : 0 < D) (h1 : 0 < δ) (h2 : 2 ^ m ∣ D) :
    LaurentPoly k R δ m (D ^ (e + e' + 1)) (f * g) := fun w hw =>
  (jets_mul_bound (E := D ^ (e + e') * δ ^ (2 * w.length - 1)) w fun u v c => ((h u (by omega)).mul (h' v (by omega))).up (by
    rw [mul_mul_mul_comm, ← pow_add, ← pow_add]
    exact mul_dvd_mul_left _ (pow_dvd_pow δ (by omega))) (by positivity)).up (by
    rw [pow_succ, mul_right_comm _ D]
    exact mul_dvd_mul_left _ ((pow_dvd_pow 2 hw).trans h2)) (by positivity)
theorem LaurentPoly.neg2 (h : LaurentPoly k R δ m D f) : LaurentPoly k R δ m D (-f) := fun w hw => (jets_isLinearMap R w).map_neg f ▸ (h w hw).neg2
theorem LaurentPoly.add (h : LaurentPoly k R δ m D f) (h' : LaurentPoly k R δ m D g) (h2 : 2 ≤ E) : LaurentPoly k R δ m (D * E) (f + g) := fun w hw => by
  rw [(jets_isLinearMap R w).map_add, mul_right_comm]
  exact (h w hw).add (h' w hw) h2
theorem expansionBound_sum {J : Type} {s : Finset J} {f : J → A} (h : ∀ j ∈ s, LaurentPoly k R δ m D (f j)) (hs : s.card ≤ E) :
    LaurentPoly k R δ m (D * E) (∑ j ∈ s, f j) := fun w hw => by
  rw [jets_sum, mul_right_comm]
  exact isBoundedDatum_finset_sum (fun j hj => h j hj w hw) hs
theorem LaurentPoly.smul {c : ℂ} (h : LaurentPoly k R δ m D f) (hc : isBoundedDatum k E c) : LaurentPoly k R δ m (E * D) (c • f) := fun w hw => by
  rw [(jets_isLinearMap R w).map_smul, mul_assoc]
  exact hc.mul (h w hw)
theorem expansionBound_algebraMap {c : ℂ} (hc : isBoundedDatum k D c) : LaurentPoly k R δ m D (algebraMap ℂ A c) := fun
  | [], _ => by simpa [PointedDifferentialAlgebra.jets] using hc
  | a :: w, _ => by rw [PointedDifferentialAlgebra.jets, Derivation.map_algebraMap, (jets_isLinearMap R w).map_zero]; exact isBoundedDatum_zero
theorem expansionBound_one : LaurentPoly k R δ m (D ^ 0) 1 := by simpa using expansionBound_algebraMap (R := R) (isBoundedDatum_one (k := k) one_pos)
theorem LaurentPoly.pow (h : LaurentPoly k R δ m (D ^ e) f) (h0 : 0 < D) (h1 : 0 < δ) (h2 : 2 ^ m ∣ D) (j : ℕ) :
    LaurentPoly k R δ m (D ^ ((e + 1) * j)) (f ^ j) := by
  induction j with
  | zero => exact pow_zero f ▸ expansionBound_one
  | succ j ih => exact pow_succ f j ▸ ih.mul h h0 h1 h2
theorem expansionBound_one_iff : LaurentPoly k R 1 m D f ↔ ∀ w, w.length ≤ m → isBoundedDatum k D (R.jets w f) := by simp only [LaurentPoly, one_pow, mul_one]
theorem weighted_jet_bound_of_mem_closure [FiniteDimensional ℚ k] {ι : Type} {G : ι → A} (h : f ∈ Subring.closure (Set.range G ∪ algebraMap ℂ A '' k)) :
    ∃ D₀ e, 0 < D₀ ∧ ∀ D δ m, D₀ ∣ D → 2 ^ m ∣ D → 2 ≤ D → 0 < δ → (∀ t, LaurentPoly k R δ m D (G t)) → LaurentPoly k R δ m (D ^ e) f := by
  induction h using Subring.closure_induction with
  | mem x hx =>
    obtain ⟨t, rfl⟩ | ⟨c, hc, rfl⟩ := hx
    · exact ⟨1, 1, one_pos, fun D _ _ _ _ _ _ h => (pow_one D).symm ▸ h t⟩
    · obtain ⟨D₀, h0, h1⟩ := exists_isBoundedDatum_of_mem {c} fun a ha => Finset.mem_singleton.1 ha ▸ hc
      exact ⟨D₀, 1, h0, fun D _ _ h _ _ _ _ => expansionBound_algebraMap ((h1 c (Finset.mem_singleton_self c)).up (h.trans (by simp)) (by positivity))⟩
  | zero => exact ⟨1, 0, one_pos, fun _ _ _ _ _ _ _ _ w _ => (jets_isLinearMap R w).map_zero ▸ isBoundedDatum_zero⟩
  | one => exact ⟨1, 0, one_pos, fun _ _ _ _ _ _ _ _ => expansionBound_one⟩
  | neg x _ ih => exact ih.imp fun _ ih => ih.imp fun _ ih => ⟨ih.1, fun D δ m a b c d h => (ih.2 D δ m a b c d h).neg2⟩
  | add x y _ _ ih ih' =>
    obtain ⟨D₀, e, h0, h1⟩ := ih
    obtain ⟨D₁, e', h2, h3⟩ := ih'
    exact ⟨D₀ * D₁, e + e' + 1, by positivity, fun D δ m a b c d h => ((h1 D δ m (dvd_of_mul_right_dvd a) b c d h).le (by omega) d
      le_self_add).add ((h3 D δ m (dvd_of_mul_left_dvd a) b c d h).le (by omega) d le_add_self) c⟩
  | mul x y _ _ ih ih' =>
    obtain ⟨D₀, e, h0, h1⟩ := ih
    obtain ⟨D₁, e', h2, h3⟩ := ih'
    exact ⟨D₀ * D₁, e + e' + 1, by positivity, fun D δ m a b c d h => (h1 D δ m (dvd_of_mul_right_dvd a) b c d h).mul
      (h3 D δ m (dvd_of_mul_left_dvd a) b c d h) (by omega) d b⟩
theorem aeval_mem_subring9 {ι : Type} {G : ι → A} {S : Subring A} {P : MvPolynomial ι ℂ} (h : ∀ c ∈ P.coeffs, algebraMap ℂ A c ∈ S)
    (h' : ∀ t, G t ∈ S) : MvPolynomial.aeval G P ∈ S := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  exact sum_mem fun ν hν => mul_mem (h _ (MvPolynomial.coeff_mem_coeffs ν (MvPolynomial.mem_support_iff.1 hν)))
    (prod_mem fun t _ => pow_mem (h' t) _)
theorem generated_app (Λ : Fin N → ℂ) (w : List (Fin N)) : ∃ ν, degree ν = w.length ∧ (w.map Λ).prod = evalMonomial Λ ν := by
  induction w with
  | nil => exact ⟨0, rfl, rfl⟩
  | cons a w ih => exact ih.elim fun ν h => ⟨ν + single a 1, by rw [degree_add_single, h.1]; rfl, by
      rw [monomial_add_single2, ← h.2, List.map_cons, List.prod_cons, mul_comm]⟩
theorem isBoundedDatum_sum_mul {J : Type} [Fintype J] {c x : J → ℂ} (hc : ∀ j, isBoundedDatum k (D ^ e) (c j)) (hx : ∀ j, isBoundedDatum k (E * D ^ e') (x j))
    (hIndexJ : Fintype.card J ≤ D) : isBoundedDatum k (E * D ^ (e + e' + 1)) (∑ j, c j * x j) := by
  rw [pow_succ, pow_add, ← mul_assoc, mul_left_comm]
  exact isBoundedDatum_finset_sum (fun j _ => (hc j).mul (hx j)) hIndexJ
theorem sum_inv_mul_eq_of_mulVec_eq {B : SquareMatrix n ℂ} (h : B.det ≠ 0) {x y : Fin n → ℂ} (e : B *ᵥ x = y) (r : Fin n) : ∑ s, B⁻¹ r s * y s = x r := by
  show (B⁻¹ *ᵥ y) r = _
  rw [← e, mulVec_mulVec, nonsing_inv_mul _ h.isUnit, one_mulVec]

theorem differential_jet_size_bound : DifferentialJetSizeBound := by
  intro A _ _ N R ι _ n G b b' P Q l Λ h1 h2 h3 h4 h5 hLambdaAux h7 hFinalCondition
  have co : ∀ {P : MvPolynomial ι ℂ}, (∀ ν, flagWeightsSatisfy (P.coeff ν)) → ∀ c ∈ P.coeffs, flagWeightsSatisfy c := fun h c hc =>
    (MvPolynomial.mem_coeffs_iff.1 hc).elim fun ν e => e.2 ▸ h ν
  obtain ⟨J, hIndexJ⟩ : ∃ J : ι → Fin n → ℂ, ∀ t r, R.ev (MvPolynomial.aeval G (Q t r)) = J t r := ⟨_, fun _ _ => rfl⟩
  have hJAlgebraic : ∀ t r, flagWeightsSatisfy (J t r) := fun t r => hIndexJ t r ▸ mem_algebraicClosure_iff.1 (aeval_mem_subring9
    (S := (algebraicClosure ℚ ℂ).toSubring.comap R.ev.toRingHom) (fun c hc => mem_algebraicClosure_iff.2
      ((congrArg flagWeightsSatisfy (R.ev.commutes c)).mpr (co (fun ν => (h1 ν).2 t r) c hc))) fun t => mem_algebraicClosure_iff.2 (h4 t))
  obtain ⟨k, fd, D₀, s0, s1⟩ := exists_common_isBoundedDatum (S := (P.coeffs ∪ ⋃ t, ⋃ r, insert (J t r) (Q t r).coeffs) ∪ (insert l (Set.range Λ) ∪
    ((⋃ a, Set.range fun r => R.jets [a] (G (b r))) ∪ Set.range fun t => R.ev (G t)))) (Set.toFinite _) (by
      simp only [Set.mem_union, or_imp, forall_and, Set.forall_mem_iUnion, Set.forall_mem_insert, Set.forall_mem_range]
      exact ⟨⟨co fun ν => (h1 ν).1, hJAlgebraic, fun t r => co fun ν => (h1 ν).2 t r⟩, ⟨h2, fun a => (h3 a).1⟩, fun a => (h3 a).2, h4⟩)
  simp only [Set.mem_union, or_imp, forall_and, Set.forall_mem_iUnion, Set.forall_mem_insert, Set.forall_mem_range] at s1
  obtain ⟨⟨s1, s2, hIterateAux⟩, ⟨hFrame, hScale⟩, hGrowth, hGrowthAux⟩ := s1
  obtain ⟨F, f1, f2⟩ : ∃ F : Option (ι × Fin n) → A, (∀ o, R.ev (F o) = 0 ∧
      F o ∈ Subring.closure (Set.range G ∪ algebraMap ℂ A '' k)) ∧ ∀ a t, R.d a (G t) = ∑ r, J t r • R.d a (G (b r)) +
        ∑ o : Option (Fin n), F (o.map (t, ·)) * R.d a (G (o.elim t b)) := by
    have c1 : ∀ c ∈ k, algebraMap ℂ A c ∈ Subring.closure (Set.range G ∪ algebraMap ℂ A '' k) := fun c h =>
      Subring.subset_closure (.inr ⟨c, h, rfl⟩)
    have c2 : ∀ t, G t ∈ Subring.closure (Set.range G ∪ algebraMap ℂ A '' k) := fun t => Subring.subset_closure (.inl ⟨t, rfl⟩)
    refine ⟨fun o => o.elim (1 - MvPolynomial.aeval G P) fun p => MvPolynomial.aeval G (Q p.1 p.2) - algebraMap ℂ A (J p.1 p.2),
      Option.rec ⟨by simp only [Option.elim, map_sub, map_one, h5, sub_self], sub_mem (one_mem _) (aeval_mem_subring9 (fun c h => c1 c (s1 c h).1) c2)⟩
        fun p => ⟨(map_sub _ _ _).trans (sub_eq_zero.2 ((hIndexJ _ _).trans (R.ev.commutes _).symm)),
          sub_mem (aeval_mem_subring9 (fun c h => c1 c (hIterateAux _ _ c h).1) c2) (c1 _ (s2 _ _).1)⟩, fun a t => ?_⟩
    simp only [Fintype.sum_option, Option.map, Option.elim, sub_mul, Finset.sum_sub_distrib, ← hLambdaAux, Algebra.smul_def]
    ring
  choose d e d0 d1 using fun o => weighted_jet_bound_of_mem_closure (R := R) (f1 o).2
  obtain ⟨e', he⟩ := Finite.exists_le e
  have d2 := Finset.prod_pos fun o (_ : o ∈ Finset.univ) => d0 o
  have d3 := fun o => Finset.dvd_prod_of_mem d (Finset.mem_univ o)
  generalize ∏ o, d o = D₁ at d2 d3
  obtain ⟨c, hc⟩ : encodedChartWitness fun M => (D₀ * D₁ * (n + 2).factorial + M) * (((M + 2 + 1) * n + 1) * (4 * Module.finrank ℚ k + 1) *
    (M + 1) ^ N + 1) * (((M + 2 + 1) * n + e' + 9) * (2 * M) + 1) := by pb
  refine ⟨k, c, fd, fun M₀ => ?_⟩
  have m1 : M₀ ≤ M₀ + 2 ∧ 2 ≤ M₀ + 2 := by omega
  generalize M₀ + 2 = M at m1
  have n1 : ∀ D, D₀ ∣ D → 2 ≤ D → ∀ ν ∈ boxFinset N M, ∀ r s, isBoundedDatum k (D ^ (M + 2))
      (((l * evalMonomial Λ ν) • (1 : SquareMatrix n ℂ) - of fun r s => J (b' r) s) r s) := fun D a1 a2 ν hν r s => by
    rw [Matrix.sub_apply, sub_eq_add_neg, Matrix.smul_apply, Matrix.one_apply]
    refine isBoundedDatum.add (D := D ^ (M + 1)) ?_ ((s2 _ _).neg2.up (a1.trans (dvd_pow_self D M.succ_ne_zero)) (by positivity)) a2
    split_ifs
    · rw [smul_eq_mul, mul_one, mul_comm]
      exact ((isBoundedDatum_monomial (fun a => (hScale a).up a1 (by omega)) ν).le (by omega) (mem_boxFinset_iff.1 hν)).mul (hFrame.up a1 (by omega))
    · rw [smul_zero]
      exact isBoundedDatum_zero
  have hMultipleProperties : ∀ D, D₀ * D₁ * (n + 2).factorial * 2 ^ M ∣ D → 0 < D →
      D₀ ∣ D ∧ D₁ ∣ D ∧ 2 ^ M ∣ D ∧ n + 2 ≤ D ∧ n.factorial ≤ D := fun D a1 a2 =>
    have a3 := dvd_of_mul_right_dvd a1
    have hPowLeD := Nat.le_of_dvd a2 (dvd_of_mul_left_dvd a3)
    ⟨dvd_of_mul_right_dvd (dvd_of_mul_right_dvd a3), dvd_of_mul_left_dvd (dvd_of_mul_right_dvd a3), dvd_of_mul_left_dvd a1,
      (Nat.self_le_factorial _).trans hPowLeD, (Nat.factorial_le le_self_add).trans hPowLeD⟩
  have hBaseMultipleProperties := hMultipleProperties _ dvd_rfl (by positivity)
  obtain ⟨D, e1, e2, hDBound, hBoxData⟩ := exists_common_inv_bound (boxFinset N M) (by positivity) (fun ν hν => isBoundedDatum_det hBaseMultipleProperties.2.2.2.2
    (n1 _ hBaseMultipleProperties.1 (le_add_self.trans hBaseMultipleProperties.2.2.2.1) ν hν)) card_boxFinset_le
  obtain ⟨g1, g2, hTwoPowDvdD, hFactorialLeD, hDataBound⟩ := hMultipleProperties D e1 e2
  have hBoxDataBound : ∀ ν ∈ boxFinset N M, ∀ r s, isBoundedDatum k (D ^ ((M + 2 + 1) * n + 1 + 1))
      (((l * evalMonomial Λ ν) • (1 : SquareMatrix n ℂ) - of fun r s => J (b' r) s)⁻¹ r s) := fun ν hν r s => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, mul_comm (_⁻¹ : ℂ), adjugate_apply]
    refine (isBoundedDatum_det hDataBound fun i j => ?_).mul (hBoxData ν hν)
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    exacts [isBoundedDatum_one (by positivity), isBoundedDatum_zero, n1 D g1 (by omega) ν hν i j]
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = D ^ ((M + 2 + 1) * n + e' + 9) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have main : ∀ m ≤ M, ∀ t, LaurentPoly k R δ m D (G t) := fun m => by
    induction m with
    | zero => exact fun _ t w hw => List.length_eq_zero_iff.1 (Nat.le_zero.1 hw) ▸ (hGrowthAux t).up (g1.mul_right _) (by positivity)
    | succ m ih =>
    intro hm t w hw
    replace ih := ih (by omega)
    obtain hw | hw := (Nat.le_succ_iff.1 hw)
    · exact ih t w hw
    obtain ⟨a, w, rfl⟩ := List.exists_cons_of_length_eq_add_one hw
    obtain rfl : w.length = m := Nat.succ_injective hw
    have hLowerPowDvdD := (pow_dvd_pow 2 (Nat.le_of_succ_le hm)).trans hTwoPowDvdD
    have hJetDifferenceBound : ∀ t, isBoundedDatum k (δ ^ (2 * w.length) * D ^ (e' + 3)) (R.jets (a :: w) (G t) - ∑ r, J t r * R.jets (a :: w) (G (b r))) := fun t => by
      rw [PointedDifferentialAlgebra.jets, f2, (jets_isLinearMap R w).map_add, jets_sum, jets_sum]
      simp only [(jets_isLinearMap R w).map_smul, smul_eq_mul, PointedDifferentialAlgebra.jets]
      rw [add_sub_cancel_left, pow_succ, ← mul_assoc]
      refine isBoundedDatum_finset_sum (fun o _ => (jets_mul_bound (E := δ ^ (2 * w.length) * D ^ (e' + 1)) w fun u v c => ?_).up
        (by rw [pow_succ D (e' + 1), ← mul_assoc]; exact mul_dvd_mul_left _ hLowerPowDvdD) (by positivity)) (by simp; omega)
      cases u with
      | nil => rw [PointedDifferentialAlgebra.jets, (f1 _).1, zero_mul]; exact isBoundedDatum_zero
      | cons a' u =>
        rw [List.length_cons] at c
        refine (((d1 _ D δ _ ((d3 _).trans g2) hLowerPowDvdD (by omega) δ0 ih).le e2 δ0 (he _) (a' :: u) (by simp; omega)).mul
          (ih _ (a :: v) (by simp; omega))).up (dvd_of_eq ?_) (by positivity)
        rw [mul_mul_mul_comm, ← pow_add δ, mul_comm, List.length_cons, List.length_cons]
        exact congrArg (δ ^ · * _) (by omega)
    have y2 : ∀ r, isBoundedDatum k (δ ^ (2 * w.length) * D ^ ((M + 2 + 1) * n + 1 + 1 + (e' + 3) + 1)) (R.jets (a :: w) (G (b r))) := fun r => by
      cases w with
      | nil => exact (hGrowth a r).up ((g1.trans (dvd_pow_self D (Nat.succ_ne_zero _))).mul_left _) (by positivity)
      | cons a' w =>
        obtain ⟨ν, v1, v2⟩ := generated_app Λ (a :: a' :: w)
        have v3 := hFinalCondition (a :: a' :: w) (by simp)
        simp only [hIndexJ, v2] at v3
        refine (congrArg _ (sum_inv_mul_eq_of_mulVec_eq v3 (x := fun r => R.jets (a :: a' :: w) (G (b r))) ?_ r)).mp
          (isBoundedDatum_sum_mul (hBoxDataBound ν (mem_boxFinset_iff.2 (v1.trans_le hm)) r) (fun s => hJetDifferenceBound (b' s)) (by simp; omega))
        rw [sub_mulVec, smul_mulVec, one_mulVec]
        funext s
        rw [h7, v2]
        rfl
    rw [← sub_add_cancel (R.jets (a :: w) (G t)) (∑ r, J t r * R.jets (a :: w) (G (b r)))]
    refine (((hJetDifferenceBound t).up (mul_dvd_mul_left _ (pow_dvd_pow D (by omega))) (by positivity)).add (isBoundedDatum_sum_mul (e := 1) (fun r =>
      (s2 t r).up (g1.trans (by simp)) (by positivity)) y2 (by simp; omega)) (le_add_self.trans hFactorialLeD)).up ⟨D, ?_⟩ (by positivity)
    rw [show 2 * (a :: w).length - 1 = 2 * w.length + 1 from rfl, pow_succ δ]
    generalize δ ^ (2 * w.length) = z
    rw [hδ]
    ring
  refine sizeAtMost_of_isBoundedDatum (D := δ ^ (2 * M) * D) (by positivity) ?_ fun z ⟨t, w, hw, e⟩ => e ▸ (main M le_rfl t w (hw.trans m1.1)).up
    (mul_comm D _ ▸ mul_dvd_mul_left D (pow_dvd_pow δ (by omega))) (by positivity)
  refine le_trans ?_ (Nat.pow_le_pow_right two_pos (hc M m1.2))
  rw [hδ, ← pow_mul, ← pow_succ, pow_mul 2, pow_mul 2, pow_add 2]
  exact Nat.pow_le_pow_left (hDBound.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le) _)) _

theorem isBoundedDatum_jets_sub {ψ : A →ₐ[ℂ] A} {T : SquareMatrix N ℂ} (h : R.Sub ψ T) (hT : ∀ a b, isBoundedDatum k (D ^ 1) (T a b)) (hD : N ≤ D) (w : List (Fin N)) :
    ∀ f, (∀ u, u.length = w.length → isBoundedDatum k E (R.jets u f)) → isBoundedDatum k (E * D ^ (2 * w.length)) (R.jets w (ψ f)) := by
  induction w with
  | nil => exact fun f hf => by simpa [PointedDifferentialAlgebra.jets, (h f).1] using hf [] rfl
  | cons a w ih =>
    intro f hf
    simp only [PointedDifferentialAlgebra.jets, (h f).2, jets_sum, (jets_isLinearMap R w).map_smul, smul_eq_mul]
    exact (show 1 + 2 * w.length + 1 = 2 * (a :: w).length by simp; omega) ▸ isBoundedDatum_sum_mul (fun b => hT b a)
      (fun b => ih _ fun u c => hf (b :: u) (congrArg (· + 1) c)) ((Fintype.card_fin N).trans_le hD)
theorem weighted_jet_bound_wronskian_det {φ : Fin (N + 1) → A} (h : ∀ i, LaurentPoly k R 1 (m + 1) (D ^ e) (φ i)) (h1 : (N + 1).factorial ≤ D) (h2 : 2 ^ m ∣ D) :
    LaurentPoly k R 1 m (D ^ ((e + 1) * (N + 1) + 1)) (R.cVar φ).det :=
  graded_det_bound (Φ := fun e => LaurentPoly k R 1 m (D ^ e)) expansionBound_one (fun h h' => h.mul h' ((Nat.factorial_pos _).trans_le h1) one_pos h2) LaurentPoly.neg2
    (fun h => expansionBound_sum (fun σ _ => h σ) (card_perm_le_of_factorial_le h1)) fun i => Fin.cases (fun w hw => h i w (hw.trans m.le_succ)) fun p =>
      expansionBound_one_iff.2 fun w hw => expansionBound_one_iff.1 (h i) (p :: w) (Nat.succ_le_succ hw)
theorem wronskian_jet_size_bound : WronskianJetSizeBound := fun k N j => by
  obtain ⟨c, hc⟩ : encodedChartWitness fun X => (2 * X + X + (N + 1).factorial) * (1 + (((((1 + 1) * N + 1) * j + (1 + 2 * X) + 1) * (N + 1) + 1) +
    ((1 + 1) * (N + 1) + 1 + 1) * (j - 1) + 1)) := by pb
  refine ⟨c, fun A _ _ R κ ι φ ψ T z M H h1 h2 => ?_⟩
  have m1 : M + 1 ≤ M + H + 2 ∧ H ≤ M + H + 2 ∧ 2 ≤ M + H + 2 := by omega
  generalize M + H + 2 = X at m1
  obtain ⟨D, d1, d2, d3, hCommonBound⟩ : ∃ D, (N + 1).factorial ≤ D ∧ 2 ^ M ∣ D ∧ D ≤ 2 ^ (2 * X + X + (N + 1).factorial) ∧
      ∀ a ∈ R.towerCombinationSystem φ (M + 1) ∪ {x | x = z ∨ ∃ g a b, x = T g a b}, isBoundedDatum k (D ^ 1) a := by
    obtain ⟨D, a1, a2, a3⟩ := exists_bounded_denominator_of_sizeAtMost h2
    refine ⟨D * 2 ^ M * (N + 1).factorial, Nat.le_mul_of_pos_left _ (by positivity), (dvd_mul_left _ _).mul_right _, ?_,
      fun a ha => (a3 a ha).up ⟨_, by rw [pow_one, mul_assoc]⟩ (by positivity)⟩
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (a2.trans (Nat.pow_le_pow_right two_pos (by omega)))
      (Nat.pow_le_pow_right two_pos (by omega))) Nat.lt_two_pow_self.le
  have d0 := (Nat.factorial_pos _).trans_le d1
  have hPhiBound : ∀ i, LaurentPoly k R 1 (M + 1) (D ^ 1) (φ i) := fun i => expansionBound_one_iff.2 fun w hw => hCommonBound _ (.inl ⟨i, w, hw, rfl⟩)
  have hTEntryBound : ∀ g a b, isBoundedDatum k (D ^ 1) (T g a b) := fun g a b => hCommonBound _ (.inr (.inr ⟨g, a, b, rfl⟩))
  have hScaledPsiBound : ∀ g i, LaurentPoly k R 1 (M + 1) (D ^ (((1 + 1) * N + 1) * j + (1 + 2 * X))) ((T g).det ^ j • ψ g (φ i)) := fun g i => by
    rw [pow_add, pow_mul]
    exact (expansionBound_one_iff.2 fun w hw => isBoundedDatum.le (pow_add D _ _ ▸ isBoundedDatum_jets_sub (h1 g) (hTEntryBound g) (N.le_succ.trans ((Nat.self_le_factorial _).trans d1)) w _
      fun u c => expansionBound_one_iff.1 (hPhiBound i) u (c.trans_le hw)) d0 (by omega)).smul ((isBoundedDatum_det ((Nat.factorial_le N.le_succ).trans d1) (hTEntryBound g)).pow j)
  refine sizeAtMost_of_isBoundedDatum (pow_pos d0 _) ((Nat.pow_le_pow_left d3 _).trans ((pow_mul _ _ _).ge.trans
    (Nat.pow_le_pow_right two_pos (hc X m1.2.2)))) ?_
  rintro _ (⟨i, w, hw, rfl⟩ | ⟨p, w, hw, rfl⟩)
  · exact (expansionBound_one_iff.1 (hPhiBound i) w (hw.trans M.le_succ)).le d0 le_self_add
  · rw [pow_add]
    refine expansionBound_one_iff.1 (((weighted_jet_bound_wronskian_det (fun i => ?_) d1 d2).mul ((weighted_jet_bound_wronskian_det (fun i => hPhiBound _) d1 d2).pow d0 one_pos d2 _) d0 one_pos d2).smul
      (hCommonBound z (.inr (.inl rfl)))) w hw
    rw [Function.update_apply]
    split_ifs
    exacts [hScaledPsiBound _ _, (hPhiBound _).le d0 one_pos (by omega)]

end PureShimura2.heightSubmodule.ExpansionCoefficientBounds
