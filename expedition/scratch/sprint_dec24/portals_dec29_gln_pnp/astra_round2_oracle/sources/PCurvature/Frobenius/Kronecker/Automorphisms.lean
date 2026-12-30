import PCurvature.Frobenius.Basic
import GaussianModel.Foundations.SlidingFunctions.RationalRelations.Automorphisms

namespace PCurvatureTheory.Frob.Kron
open Polynomial

variable {p : ℕ} [Fact p.Prime] {z : ℂ_[p]}

open Cardinal in
variable (p) in
theorem nonempty_equiv : Nonempty (ℂ_[p] ≃+* ℂ) := by
  have a : #ℚ_[p] ≤ 𝔠 := mk_quotient_le.trans ((mk_subtype_le _).trans (by simp))
  have b : #(PadicAlgCl p) ≤ 𝔠 := (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] _).trans (max_le a aleph0_le_continuum)
  choose u hu l using fun x : ℂ_[p] => mem_closure_iff_seq_limit.1 (UniformSpace.Completion.denseRange_coe x)
  choose v hv using hu
  have i : Function.Injective v := fun x y h => tendsto_nhds_unique (l x) ((l y).congr fun n => by rw [← hv, ← hv, h])
  have c : #ℂ_[p] = 𝔠 := le_antisymm ((mk_le_of_injective i).trans (by simpa using power_le_power_right (c := ℵ₀) b))
    (continuum_le_cardinal_of_nontriviallyNormedField _)
  exact IsAlgClosed.ringEquiv_of_equiv_of_charZero (c ▸ aleph0_lt_continuum) (Cardinal.eq.1 (by simp [c]))

theorem exists_equiv {K : Type} [Field K] [CharZero K] (i : K ≃+* ℂ) {w : K} (h : w ∈ (minpoly ℚ z).aroots K) : ∃ τ : ℂ_[p] ≃+* K, τ z = w := by
  obtain ⟨j⟩ := nonempty_equiv p
  have e : minpoly ℚ (j z) = minpoly ℚ z := minpoly.algHom_eq j.toRingHom.toRatAlgHom j.injective z
  rw [mem_aroots] at h
  obtain ⟨τ, t⟩ := GaussianFoundations.SlidingFunctions.Relations.exists_automorphism_root (z := j z) (z' := i w)
    (e ▸ mem_aroots.2 ⟨h.1, (aeval_algHom_apply i.toRingHom.toRatAlgHom w _).trans (by rw [h.2, map_zero])⟩)
  exact ⟨j.trans (τ.trans i.symm), by simp [t]⟩

theorem mem_away : z ∈ away ℂ_[p] p ↔ ∃ k : ℕ, IsIntegral ℤ ((p : ℂ_[p]) ^ k * z) :=
  exists_congr fun k => iff_of_eq congr(@IsIntegral ℤ _ _ _ $(Subsingleton.elim _ _) _)

theorem isAlgebraic_of_away (h : z ∈ away ℂ_[p] p) : IsAlgebraic ℤ z := by
  obtain ⟨k, h⟩ := mem_away.1 h
  exact .of_mul (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k (NeZero.ne (p : ℂ_[p])))) ((isAlgebraic_natCast p).pow k) h.isAlgebraic

theorem isIntegral_rat (h : z ∈ away ℂ_[p] p) : IsIntegral ℚ z :=
  ((isAlgebraic_of_away h).extendScalars (algebraMap ℤ ℚ).injective_int).isIntegral

noncomputable local instance (priority := high) intAlgebra : Algebra ℤ ℂ_[p] := Ring.toIntAlgebra _

theorem away_of_pow {n : ℕ} (hn : 0 < n) (h : z ^ n ∈ away ℂ_[p] p) : z ∈ away ℂ_[p] p := by
  obtain ⟨k, h⟩ := h
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 hn
  exact ⟨k, .of_pow hn (by convert ((isIntegral_natCast p).pow (k * n)).mul h using 1; ring)⟩

theorem exists_int {c : ℚ} (h : (c : ℂ_[p]) ∈ away ℂ_[p] p) (n : ‖(c : ℂ_[p])‖ ≤ 1) : ∃ m : ℤ, m = c := by
  obtain ⟨k, h⟩ := h
  obtain ⟨m, e⟩ := IsIntegrallyClosed.isIntegral_iff (R := ℤ) (x := p ^ k * c).1
    ((isIntegral_algHom_iff (Rat.castHom ℂ_[p]).toIntAlgHom Rat.cast_injective).1 (by simpa using h))
  have u := PadicInt.isUnit_den (p := p) c (by rwa [← norm_algebraMap' ℂ_[p], map_ratCast])
  rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff] at u
  have d : c.den ∣ p ^ k := by
    have : c = Rat.divInt m (p ^ k) := by simp_all [Rat.divInt_eq_div, NeZero.ne p]
    exact_mod_cast this ▸ Rat.den_dvd m (p ^ k)
  exact ⟨c.num, Rat.coe_int_num_of_den_eq_one ((u.symm.pow_right k).eq_one_of_dvd d)⟩

theorem mem_integers : z ∈ 𝓞_ℂ_[p] ↔ ‖z‖ ≤ 1 := by
  rw [PadicComplex.norm_eq_norm]; exact (Valued.toNormedField.norm_le_one_iff (x := z)).symm

theorem isIntegral_of_away (h : z ∈ away ℂ_[p] p) (n : ∀ τ : ℂ_[p] ≃+* ℂ_[p], ‖τ z‖ ≤ 1) : IsIntegral ℤ z := by
  obtain ⟨j⟩ := nonempty_equiv p
  have m := minpoly.monic (isIntegral_rat h)
  have key (S : Subring ℂ_[p]) (hS : ∀ τ : ℂ_[p] ≃+* ℂ_[p], τ z ∈ S) (k) : ((minpoly ℚ z).coeff k : ℂ_[p]) ∈ S := by
    simpa using (lifts_iff_coeff_lifts _).1 ((IsAlgClosed.splits _).mem_lift_of_roots_mem_range (m.map (algebraMap ℚ ℂ_[p])) S.subtype fun w hw => by
      obtain ⟨τ, rfl⟩ := exists_equiv j hw
      simpa using hS τ) k
  obtain ⟨k, h⟩ := h
  obtain ⟨P, e, -, hP⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap ℤ ℚ) ((lifts_iff_coeff_lifts _).2 fun i =>
    exists_int (key (away ℂ_[p] p) (fun τ => ⟨k, by simpa using h.map τ.toRingHom.toIntAlgHom⟩) i)
      (mem_integers.1 (key 𝓞_ℂ_[p].toSubring (fun τ => mem_integers.2 (n τ)) i))) m
  exact ⟨P, hP, by rw [← aeval_def, ← aeval_map_algebraMap ℚ, e, minpoly.aeval]⟩

theorem dvd_of_totient_le {n D : ℕ} (hn : 0 < n) (h : n.totient ≤ D) : n ∣ (2 * D).factorial := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2 fun q k hq d => ?_
  obtain _ | k := k
  · simp
  have := (Nat.le_of_dvd (Nat.totient_pos.2 hn) (Nat.totient_dvd_of_dvd d)).trans h
  rw [Nat.totient_prime_pow_succ hq] at this
  have l : q ≤ 2 * (q - 1) := by have := hq.two_le; omega
  exact Nat.dvd_factorial (pow_pos hq.pos _) (by rw [pow_succ]; nlinarith [Nat.mul_le_mul_left (q ^ k) l])

theorem pow_eq_one (h : z ∈ away ℂ_[p] p) (n : ∀ τ : ℂ_[p] ≃+* ℂ_[p], ‖τ z‖ = 1) (c : ∀ j : ℂ_[p] ≃+* ℂ, ‖j z‖ ≤ 1)
    {s : Finset ℂ_[p]} (hs : ∀ τ : ℂ_[p] ≃+* ℂ_[p], τ z ∈ s) {D : ℕ} (hD : s.card ≤ D) : z ^ (2 * D).factorial = 1 := by
  obtain ⟨j⟩ := nonempty_equiv p
  have i := isIntegral_of_away h fun τ => (n τ).le
  have e := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ i
  have m := minpoly.monic i
  have z0 : z ≠ 0 := by rintro rfl; simpa using n 1
  obtain ⟨k, hk, u⟩ := pow_eq_one_of_mahlerMeasure_eq_one (p := minpoly ℤ z) (z := j z) (by
    rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, (m.map _).leadingCoeff, norm_one, one_mul]
    refine Multiset.prod_eq_one (Multiset.forall_mem_map_iff.2 fun w hw => ?_)
    obtain ⟨j, rfl⟩ := exists_equiv (z := z) (.refl ℂ) (w := w) (by rwa [e, aroots_map])
    exact max_eq_left (c j)) (by simpa)
    (mem_aroots.2 ⟨m.ne_zero, (aeval_algHom_apply j.toRingHom.toIntAlgHom z _).trans (by simp)⟩)
  have o : 0 < orderOf z := (isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk, j.injective (by simpa using u)⟩).orderOf_pos
  refine orderOf_dvd_iff_pow_eq_one.1 (dvd_of_totient_le o ((IsPrimitiveRoot.orderOf z).totient_le_degree_minpoly.trans (le_trans ?_ hD)))
  rw [← m.natDegree_map (algebraMap ℤ ℚ), ← e, ← IsAlgClosed.card_aroots_eq_natDegree (B := ℂ_[p])]
  refine Multiset.card_le_card ((Multiset.le_iff_subset (nodup_roots (minpoly.irreducible i.tower_top).separable.map)).2 fun w hw => ?_)
  obtain ⟨τ, rfl⟩ := exists_equiv j hw
  exact hs τ

end PCurvatureTheory.Frob.Kron
