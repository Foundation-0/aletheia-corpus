/- Reading edition
Gathers basic lemmas on valuations of products, linear independence of monomials under
derivations, homogeneous degree of coefficients, invariance under subgroups and finite
coset sums used throughout the algebraicity argument.
-/

import P.PureShimura.H.HeckeFrobeniusReductionSpecifications
import P.PureShimura.I.IntegralPowerSeriesResidueReduction
import P.PureShimura.G.GoodReductionDehomogenization

set_option autoImplicit false
noncomputable section
namespace PureShimura2.hwLe
open Polynomial PureShimura2.MatrixGroup PureShimura2.ModPFrobenius PureShimura2.ModPFrobenius.P PureShimura2.Lattice3
open PureShimura2.MatrixGroup.AuxiliaryBounds hiding X ext

section
variable {L : Type} [Field L] {O : ValuationSubring L}
theorem valuation_coeff_lt_one_of_mul (P Q : L[X]) (hP : ∀ i, P.coeff i ∈ O) (hQ : ∀ i, Q.coeff i ∈ O) (h : ∀ i, O.valuation ((P * Q).coeff i) < 1) :
    (∀ i, O.valuation (P.coeff i) < 1) ∨ ∀ i, O.valuation (Q.coeff i) < 1 := by
  obtain ⟨P, rfl⟩ := (mem_lifts (f := O.subtype) P).1 ((lifts_iff_coeff_lifts P).2 fun i => ⟨⟨_, hP i⟩, rfl⟩)
  obtain ⟨Q, rfl⟩ := (mem_lifts (f := O.subtype) Q).1 ((lifts_iff_coeff_lifts Q).2 fun i => ⟨⟨_, hQ i⟩, rfl⟩)
  have k : ∀ R : O[X], (∀ i, O.valuation ((R.map O.subtype).coeff i) < 1) ↔ R.map (IsLocalRing.residue O) = 0 := fun R => by
    simp only [Polynomial.ext_iff, coeff_map, coeff_zero, residue_eq_zero_iff8]; rfl
  rw [← Polynomial.map_mul, k, Polynomial.map_mul] at h
  rw [k, k]; exact mul_eq_zero.1 h
theorem modular_uniform_below_budget {x : L} (h : x ∈ O) (n : ¬ O.valuation x < 1) : O.valuation x = 1 := (valuation_aeval_le_one h).eq_of_not_lt n
theorem mem_of_valuation_eq_one2 {x : L} (h : O.valuation x = 1) : x ∈ O := (O.valuation_le_one_iff x).1 h.le
theorem valuation_mul_lt_one_right {x y : L} (h : x ∈ O) (h' : O.valuation y < 1) : O.valuation (x * y) < 1 := mul_comm y x ▸ small h' h
theorem valuation_eq_one_of_mul_eq_one5 {x y : L} (h : x ∈ O) (h' : y ∈ O) (e : O.valuation (x * y) = 1) : O.valuation x = 1 ∧ O.valuation y = 1 :=
  ⟨modular_uniform_below_budget h fun n => (small n h').ne e, modular_uniform_below_budget h' fun n => (valuation_mul_lt_one_right h n).ne e⟩
theorem valuation_mul_of_valuation_eq_one {x y : L} (h : O.valuation x = 1) : O.valuation (x * y) = O.valuation y := by rw [map_mul, h, one_mul]
theorem mem_of_mul_mem_of_valuation_eq_one3 {x y : L} (h : O.valuation x = 1) (k : x * y ∈ O) : y ∈ O := (O.valuation_le_one_iff y).1 (valuation_mul_of_valuation_eq_one h ▸ valuation_aeval_le_one k)
end

theorem coeff_eq_zero_of_sum_mul_pow_eq_zero {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (D : Derivation R S S) (t : S) (h : D t = 1) (N : ℕ) (u : ∀ k < N, k ≠ 0 → IsUnit (k : S))
    (c : Fin N → S) (hc : ∀ a, D (c a) = 0) (e : ∑ a, c a * t ^ a.1 = 0) : ∀ a, c a = 0 := by
  induction N with
  | zero => exact fun a => a.elim0
  | succ N ih =>
    have := ih (fun k a => u k (by omega)) (fun a => (a.1 + 1 : ℕ) * c a.succ) (fun a => by simp [hc]) (by
      have := congrArg D e
      simp only [Fin.sum_univ_succ, map_add, map_sum, Derivation.leibniz, hc, Derivation.leibniz_pow, h, smul_zero, add_zero, map_zero,
        Fin.val_zero, zero_smul, zero_add, Fin.val_succ, Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, mul_one, mul_zero] at this
      exact (Finset.sum_congr rfl fun a _ => by ring).trans this)
    have z : ∀ a : Fin N, c a.succ = 0 := fun a => (u _ (by omega) (by omega)).mul_right_eq_zero.1 (this a)
    exact Fin.cases (by simpa [Fin.sum_univ_succ, z] using e) z
theorem indZ {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (p : ℕ) (u : ∀ k < p, k ≠ 0 → IsUnit (k : S)) (n : ℕ)
    (D : Fin n → Derivation R S S)
    (t : Fin n → S) (h : ∀ i j, D i (t j) = if i = j then 1 else 0) (c : (Fin n → Fin p) → S) (hc : ∀ i a, D i (c a) = 0)
    (e : ∑ a, c a * ∏ i, t i ^ (a i).1 = 0) : ∀ a, c a = 0 := by
  induction n with
  | zero => exact fun a => by rw [Fintype.sum_subsingleton _ a] at e; simpa using e
  | succ n ih =>
    have := coeff_eq_zero_of_sum_mul_pow_eq_zero (D 0) (t 0) (by simp [h]) p u (fun b => ∑ a : Fin n → Fin p, c (Fin.cons b a) * ∏ i, t i.succ ^ (a i).1) (fun b => by
      rw [map_sum]; refine Finset.sum_eq_zero fun a _ => ?_
      rw [Derivation.leibniz, hc, smul_zero, add_zero, Finset.prod_induction _ (D 0 · = 0) (fun a b x y => by simp [x, y]) (by simp)
        fun i _ => by simp [h, (Fin.succ_ne_zero i).symm], smul_zero]) (by
      rw [← e, ← (Fin.consEquiv fun _ => Fin p).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by simp [Fin.consEquiv, Fin.prod_univ_succ]; ring)
    intro a
    rw [← Fin.cons_self_tail a]
    exact ih (fun i => D i.succ) (fun i => t i.succ) (fun i j => by simp [h]) _ (fun i b => hc _ _) (this (a 0)) _
open MvPowerSeries in
theorem hElim2 {σ : Type} [Finite σ] {V : ValuationSubring ℂ} {F : MvPowerSeries σ ℂ} (h0 : MvPowerSeries.constantCoeff F ∈ V)
    (h : ∀ G, rescaleRange V G → MvPowerSeries.constantCoeff G = MvPowerSeries.constantCoeff F →
      ∃ U, rescaleRange V ((G - F) * U) ∧ V.valuation (MvPowerSeries.constantCoeff U) = 1) : rescaleRange V F := by
  classical
  let G : MvPowerSeries σ ℂ := fun a => if F a ∈ V then F a else 0
  have g : rescaleRange V G := fun a => show (if F a ∈ V then F a else 0) ∈ V by split_ifs with k; exacts [k, zero_mem _]
  obtain ⟨U, a, b⟩ := h G g (if_pos h0)
  suffices ∀ i, MvPowerSeries.coeff i (G - F) = 0 from fun i => sub_eq_zero.1 ((map_sub _ G F).symm.trans (this i)) ▸ g i
  intro i
  induction i using WellFoundedLT.induction with | ind i ih =>
  have := a i
  rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (i, 0) (fun q k n => by
    have k : q.1 + q.2 = i := by simpa using k
    rw [ih q.1 ((k ▸ le_self_add : q.1 ≤ i).lt_of_ne fun z => n (Prod.ext z (by simpa [z] using k))), zero_mul]) (by simp), mul_comm] at this
  have k : MvPowerSeries.coeff i F ∈ V := by simpa using sub_mem (g i) (mem_of_mul_mem_of_valuation_eq_one3 b this)
  exact (map_sub _ G F).trans (sub_eq_zero.2 (if_pos k))

variable {T : AuxiliaryBounds} {m : T.termModel} {V : ValuationSubring ℂ} {p j : ℕ} {f : T.R} {w : ValuationSubring T.Ω} {A H : Subgroup T.G} {g γ : T.G}
  {s : ℂˣ} {Φ : IsIntegralAutomorph T}
abbrev co (f : T.R) (k : ℕ) : T.R := (T.indicatorWeight f).coeff k
theorem eq_sum_coefficients (f : T.R) : f = ∑ k ∈ Finset.range ((T.indicatorWeight f).natDegree + 1), co f k := (torusCoaction_eval_one f).symm.trans (by simp [eval_eq_sum_range])
theorem valuation_lt_one_of_coeffs {L : Type} [Field L] (ψ : T.R →+* L) {O : ValuationSubring L} (h : ∀ k, O.valuation (ψ (co f k)) < 1) :
    O.valuation (ψ f) < 1 := by rw [eq_sum_coefficients f, map_sum]; exact O.valuation.map_sum_lt one_ne_zero fun k _ => h k
theorem exists_coeff_valuation_eq_one {L : Type} [Field L] (ψ : T.R →+* L) {O : ValuationSubring L} (h : ∀ k, ψ (co f k) ∈ O) (u : O.valuation (ψ f) = 1) :
    ∃ k, O.valuation (ψ (co f k)) = 1 := by_contra fun n => (valuation_lt_one_of_coeffs ψ fun k => valuation_lt_one_of_ne_one (h k) fun e => n ⟨k, e⟩).ne u
theorem coeff_mul_homogeneous (d : T.extendedDegree j f) (a : T.R) (k : ℕ) : co (a * f) (k + j) = co a k * f := by
  simp only [co, map_mul, torusCoaction_homogeneous d, coeff_mul_monomial]
theorem isHomogeneous_sum2 {ι : Type} (t : Finset ι) {a : ι → T.R} (h : ∀ i ∈ t, T.extendedDegree j (a i)) : T.extendedDegree j (∑ i ∈ t, a i) := fun u x => by
  simp only [map_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i k => h i k u x
theorem isHomogeneous_prod2 {ι : Type} (t : Finset ι) {a : ι → T.R} {d : ι → ℕ} (h : ∀ i ∈ t, T.extendedDegree (d i) (a i)) : T.extendedDegree (∑ i ∈ t, d i) (∏ i ∈ t, a i) :=
  fun u x => by
    simp only [map_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i k => h i k u x
theorem isHomogeneous_sub2 {f' : T.R} (h : T.extendedDegree j f) (h' : T.extendedDegree j f') : T.extendedDegree j (f - f') := fun u x => by
  simp only [map_sub, mul_sub]; exact congrArg₂ _ (h u x) (h' u x)
theorem degree_algebraMap_mul (c : AlgNumbers) (h : T.extendedDegree j f) : T.extendedDegree j (algebraMap AlgNumbers T.R c * f) := by simpa using degree_mul4 (homogeneous_algebraMap c) h
theorem isHomogeneous_coord_pow (i : m.κ) (k : ℕ) : T.extendedDegree k (m.z i ^ k) := by simpa using extended_degree_pow (m.hOneLeZ2 i) k
theorem mem_invariants_of_le2 (h : A ≤ H) (a : f ∈ T.fixedPoints H) : f ∈ T.fixedPoints A := fun g k => a g (h k)
theorem mem_invariants_bot2 : f ∈ T.fixedPoints ⊥ := fun g k => by rw [Subgroup.mem_bot.1 k, map_one]; rfl
theorem mem_B_bot_iff_isIntegral : f ∈ m.B V ⊥ ↔ IsIntegral (m.A V ⊤) f := m.mem_integral_iff.trans (and_iff_right mem_invariants_bot2)
theorem mem_B_bot (h : f ∈ m.B V A) : f ∈ m.B V ⊥ := mem_B_bot_iff_isIntegral.2 (m.mem_integral_iff.1 h).2
theorem rho_mem_B_bot (a : γ ∈ m.Γ) (h : f ∈ m.B V A) : T.ρ γ f ∈ m.B V ⊥ := mem_B_bot_iff_isIntegral.2 (m.isIntegral_rho a (m.mem_integral_iff.1 h).2)
theorem mem_of_integral3 (u : m.IsAdaptedValuation2 V w) (h : f ∈ m.B V A) : T.ι f ∈ w := u.int (m.mem_integral_iff.1 h).2
theorem grw (u : m.IsAdaptedValuation2 V w) (i : f ∈ m.B V A) (h : w.valuation (T.ι f) < 1) (k : ℕ) : w.valuation (T.ι (co f k)) < 1 := by
  let S := integralClosure (m.A V ⊤) T.R
  have c : ∀ (b : S) k, T.ι (co b.1 k) ∈ w := fun b k => mem_of_integral3 u (termModel.coeff_torusConjugate_mem_B (mem_B_bot_iff_isIntegral.2 b.2) k)
  obtain ⟨q, -, e⟩ := AsympMonotone.T.exists_prime_of_valuation (T.ι.comp (S.val : S →+* T.R)) w fun b => u.int b.2
  let q' : Ideal S :=
    { carrier := {b | ∀ k, w.valuation (T.ι (co b.1 k)) < 1}
      zero_mem' := fun k => by simp [co]
      add_mem' := fun a b k => by simpa [co] using w.valuation.map_add_lt (a k) (b k)
      smul_mem' := fun a b r k => by
        simp only [co, smul_eq_mul, MulMemClass.coe_mul, map_mul, coeff_mul, map_sum]
        exact w.valuation.map_sum_lt one_ne_zero fun t _ => valuation_mul_lt_one_right (c a _) (r _) }
  haveI : q'.IsPrime := ⟨(Ideal.ne_top_iff_one _).2 fun n => by simpa [co] using n 0, fun {a b} n => show (∀ k, w.valuation (T.ι (co a.1 k)) < 1) ∨ ∀ k, w.valuation (T.ι (co b.1 k)) < 1 by
    simpa only [coeff_map] using valuation_coeff_lt_one_of_mul ((T.indicatorWeight a.1).map T.ι) ((T.indicatorWeight b.1).map T.ι) (fun k => coeff_map T.ι k ▸ c a k)
      (fun k => coeff_map T.ι k ▸ c b k) fun k => by rw [← Polynomial.map_mul, ← map_mul, coeff_map]; exact n k⟩
  by_contra n
  refine (Ideal.under_lt_under_of_integral_mem_sdiff (R := m.A V ⊤) (I := q') (J := q) (x := ⟨f, (m.mem_integral_iff.1 i).2⟩)
    (fun b r => (e b).2 (valuation_lt_one_of_coeffs T.ι r)) ⟨(e _).2 h, fun r => n (r k)⟩ (integralClosure.isIntegral _)).not_ge fun a r => ?_
  refine (Ideal.span_le.2 ?_ : m.toFamily2 V ⊤ ≤ q'.comap _) ((u a).2.1 ((e _).1 r))
  rintro a ⟨b, l, r⟩ k
  show w.valuation (T.ι (co a.1 k)) < 1
  rw [r, co, torusCoaction_homogeneous (homogeneous_algebraMap b), coeff_monomial]
  split_ifs; exacts [(u.valuation_const_lt_one_iff b).2 l, by simp]
theorem exists_valuation_one_mul_mem (G : TaggedIndex m V p) (le : A ≤ m.Γ) (u : m.IsAdaptedValuation2 V w) (a : f ∈ T.fixedPoints A) (h : T.ι f ∈ w) :
    ∃ e ∈ m.B V A, w.valuation (T.ι e) = 1 ∧ e * f ∈ m.B V A := by
  obtain ⟨-, _, _, _, -, G⟩ := G
  obtain ⟨e, b, r, c, d, k⟩ := G.compare_of_coordinate_dependence le u a (IsTrivialOn A).one_mem one_ne_zero (by simpa using h)
  exact ⟨e, b, d, k ▸ mul_mem c (one_mem _)⟩
theorem exists_homogeneous_unit_multiplier (G : TaggedIndex m V p) (le : A ≤ m.Γ) (u : m.IsAdaptedValuation2 V w) (a : f ∈ T.fixedPoints A) (h : T.ι f ∈ w) (d : T.extendedDegree j f) :
    ∃ k, ∃ e ∈ m.B V A, T.extendedDegree k e ∧ w.valuation (T.ι e) = 1 ∧ e * f ∈ m.B V A := by
  obtain ⟨e, b, c, r⟩ := exists_valuation_one_mul_mem G le u a h
  obtain ⟨k, t⟩ := exists_coeff_valuation_eq_one T.ι (fun k => mem_of_integral3 u (termModel.coeff_torusConjugate_mem_B b k)) c
  exact ⟨k, _, termModel.coeff_torusConjugate_mem_B b k, coeff_torusCoaction_homogeneous e k, t, coeff_mul_homogeneous d e k ▸ termModel.coeff_torusConjugate_mem_B r _⟩
theorem coeff_valuation_lt_one_of_lt_one (G : TaggedIndex m V p) (u : m.IsAdaptedValuation2 V w) (c : ∀ k, T.ι (co f k) ∈ w) (h : w.valuation (T.ι f) < 1) (k : ℕ) :
    w.valuation (T.ι (co f k)) < 1 := by
  obtain ⟨e, b, d, r⟩ := exists_valuation_one_mul_mem G bot_le u mem_invariants_bot2 (mem_of_valuation_lt_one h)
  have := valuation_coeff_lt_one_of_mul ((T.indicatorWeight e).map T.ι) ((T.indicatorWeight f).map T.ι) (fun k => coeff_map T.ι k ▸ mem_of_integral3 u (termModel.coeff_torusConjugate_mem_B b k)) (fun k => coeff_map T.ι k ▸ c k)
    fun k => by rw [← Polynomial.map_mul, ← map_mul, coeff_map]; exact grw u r (by rw [map_mul, valuation_mul_of_valuation_eq_one d]; exact h) k
  simp only [coeff_map] at this
  exact this.resolve_left (fun n => (valuation_lt_one_of_coeffs T.ι n).ne d) k
def slotDegree {L : Type} [CommRing L] (ψ : T.R →+* L) (μ : L) : T.R →+* L := (eval₂RingHom ψ μ).comp (T.indicatorWeight : T.R →+* T.R[X])
theorem slotEval_of_homogeneous {L : Type} [CommRing L] (ψ : T.R →+* L) (μ : L) (d : T.extendedDegree j f) : slotDegree ψ μ f = ψ f * μ ^ j := by simp [slotDegree, torusCoaction_homogeneous d]
theorem isHomogeneous_map_iff (b : encodedChartWitness s g Φ) : T.extendedDegree j (Φ f) ↔ T.extendedDegree j f := by
  refine ⟨fun h u x => ?_, fun h u x => ?_⟩
  · simpa only [b _ f, T.stabilizer_proj_eq_of_cond_indep, smul_inv_smul, smul_comm s u] using h u (g⁻¹ • s⁻¹ • x)
  · simp only [b _ f, T.stabilizer_proj_eq_of_cond_indep, smul_comm s u]; exact h u _
theorem map_conj_rho (b : encodedChartWitness s g Φ) (γ : T.G) (f : T.R) : Φ (T.ρ (g * γ * g⁻¹) f) = T.ρ γ (Φ f) := eq_of_agree_on_eigenvectors fun x => by
  simp only [b _ _, ev_rho, T.stabilizer_proj_eq_of_cond_indep, mul_inv_rev, inv_inv, mul_smul, inv_smul_smul]
theorem map_mem_invariants_inf_conj (b : encodedChartWitness s g Φ) (h : f ∈ T.fixedPoints A) : Φ f ∈ T.fixedPoints (H ⊓ powAct g A) := fun γ k => by rw [← map_conj_rho b]; exact congrArg Φ (h _ k.2)
theorem coeff_map_of_equivariant (b : encodedChartWitness s g Φ) (f : T.R) (k : ℕ) : co (Φ f) k = Φ (co f k) :=
  (congrArg (coeff · k) (torusCoaction_map (Φ : T.R →+* T.R) (fun _ _ => (isHomogeneous_map_iff b).2) f)).trans (coeff_map _ _)
theorem encoded_witness_trans_rho (b : encodedChartWitness s g Φ) (β : T.G) : encodedChartWitness s β (Φ.trans (T.ρ (β⁻¹ * g))) := fun x f => by
  simp only [AlgEquiv.trans_apply, ev_rho, b _ _, mul_inv_rev, inv_inv, mul_smul, smul_inv_smul]
theorem encodedChartWitness_rho_inv (g : T.G) : encodedChartWitness 1 g (T.ρ g⁻¹) := fun x f => by rw [ev_rho, inv_inv, one_smul]
theorem conj_mem_open (o : A ∈ T.Op) (g : T.G) : powAct g A ∈ T.Op := (T.up _ ((T.up A o).2.2 g⁻¹)).1 _ (by
  rintro _ ⟨a, k, rfl⟩; simpa [Subgroup.mem_comap, mul_assoc] using k)
theorem inf_conj_mem_open (g : T.G) : m.Γ ⊓ powAct g m.Γ ∈ T.Op := (T.up _ m.op.1).2.1 _ (conj_mem_open m.op.1 g)

abbrev densityProperty (H A : Subgroup T.G) := H ⧸ A.subgroupOf H
theorem finite_quotient_of_open (le : H ≤ m.Γ) (o : A ∈ T.Op) : Finite (densityProperty H A) :=
  haveI : (A.subgroupOf H).FiniteIndex := ⟨fun e => m.op.2 A o (Subgroup.relIndex_eq_zero_of_le_right le e)⟩
  Subgroup.finite_quotient_of_finiteIndex
theorem rho_out_eq_of_invariant (a : f ∈ T.fixedPoints A) (γ : H) : T.ρ (γ : densityProperty H A).out f = T.ρ γ f := by
  obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf H) γ
  rw [e]; exact (rho_mul_apply _ _ _).trans (congrArg _ (a _ t.2))
theorem rho_one_coset_out (a : f ∈ T.fixedPoints A) : T.ρ ((1 : H) : densityProperty H A).out f = f := (rho_out_eq_of_invariant a 1).trans (by simp)
theorem rho_smul_coset_out (a : f ∈ T.fixedPoints A) (γ : H) (q : densityProperty H A) : T.ρ γ (T.ρ q.out f) = T.ρ (γ • q).out f := by
  rw [← MulAction.Quotient.coe_smul_out, rho_out_eq_of_invariant a]; exact (rho_mul_apply _ _ f).symm
theorem sum_orbit_mem_invariants [Fintype (densityProperty H A)] (a : f ∈ T.fixedPoints A) : ∑ q : densityProperty H A, T.ρ q.out f ∈ T.fixedPoints H := fun γ k => by
  rw [map_sum]; exact Fintype.sum_equiv (MulAction.toPerm (⟨γ, k⟩ : H)) _ _ (rho_smul_coset_out a ⟨γ, k⟩)
theorem coeff_orbit_poly_mem_invariants [Fintype (densityProperty H A)] (a : f ∈ T.fixedPoints A) (n : ℕ) : (∏ q : densityProperty H A, (X + C (T.ρ q.out f))).coeff n ∈ T.fixedPoints H := fun γ k => by
  refine (coeff_map (T.ρ γ : T.R →+* T.R) n).symm.trans (congrArg (coeff · n) ?_)
  rw [Polynomial.map_prod]
  exact Fintype.prod_equiv (MulAction.toPerm (⟨γ, k⟩ : H)) _ _ fun q => by simp [← rho_smul_coset_out a ⟨γ, k⟩ q]
theorem dropUnit (le : H ≤ m.Γ) (b : f ∈ m.B V ⊥) {L : Type} [Field L] (ψ : T.R →+* L) {O : ValuationSubring L}
    (i : ∀ a ∈ m.B V ⊥, ψ a ∈ O) (u : O.valuation (ψ f) = 1) : ∃ h ∈ m.B V H, O.valuation (ψ h) = 1 ∧ (∀ j, T.extendedDegree j f → ∃ k, T.extendedDegree k h) ∧
      ∀ J : AddSubmonoid T.R, (∀ γ ∈ H, ∀ a ∈ m.B V ⊥, T.ρ γ f * a ∈ J) → h ∈ J := by
  classical
  obtain ⟨A, o, a⟩ := T.exists_finite_valuation_conditions f
  haveI := finite_quotient_of_open le o
  haveI := Fintype.ofFinite (densityProperty H A)
  let r : densityProperty H A → T.R := fun q => T.ρ q.out f
  have hrMem : ∀ q, r q ∈ m.B V ⊥ := fun q => rho_mem_B_bot (le q.out.2) b
  let P := ∏ q, (X + C (r q))
  have hPMonic : P.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_add_C _
  have hPDegree : P.natDegree = Finset.univ.card (α := densityProperty H A) := by
    rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_add_C _]; simp
  have c : ∀ k < P.natDegree, P.coeff k = _ := fun k l => Finset.prod_X_add_C_coeff Finset.univ r (hPDegree ▸ l.le)
  have hCoeffMem : ∀ k < P.natDegree, P.coeff k ∈ m.B V ⊥ := fun k l => c k l ▸ sum_mem fun t _ => prod_mem fun q _ => hrMem q
  have e : P.eval (-f) = 0 := by
    rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ ((1 : H) : densityProperty H A)) (by simp [r, rho_one_coset_out a])
  rw [eval_eq_sum_range, Finset.sum_range_succ, hPMonic.coeff_natDegree, one_mul] at e
  obtain ⟨k, l, v⟩ : ∃ k < P.natDegree, O.valuation (ψ (P.coeff k)) = 1 := by_contra fun n => by
    have := O.valuation.map_sum_lt (s := Finset.range P.natDegree) (f := fun k => ψ (P.coeff k * (-f) ^ k)) one_ne_zero fun k l => by
      have l := Finset.mem_range.1 l
      rw [map_mul]; exact small (valuation_lt_one_of_ne_one (i _ (hCoeffMem k l)) fun z => n ⟨k, l, z⟩) (i _ (pow_mem (neg_mem b) k))
    rw [← map_sum, eq_neg_of_add_eq_zero_left e] at this
    simp [u] at this
  refine ⟨_, m.mem_integral_iff.2 ⟨coeff_orbit_poly_mem_invariants a k, mem_B_bot_iff_isIntegral.1 (hCoeffMem k l)⟩, v, fun j d => ⟨(Finset.univ.card (α := densityProperty H A) - k) * j, c k l ▸ isHomogeneous_sum2 _ fun t z => ?_⟩,
    fun J h => c k l ▸ sum_mem fun t z => ?_⟩
  · simpa [(Finset.mem_powersetCard.1 z).2] using isHomogeneous_prod2 t (d := fun _ => j) (a := r) fun _ _ => homogeneous_rho d
  · obtain ⟨q, y⟩ := Finset.card_pos.1 ((Finset.mem_powersetCard.1 z).2 ▸ Nat.sub_pos_of_lt (hPDegree ▸ l) : 0 < t.card)
    rw [← Finset.mul_prod_erase t r y]
    exact h _ q.out.2 _ (prod_mem fun q _ => hrMem q)
def smallValuationSubmonoid {L : Type} [Field L] (ψ : T.R →+* L) (O : ValuationSubring L) : AddSubmonoid T.R where
  carrier := {a | O.valuation (ψ a) < 1}
  zero_mem' := by simp
  add_mem' a b := by simpa using O.valuation.map_add_lt a b
theorem empty2 (G : TaggedIndex m V p) (u : m.IsAdaptedValuation2 V w) (b : f ∈ m.B V ⊥) (h : ∀ γ ∈ m.Γ, w.valuation (T.ι (T.ρ γ f)) < 1) {x : T.X}
    (k : m.CoordinateFamily V x) : V.valuation (T.ev x f) < 1 := by_contra fun n => by
  obtain ⟨-, _, _, _, -, G⟩ := G
  obtain ⟨a, c, d, -, e⟩ := dropUnit le_rfl b (T.ev x : T.R →+* ℂ) (fun _ => termModel.ev_mem k.1) (modular_uniform_below_budget (termModel.ev_mem k.1 b) n)
  exact (termModel.exists_coordinate_polynomial k.1 ((u ⟨a, G.inv2 (m.mem_integral_iff.1 c).1 (m.mem_integral_iff.1 c).2⟩).2.1
    (e (smallValuationSubmonoid T.ι w) fun γ l y z => show w.valuation _ < 1 by rw [map_mul]; exact small (h γ l) (mem_of_integral3 u z)))).ne d
theorem rel (G : TaggedIndex m V p) (o : A ∈ T.Op) {ι : Type} [Fintype ι] (y : ι → T.R) (a : ∀ i, y i ∈ T.fixedPoints A ∧ T.extendedDegree j (y i))
    (n : A.relIndex m.Γ < Fintype.card ι) : ∃ (k : ℕ) (c : ι → m.A V ⊤), (∀ i, T.extendedDegree k (c i).1) ∧ (∃ i, c i ∉ m.toFamily2 V ⊤) ∧
      ∑ i, (c i).1 * y i = 0 := by
  classical
  obtain ⟨-, _, _, _, -, G⟩ := G
  haveI := finite_quotient_of_open (m := m) le_rfl o
  haveI := Fintype.ofFinite (densityProperty m.Γ A)
  obtain ⟨c, e, i, c0⟩ := Fintype.not_linearIndependent_iff.1 fun l : LinearIndependent T.R fun i (q : densityProperty m.Γ A) => T.ρ q.out (y i) =>
    n.not_ge (l.fintype_card_le_finrank.trans_eq ((Module.finrank_fintype_fun_eq_card _).trans Nat.card_eq_fintype_card.symm))
  obtain ⟨κ, _, t, ⟨l, t1⟩, t2⟩ := m.norm (C (c i))
  simp only [map_C, ← map_prod, C_inj] at t1 t2
  replace t2 := t2 0
  rw [coeff_C_zero, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l), t1] at t2
  set ν := ∏ x ∈ Finset.univ.erase l, (T.ρ (t x) : T.R →+* T.R) (c i)
  have hNuNeZero : ν ≠ 0 := Finset.prod_ne_zero_iff.2 fun x _ => (map_ne_zero_iff _ (T.ρ (t x)).injective).2 c0
  obtain ⟨N, lv, b⟩ := m.level_bound fun i => c i * ν
  haveI := finite_quotient_of_open (m := m) le_rfl lv.op
  haveI := Fintype.ofFinite (densityProperty m.Γ N)
  let d := fun i => ∑ q : densityProperty m.Γ N, T.ρ q.out (c i * ν)
  have d0 : d i ≠ 0 := by
    rw [show d i = _ from Finset.sum_congr rfl fun q _ => t2 _ q.out.2]; simp [c0, hNuNeZero]
  have e : ∑ i, d i * y i = 0 := by
    simp only [d, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun q _ => ?_
    have := congrArg (fun u => T.ρ q.out (ν * u)) (congrFun e (q.out⁻¹ : m.Γ))
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rho_out_eq_of_invariant (a _).1, Finset.mul_sum, map_sum, map_mul, Pi.zero_apply, map_zero,
      mul_zero, Subgroup.coe_inv, rho_rho_inv] at this ⊢
    exact (Finset.sum_congr rfl fun _ _ => by ring).trans this
  obtain ⟨k, hcoNe⟩ : ∃ k, co (d i) k ≠ 0 := by_contra fun z => d0 ((eq_sum_coefficients _).trans (Finset.sum_eq_zero fun k _ => by_contra fun u => z ⟨k, u⟩))
  choose x v v1 v2 using fun i => G.exists_smul_eq2 (coeff_torusCoaction_mem_invariants (sum_orbit_mem_invariants (b i)) k)
  obtain ⟨l, hl, l1⟩ := exists_div_mem_valuationSubring V (fun i => (x i : ℂ)) ⟨i, fun z => hcoNe ((v2 i).trans (by rw [show x i = 0 from Subtype.ext z, zero_smul]))⟩
  have x0 : x l ≠ 0 := fun z => hl (by simp [z])
  have v3 : ∀ i, algebraMap AlgNumbers T.R (x i / x l) * (v i).1 = algebraMap AlgNumbers T.R (x l)⁻¹ * co (d i) k := fun i => by
    rw [show co (d i) k = _ from v2 i, Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_eq_div]
  refine ⟨k, fun i => ⟨_, m.algebraMap_mem5 (c := x i / x l) (by simpa using l1 i)⟩ * v i, fun i => (v3 i).symm ▸ degree_algebraMap_mul _ (coeff_torusCoaction_homogeneous _ k),
    ⟨l, fun z => v1 l ?_⟩, ?_⟩
  · convert z; exact Subtype.ext (by simp [x0])
  have := congrArg (co · (k + j)) e
  simp only [co, map_sum, finsetSum_coeff, map_zero, coeff_zero] at this
  simp only [MulMemClass.coe_mul, v3, mul_assoc, ← Finset.mul_sum, ← coeff_mul_homogeneous (a _).2, co, this, mul_zero]

end PureShimura2.hwLe
