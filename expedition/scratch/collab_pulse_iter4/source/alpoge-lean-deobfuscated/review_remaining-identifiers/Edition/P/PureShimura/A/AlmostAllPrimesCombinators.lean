/- Reading edition
Establishes closure rules for properties holding at almost all primes, covering universal
statements, finite conjunctions and binary conjunctions. It then shows invariant elements
and fixed functions lie in bounded rings for almost all primes.
-/

import P.PureShimura.V.VanishingIdealsAndCoefficientBounds
import P.PureShimura.G.GaloisTraceDescentIdentity
set_option autoImplicit false
noncomputable section
namespace PureShimura2.Lattice3.SpanProof
open MvPowerSeries PureShimura2.MatrixGroup PureShimura2.ModPFrobenius PureShimura2.AsympMonotone.T
open PureShimura2.MatrixGroup.AuxiliaryBounds hiding X ext

variable {P Q : ℕ → ValuationSubring ℂ → Prop}
theorem mono22 (h : ForAlmostAllPrimes P) (k : ∀ p V, P p V → Q p V) : ForAlmostAllPrimes Q := h.imp fun _ h => ⟨h.1, fun p a b V c => k p V (h.2 p a b V c)⟩
theorem forAlmostAllPrimes_of_forall (k : ∀ p V, P p V) : ForAlmostAllPrimes P := ⟨1, one_pos, fun p _ _ V _ => k p V⟩
theorem forAlmostAllPrimes_finite_forall {ι : Type} [Finite ι] {P : ι → ℕ → ValuationSubring ℂ → Prop} (h : ∀ i, ForAlmostAllPrimes (P i)) : ForAlmostAllPrimes fun p V => ∀ i, P i p V := by
  have := Fintype.ofFinite ι
  choose N a b using h
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => a i, fun p u v V l i =>
    b i p u (fun d => v (d.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))) V l⟩
theorem forAlmostAllPrimes_and (h : ForAlmostAllPrimes P) (k : ForAlmostAllPrimes Q) : ForAlmostAllPrimes fun p V => P p V ∧ Q p V :=
  let ⟨N, a, b⟩ := h
  let ⟨M, c, d⟩ := k
  ⟨N * M, mul_pos a c, fun p u v V l => ⟨b p u (fun e => v (e.mul_right _)) V l, d p u (fun e => v (e.mul_left _)) V l⟩⟩
variable {T T₁ : AuxiliaryBounds} (m : T.termModel) {f : T.R}
theorem truncatedStep (S : ValuationSubring ℂ → Subring T.R) (c : ∀ c : AlgNumbers, ForAlmostAllPrimes fun _ V => algebraMap AlgNumbers T.R c ∈ S V) (z : ∀ V i, m.z i ∈ S V)
    (h : f ∈ T.fixedPoints m.Γ) : ForAlmostAllPrimes fun _ V => f ∈ S V := by
  refine Algebra.adjoin_induction (p := fun f _ => ForAlmostAllPrimes fun _ V => f ∈ S V) ?_ c (fun _ _ _ _ a b => mono22 (forAlmostAllPrimes_and a b) fun _ _ k =>
    add_mem k.1 k.2) (fun _ _ _ _ a b => mono22 (forAlmostAllPrimes_and a b) fun _ _ k => mul_mem k.1 k.2) ((m.full f).1 h)
  rintro _ ⟨i, rfl⟩
  exact forAlmostAllPrimes_of_forall fun _ V => z V i
theorem hScaledIndicator (f : T.R) : ForAlmostAllPrimes fun _ V => f ∈ m.B V ⊥ := by
  obtain ⟨P, a, b, c⟩ := m.exists_polynomial_simple_root f
  refine mono22 (forAlmostAllPrimes_finite_forall fun n : P.support => truncatedStep m (m.A · ⊤) (fun c => mono22 (den (mem_algebraicClosure_iff.1 c.2)) fun _ _ => m.algebraMap_mem5)
    (fun V => m.z_mem2 V) (c n).1) fun _ V k => m.mem_integral_iff.2 ⟨fun g u => by rw [Subgroup.mem_bot.1 u, map_one]; rfl, isIntegral_of_monic_coeffs_mem2 _ a (fun n => ?_) b⟩
  by_cases e : n ∈ P.support
  · exact k ⟨n, e⟩
  · rw [Polynomial.notMem_support_iff.1 e]; exact zero_mem _
theorem ev_lam_eq_ev_smul (L : RationalPeriodMap T T₁) {a y} {t : ℂˣ} (h : t.1 = L.s a y) (f : T.R) : T₁.ev y (L.lam a f) = T.ev (t • L.l y) f := by
  obtain ⟨N, g, d, rfl⟩ := T.inducedMap f
  simp only [map_sum]
  exact Finset.sum_congr rfl fun j _ => ((L.ev.2 a j _ (d j)).2 y).trans (h ▸ (d j t _).symm)

theorem exists_iterated_contraction (hbStep : DensePeriodSubspaceIsTop) : BoundedSymplecticDiagonalization := by
  refine fun T T₁ m m₁ L => ⟨?_, fun V p x I τ a y t τ₁ G k h e c0 f c => ?_⟩
  swap
  · obtain ⟨d, hd, u⟩ := k.2.1
    have c1 : ∀ f, constantCoeff ((τ₁.comp (L.lam a)) f) = T.ev x f := fun f => (c0 _).trans (e ▸ ev_lam_eq_ev_smul L h f)
    refine (congrArg _ (hbStep T m V p G d hd x I τ (fun e => by simp [e] at u) k.2.2 _ _ c1 f)).trans ?_
    rw [coeff_single_subst fun b => by rw [map_sub, c1, constantCoeff_C, sub_self]]
    simp only [map_sub, coeff_single_one_C2, sub_zero]; rfl
  let u (i : Fin L.N × m.χ) := L.lam i.1 (m.generatorMonomial i.2)
  obtain ⟨A, l, fx⟩ := m₁.level_bound u
  choose N r e using fun c : m₁.χ => show ∃ N : ℕ, ∃ r : _ → T₁.R, ∑ i, r i * u i = (m₁.generatorMonomial c * 1) ^ N from
    (m₁.radius2 l.op (.range u) (Set.range_subset_iff.2 fx) (fun _ _ => map_one _) (fun y h => by
      obtain ⟨a, n⟩ := L.cast_val_of_dvd y
      obtain ⟨c, k, z⟩ := ((m.periodPoints2 _).1 ⟨Units.mk0 _ n • L.l y, rfl⟩).1
      exact absurd ((ev_lam_eq_ev_smul L rfl _).symm.trans (h _ ⟨(a, ⟨c, k⟩), rfl⟩))
        ((m.map_monomial_ne_zero_iff (T.ev (Units.mk0 _ n • L.l y) : T.R →+* ℂ)).2 z)) c.2).imp fun _ => Ideal.mem_span_range_iff_exists_fun.1
  refine mono22 (forAlmostAllPrimes_and (forAlmostAllPrimes_finite_forall fun i : _ × m.κ => hScaledIndicator m₁ (L.lam i.1 (m.z i.2))) (forAlmostAllPrimes_finite_forall fun i : _ × _ => hScaledIndicator m₁ (r i.1 i.2))) fun _ V ⟨a, b⟩ => ?_
  have k : ∀ j, ∀ f ∈ m.A V ⊤, L.lam j f ∈ m₁.B V ⊥ := fun j => m.aLeM (S := (m₁.B V ⊥).comap (L.lam j : T.R →+* T₁.R))
    (fun c h => show L.lam j _ ∈ m₁.B V ⊥ from (L.lam j).commutes c ▸ m₁.A_top_le_B bot_le (m₁.algebraMap_mem5 h)) fun i => a (j, i)
  refine ⟨fun j f h => m₁.mem_integral_iff.2 ⟨fun g u => by rw [Subgroup.mem_bot.1 u, map_one]; rfl, isIntegral_trans (A := integralClosure (m₁.A V ⊤) T₁.R) _
    ((m.mem_integral_iff.1 h).2.map_of_comp_eq (((L.lam j : T.R →+* T₁.R).comp (m.A V ⊤).subtype).codRestrict _ fun b => (m₁.mem_integral_iff.1 (k j _ b.2)).2)
      (L.lam j : T.R →+* T₁.R) rfl)⟩, fun y h => ?_⟩
  obtain ⟨c, hc, v⟩ := h.2
  obtain ⟨i, w⟩ : ∃ i, V.valuation (T₁.ev y (u i)) = 1 := by
    by_contra! n
    have := V.valuation.map_sum_lt one_ne_zero fun i (_ : i ∈ Finset.univ) => valuation_mul_lt_one_of_mem_of_lt V (ev_mem_of_wittFamily h (b (⟨c, hc⟩, i)))
      (not_not.1 (mt (valuation_eq_one_iff6 V (ev_mem_of_wittFamily h (k _ _ (m.monomial_mem2 V _)))).2 (n i)))
    simp only [← map_mul (T₁.ev y), ← map_sum (T₁.ev y)] at this
    rw [e ⟨c, hc⟩, mul_one, map_pow, map_pow, v, one_pow] at this
    exact this.false
  have n : L.s i.1 y ≠ 0 := fun z => by
    rw [(L.ev.2 _ _ _ (m.monomial_homogeneous _)).2, z, m.mapSub.2 _ i.2.2, zero_pow m.mapSub.1.ne', zero_mul, map_zero] at w
    exact zero_ne_one w
  exact ⟨i.1, .mk0 _ n, rfl, fun j => ev_lam_eq_ev_smul L (t := .mk0 _ n) rfl _ ▸ ev_mem_of_wittFamily h (a (_, j)), _, i.2.2, ev_lam_eq_ev_smul L (t := .mk0 _ n) rfl _ ▸ w⟩

end PureShimura2.Lattice3.SpanProof
