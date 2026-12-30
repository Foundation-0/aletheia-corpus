import PCurvature.Monodromy.Defs
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Finiteness.NilpotentKer
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

namespace PCurvatureTheory.Monodromy.Variety
open MvPolynomial Module Function
variable {F K ξ σ : Type} [Field F] [CharZero F] [Field K] [Algebra F K]

theorem exists_lift {P T : Type} [CommRing P] [IsDomain P] [CharZero P] [CommRing T] (a : P →+* T) (π : T →+* K)
    (hi : Injective (π.comp a)) (hs : Surjective π) (hn : IsNilpotent (RingHom.ker π)) :
    ∃ φ : K →+* T, (∀ p, φ (π (a p)) = a p) ∧ ∀ x, π (φ x) = x := by
  let _ := a.toAlgebra
  let _ := (π.comp a).toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective P K).2 hi
  let _ := FractionRing.liftAlgebra P K
  obtain ⟨s, b⟩ := exists_isTranscendenceBasis (FractionRing P) K
  have := b.isAlgebraic_field
  have := Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable b.1
  have : Algebra.FormallySmooth P (FractionRing P) := .of_isLocalization (nonZeroDivisors P)
  have : Algebra.FormallySmooth P K := .comp P (FractionRing P) K
  let π' : T →ₐ[P] K := ⟨π, fun _ => rfl⟩
  let φ := Algebra.FormallySmooth.liftOfSurjective (.id P K) π' hs hn
  exact ⟨φ, φ.commutes, Algebra.FormallySmooth.liftOfSurjective_apply (.id P K) π' hs hn⟩

theorem finite_quotient [Finite ξ] (z : ξ → K) {k : ℕ} {I : Ideal (MvPolynomial ξ K)} (h : point z ^ k ≤ I) :
    Module.Finite K (MvPolynomial ξ K ⧸ I) := by
  have : Algebra.IsIntegral K (MvPolynomial ξ K ⧸ I) := ⟨fun x => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    have : p - C (MvPolynomial.eval z p) ∈ point z := by simp [point]
    have : IsIntegral K (Ideal.Quotient.mk I (p - C (MvPolynomial.eval z p))) := by
      refine .of_pow k.succ_pos ?_
      rw [pow_succ, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.2 (h (Ideal.pow_mem_pow this k)), zero_mul]
      exact isIntegral_zero
    have := this.add (isIntegral_algebraMap (x := MvPolynomial.eval z p))
    rwa [← Ideal.Quotient.mk_algebraMap, ← map_add, algebraMap_eq, sub_add_cancel] at this⟩
  exact Algebra.IsIntegral.finite

theorem point_zero : point (0 : σ → K) = idealOfVars σ K := by
  ext p
  rw [← pow_one (idealOfVars σ K), mem_pow_idealOfVars_iff']
  simp [point, Finsupp.degree_eq_zero_iff, constantCoeff_eq]

theorem le_finrank_trunc (d k : ℕ) : (k + d).choose d ≤ finrank K (Trunc (Fin d) K (k + 1)) := by
  have : Module.Finite K (Trunc (Fin d) K (k + 1)) := finite_quotient 0 (k := k + 1) (by rw [point_zero])
  let s := (Finset.range (k + 1)).biUnion (Finset.univ : Finset (Fin d)).finsuppAntidiag
  have hs : s.card = (k + d).choose d := by
    rw [Finset.card_biUnion]
    · simp [Finset.card_finsuppAntidiag_nat_eq_multichoose, Nat.sum_range_multichoose]
    · exact fun a _ b _ h => Finset.disjoint_left.2 fun m ha hb =>
        h ((Finset.mem_finsuppAntidiag.1 ha).1.symm.trans (Finset.mem_finsuppAntidiag.1 hb).1)
  have : LinearIndependent K fun m : s => Ideal.Quotient.mkₐ K (idealOfVars (Fin d) K ^ (k + 1)) (monomial m.1 1) := by
    refine Fintype.linearIndependent_iff.2 fun c h m => ?_
    simp only [← map_smul, ← map_sum] at h
    have := (mem_pow_idealOfVars_iff' _ _).1 (Ideal.Quotient.eq_zero_iff_mem.1 h) m
      (by obtain ⟨m, hm⟩ := m; simpa [s, Finsupp.degree_eq_sum] using hm)
    simpa [coeff_sum, coeff_monomial] using this
  simpa [hs] using this.fintype_card_le_finrank

theorem le_finrank_jets [Finite ξ] {d : ℕ} (z : ξ → K) (p : Fin d → MvPolynomial ξ F)
    (hp : AlgebraicIndependent F fun i => aeval z (p i)) (k : ℕ) :
    (k + d).choose d ≤ finrank K (MvPolynomial ξ K ⧸ point z ^ (k + 1) ⊔ closure (algebraMap F K) z) := by
  let T := Trunc (Fin d) K (k + 1)
  let q : MvPolynomial (Fin d) K →ₐ[K] T := Ideal.Quotient.mkₐ K _
  have h0 : ∀ f ∈ idealOfVars (Fin d) K ^ (k + 1), MvPolynomial.eval 0 f = 0 :=
    fun _ h => point_zero.ge (Ideal.pow_le_self k.succ_ne_zero h)
  let π : T →+* K := Ideal.Quotient.lift _ (eval 0) h0
  have hπ (f) : π (q f) = eval 0 f := rfl
  have hn : RingHom.ker π ^ (k + 1) = ⊥ := by
    have : RingHom.ker π = (point 0).map (Ideal.Quotient.mk _) := Ideal.ker_quotient_lift _ h0
    rw [this, point_zero, ← Ideal.map_pow, Ideal.map_quotient_self]
  let a : MvPolynomial (Fin d) F →+* T := q.toRingHom.comp (eval₂Hom (C.comp (algebraMap F K)) fun i => C (aeval z (p i)) + X i)
  have aC (c) : a (C c) = algebraMap K T (algebraMap F K c) := congrArg q (eval₂Hom_C ..)
  have aX (i) : a (X i) = q (C (aeval z (p i)) + X i) := congrArg q (eval₂Hom_X' ..)
  have πC (c) : π (algebraMap K T c) = c := eval_C _
  have πX (i) : π (a (X i)) = aeval z (p i) := by rw [aX, hπ, map_add, eval_C]; simp
  have ha : π.comp a = (aeval fun i => aeval z (p i)).toRingHom :=
    ringHom_ext (fun c => by rw [RingHom.comp_apply, aC, πC]; simp) fun i => by simp [πX]
  obtain ⟨φ, h1, h2⟩ := exists_lift a π (ha ▸ hp) (fun c => ⟨_, πC c⟩) ⟨_, hn⟩
  let Φ : MvPolynomial ξ K →ₐ[K] T := aeval fun i => φ (z i)
  have hΦ : Φ.toRingHom.comp (map (algebraMap F K)) = φ.comp (aeval z).toRingHom := by
    refine ringHom_ext (fun c => ?_) fun i => by simp [Φ]
    have := h1 (C c)
    rw [aC, πC] at this
    simp [Φ, this]
  replace hΦ (f) : Φ (map (algebraMap F K) f) = φ (aeval z f) := congr($hΦ f)
  have hz : π.comp Φ.toRingHom = MvPolynomial.eval z := ringHom_ext (fun c => by simp [Φ, πC]) fun i => by simp [Φ, h2]
  have ker : point z ^ (k + 1) ⊔ closure (algebraMap F K) z ≤ RingHom.ker Φ.toRingHom := by
    refine sup_le ?_ (Ideal.map_le_iff_le_comap.2 fun f hf => (hΦ f).trans ((congrArg φ hf).trans φ.map_zero))
    rw [point, ← hz, ← RingHom.comap_ker]
    exact (Ideal.le_comap_pow _ _).trans (Ideal.comap_mono hn.le)
  have onto (f) : q f ∈ Φ.range := by
    induction f using MvPolynomial.induction_on with
    | C c => exact Φ.range.algebraMap_mem c
    | add f g hf hg => exact Φ.range.add_mem hf hg
    | mul_X f i hf =>
      rw [map_mul]
      refine mul_mem hf ((AlgHom.mem_range _).2 ⟨map (algebraMap F K) (p i) - C (aeval z (p i)), ?_⟩)
      have := h1 (X i)
      rw [πX, aX] at this
      rw [map_sub, hΦ, this, map_add, algHom_C, algHom_C, add_sub_cancel_left]
  have := finite_quotient z (le_sup_left (a := point z ^ (k + 1)) (b := closure (algebraMap F K) z))
  refine (le_finrank_trunc d k).trans (LinearMap.finrank_le_finrank_of_surjective
    (f := (Ideal.Quotient.liftₐ _ Φ ker).toLinearMap) fun x => ?_)
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨g, hg⟩ := onto f
  exact ⟨Ideal.Quotient.mk _ g, hg⟩

end PCurvatureTheory.Monodromy.Variety
