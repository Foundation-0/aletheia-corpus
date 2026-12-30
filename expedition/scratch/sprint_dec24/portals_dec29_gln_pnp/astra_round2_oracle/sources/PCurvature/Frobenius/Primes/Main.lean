import PCurvature.Basic.ZeroCurvature
import PCurvature.Basic.GalochkinCondition
import PCurvature.Frobenius.Defs
import PCurvature.Frobenius.Primes.DegreeOneDensity
import PCurvature.Frobenius.Primes.Places
import PCurvature.Frobenius.Primes.GenericRadius
import GaussianModel.RankTwo.BaseField.Existence.Takagi.Frobenius

namespace PCurvatureTheory.Frob
open Polynomial Filter NumberField
variable {F ι Γ : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {M E : ℕ}

theorem frequently_isFrob [IsGalois ℚ F] (hM : 0 < M) (φ : F ≃ₐ[ℚ] F) :
    ∃ᶠ p in atTop, ∃ (O : Type) (_ : CommRing O) (f : away F M →+* O), Adic O p ∧ IsFrob p f φ := frequently_atTop.2 fun n => by
  obtain ⟨P, ⟨max, hp, h⟩, a⟩ := ((Takagi.chebotarev φ).and_eventually (Takagi.eventually_away (n + M + (discr F).natAbs).factorial_pos)).exists
  obtain ⟨m, h⟩ := (Takagi.prime_frob hp).1 ⟨rfl, h⟩
  generalize (P.under (𝓞 ℚ)).absNorm = p at hp m h
  have l := mt (Nat.dvd_factorial hp.pos) fun d => a.notMem max.ne_top (P.mem_of_dvd (Nat.cast_dvd_cast d) m)
  exact ⟨p, by omega, Primes.exists_isFrob hp (Nat.not_dvd_of_pos_of_lt hM (by omega))
    (fun d => by have := Int.natAbs_le_of_dvd_ne_zero d (discr_ne_zero F); omega) P m h⟩

theorem eventually_wide {T : Sys (away F M) ι} (h : (T.map (away F M).subtype).Flat) (_ : 0 < M) (hE : 0 < E) :
    ∀ᶠ p in atTop, ∀ (O : Type) [CommRing O], Adic O p → ∀ f : away F M →+* O, Wide p (T.map f) E := by
  obtain ⟨N, hN, k⟩ := h.dual.exists_higher
  filter_upwards [eventually_gt_atTop N, eventually_gt_atTop E] with p lN lE O _ a f
  refine ⟨0, fun n i j => Primes.local_dvd a f (mul_ne_zero (by positivity) (thin_pos n).ne') ?_ (k n i j)⟩
  rw [Nat.factorization_mul (by positivity) (thin_pos n).ne']
  simpa [factorization_thin a.prime, Nat.factorization_eq_zero_of_lt lN, mul_comm p] using
    Nat.div_le_div_left (a := n) (Nat.mul_le_mul_right p (Nat.le_sub_one_of_lt lE)) (Nat.mul_pos hE a.prime.pos)

theorem exists_wide [Finite Γ] {T : Γ → Sys (away F M) ι} (h : ∀ σ, ((T σ).map (away F M).subtype).IsG) (hM : 0 < M) (hE : 0 < E)
    {Q : ∀ (p : ℕ) [Fact p.Prime], Prop} (hQ : AtSplitPrimes Q) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (f : away F M →+* ℤ_[p]) (e : F →+* ℚ_[p]), Q p ∧
      (algebraMap ℤ_[p] ℚ_[p]).comp f = e.comp (away F M).subtype ∧ ∀ σ, Wide p ((T σ).map f) E := by
  have := Fintype.ofFinite Γ
  obtain ⟨p₀, P, -, hQ⟩ := hQ
  choose C D pos le int using fun σ => (Sys.isG_iff.1 (h σ).dual).2
  let K := (P.map (algebraMap ℚ F)).SplittingField
  have : NumberField K := .of_module_finite F K
  obtain ⟨s, good, large⟩ := Primes.exists_primes K (Q := fun p => p₀ + M + 2 * E < p ∧ ∃ _ : Fact p.Prime, Nonempty (K →+* ℚ_[p]))
    (by filter_upwards [Primes.eventually_embeds K, eventually_gt_atTop (p₀ + M + 2 * E)] with p k l hp P e using ⟨l, ⟨hp⟩, @k ⟨hp⟩ P e⟩)
    (4 * E * Real.log (∏ σ, C σ : ℕ))
  obtain ⟨n, n0, dvd⟩ : ∃ n > 0, ∀ p ∈ s, p ∣ n :=
    ⟨∏ p ∈ s, p, Finset.prod_pos fun p m => (good p m).1.pos, fun _ => Finset.dvd_prod_of_mem _⟩
  have D0 : 0 < ∏ σ, D σ (4 * E * n) := Finset.prod_pos fun σ _ => pos σ _
  obtain ⟨p, m, small⟩ := Primes.exists_factorization_le (s := s) (D := ∏ σ, D σ (4 * E * n)) (x := n) (by
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left large (Nat.cast_pos.2 n0))
    refine (Real.log_le_log (Nat.cast_pos.2 D0) (Nat.cast_le.2 (Finset.prod_le_prod fun σ _ => le σ _))).trans_eq ?_
    rw [Finset.prod_pow, Nat.cast_pow, Real.log_pow]; push_cast; ring)
  obtain ⟨l, hp, ⟨e⟩⟩ := good p m
  obtain ⟨u, rfl⟩ := dvd p m
  rw [Nat.cast_mul, mul_div_cancel_left₀ _ (mod_cast hp.1.ne_zero), Nat.cast_le] at small
  have a : Adic ℤ_[p] p := ⟨hp.1, PadicInt.irreducible_p⟩
  obtain ⟨f, hf⟩ := Primes.exists_hom ℤ_[p] (e.comp (algebraMap F K)) (a.isUnit_natCast (Nat.not_dvd_of_pos_of_lt hM (by omega)))
  refine ⟨p, hp, f, _, hQ p (by omega) ?_, hf, fun σ => Primes.wide a hE (Nat.pos_of_mul_pos_left n0) (by omega) fun m lm i j => ?_⟩
  · have := (SplittingField.splits (P.map (algebraMap ℚ F))).map e
    rwa [Polynomial.map_map, Polynomial.map_map, RingHom.ext_rat (RingHom.comp ..) (algebraMap ℚ ℚ_[p])] at this
  exact Primes.local_dvd a f (pos σ _).ne'
    (((Nat.factorization_le_iff_dvd (pos σ _).ne' D0.ne').2 (Finset.dvd_prod_of_mem _ (Finset.mem_univ σ)) p).trans small)
    (int σ (4 * E * (p * u)) m (by nlinarith [Nat.mul_pos hE n0]) i j)

end PCurvatureTheory.Frob
