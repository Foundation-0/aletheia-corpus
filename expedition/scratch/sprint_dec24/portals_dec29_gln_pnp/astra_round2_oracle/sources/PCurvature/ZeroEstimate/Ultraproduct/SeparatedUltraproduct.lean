import PCurvature.ZeroEstimate.Ultraproduct.Coordinates
import PCurvature.ZeroEstimate.Ultraproduct.Series
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPowerSeries.Trunc
import Mathlib.RingTheory.Finiteness.NilpotentKer

noncomputable section

namespace PCurvatureTheory.Zero.Limit

open Filter Function Module

theorem exists_factor {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] {f : A →+* B} (hf : Surjective f) (g : A →+* C)
    (h : ∀ x, f x = 0 → g x = 0) : ∃ g' : B →+* C, ∀ x, g' (f x) = g x :=
  ⟨f.liftOfSurjective hf ⟨g, h⟩, f.liftOfRightInverse_comp_apply _ _ _⟩

variable {κ R : ℕ → Type} [∀ k, Field (κ k)] [∀ k, CommRing (R k)] [∀ k, Algebra (κ k) (R k)] (p : ∀ k, R k →ₐ[κ k] κ k)
  (K S : Type) [Field K] [CommRing S] [Algebra K S]

structure SeparatedUltraproduct where
  φ : (∀ k, κ k) →+* K
  ψ : (∀ k, R k) →+* S
  point : S →ₐ[K] K
  ultra : IsUltra φ
  onto : Surjective ψ
  eq_zero {x} : ψ x = 0 ↔ ∀ i : ℕ, ∀ᶠ k in hyperfilter ℕ, x k ∈ RingHom.ker (p k) ^ i
  algebraMap_φ c : algebraMap K S (φ c) = ψ fun k => algebraMap _ _ (c k)
  point_ψ x : point (ψ x) = φ fun k => p k (x k)

theorem exists_separatedUltraproduct : ∃ (K S : Type) (_ : Field K) (_ : CommRing S) (_ : Algebra K S), Nonempty (SeparatedUltraproduct p K S) := by
  obtain ⟨K, _, φ, hφ⟩ := exists_ultra κ
  obtain ⟨S, _, ψ, hψ, h0⟩ : ∃ (S : Type) (_ : CommRing S) (ψ : (∀ k, R k) →+* S), Surjective ψ ∧
      ∀ x, ψ x = 0 ↔ ∀ i : ℕ, ∀ᶠ k in hyperfilter ℕ, x k ∈ RingHom.ker (p k) ^ i :=
    ⟨_, inferInstance, Ideal.Quotient.mk (⨅ i : ℕ, almost fun k => RingHom.ker (p k) ^ i), Ideal.Quotient.mk_surjective,
      fun _ => Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_iInf⟩
  obtain ⟨a, ha⟩ := exists_factor hφ.onto (ψ.comp (RingHom.pi fun k => (algebraMap (κ k) (R k)).comp (Pi.evalRingHom κ k)))
    fun x hx => (h0 _).2 fun i => (hφ.eq_zero.1 hx).mono fun k hk => by simp [hk]
  obtain ⟨b, hb⟩ := exists_factor hψ (φ.comp (RingHom.pi fun k => (p k).toRingHom.comp (Pi.evalRingHom R k)))
    fun x hx => hφ.eq_zero.2 (((h0 _).1 hx 1).mono fun k hk => by simpa using hk)
  let := a.toAlgebra
  refine ⟨K, S, _, _, this, ⟨φ, ψ, ⟨b, hφ.onto.forall.2 fun c => ?_⟩, hφ, hψ, h0 _, ha, hb⟩⟩
  exact (congrArg b (ha c)).trans ((hb _).trans (congrArg φ (funext fun k => (p k).commutes _)))

namespace SeparatedUltraproduct

variable {p K S} (L : SeparatedUltraproduct p K S) {e : ℕ} (E : ∀ k, Coords (p k) e)

theorem zero {x} (h : ∀ᶠ k in hyperfilter ℕ, x k = 0) : L.ψ x = 0 := L.eq_zero.2 fun _ => h.mono fun _ hk => hk ▸ zero_mem _

theorem sum_smul {J : Type*} [Fintype J] (c : J → ∀ k, κ k) (x : J → ∀ k, R k) :
    ∑ j, L.φ (c j) • L.ψ (x j) = L.ψ fun k => ∑ j, c j k • x j k := by
  simp only [Algebra.smul_def, L.algebraMap_φ, ← map_mul, ← map_sum, Finset.sum_fn]
  rfl

theorem mem_pow {x} {i : ℕ} (h : L.ψ x ∈ RingHom.ker L.point ^ i) : ∀ᶠ k in hyperfilter ℕ, x k ∈ RingHom.ker (p k) ^ i := by
  have (i : ℕ) : RingHom.ker L.point ^ i ≤ (almost fun k => RingHom.ker (p k) ^ i).map L.ψ := by
    induction i with
    | zero => exact L.onto.forall.2 fun y _ => Ideal.mem_map_of_mem _ (Eventually.of_forall (by simp))
    | succ i ih =>
      rw [pow_succ]
      refine Ideal.mul_le.2 fun y hy => L.onto.forall.2 fun z hz => ?_
      obtain ⟨w, hw, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ L.onto).1 (ih hy)
      rw [RingHom.mem_ker, L.point_ψ, L.ultra.eq_zero] at hz
      simp only [← map_mul, pow_succ]
      exact Ideal.mem_map_of_mem _ ((Eventually.and hw hz).mono fun k hk => Ideal.mul_mem_mul hk.1 hk.2)
  obtain ⟨y, hy, e⟩ := (Ideal.mem_map_iff_of_surjective _ L.onto).1 (this i h)
  exact (Eventually.and hy ((L.eq_zero (x := x - y)).1 (by simp [e]) i)).mono fun k hk => by simpa using add_mem hk.1 hk.2

include E in
theorem exists_eq (y : ∀ k, R k) : ∃ z : ∀ k, Fin e → R k, (∀ k, algebraMap _ _ (p k (y k)) + ∑ i, z k i * (E k).x i = y k) ∧
    algebraMap K S (L.point (L.ψ y)) + ∑ i, L.ψ (z · i) * L.ψ (fun k => (E k).x i) = L.ψ y := by
  choose z hz using fun k => (E k).exists_eq (y k)
  refine ⟨z, hz, ?_⟩
  simp only [L.point_ψ, L.algebraMap_φ, ← map_mul, ← map_sum, ← map_add]
  exact congrArg L.ψ (funext fun k => by simpa using hz k)

include E

theorem exists_tangent {t : S →ₗ[K] K} (ht : t ∈ tangents L.point) :
    ∃ s : ∀ k, R k →ₗ[κ k] κ k, (∀ k, s k ∈ tangents (p k)) ∧ ∀ y, t (L.ψ y) = L.φ fun k => s k (y k) := by
  choose c hc using fun i => L.ultra.onto (t (L.ψ fun k => (E k).x i))
  refine ⟨fun k => (E k).vector (c · k), fun k => (E k).vector_mem _, fun y => ?_⟩
  obtain ⟨z, hz, h⟩ := L.exists_eq E y
  rw [← h, tangent_sum ht _ _ _ fun i => by simp [L.point_ψ, L.ultra.eq_zero]]
  simp only [L.point_ψ, ← hc, ← map_mul, ← map_sum]
  refine congrArg L.φ (funext fun k => ?_)
  rw [← hz k, tangent_sum ((E k).vector_mem _) _ _ _ (E k).point_x]
  simp

theorem finite (i : ℕ) : Module.Finite K (S ⧸ RingHom.ker L.point ^ i) := by
  have fg : (RingHom.ker L.point).FG := by
    refine Submodule.fg_def.2 ⟨_, Set.finite_range fun i => L.ψ fun k => (E k).x i, le_antisymm ?_ (L.onto.forall.2 fun y hy => ?_)⟩
    · exact Ideal.span_le.2 (Set.range_subset_iff.2 fun i => by simp [L.point_ψ, L.ultra.eq_zero])
    · obtain ⟨z, -, h⟩ := L.exists_eq E y
      rw [RingHom.mem_ker.1 hy, map_zero, zero_add] at h
      exact Ideal.mem_span_range_iff_exists_fun.2 ⟨_, h⟩
  obtain rfl | hi := eq_or_ne i 0
  · have := Ideal.Quotient.subsingleton_iff.2 (show RingHom.ker L.point ^ 0 = ⊤ by simp)
    exact Module.Finite.of_finite
  let f := Ideal.Quotient.liftₐ (RingHom.ker L.point ^ i) L.point fun _ h => Ideal.pow_le_self hi h
  have hf : RingHom.ker f = (RingHom.ker L.point).map (Ideal.Quotient.mk _) := Ideal.ker_quotient_lift L.point.toRingHom (Ideal.pow_le_self hi)
  refine Module.finite_of_surjective_of_ker_le_nilradical f (fun c => ⟨_, f.commutes c⟩) ?_ (hf ▸ fg.map _)
  rw [hf, Ideal.map_le_iff_le_comap]
  exact fun y hy => ⟨i, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow hy i)⟩

theorem le_finrank {i N : ℕ} (h : ∀ᶠ k in hyperfilter ℕ, N ≤ finrank (κ k) (R k ⧸ RingHom.ker (p k) ^ i)) :
    N ≤ finrank K (S ⧸ RingHom.ker L.point ^ i) := by
  have := L.finite E i
  obtain ⟨x, hx⟩ : ∃ x : ∀ k, Fin N → R k, ∀ᶠ k in hyperfilter ℕ,
      LinearIndependent (κ k) fun j => Ideal.Quotient.mkₐ (κ k) (RingHom.ker (p k) ^ i) (x k j) := by
    refine (skolem (P := fun k (x : Fin N → R k) => LinearIndependent (κ k) fun j => Ideal.Quotient.mkₐ (κ k) (RingHom.ker (p k) ^ i) (x j))).1 (h.mono fun k hk => ?_)
    obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank hk
    choose x hx using fun j => Ideal.Quotient.mkₐ_surjective (κ k) _ (v j)
    exact ⟨x, by simpa only [hx] using hv⟩
  have : LinearIndependent K fun j => Ideal.Quotient.mkₐ K (RingHom.ker L.point ^ i) (L.ψ (x · j)) := by
    simp only [Fintype.linearIndependent_iff, ← map_smul, ← map_sum] at hx ⊢
    intro c hc j
    choose d hd using fun j => L.ultra.onto (c j)
    simp only [← hd, L.sum_smul] at hc ⊢
    exact L.ultra.eq_zero.2 ((hx.and (L.mem_pow (Ideal.Quotient.eq_zero_iff_mem.1 hc))).mono fun k hk =>
      hk.1 (d · k) (Ideal.Quotient.eq_zero_iff_mem.2 hk.2) j)
  simpa using this.fintype_card_le_finrank

open MvPolynomial in
theorem exists_presentation (h : ∀ k, IsNilpotent (RingHom.ker (p k))) : ∃ π : MvPowerSeries (Fin e) K →ₐ[K] S,
    Surjective π ∧ (∀ f, L.point (π f) = f.constantCoeff) ∧ ∀ f, π f = 0 → ∀ i, f.coeff (.single i 1) = 0 := by
  let P k := MvPolynomial (Fin e) (κ k)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (∀ k, P k) →+* MvPowerSeries (Fin e) K, ∀ f d, (Φ f).coeff d = L.φ fun k => (f k).coeff d :=
    ⟨(mvSeries L.φ _).comp (RingHom.pi fun k => coeToMvPowerSeries.ringHom.comp (Pi.evalRingHom P k)), fun _ _ => rfl⟩
  have onto : Surjective Φ := fun f => by
    choose c hc using fun d => L.ultra.onto (f.coeff d)
    refine ⟨fun k => ∑ d ∈ (Finsupp.finite_of_degree_le k).toFinset, monomial d (c d k), MvPowerSeries.ext fun d => ?_⟩
    rw [hΦ, ← hc, ← sub_eq_zero, ← map_sub]
    exact L.ultra.eq_zero.2 ((large d.degree).mono fun k hk => by rw [Pi.sub_apply, coeff_sum]; simp [coeff_monomial, hk])
  obtain ⟨π, hπ⟩ : ∃ π : MvPowerSeries (Fin e) K →+* S, ∀ f, π (Φ f) = L.ψ fun k => aeval (E k).x (f k) := by
    refine exists_factor onto (L.ψ.comp (RingHom.pi fun k => (aeval (E k).x).toRingHom.comp (Pi.evalRingHom P k))) fun f hf => L.eq_zero.2 fun i => ?_
    have := (Finsupp.finite_of_degree_lt (σ := Fin e) i).eventually_all.2 fun d _ => L.ultra.eq_zero.1 ((hΦ f d).symm.trans (by simp [hf]))
    refine this.mono fun k hk => ?_
    have := Ideal.mem_map_of_mem (aeval (E k).x) ((mem_pow_idealOfVars_iff' i (f k)).2 hk)
    simpa [Ideal.map_pow, Ideal.map_span, ← Set.range_comp, comp_def, (E k).ker_eq] using this
  refine ⟨⟨π, L.ultra.onto.forall.2 fun c => ?_⟩, L.onto.forall.2 fun y => ?_, onto.forall.2 fun f => ?_, onto.forall.2 fun f hf i => ?_⟩
  · have : algebraMap K _ (L.φ c) = Φ fun k => C (c k) := MvPowerSeries.ext fun d => by
      simp only [hΦ, coeff_C, ← MvPowerSeries.c_eq_algebraMap, MvPowerSeries.coeff_C, eq_comm (a := d)]
      split_ifs
      exacts [rfl, L.φ.map_zero.symm]
    exact (congrArg π this).trans (by simp [hπ, L.algebraMap_φ])
  · choose f hf using fun k => (E k).aeval_onto (h k) (y k)
    exact ⟨Φ f, (hπ f).trans (by simp only [hf])⟩
  · refine (congrArg L.point (hπ f)).trans (Eq.trans ?_ (hΦ f 0).symm)
    simp only [L.point_ψ, Coords.point_aeval]
  · exact (hΦ f _).trans (L.ultra.eq_zero.2 ((L.eq_zero.1 ((hπ f).symm.trans hf) 2).mono fun k hk =>
      ((E k).t_aeval i _).symm.trans (tangent_sq ((E k).t_mem i) hk)))

end SeparatedUltraproduct

end PCurvatureTheory.Zero.Limit
