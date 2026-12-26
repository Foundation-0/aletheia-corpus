/- Reading edition
Develops integral extension lemmas, maximal-rank minor bases, and the weighted cone
coordinate ring to relate weighted-homogeneous vanishing, algebraic independence, minimal
monic relations, and ideal membership in families.
-/

import P.PureShimura.W.WeightedConeIntegralRelation
import P.PureShimura.G.GaloisConjugatesAndCountability

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModelValuationsAndHeights.A
open MvPolynomial Matrix W W.Closure4

theorem hLoPos {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [IsDomain S] (f : R →+* S) (hf : f.IsIntegral) (χ : R →+* ℂ)
    (bounds_pull : Function.Injective f) (hChiInj : Function.Injective χ) : ∃ χ' : S →+* ℂ, ∀ x, χ' (f x) = χ x := by
  let _ := f.toAlgebra
  let _ := χ.toAlgebra
  have : Algebra.IsIntegral R S := ⟨hf⟩
  have : FaithfulSMul R ℂ := (faithfulSMul_iff_algebraMap_injective _ _).2 hChiInj
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective _ _).2 bounds_pull
  let ψ : S →ₐ[R] ℂ := IsAlgClosed.lift
  exact ⟨ψ.toRingHom, ψ.commutes⟩
theorem lo {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (hf : f.IsIntegral) (χ : R →+* ℂ)
    (h : ∀ x, f x = 0 → χ x = 0) : ∃ χ' : S →+* ℂ, ∀ x, χ' (f x) = χ x := by
  obtain ⟨Q, hQ, e⟩ : ∃ Q : Ideal S, Q.IsPrime ∧ Q.comap f = RingHom.ker χ := by
    let _ := f.toAlgebra
    have : Algebra.IsIntegral R S := ⟨hf⟩
    have := RingHom.ker_isPrime χ
    obtain ⟨Q, -, hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker χ) (⊥ : Ideal S) fun x hx => h x hx
    exact ⟨Q, hQ⟩
  obtain ⟨ψ, hψ⟩ := hLoPos (Ideal.quotientMap Q f le_rfl) (hf.quotient f) (Ideal.Quotient.lift _ χ fun x hx => e.le hx)
    Ideal.quotientMap_injective (RingHom.lift_injective_of_ker_le_ideal _ _ e.ge)
  exact ⟨ψ.comp (Ideal.Quotient.mk Q), fun x => hψ (Ideal.Quotient.mk _ x)⟩
theorem algebraicIndependent_and_minpoly {𝔄 : Type} [CommRing 𝔄] [Algebra ℂ 𝔄] [IsDomain 𝔄] {τ : Type} [Fintype τ] (s γ : τ → 𝔄) (hγ : AlgebraicIndependent ℂ γ)
    (h : ∀ T : Subalgebra ℂ 𝔄, approxClosure T → (∀ j, s j ∈ T) → ∀ x, x ∈ T) (α : 𝔄) : AlgebraicIndependent ℂ s ∧
      ∃ H : MvPolynomial (Option τ) ℂ, (optionEquivLeft ℂ τ H).Monic ∧ 0 < (optionEquivLeft ℂ τ H).natDegree ∧
        ∀ F, aeval (fun o : Option τ => o.elim α s) F = 0 ↔ H ∣ F := by
  have : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range s)) 𝔄 :=
    ⟨fun x => (isIntegral_of_generates_closure s h _ (fun j => ⟨⟨s j, Algebra.subset_adjoin ⟨j, rfl⟩⟩, rfl⟩) x).isAlgebraic⟩
  have hs := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℂ s hγ.cardinalMk_le_trdeg).1
  let _ := (aeval s : MvPolynomial τ ℂ →ₐ[ℂ] 𝔄).toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial τ ℂ) 𝔄 := IsScalarTower.of_algebraMap_eq fun r => ((aeval s).commutes r).symm
  have : FaithfulSMul (MvPolynomial τ ℂ) 𝔄 := (faithfulSMul_iff_algebraMap_injective _ _).2 hs
  have hα := isIntegral_of_generates_closure s h (MvPolynomial τ ℂ) (fun j => ⟨X j, aeval_X s j⟩) α
  obtain ⟨H, hH⟩ := (optionEquivLeft ℂ τ).surjective (minpoly (MvPolynomial τ ℂ) α)
  refine ⟨hs, H, hH ▸ minpoly.monic hα, hH ▸ minpoly.natDegree_pos hα, fun F => ?_⟩
  rw [← map_dvd_iff (optionEquivLeft ℂ τ), hH, ← minpoly.isIntegrallyClosed_dvd_iff hα, ← opt]
  rfl
theorem exists_algHom_of_relations {𝔄 τ : Type} [CommRing 𝔄] [Algebra ℂ 𝔄] (g : τ → 𝔄) (h : ∀ T : Subalgebra ℂ 𝔄, approxClosure T → (∀ o, g o ∈ T) → ∀ x, x ∈ T)
    (p : τ → ℂ) (hp : ∀ F : MvPolynomial τ ℂ, aeval g F = 0 → eval p F = 0) : ∃ χ : 𝔄 →ₐ[ℂ] ℂ, ∀ o, χ (g o) = p o := by
  let _ := (aeval g : MvPolynomial τ ℂ →ₐ[ℂ] 𝔄).toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial τ ℂ) 𝔄 := IsScalarTower.of_algebraMap_eq fun r => ((aeval g).commutes r).symm
  obtain ⟨χ, hχ⟩ := lo (aeval g : MvPolynomial τ ℂ →ₐ[ℂ] 𝔄).toRingHom
    (isIntegral_of_generates_closure g h (MvPolynomial τ ℂ) fun o => ⟨X o, aeval_X g o⟩) (eval p) hp
  exact ⟨⟨χ, fun r => by simpa using hχ (C r)⟩, fun o => by simpa using hχ (X o)⟩

theorem mem_of_pow_mem4 {𝔄 : Type} [CommRing 𝔄] [Algebra ℂ 𝔄] {T : Subalgebra ℂ 𝔄} (hT : approxClosure T) {n : ℕ} (n0 : 0 < n) {x : 𝔄} (h : x ^ n ∈ T) :
    x ∈ T := by
  exact hT _ (IsIntegral.of_pow n0 (isIntegral_algebraMap (x := (⟨_, h⟩ : T))))
theorem aeval_option_map_eq_zero {R 𝔄 τ : Type} [CommRing R] [Algebra ℂ R] [CommRing 𝔄] [Algebra ℂ 𝔄] (φ : R →ₐ[ℂ] 𝔄) {f : R} {g : τ → R}
    {F : MvPolynomial (Option τ) ℂ} (h : φ (aeval (fun o : Option τ => o.elim f g) F) = 0) :
    aeval (fun o : Option τ => o.elim (φ f) fun j => φ (g j)) F = 0 := by
  rw [← h, comp_aeval_apply]
  exact congrArg (fun x => aeval x F) (funext fun o => by cases o <;> rfl)
theorem mem_of_mul_mem_span {𝔄 π : Type} [CommRing 𝔄] [Algebra ℂ 𝔄] [IsDomain 𝔄] [Fintype π] (T : Subalgebra ℂ 𝔄) (hT : approxClosure T)
    (V : Submodule ℂ 𝔄) (fg : V.FG) (h0 : ∃ v ∈ V, v ≠ 0) (g : π → 𝔄) (hg : ∀ p, g p ∈ T) (x : 𝔄)
    (h : ∀ v ∈ V, ∃ a : π → 𝔄, (∀ p, a p ∈ V) ∧ v * x = ∑ p, a p * g p) : x ∈ T := by
  obtain ⟨v, v1, v0⟩ := h0
  refine hT _ (isIntegral_of_smul_mem_submodule (Submodule.span T (V : Set 𝔄)) (fun h0 => v0 (Submodule.span_eq_bot.1 h0 _ v1))
    fg.span _ fun y hy => ?_)
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, a1, a2⟩ := h y hy
    rw [smul_eq_mul, mul_comm, a2]
    refine sum_mem fun p _ => ?_
    rw [mul_comm]
    exact Submodule.smul_mem _ (⟨_, hg p⟩ : T) (Submodule.subset_span (a1 p))
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul t x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ _ hx

theorem exists_max_rank_minor_basis {Y Q : Type} (a : Y → Q → ℂ) (b : ℕ) (hb : ∀ r (J : Fin r → Q), LinearIndependent ℂ (fun i y => a y (J i)) → r ≤ b) :
    ∃ r ≤ b, ∃ I : Fin r → Y, (∃ J, CramerKernelSpan.minorDet3 a I J ≠ 0) ∧ ∀ J, CramerKernelSpan.minorDet3 a I J ≠ 0 → ∀ q, ∃ c : Fin r → ℂ, ∀ y,
      a y q = ∑ i, c i * a y (J i) := by
  classical
  have le : ∀ r (I : Fin r → Y) J, CramerKernelSpan.minorDet3 a I J ≠ 0 → r ≤ b := fun r I J h => hb r J
    (LinearIndependent.of_comp (LinearMap.funLeft ℂ ℂ I) (Matrix.linearIndependent_cols_of_det_ne_zero h))
  have h0 : ∃ (I : Fin 0 → Y) (J : Fin 0 → Q), CramerKernelSpan.minorDet3 a I J ≠ 0 := ⟨Fin.elim0, Fin.elim0, by simp [CramerKernelSpan.minorDet3]⟩
  obtain ⟨r, r1, ⟨I, h1⟩, h2⟩ : ∃ r ≤ b, (∃ (I : Fin r → Y) (J : Fin r → Q), CramerKernelSpan.minorDet3 a I J ≠ 0) ∧
      (r + 1 ≤ b → ¬∃ (I : Fin (r + 1) → Y) (J : Fin (r + 1) → Q), CramerKernelSpan.minorDet3 a I J ≠ 0) := ⟨_, Nat.findGreatest_le b,
    Nat.findGreatest_spec (P := fun r => ∃ (I : Fin r → Y) (J : Fin r → Q), CramerKernelSpan.minorDet3 a I J ≠ 0) b.zero_le h0,
    Nat.findGreatest_is_greatest (P := fun r => ∃ (I : Fin r → Y) (J : Fin r → Q), CramerKernelSpan.minorDet3 a I J ≠ 0) (Nat.lt_succ_self _)⟩
  refine ⟨r, r1, I, h1, fun J hIndexJ q => ?_⟩
  refine ⟨fun i => -((-1) ^ (i.succ : ℕ) * CramerKernelSpan.minorDet3 a I (Fin.cons q J ∘ i.succ.succAbove)) / CramerKernelSpan.minorDet3 a I J, fun y => ?_⟩
  have h3 : CramerKernelSpan.minorDet3 a (Fin.cons y I) (Fin.cons q J) = 0 := by_contra fun h => h2 (le _ _ _ h) ⟨_, _, h⟩
  rw [CramerKernelSpan.minorDet3, det_succ_row_zero, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul] at h3
  have h4 : a y q * CramerKernelSpan.minorDet3 a I J + ∑ i : Fin r, (-1) ^ (i.succ : ℕ) * a y (J i) * CramerKernelSpan.minorDet3 a I (Fin.cons q J ∘ i.succ.succAbove) = 0 := h3
  rw [(eq_div_iff hIndexJ).2 (eq_neg_of_add_eq_zero_left h4), ← Finset.sum_neg_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

variable {A σ : Type} (Y : Set A) (w : σ → ℕ) (u : A → σ → ℂ)
def natSmulCancels : Set (σ → ℂ) := {v | ∃ y ∈ Y, ∃ l : ℂ, v = fun o => l ^ w o * u y o}
def transport2 : Set (σ → ℂ) := {v | ∀ P, (∀ x ∈ natSmulCancels Y w u, eval x P = 0) → eval v P = 0}
def CoordinateRing5 : Type := (cone2 Y w u).range
instance : CommRing (CoordinateRing5 Y w u) := inferInstanceAs (CommRing (cone2 Y w u).range)
instance : Algebra ℂ (CoordinateRing5 Y w u) := inferInstanceAs (Algebra ℂ (cone2 Y w u).range)
def toCoordinateRing4 : MvPolynomial σ ℂ →ₐ[ℂ] CoordinateRing5 Y w u := (cone2 Y w u).rangeRestrict
variable {Y w u}
theorem toCoordinateRing_eq_zero_iff {P : MvPolynomial σ ℂ} : toCoordinateRing4 Y w u P = 0 ↔ cone2 Y w u P = 0 := by
  exact ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩
theorem cone_hom_surjective : Function.Surjective (toCoordinateRing4 Y w u) := by
  exact (cone2 Y w u).rangeRestrict_surjective
theorem cone_ring_isDomain (h : IsAnalyticallyIrreducible Y w u) (hY : Y.Nonempty) : IsDomain (CoordinateRing5 Y w u) := by
  exact Closure4.hermitianDomain2 h hY
attribute [irreducible] toCoordinateRing4 CoordinateRing5
theorem cayley_eq_iff {P : MvPolynomial σ ℂ} : toCoordinateRing4 Y w u P = 0 ↔ ∀ x ∈ natSmulCancels Y w u, eval x P = 0 := by
  have h : ∀ (y : Y) l, (cone2 Y w u P y).eval l = eval (fun o => l ^ w o * u y o) P := fun y l => by
    induction P using MvPolynomial.induction_on with
    | C r => simp [cone2]
    | add p q hp hq => simp only [map_add, Pi.add_apply, Polynomial.eval_add, hp, hq]
    | mul_X p o hp => rw [map_mul, map_mul, Pi.mul_apply, Polynomial.eval_mul, hp, cone2, aeval_X, eval_X,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  refine ⟨fun h0 => ?_, fun h0 => toCoordinateRing_eq_zero_iff.2 (funext fun y => Polynomial.funext fun l => (h y l).trans
    ((h0 _ ⟨y, y.2, l, rfl⟩).trans Polynomial.eval_zero.symm))⟩
  rintro _ ⟨y, hy, l, rfl⟩
  rw [← h ⟨y, hy⟩, toCoordinateRing_eq_zero_iff.1 h0]
  exact Polynomial.eval_zero
theorem cone_hom_eq_zero_iff_of_weightedHom {P : MvPolynomial σ ℂ} {j : ℕ} (h : IsWeightedHomogeneous w P j) : toCoordinateRing4 Y w u P = 0 ↔ ∀ y ∈ Y, eval (u y) P = 0 := by
  refine cayley_eq_iff.trans ⟨fun h0 y hy => h0 _ ⟨y, hy, 1, by simp⟩, ?_⟩
  rintro h0 _ ⟨y, hy, l, rfl⟩
  exact (estimates6.eval2_pow_mul_of_isWeightedHomogeneous (RingHom.id ℂ) h l _).trans (mul_eq_zero_of_right _ (h0 y hy))
theorem eval_eq_zero_on_cone_closure {P : MvPolynomial σ ℂ} {j : ℕ} (h : IsWeightedHomogeneous w P j) (h0 : ∀ y ∈ Y, eval (u y) P = 0) {v : σ → ℂ}
    (hWitness : v ∈ transport2 Y w u) : eval v P = 0 := by
  exact hWitness P (cayley_eq_iff.1 ((cone_hom_eq_zero_iff_of_weightedHom h).2 h0))
theorem eval_aeval13 {τ : Type} (x : σ → ℂ) (g : τ → MvPolynomial σ ℂ) (F : MvPolynomial τ ℂ) :
    eval x (aeval g F) = eval (fun o => eval x (g o)) F := by
  exact comp_aeval_apply g (aeval x) F
theorem up {τ : Type} (g : τ → MvPolynomial σ ℂ) (h : ∀ T, approxClosure T → (∀ o, toCoordinateRing4 Y w u (g o) ∈ T) → ∀ x, x ∈ T) (p : τ → ℂ)
    (hp : ∀ F, toCoordinateRing4 Y w u (aeval g F) = 0 → eval p F = 0) : ∃ v ∈ transport2 Y w u, ∀ o, eval v (g o) = p o := by
  obtain ⟨χ, hχ⟩ := exists_algHom_of_relations _ h p fun F hF => hp F ((comp_aeval_apply g _ F).trans hF)
  have e : ∀ P, eval (fun o => χ (toCoordinateRing4 Y w u (X o))) P = χ (toCoordinateRing4 Y w u P) := fun P =>
    DFunLike.congr_fun (algHom_ext (f := aeval fun o => χ (toCoordinateRing4 Y w u (X o))) (g := χ.comp (toCoordinateRing4 Y w u)) fun o => aeval_X _ o) P
  exact ⟨_, fun P hP => by rw [e, cayley_eq_iff.2 hP, map_zero], fun o => (e _).trans (hχ o)⟩
theorem gen (T : Subalgebra ℂ (CoordinateRing5 Y w u)) (h : ∀ o, toCoordinateRing4 Y w u (X o) ∈ T) (x : CoordinateRing5 Y w u) : x ∈ T := by
  obtain ⟨P, rfl⟩ := cone_hom_surjective x
  induction P using MvPolynomial.induction_on with
  | C r => exact ((toCoordinateRing4 Y w u).commutes r).symm ▸ T.algebraMap_mem r
  | add p q hp hq => rw [map_add]; exact T.add_mem hp hq
  | mul_X p o hp => rw [map_mul]; exact T.mul_mem hp (h o)
theorem mem_of_integral_homogeneous {τ : Type} {g : τ → MvPolynomial σ ℂ} {f : MvPolynomial σ ℂ} {a k : ℕ} (hg : ∀ o, IsWeightedHomogeneous w (g o) a)
    (hf : IsWeightedHomogeneous w f (a * k)) (h : Int Y Set.univ k (fun y => eval (u y) f) fun y o => eval (u y) (g o))
    {T : Subalgebra ℂ (CoordinateRing5 Y w u)} (hT : approxClosure T) (hs : ∀ o, toCoordinateRing4 Y w u (g o) ∈ T) : toCoordinateRing4 Y w u f ∈ T := by
  obtain ⟨P, p1, p2, hPProp⟩ := h
  refine hT _ ⟨P.map (aeval fun o => (⟨_, hs o⟩ : T) : MvPolynomial τ ℂ →ₐ[ℂ] T).toRingHom, p1.map _, ?_⟩
  have h1 : toCoordinateRing4 Y w u (P.eval₂ (aeval g : MvPolynomial τ ℂ →ₐ[ℂ] _).toRingHom f) = 0 := cayley_eq_iff.2 (by
    rintro _ ⟨y, hy, l, rfl⟩
    have h2 := liftData7.hScale9 (RingHom.id ℂ) (fun m => (p2 m).1) (l ^ a) (eval (u y) f) fun o => eval (u y) (g o)
    rw [show Polynomial.eval₂ (eval₂Hom (RingHom.id ℂ) fun o => eval (u y) (g o)) _ P = 0 from hPProp y hy, mul_zero, ← pow_mul] at h2
    rw [Polynomial.hom_eval₂, show eval _ f = _ from estimates6.eval2_pow_mul_of_isWeightedHomogeneous (RingHom.id ℂ) hf l _]
    refine Eq.trans ?_ h2
    refine congrArg (fun φ => P.eval₂ φ _) (RingHom.ext fun F => (eval_aeval13 _ g F).trans ?_)
    exact congrArg (fun x => eval x F) (funext fun o => estimates6.eval2_pow_mul_of_isWeightedHomogeneous (RingHom.id ℂ) (hg o) l _))
  rw [Polynomial.eval₂_map]
  refine Eq.trans ?_ ((Polynomial.hom_eval₂ _ _ (toCoordinateRing4 Y w u).toRingHom _).symm.trans h1)
  refine congrArg (fun φ => P.eval₂ φ _) (RingHom.ext fun F => ?_)
  exact (comp_aeval_apply _ T.val F).trans (comp_aeval_apply g (toCoordinateRing4 Y w u) F).symm
theorem algebraicIndependent_iff2 {τ : Type} {g : τ → MvPolynomial σ ℂ} (hg : ∀ o, IsWeightedHomogeneous w (g o) 1) :
    (AlgebraicIndependent ℂ fun o => toCoordinateRing4 Y w u (g o)) ↔ IsNondegenerate2 Y fun y o => eval (u y) (g o) := by
  classical
  rw [algebraicIndependent_iff]
  refine ⟨fun h j P hP h0 => h P ?_, fun h p hp => ?_⟩
  · rw [← comp_aeval_apply, cone_hom_eq_zero_iff_of_weightedHom (estimates6.weightedHomogeneous_aeval (w' := 1) hg hP)]
    exact fun y hy => (eval_aeval13 _ g P).trans (h0 y hy)
  · rw [← comp_aeval_apply] at hp
    have h1 := (aeval_component_zero Y w u (w' := 1) hg p).symm.trans (toCoordinateRing_eq_zero_iff.1 hp)
    ext μ
    have h2 := h _ _ (weightedHomogeneousComponent_isWeightedHomogeneous (w := 1) (Finsupp.weight 1 μ) p) fun y hy => by
      rw [← cone_coeff2 Y 1 (fun y o => eval (u y) (g o)) p ⟨y, hy⟩, h1]; rfl
    simpa [coeff_weightedHomogeneousComponent] using congrArg (fun P : MvPolynomial _ ℂ => P.coeff μ) h2

abbrev optionWeights {τ : Type} (k : ℕ) : Option τ → ℕ := fun o => o.elim k fun _ => 1
structure polynomialGrowthLiftSubring {τ : Type} (k n : ℕ) (H : MvPolynomial (Option τ) ℂ) : Prop where
  pos : 0 < n
  hom : IsWeightedHomogeneous (optionWeights k) H (n * k)
  deg : (optionEquivLeft ℂ τ H).natDegree = n
  mon : (optionEquivLeft ℂ τ H).Monic
theorem squareZeroMap {e Δ : ℕ} [IsDomain (CoordinateRing5 Y w u)] (hd : DegreeBound4 Y w u e Δ) (γ : Fin (e + 1) → CoordinateRing5 Y w u) (hγ : AlgebraicIndependent ℂ γ)
    (k : ℕ) (g : Option (Fin (e + 1)) → MvPolynomial σ ℂ) (hg : ∀ o, IsWeightedHomogeneous w (g o) (optionWeights k o))
    (h : ∀ T, approxClosure T → (∀ j, toCoordinateRing4 Y w u (g (some j)) ∈ T) → ∀ x, x ∈ T) : (AlgebraicIndependent ℂ fun j => toCoordinateRing4 Y w u (g (some j))) ∧
      ∃ n ≤ Δ * (e + 1) ^ e, ∃ H, polynomialGrowthLiftSubring k n H ∧ ∀ F, toCoordinateRing4 Y w u (aeval g F) = 0 ↔ H ∣ F := by
  classical
  obtain ⟨hs, H, m1, hHSpec, hHBound⟩ := algebraicIndependent_and_minpoly _ γ hγ h (toCoordinateRing4 Y w u (g none))
  have hZeroIffDvd : ∀ F, toCoordinateRing4 Y w u (aeval g F) = 0 ↔ H ∣ F := fun F => by
    rw [← hHBound, comp_aeval_apply]
    exact Eq.congr_left (congrArg (fun x => aeval x F) (funext fun o => by cases o <;> rfl))
  obtain ⟨F, hFProp, -, f1, f2⟩ := count2 hd k g hg
  refine ⟨hs, _, (Polynomial.natDegree_le_of_dvd (map_dvd (optionEquivLeft ℂ _) ((hZeroIffDvd F).1 (toCoordinateRing_eq_zero_iff.2 f2)))
    ((map_ne_zero_iff _ (optionEquivLeft ℂ _).injective).2 hFProp)).trans ((natDegree_optionEquivLeft ℂ F).le.trans f1), H,
    ⟨hHSpec, ?_, rfl, m1⟩, hZeroIffDvd⟩
  generalize hn : (optionEquivLeft ℂ _ H).natDegree = n
  have h0 := weightedHomogeneousComponent_isWeightedHomogeneous (w := optionWeights k) (n * k) H
  have h1 := (hZeroIffDvd _).1 ((cone_hom_eq_zero_iff_of_weightedHom (estimates6.weightedHomogeneous_aeval hg h0)).2 fun y hy => by
    rw [eval_aeval13, ← cone_coeff2 Y (optionWeights k) (fun y o => eval (u y) (g o)) H ⟨y, hy⟩, ← aeval_component_zero Y w u hg,
      toCoordinateRing_eq_zero_iff.1 ((hZeroIffDvd H).2 dvd_rfl)]
    rfl)
  have h2 : optionEquivLeft ℂ _ (H - weightedHomogeneousComponent (optionWeights k) (n * k) H) = 0 := by
    refine Polynomial.eq_zero_of_dvd_of_degree_lt (map_dvd _ (dvd_rfl.sub h1)) ?_
    rw [Polynomial.degree_eq_natDegree m1.ne_zero, hn, Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    ext μ
    rw [optionEquivLeft_coeff_coeff, coeff_sub, coeff_weightedHomogeneousComponent]
    split_ifs with h3
    · simp
    rw [sub_zero, ← optionEquivLeft_coeff_coeff]
    rcases hm.eq_or_lt with rfl | hm
    · rw [← hn, m1.coeff_natDegree, coeff_one, if_neg]
      · simp
      · rintro rfl
        exact h3 (by simp [Finsupp.weight_eq_sum, Fintype.sum_option])
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hn ▸ hm)]
  rw [sub_eq_zero.1 ((map_eq_zero_iff _ (optionEquivLeft ℂ _).injective).1 h2)]
  exact h0

section
variable {τ : Type} [Fintype τ] {k n : ℕ} {H : MvPolynomial (Option τ) ℂ} (h : polynomialGrowthLiftSubring k n H)
include h
theorem polynomialGrowthLiftSubring.co (m : ℕ) : ((optionEquivLeft ℂ τ H).coeff m).IsHomogeneous ((n - m) * k) := by
  intro μ hμ
  rw [optionEquivLeft_coeff_coeff] at hμ
  have := h.hom hμ
  simp only [Finsupp.weight_eq_sum, Fintype.sum_option, Finsupp.optionElim_apply_none, Finsupp.optionElim_apply_some,
    Option.elim, smul_eq_mul, mul_one, Pi.one_apply] at this ⊢
  rw [Nat.sub_mul]
  omega
omit [Fintype τ] in
theorem polynomialGrowthLiftSubring.top : (∀ μ ∈ H.support, μ none ≤ n) ∧ H.coeff (Finsupp.single none n) = 1 := by
  refine ⟨degreeOf_le_iff.1 ((natDegree_optionEquivLeft ℂ H).symm.trans h.deg).le, ?_⟩
  rw [← optionEquivLeft_coeff_some_coeff_none, Finsupp.single_eq_same]
  conv_lhs => rw [← h.deg, h.mon.coeff_natDegree]
  simp
theorem polynomialGrowthLiftSubring.int {a : A → ℂ} {s : A → τ → ℂ} (h0 : ∀ y ∈ Y, eval (fun o : Option τ => o.elim (a y) (s y)) H = 0) :
    Int Y Set.univ k a s := by
  exact ⟨_, h.mon, fun m => ⟨h.deg.symm ▸ h.co m, fun _ => trivial⟩, fun y hy => (opt (s y) (a y) H).trans (h0 y hy)⟩
theorem polynomialGrowthLiftSubring.scale2 {𝔄 : Type} [CommRing 𝔄] [Algebra ℂ 𝔄] (hK6 : 0 < k) (a : 𝔄) (s : τ → 𝔄)
    (h0 : aeval (fun o : Option τ => o.elim a s) H = 0) : a ^ n ∈ Ideal.span (Set.range s) := by
  rw [← opt, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, h.mon.coeff_natDegree, map_one, one_mul, h.deg] at h0
  rw [eq_neg_of_add_eq_zero_right h0]
  refine neg_mem (sum_mem fun m hm => Ideal.mul_mem_right _ _ (Ideal.Quotient.eq_zero_iff_mem.1 ?_))
  have h1 := estimates6.eval_scale_homogeneous (algebraMap ℂ (𝔄 ⧸ Ideal.span (Set.range s))) (h.co m) 0 0
  rw [zero_pow (Nat.mul_pos (Nat.sub_pos_of_lt (Finset.mem_range.1 hm)) hK6).ne', zero_mul] at h1
  refine (comp_aeval_apply s (Ideal.Quotient.mkₐ ℂ _) _).trans (Eq.trans ?_ h1)
  refine congrArg (fun x => aeval x _) (_root_.funext fun j => ?_)
  exact (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_range_self j))).trans (zero_mul _).symm
theorem polynomialGrowthLiftSubring.eq_C_mul_of_dvd_support_subset {G : MvPolynomial (Option τ) ℂ} (h1 : G.support ⊆ H.support) (h2 : H ∣ G) :
    G = C (G.coeff (Finsupp.single none n)) * H := by
  classical
  refine sub_eq_zero.1 ((map_eq_zero_iff _ (optionEquivLeft ℂ _).injective).1
    (Polynomial.eq_zero_of_dvd_of_degree_lt (map_dvd _ (h2.sub (dvd_mul_left _ _))) ?_))
  rw [Polynomial.degree_eq_natDegree h.mon.ne_zero, h.deg, Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  ext μ
  rw [optionEquivLeft_coeff_coeff, coeff_sub, coeff_C_mul]
  by_cases h3 : μ.optionElim m ∈ H.support
  · have h4 : m = n := le_antisymm (by simpa using h.top.1 _ h3) hm
    rw [mem_support_iff, ← optionEquivLeft_coeff_coeff, h4, ← h.deg, h.mon.coeff_natDegree, coeff_one] at h3
    rw [← (ite_ne_right_iff.1 h3).1, h4, show Finsupp.optionElim n (0 : τ →₀ ℕ) = Finsupp.single none n from
      Finsupp.ext fun o => by cases o <;> simp, h.top.2]
    simp
  · simp [notMem_support_iff.1 h3, notMem_support_iff.1 fun h => h3 (h1 h)]
end

theorem comp {π : Type} [Fintype π] {g : π → MvPolynomial σ ℂ} {d : π → ℕ} (hg : ∀ p, IsWeightedHomogeneous w (g p) (d p))
    {P : MvPolynomial σ ℂ} {N : ℕ} (hP : IsWeightedHomogeneous w P N) (hN : ∀ p, d p ≤ N)
    (h : toCoordinateRing4 Y w u P ∈ Ideal.span (Set.range fun p => toCoordinateRing4 Y w u (g p))) : ∃ a : π → MvPolynomial σ ℂ,
      (∀ p, IsWeightedHomogeneous w (a p) (N - d p)) ∧ ∀ y ∈ Y, eval (u y) P = ∑ p, eval (u y) (a p) * eval (u y) (g p) := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 h
  choose a ha using fun p => cone_hom_surjective (c p)
  refine ⟨fun p => weightedHomogeneousComponent w (N - d p) (a p), fun p =>
    weightedHomogeneousComponent_isWeightedHomogeneous _ _, fun y hy => ?_⟩
  have h1 : toCoordinateRing4 Y w u (∑ p, a p * g p) = toCoordinateRing4 Y w u P := by
    rw [← hc, map_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [map_mul, ha]
  have h2 : (cone2 Y w u (∑ p, a p * g p) ⟨y, hy⟩).coeff N = (cone2 Y w u P ⟨y, hy⟩).coeff N := by
    rw [← sub_eq_zero, ← map_sub, toCoordinateRing_eq_zero_iff, map_sub, sub_eq_zero] at h1
    rw [h1]
  rw [aeval_homogeneous Y w u hP, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow_self, one_mul, map_sum, Finset.sum_apply,
    Polynomial.finsetSum_coeff] at h2
  refine h2.symm.trans (Finset.sum_congr rfl fun p _ => ?_)
  rw [map_mul, Pi.mul_apply, aeval_homogeneous Y w u (hg p), ← mul_assoc, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow',
    if_pos (hN p), cone_coeff2]
theorem exists_finite_valuation_conditions {π α : Type} [Fintype π] {e Δ : ℕ} (hd : DegreeBound4 Y w u e Δ) (g : (α → ℂ) → π → MvPolynomial σ ℂ) (d : π → ℕ)
    (hg : ∀ c p, IsWeightedHomogeneous w (g c p) (d p)) (b : ℕ)
    (hb : ∀ y ∈ Y, ∀ p, ∃ q : MvPolynomial α ℂ, q.totalDegree ≤ b ∧ ∀ c, eval (u y) (g c p) = eval c q) (N : ℕ) (hN : ∀ p, d p ≤ N)
    (c₀ : α → ℂ) (h : ∀ P, IsWeightedHomogeneous w P N → toCoordinateRing4 Y w u P ∈ Ideal.span (Set.range fun p => toCoordinateRing4 Y w u (g c₀ p))) :
    ∃ q : MvPolynomial α ℂ, eval c₀ q ≠ 0 ∧ q.totalDegree ≤ Δ * (N + 1) ^ e * b ∧ ∀ c, eval c q ≠ 0 → ∀ P,
      IsWeightedHomogeneous w P N → toCoordinateRing4 Y w u P ∈ Ideal.span (Set.range fun p => toCoordinateRing4 Y w u (g c p)) := by
  obtain ⟨r, r1, I, ⟨J, hIndexJ⟩, r2⟩ := exists_max_rank_minor_basis (fun (y : Y) (P : {P // IsWeightedHomogeneous w P N}) => eval (u y) P.1) _
    fun r J => hd N r _ fun i => (J i).2
  choose a a1 a2 using fun i => comp (hg c₀) (J i).2 hN (h _ (J i).2)
  choose q hQLe19 complement_mul_add using fun (y : Y) p => hb y y.2 p
  let J' : (α → ℂ) → Fin r → {P // IsWeightedHomogeneous w P N} := fun c i => ⟨∑ p, a i p * g c p,
    IsWeightedHomogeneous.sum _ _ _ fun p _ => Nat.sub_add_cancel (hN p) ▸ (a1 i p).mul (hg c p)⟩
  have e1 : ∀ c, eval c (of fun j i => ∑ p, C (eval (u (I j)) (a i p)) * q (I j) p).det =
      CramerKernelSpan.minorDet3 (fun (y : Y) (P : {P // IsWeightedHomogeneous w P N}) => eval (u y) P.1) I (J' c) := fun c => by
    rw [RingHom.map_det]
    exact congrArg det (Matrix.ext fun j i => by simp [J', complement_mul_add])
  refine ⟨_, (e1 c₀).trans_ne fun h0 => hIndexJ (Eq.trans (congrArg det (Matrix.ext fun j i => ?_)) h0), ?_, fun c hc P hP => ?_⟩
  · simpa [J'] using a2 i _ (I j).2
  · rw [det_apply]
    refine totalDegree_finsetSum_le fun τ _ => (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_card_nsmul _ _ b fun j _ => ?_).trans (by simpa using Nat.mul_le_mul_right b r1)))
    exact totalDegree_finsetSum_le fun p _ => (totalDegree_mul _ _).trans (by simpa using hQLe19 _ _)
  · obtain ⟨x, hx⟩ := r2 _ (e1 c ▸ hc) ⟨P, hP⟩
    have := (cone_hom_eq_zero_iff_of_weightedHom (Y := Y) (u := u) (hP.sub (IsWeightedHomogeneous.sum Finset.univ _ _ fun i _ => (J' c i).2.C_mul (x i)))).2
      fun y hy => by simpa [sub_eq_zero] using hx ⟨y, hy⟩
    rw [map_sub, sub_eq_zero] at this
    simp only [this, J', map_sum, map_mul]
    exact sum_mem fun i _ => Ideal.mul_mem_left _ _ (sum_mem fun p _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨p, rfl⟩))
theorem mem_ideal_of_weightedHomogeneous [Fintype σ] (𝔞 : Ideal (CoordinateRing5 Y w u)) (n N : ℕ) (h : ∀ o, toCoordinateRing4 Y w u (X o) ^ n ∈ 𝔞) (hN : ∑ o, n * w o < N)
    (P : MvPolynomial σ ℂ) (hP : IsWeightedHomogeneous w P N) : toCoordinateRing4 Y w u P ∈ 𝔞 := by
  classical
  rw [P.as_sum, map_sum]
  refine sum_mem fun μ hμ => ?_
  rw [← hP (mem_support_iff.1 hμ), Finsupp.weight_eq_sum] at hN
  obtain ⟨o, -, ho⟩ := Finset.exists_lt_of_sum_lt hN
  rw [monomial_eq, Finsupp.prod_pow, map_mul, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ o), map_pow]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_pow_mem _ (h o) (Nat.lt_of_mul_lt_mul_right ho).le))
theorem subalgebra_eq_top_of_generators [Fintype σ] [IsDomain (CoordinateRing5 Y 1 u)] {π : Type} [Fintype π] {g : π → MvPolynomial σ ℂ}
    (hg : ∀ p, IsWeightedHomogeneous 1 (g p) 1) (N : ℕ) (h : ∀ P, IsWeightedHomogeneous 1 P (N + 1) →
      toCoordinateRing4 Y 1 u P ∈ Ideal.span (Set.range fun p => toCoordinateRing4 Y 1 u (g p))) (T : Subalgebra ℂ (CoordinateRing5 Y 1 u)) (hT : approxClosure T)
    (hs : ∀ p, toCoordinateRing4 Y 1 u (g p) ∈ T) : ∀ x, x ∈ T := by
  refine gen T fun o => ?_
  by_cases hImageZero : toCoordinateRing4 Y 1 u (X o) = 0
  · exact hImageZero ▸ T.zero_mem
  refine mem_of_mul_mem_span T hT ((homogeneousSubmodule σ ℂ N).map (toCoordinateRing4 Y 1 u).toLinearMap) ((homogeneousSubmodule_fg σ ℂ N).map _)
    ⟨_, ⟨X o ^ N, isHomogeneous_X_pow o N, map_pow (toCoordinateRing4 Y 1 u) _ _⟩, pow_ne_zero N hImageZero⟩ _ hs _ ?_
  rintro _ ⟨P, hP, rfl⟩
  have h1 : IsWeightedHomogeneous 1 (P * X o) (N + 1) := IsWeightedHomogeneous.mul hP (isWeightedHomogeneous_X ℂ 1 o)
  obtain ⟨a, a1, a2⟩ := comp hg h1 (fun _ => by omega) (h _ h1)
  have := (cone_hom_eq_zero_iff_of_weightedHom (Y := Y) (u := u) (h1.sub (IsWeightedHomogeneous.sum Finset.univ _ _ fun p _ => (a1 p).mul (hg p)))).2
    fun y hy => by rw [map_sub, a2 y hy]; simp
  simp only [map_sub, sub_eq_zero, map_mul, map_sum] at this
  exact ⟨fun p => toCoordinateRing4 Y 1 u (a p), fun p => ⟨a p, a1 p, rfl⟩, this⟩

end PureShimura2.ModelValuationsAndHeights.A
