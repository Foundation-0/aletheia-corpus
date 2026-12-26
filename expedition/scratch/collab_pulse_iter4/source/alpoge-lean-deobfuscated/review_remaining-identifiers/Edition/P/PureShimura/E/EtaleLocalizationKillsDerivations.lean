/- Reading edition
Shows derivation-like additive maps vanishing on a subring are annihilated by a power of
an element whose localization makes the extension étale, and records membership of chart
Jacobians in the coordinate algebra.
-/

import P.PureShimura.V.ValuedFieldChartsAndDerivationBounds
import P.PureShimura.E.EtaleInvariantRingReduction

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.ModPFrobenius.P
open MvPowerSeries PureShimura2.MatrixGroup
open PureShimura2.MatrixGroup.AuxiliaryBounds hiding X ext

theorem exists_poly_derivation_extends {A B M : Type} [CommRing A] [CommRing B] [AddCommGroup M] [Module B M] (f : A →+* B) (a : B)
    (h : ((algebraMap B (Localization.Away a)).comp f).FormallyUnramified) (δ : B →+ M)
    (l : ∀ x y, δ (x * y) = x • δ y + y • δ x) (z : ∀ x, δ (f x) = 0) (b : B) : ∃ N : ℕ, a ^ N • δ b = 0 := by
  let := f.toAlgebra
  let := Module.compHom M f
  have : IsScalarTower A B M := ⟨fun x y m => mul_smul (f x) y m⟩
  have : Algebra.FormallyUnramified A (Localization.Away a) := RingHom.formallyUnramified_algebraMap.1 (by
    rw [IsScalarTower.algebraMap_eq A B]; exact h)
  let D : Derivation A B M := .mk' { δ with map_smul' := fun x y => (l (f x) y).trans (by rw [z, smul_zero, add_zero]; rfl) } l
  obtain ⟨⟨_, N, rfl⟩, e⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers a)
    (KaehlerDifferential.map A A B (Localization.Away a))).1 (Subsingleton.elim
      (KaehlerDifferential.map A A B (Localization.Away a) (KaehlerDifferential.D A B b)) 0)
  have := congrArg D.liftKaehlerDifferential (show a ^ N • KaehlerDifferential.D A B b = 0 from e)
  rw [map_smul, Derivation.liftKaehlerDifferential_comp_D, map_zero] at this
  exact ⟨N, this⟩

theorem pow_smul_derivation_eq_zero_of_etale {B M : Type} [CommRing B] [AddCommGroup M] [Module B M] {S S' : Subring B} (le : S ≤ S') (a : S)
    (h : (Localization.awayMap (Subring.inclusion le) a).Etale) (δ : B →+ M) (l : ∀ x y, δ (x * y) = x • δ y + y • δ x)
    (z : ∀ ⦃x⦄, x ∈ S → δ x = 0) {b : B} (hb : b ∈ S') : ∃ N : ℕ, a.1 ^ N • δ b = 0 :=
  exists_poly_derivation_extends (Subring.inclusion le) (Subring.inclusion le a) (by
    have := RingHom.FormallyUnramified.stableUnderComposition (algebraMap S _) _
      (RingHom.formallyUnramified_algebraMap.2 inferInstance) h.formallyUnramified
    rwa [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_comp] at this)
    (δ.comp S'.subtype.toAddMonoidHom) (fun a b => l a b) (fun a => z a.2) ⟨b, hb⟩

def derivationKernelSubring {B M : Type} [CommRing B] [AddCommGroup M] [Module B M] (δ : B →+ M) (l : ∀ x y, δ (x * y) = x • δ y + y • δ x) :
    Subring B := { δ.ker with
  mul_mem' := fun {a b} (x : δ a = 0) (y : δ b = 0) => show δ _ = 0 by rw [l, x, y, smul_zero, smul_zero, add_zero]
  one_mem' := by simpa using l 1 1 }

variable {T : AuxiliaryBounds} {m : T.termModel} {V : ValuationSubring ℂ} {p : ℕ} {c : m.κ →₀ ℕ} {I : LayeredIndex m}
theorem algebraMap_eq_C7 {σ : Type} (a : AlgNumbers) : algebraMap AlgNumbers (MvPowerSeries σ ℂ) a = C a.1 := rfl
theorem jacobian_mem_coordAlgebra (G : TaggedIndex m V p) (I : LayeredIndex m) : m.J I ∈ m.A V ⊤ := G.2.elim fun _ ⟨_, _, h⟩ => m.A_le_A_top (h.2.gen.1 I)
theorem monomial_mem3 (G : TaggedIndex m V p) (c : m.κ →₀ ℕ) (I : LayeredIndex m) : logHeight2 m c I ∈ m.A V ⊤ :=
  mul_mem (m.monomial_mem2 V c) (mul_mem (m.z_mem2 V _) (jacobian_mem_coordAlgebra G I))

theorem parameterCoord : UniformConstantsImplication := by
  intro T m V p G c hc I M _
  have hm := monomial_mem3 G c I
  obtain ⟨-, K, π, s, -, g⟩ := G
  refine (and_iff_right_of_imp fun H => ?_).2 fun δ l z f h e => exists_poly_derivation_extends _ h (g.intervalProjection2 ⊤ le_top c hc I h (m.constantLift_le_coordRing V)
    (fun b => ⟨_, m.z_mem2 V (I b)⟩) e fun _ => rfl).formallyUnramified δ l (fun P => ?_) f
  · intro _ δ l hDeltaCondition hDeltaBound f
    choose N hN using fun i => @H (Module.compHom M (m.A V ⊤).subtype) (δ.comp (m.A V ⊤).subtype.toAddMonoidHom) (fun a b => l a b) (by
      rintro ⟨_, _⟩ (⟨a, -, rfl⟩ | ⟨b, rfl⟩)
      exacts [hDeltaCondition a, hDeltaBound b]) ⟨_, m.z_mem2 V i⟩ ⟨_, hm⟩ rfl
    let δ' := (DistribSMul.toAddMonoidHom M (logHeight2 m c I ^ ∑ i, N i)).comp δ
    have l' : ∀ x y, δ' (x * y) = x • δ' y + y • δ' x := fun x y => by simp [δ', l, smul_comm x, smul_comm y]
    have k : m.A ⊤ ⊤ ≤ derivationKernelSubring δ' l' := m.aLeM (fun a _ => show logHeight2 m c I ^ (∑ i, N i) • δ (algebraMap AlgNumbers T.R a) = 0 by
      rw [hDeltaCondition, smul_zero]) fun i => by
      obtain ⟨j, e⟩ := Nat.exists_eq_add_of_le' (Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      change logHeight2 m c I ^ (∑ i, N i) • δ (m.z i) = 0
      rw [e, pow_add, mul_smul, show logHeight2 m c I ^ N i • δ (m.z i) = 0 from hN i, smul_zero]
    obtain ⟨A, a1, a2⟩ := m.level_bound fun _ : Unit => f
    obtain ⟨le, intervalProjection2⟩ := a1.etale_chart_of_tame_assumption
    obtain ⟨n, e⟩ := pow_smul_derivation_eq_zero_of_etale le ⟨_, m.monomial_mem2 ⊤ c⟩ (intervalProjection2 c hc _ rfl).1 δ' l' k (termModel.mem_B_top_of_invariant (a2 ()))
    refine ⟨n + ∑ i, N i, ?_⟩
    rw [pow_add, mul_smul, show logHeight2 m c I ^ n = (m.z (I 0) * m.J I) ^ n * m.generatorMonomial c ^ n by rw [logHeight2, mul_pow, mul_comm], mul_smul]
    exact smul_eq_zero_of_right _ e
  · change _ ∈ derivationKernelSubring δ l
    induction P using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.eval₂Hom_C]; exact z _ (.inl a.2)
    | add P Q a b => rw [map_add]; exact add_mem a b
    | mul_X P i a => rw [map_mul, MvPolynomial.eval₂Hom_X']; exact mul_mem a (z _ (.inr ⟨i, rfl⟩))

theorem computable_nat_mul {σ S : Type} [CommRing S] (W : AddSubgroup S) (F G : MvPowerSeries σ S) {a : σ →₀ ℕ} (a0 : a ≠ 0)
    (h : ∀ b < a, ∀ c < a, coeff b F * coeff c G ∈ W) :
    coeff a (F * G) - constantCoeff F * coeff a G - constantCoeff G * coeff a F ∈ W := by
  classical
  rw [coeff_mul, ← Finset.sum_sdiff (s₁ := {(0, a), (a, 0)}) (by simp [Finset.insert_subset_iff]), Finset.sum_pair (by simp [a0]),
    coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, mul_comm (coeff a F), sub_sub, add_sub_cancel_right]
  refine sum_mem fun ⟨b, c⟩ e => ?_
  simp only [Finset.mem_sdiff, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, not_or] at e
  obtain ⟨rfl, e1, e2⟩ := e
  exact h b (lt_add_of_pos_right b (pos_iff_ne_zero.2 fun z => e2 (by simp [z]))) c
    (lt_add_of_pos_left c (pos_iff_ne_zero.2 fun z => e1 (by simp [z])))

theorem jet_row_reconstruction_of_inputs (G : TaggedIndex m V p) (hc : c ∈ m.χ) {x : T.X} (h : T.ev x (logHeight2 m c I) ≠ 0) {σ : Type}
    (τ τ' : T.R →ₐ[AlgNumbers] MvPowerSeries σ ℂ) (a : ∀ f, constantCoeff (τ f) = T.ev x f) (a' : ∀ f, constantCoeff (τ' f) = T.ev x f)
    (e : ∀ b, τ (m.z (I b)) = τ' (m.z (I b))) (f : T.R) : τ f = τ' f := by
  let := Module.compHom ℂ (T.ev x : T.R →+* ℂ)
  suffices ∀ μ f, coeff μ (τ f - τ' f) = 0 from sub_eq_zero.1 (MvPowerSeries.ext fun μ => this μ f)
  intro μ
  induction μ using WellFoundedLT.induction with
  | ind μ ih =>
    have z : ∀ f, constantCoeff (τ f - τ' f) = 0 := fun f => by rw [map_sub, a, a', sub_self]
    obtain rfl | hMuNe4 := eq_or_ne μ 0
    · exact z
    intro f
    obtain ⟨N, q⟩ := (parameterCoord T m V p G c hc I ℂ).1 (.mk' (fun f => coeff μ (τ f - τ' f)) fun f g => by
      rw [map_add, map_add, add_sub_add_comm, map_add]) (fun f g => by
        have hMulDiffG := computable_nat_mul ⊥ (τ f) (τ g - τ' g) hMuNe4 fun _ _ ν l => by rw [ih ν l, mul_zero]; rfl
        have hMulDiffF := computable_nat_mul ⊥ (τ' g) (τ f - τ' f) hMuNe4 fun _ _ ν l => by rw [ih ν l, mul_zero]; rfl
        rw [z, zero_mul, sub_zero, AddSubgroup.mem_bot, sub_eq_zero] at hMulDiffG hMulDiffF
        change coeff μ (τ (f * g) - τ' (f * g)) = T.ev x f * coeff μ (τ g - τ' g) + T.ev x g * coeff μ (τ f - τ' f)
        rw [← a, ← a', ← hMulDiffG, ← hMulDiffF, ← map_add, map_mul, map_mul]
        exact congrArg _ (by ring)) (fun b => by simp) (fun b => by simp [e]) f
    exact (mul_eq_zero.1 q).resolve_left (by simpa using fun z => absurd z h)

theorem sub2 : DensePeriodSubspaceIsTop := by
  intro T m V p G c hc x I τ h t r σ a f
  have z : ∀ b, constantCoeff (σ (m.z (I b)) - C (T.ev x (m.z (I b)))) = 0 := fun b => by simp [a]
  have s := hasSubst_of_constantCoeff_zero z
  have k : ∀ y : ℂ, substAlgHom s (C y) = C y := (substAlgHom s).commutes
  rw [← coe_substAlgHom s]
  refine jet_row_reconstruction_of_inputs G hc h σ (((substAlgHom s).restrictScalars AlgNumbers).comp τ) a (fun f => ?_) (fun b => ?_) f
  · change constantCoeff (substAlgHom s (τ f)) = _
    rw [← sub_add_cancel (τ f) (C (T.ev x f)), map_add, map_add, k, coe_substAlgHom,
      constantCoeff_subst_eq_zero s z (by simp [t.1]), zero_add, constantCoeff_C]
  · change _ = substAlgHom s (τ _)
    rw [t.2, map_add, k, substAlgHom_X, add_sub_cancel]

end PureShimura2.ModPFrobenius.P
