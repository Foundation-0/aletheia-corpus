/- Reading edition
Proves that ring maps agreeing on invariants differ by a group element, that jets of
invariant functions are determined by coordinate jets, have algebraic coefficients, and
transform equivariantly under compatible automorphisms.
-/

import P.PureShimura.M.ModelReductionAndFrobeniusLiftSpecs
import P.PureShimura.E.EtaleLocalizationKillsDerivations
import P.Siegel.T.ThetaLevelShiftsAndGaloisDescent
import P.AdditionalResults.C.ComplexEmbeddingsAndIndependentTuples
import P.Siegel.C.ComplexAutomorphismToolkit
import P.Siegel.I.IntegralHullHeightBounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.Lattice3.P
open MvPowerSeries PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.MatrixGroup.AuxiliaryBounds.termModel PureShimura2.ModPFrobenius PureShimura2.ModPFrobenius.P PureShimura2.AsympMonotone.T
variable {T : AuxiliaryBounds} {m : T.termModel} {V : ValuationSubring ℂ} {p : ℕ} {A : Subgroup T.G} {x : T.X} {I : LayeredIndex m} {τ : ExponentVector T}

theorem affineLineGrading (h : logT m A) : m.logT A := ⟨h.1, h.2.1, h.2.2⟩
theorem of_model (h : m.logT A) : logT m A := ⟨h.op, h.le, h.norm2⟩
theorem mem_invariants_of_le {B : Subgroup T.G} (h : A ≤ B) {f : T.R} (a : f ∈ T.fixedPoints B) : f ∈ T.fixedPoints A := fun g k => a g (h k)
theorem mem_of_le4 {B : Subgroup T.G} (h : A ≤ B) {f : T.R} (a : f ∈ m.B V B) : f ∈ m.B V A := m.mem_integral_iff.2 ((m.mem_integral_iff.1 a).imp_left (mem_invariants_of_le h))
theorem exists_conjugate_of_agree_on_invariants (l : m.logT A) {B : Subgroup T.G} (le : B ≤ m.Γ) {k : Type} [CommRing k] [IsDomain k] (φ ψ : m.B V A →+* k)
    (h : ∀ b : m.B V A, b.1 ∈ T.fixedPoints B → ψ b = φ b) : ∃ g, ∃ a : g ∈ B, ∀ b, ψ b = φ ⟨_, l.diagonal_equalizer_stable V (le a) b.2⟩ := by
  letI := l.instGroup; letI := l.act2 V; haveI := m.levelQuotient_finite l.op; haveI := l.norm2
  obtain ⟨⟨_, g, a, rfl⟩, e⟩ := AsympMonotone.T.conj (G := (B.subgroupOf m.Γ).map (QuotientGroup.mk' (A.subgroupOf m.Γ))) (.id _) φ ψ
    (by rintro _ rfl; simp) fun b k => ⟨b, rfl, h b fun g a => congrArg Subtype.val (k ⟨_, ⟨g, le a⟩, a, rfl⟩)⟩
  exact ⟨g, a, e⟩
theorem reduction_holds : LinearLeafMapIntoTarget := fun T m A o => ⟨fun L _ _ a b B le h => by
  obtain ⟨A', i, l⟩ := m.exists_normal_level_subgroup o
  obtain ⟨g, r, e⟩ := exists_conjugate_of_agree_on_invariants (V := ⊤) l le (b.comp (Subring.subtype _)) (a.comp (Subring.subtype _)) fun f => h f.1
  exact ⟨g, r, fun f k => e ⟨f, mem_B_top_of_invariant (mem_invariants_of_le i k)⟩⟩, fun a ⟨c, k, n⟩ => by
  obtain ⟨x, e⟩ := m.exists_point4 (IsTrivialOn (A ⊓ m.Γ)).val (a.comp (Subalgebra.val _)) ((T.up A o).2.1 _ m.op.1) (fun s => s.2)
    (fun s z => (congrArg a z).trans (map_zero a)) (fun i => ⟨_, fun g r => m.z_mem_invariants i g r.2⟩) (fun _ => rfl)
    ⟨c, k, (m.map_monomial_ne_zero_iff a.toRingHom).1 n⟩
  exact ⟨x, fun f r => e ⟨f, mem_invariants_of_le inf_le_left r⟩⟩⟩
theorem exists_ev_ne_zero2 (h : IsGoodPoint4 m V x I τ) : ∃ c ∈ m.χ, T.ev x (logHeight2 m c I) ≠ 0 := h.2.1.imp fun _ a => ⟨a.1, fun z => by simpa [z] using a.2⟩
theorem jet_eq_of_coordinates_agree (G : TaggedIndex m V p) {c} (hc : c ∈ m.χ) (h : T.ev x (logHeight2 m c I) ≠ 0) (o : A ∈ T.Op) (le : A ≤ m.Γ) {σ : Type}
    (τ τ' : T.R →ₐ[AlgNumbers] MvPowerSeries σ ℂ) (a : ∀ f, constantCoeff (τ f) = T.ev x f)
    (a' : ∀ f ∈ T.fixedPoints A, constantCoeff (τ' f) = T.ev x f) (e : ∀ b, τ' (m.z (I b)) = τ (m.z (I b))) : ∀ f ∈ T.fixedPoints A, τ' f = τ f := by
  let := Module.compHom ℂ ((T.ev x : T.R →+* ℂ).comp (m.A V ⊤).subtype)
  have b' : ∀ f : m.A V ⊤, constantCoeff (τ' f) = T.ev x f := fun f => a' _ (mem_invariants_of_le le (m.mem_invariants_of_mem_A f.2))
  have k : ∀ μ (f : m.A V ⊤), coeff μ (τ f - τ' f) = 0 := fun μ => by
    induction μ using WellFoundedLT.induction with
    | ind μ ih =>
      have z : ∀ f : m.A V ⊤, constantCoeff (τ f - τ' f) = 0 := fun f => by rw [map_sub, a, b', sub_self]
      obtain rfl | hMuNe4 := eq_or_ne μ 0
      · exact z
      intro f
      obtain ⟨N, q⟩ := (parameterCoord T m V p G c hc I ℂ).2 (.mk' (fun f => coeff μ (τ f - τ' f)) fun f g => by
        rw [Subring.coe_add, map_add, map_add, add_sub_add_comm, map_add]) (fun f g => by
          have hMulDiffG := computable_nat_mul ⊥ (τ f) (τ g - τ' g) hMuNe4 fun _ _ ν l => by rw [ih ν l, mul_zero]; rfl
          have hMulDiffF := computable_nat_mul ⊥ (τ' g) (τ f - τ' f) hMuNe4 fun _ _ ν l => by rw [ih ν l, mul_zero]; rfl
          rw [z, zero_mul, sub_zero, AddSubgroup.mem_bot, sub_eq_zero] at hMulDiffG hMulDiffF
          change coeff μ (τ (f.1 * g.1) - τ' (f.1 * g.1)) = T.ev x f * coeff μ _ + T.ev x g * coeff μ _
          rw [← a, ← b', ← hMulDiffG, ← hMulDiffF, ← map_add, map_mul, map_mul]
          exact congrArg _ (by ring)) (by
            rintro ⟨_, r⟩ (⟨b, -, rfl⟩ | ⟨b, rfl⟩)
            exacts [by simp, by simp [e]]) f ⟨_, monomial_mem3 G c I⟩ rfl
      exact (mul_eq_zero.1 q).resolve_left (by simpa using fun z => absurd z h)
  haveI := NoZeroDivisors.to_isDomain (MvPowerSeries σ ℂ)
  obtain ⟨g, r, q⟩ := (reduction_holds T m A o).1 _ (τ').toRingHom (τ).toRingHom _ le_rfl fun f s => Algebra.adjoin_le
    (S := AlgHom.equalizer τ' τ) (Set.range_subset_iff.2 fun i => (sub_eq_zero.1 (MvPowerSeries.ext fun μ => k μ ⟨_, m.z_mem2 V i⟩)).symm)
    ((m.full f).1 s)
  have i := A.inv_mem_iff.1 (m.mem_of_ev_invariant (x := x) o le (inv_mem r) fun f s => by
    rw [← ev_rho, ← a, ← a' f s]; exact (congrArg constantCoeff (q f s)).symm)
  exact fun f s => (q f s).trans (congrArg τ (s g i))
theorem jet_reconstruction_holds : jetRowReconstruction := fun _ _ _ _ G _ _ _ τ o le h τ' a e => let ⟨_, k, n⟩ := exists_ev_ne_zero2 h; jet_eq_of_coordinates_agree G k n o le τ τ' h.2.2.1 a e
theorem algebraic_image_of_ringEquiv {σ : ℂ ≃+* ℂ} {Ψ : T.R ≃+* T.R} (h : ∀ (a : AlgNumbers) x, T.ev x (Ψ (algebraMap AlgNumbers _ a)) = σ a) (a : AlgNumbers) :
    ∃ b : AlgNumbers, b.1 = σ a ∧ Ψ (algebraMap AlgNumbers _ a) = algebraMap AlgNumbers _ b :=
  ⟨⟨σ a, mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 a.2).algHom (σ : ℂ →+* ℂ).toRatAlgHom)⟩, rfl,
    eq_of_agree_on_eigenvectors fun x => by rw [h, AlgHom.commutes]; rfl⟩
theorem algebraMap_eq_C6 {σ : Type} (a : AlgNumbers) : algebraMap AlgNumbers (MvPowerSeries σ ℂ) a = C a.1 := rfl
theorem slotDegree (G : TaggedIndex m V p) (c : IsGoodPoint4 m V x I τ) (o : A ∈ T.Op) (le : A ≤ m.Γ) {σ : ℂ ≃+* ℂ} {Ψ : T.R ≃+* T.R}
    (h : ∀ (a : AlgNumbers) x, T.ev x (Ψ (algebraMap AlgNumbers _ a)) = σ a) (z : ∀ i, Ψ (m.z i) = m.z i) (v : T.SingleStepContraction σ Ψ A x x) :
    ∀ f ∈ T.fixedPoints A, τ (Ψ f) = map (σ : ℂ →+* ℂ) (τ f) := fun f r => by
  have := jet_reconstruction_holds T m V p G A x I τ o le c ⟨(map (σ.symm : ℂ →+* ℂ)).comp ((τ).toRingHom.comp Ψ.toRingHom), fun a => by
      obtain ⟨b, e, e'⟩ := algebraic_image_of_ringEquiv h a
      change map (σ.symm : ℂ →+* ℂ) (τ (Ψ (algebraMap AlgNumbers _ a))) = _
      rw [e', AlgHom.commutes, algebraMap_eq_C6, algebraMap_eq_C6, map_C, e]
      exact congrArg C (σ.symm_apply_apply _)⟩
    (fun f r => show σ.symm (constantCoeff (τ (Ψ f))) = _ by rw [c.2.2.1, v f r, σ.symm_apply_apply]) (fun b => by
      have := v _ (mem_invariants_of_le le (m.z_mem_invariants (I b)))
      change map (σ.symm : ℂ →+* ℂ) (τ (Ψ (m.z (I b)))) = _
      rw [z] at this ⊢
      rw [c.2.2.2, map_add, map_C, map_X]
      exact congrArg (C · + _) (σ.symm_apply_eq.2 this)) f r
  rw [← this]
  exact MvPowerSeries.ext fun μ => (σ.apply_symm_apply _).symm
theorem coeff_jet_algebraic (G : TaggedIndex m V p) (c : IsGoodPoint4 m V x I τ) (r : m.CoordinatesIn AlgNumbers x) (f : T.R) (a) : coeff a (τ f) ∈ AlgNumbers := by
  obtain ⟨A, l, h⟩ := m.level_bound fun _ : Unit => f
  refine Siegel2.IsKeyConsistent.mem_of_fixed_by_automorphisms5 (Siegel2.F.complex_automorphism_toolkit Siegel2.F.complex_extensions_and_independence) (K := AlgNumbers.toSubfield)
    ((Algebraic.countable ℚ ℂ).mono fun a => mem_algebraicClosure_iff.1).to_subtype fun σ k => ?_
  exact (congrArg (coeff a) (slotDegree G c l.op l.le (σ := σ) (Ψ := .refl _) (fun a x => ((T.ev x).commutes a).trans (k _ a.2).symm)
    (fun _ => rfl) (fun f _ => (k _ (mem_algebraicClosure_iff.2 (isAlgebraic_ev r f))).symm) f (h ()))).symm
theorem jet_algebraic_and_equivariant_holds : expansion_coeff_algebraic_and_equivariant := fun _ _ _ _ G _ _ _ c => ⟨coeff_jet_algebraic G c, fun _ _ _ o le s => slotDegree G c o le s.1⟩
theorem eq_sum_homogeneous_parts (f : T.R) : f = ∑ j ∈ Finset.range ((T.indicatorWeight f).natDegree + 1), (T.indicatorWeight f).coeff j :=
  (torusCoaction_eval_one f).symm.trans (by simp [Polynomial.eval_eq_sum_range])
theorem integral_subring_characterization_holds : integral_closure_graded_description := fun _ m _ _ ⟨_, _, _, _, _, h⟩ => ⟨le_antisymm (fun _ a => h.inv2 (m.mem_integral_iff.1 a).1 (m.mem_integral_iff.1 a).2) (m.A_top_le_B le_rfl),
  fun _ f => ⟨m.mem_integral_iff, fun a => ⟨_, _, fun j => ⟨coeff_torusCoaction_homogeneous f j, coeff_torusConjugate_mem_B a j⟩, eq_sum_homogeneous_parts f⟩⟩⟩
theorem finite_family_lemma : stabilizer_fixed_algebraic_over_generators := by
  intro T m E f fin h
  haveI := fin.to_subtype
  obtain ⟨A, l, k⟩ := m.level_bound fun o : Option E => o.elim f (·.1)
  haveI : CharZero T.Ω := charZero_of_injective_ringHom iota_injective
  have a : ∀ b ∈ m.A ⊤ ⊤, T.ι b ∈ HasCompatibleGaloisLift T ⊤ (.range m.z ∪ E) := m.aLeM (S := (HasCompatibleGaloisLift T ⊤ _).toSubring.comap T.ι)
    (fun c _ => Subfield.subset_closure ⟨_, .inl ⟨c, ⟨trivial, trivial⟩, rfl⟩, rfl⟩) fun i => Subfield.subset_closure ⟨_, .inr (.inl ⟨i, rfl⟩), rfl⟩
  have b : ∀ e ∈ E, T.ι e ∈ HasCompatibleGaloisLift T ⊤ (.range m.z ∪ E) := fun e r => Subfield.subset_closure ⟨_, .inr (.inr r), rfl⟩
  generalize HasCompatibleGaloisLift T ⊤ (.range m.z ∪ E) = L at a b ⊢
  have i : ∀ f, IsAlgebraic L (T.ι f) := fun f => IsIntegral.isAlgebraic ((Siegel2.FrobeniusProjectiveFiltration.mem_all_valuation_iff_integral (algebraMap L T.Ω)).2 fun O c =>
    m.mem_of_isIntegral T.ι O (fun y r => c ⟨_, a y r⟩) (m.isIntegral_over_A_top f))
  haveI : Algebra.IsAlgebraic L T.Ω := ⟨fun y => by
    obtain ⟨u, v, -, rfl⟩ := IsFractionRing.div_surjective (A := T.R) y
    exact div_eq_mul_inv (T.ι u) _ ▸ (i u).mul (i v).inv⟩
  haveI : IsAlgClosure L (AlgebraicClosure T.Ω) := ⟨inferInstance, Algebra.IsAlgebraic.trans L T.Ω _⟩
  let j := algebraMap T.Ω (AlgebraicClosure T.Ω)
  obtain ⟨y, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) (j (T.ι f))).2 fun s => by
    obtain ⟨g, r, q⟩ := (reduction_holds T m A l.op).1 _ (s.toRingEquiv.toRingHom.comp (j.comp T.ι)) (j.comp T.ι) _ le_rfl fun y r =>
      s.commutes ⟨_, a y (m.mem_top_of_mem r)⟩
    exact (q f (k none)).trans (congrArg _ (h g r fun e t => iota_injective (j.injective ((q e (k (some ⟨e, t⟩))).symm.trans (s.commutes ⟨_, b e t⟩)))))
  exact (j.injective e : y.1 = _) ▸ y.2

end PureShimura2.Lattice3.P
