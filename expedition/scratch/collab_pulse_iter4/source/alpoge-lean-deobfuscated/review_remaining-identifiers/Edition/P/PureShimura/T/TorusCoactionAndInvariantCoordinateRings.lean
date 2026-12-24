/- Reading edition
Builds a torus coaction on a function ring, proves homogeneity properties, defines
coordinate and integral subrings with group invariants, and constructs finite normal level
subgroups acting on them.
-/

import P.PureShimura.M.ModularFieldTheoryFramework
import P.PureShimura.V.ValuationSubringBasics
import P.PureShimura.G.GaloisActionEtaleLocalization

set_option autoImplicit false
noncomputable section
namespace PureShimura2.MatrixGroup.AuxiliaryBounds
open Polynomial PureShimura2.AsympMonotone.T
variable {T : AuxiliaryBounds} {f : T.R} {g : T.G} {j : ℕ} {A : Subgroup T.G}

instance : CharZero T.R := charZero_of_injective_algebraMap (algebraMap AlgNumbers T.R).injective
theorem iota_injective : Function.Injective T.ι := IsFractionRing.injective _ _
instance : CharZero T.Ω := charZero_of_injective_algebraMap (R := T.R) iota_injective
instance : IsAlgClosed AlgNumbers := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
theorem nonempty_algHom_complex (L : Type) [Field L] [Algebra AlgNumbers L] [Algebra.IsIntegral AlgNumbers L] : Nonempty (L →ₐ[AlgNumbers] ℂ) := ⟨IsAlgClosed.lift⟩
theorem eq_zero_of_ev (h : ∀ x, T.ev x f = 0) : f = 0 := by_contra fun n =>
  (T.ind {f} (LinearIndepOn.singleton n)).ne_zero rfl (funext h)
theorem eq_of_agree_on_eigenvectors {f' : T.R} (h : ∀ x, T.ev x f = T.ev x f') : f = f' := sub_eq_zero.1 (eq_zero_of_ev fun x => by rw [map_sub, h, sub_self])
theorem ev_rho (g : T.G) (x : T.X) (f : T.R) : T.ev x (T.ρ g f) = T.ev (g⁻¹ • x) f := by rw [← T.ev_smul_action g f (g⁻¹ • x), smul_inv_smul]
theorem rho_mul_apply (g g' : T.G) (f : T.R) : T.ρ (g * g') f = T.ρ g (T.ρ g' f) := by rw [map_mul]; rfl
theorem rho_rho_inv (g : T.G) (f : T.R) : T.ρ g (T.ρ g⁻¹ f) = f := by rw [← rho_mul_apply, mul_inv_cancel, map_one]; rfl
theorem ext_iota (Φ : T.R ≃+* T.R) (f : T.R) : T.ext Φ (T.ι f) = T.ι (Φ f) := IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _
theorem homogeneous_rho (h : T.extendedDegree j f) : T.extendedDegree j (T.ρ g f) := fun s x => by simp only [ev_rho, T.stabilizer_proj_eq_of_cond_indep]; exact h s _
theorem degree_mul4 {f' : T.R} {j' : ℕ} (h : T.extendedDegree j f) (h' : T.extendedDegree j' f') : T.extendedDegree (j + j') (f * f') := fun s x => by
  simp only [map_mul, h s x, h' s x]; ring
theorem extended_degree_pow (h : T.extendedDegree j f) (n : ℕ) : T.extendedDegree (j * n) (f ^ n) := fun s x => by simp only [map_pow, h s x]; ring
theorem homogeneous_algebraMap (c : AlgNumbers) : T.extendedDegree 0 (algebraMap AlgNumbers T.R c) := fun s x => by simp
theorem eq_of_eval_units {P Q : T.R[X]} (h : ∀ x (s : ℂˣ), P.eval₂ (T.ev x : T.R →+* ℂ) s.1 = Q.eval₂ (T.ev x : T.R →+* ℂ) s.1) : P = Q :=
  Polynomial.ext fun n => eq_of_agree_on_eigenvectors fun x => by
    have := eq_of_infinite_eval_eq (P.map (T.ev x : T.R →+* ℂ)) (Q.map _) ((Set.finite_singleton 0).infinite_compl.mono
      fun s (z : s ≠ 0) => (eval_map _ _).trans ((h x (.mk0 s z)).trans (eval_map _ _).symm))
    simpa using congrArg (coeff · n) this
theorem exists_torus_coaction (T : AuxiliaryBounds) : ∃ γ : T.R →ₐ[AlgNumbers] T.R[X], ∀ f x (s : ℂˣ), (γ f).eval₂ (T.ev x : T.R →+* ℂ) s.1 = T.ev (s • x) f := by
  have : ∀ f, ∃ P : T.R[X], ∀ x (s : ℂˣ), P.eval₂ (T.ev x : T.R →+* ℂ) s.1 = T.ev (s • x) f := fun f => by
    obtain ⟨N, g, a, rfl⟩ := T.inducedMap f
    exact ⟨∑ j ∈ Finset.range N, monomial j (g j), fun x s => by
      simp only [eval₂_finset_sum, eval₂_monomial, map_sum, fun j => a j s x, mul_comm]; rfl⟩
  choose γ e using this
  exact ⟨⟨⟨⟨⟨γ, eq_of_eval_units fun x s => by simp [e]⟩, fun a b => eq_of_eval_units fun x s => by simp [e]⟩, eq_of_eval_units fun x s => by simp [e],
    fun a b => eq_of_eval_units fun x s => by simp [e]⟩, fun c => eq_of_eval_units fun x s => by simp [e]⟩, e⟩
def indicatorWeight (T : AuxiliaryBounds) : T.R →ₐ[AlgNumbers] T.R[X] := (exists_torus_coaction T).choose
theorem torusCoaction_eval (f : T.R) (x : T.X) (s : ℂˣ) : (T.indicatorWeight f).eval₂ (T.ev x : T.R →+* ℂ) s.1 = T.ev (s • x) f := (exists_torus_coaction T).choose_spec f x s
theorem torusCoaction_homogeneous (h : T.extendedDegree j f) : T.indicatorWeight f = monomial j f := eq_of_eval_units fun x s => by
  rw [torusCoaction_eval, eval₂_monomial, mul_comm]; exact h s x
theorem torusCoaction_eval_one (f : T.R) : (T.indicatorWeight f).eval 1 = f := eq_of_agree_on_eigenvectors fun x => by
  simpa using (eval₂_at_one (T.ev x : T.R →+* ℂ)).symm.trans (torusCoaction_eval f x 1)
theorem torusCoaction_map (Φ : T.R →+* T.R) (h : ∀ j f, T.extendedDegree j f → T.extendedDegree j (Φ f)) (f : T.R) : T.indicatorWeight (Φ f) = (T.indicatorWeight f).map Φ := by
  obtain ⟨N, g, a, rfl⟩ := T.inducedMap f
  simp only [map_sum, Polynomial.map_sum, fun j => torusCoaction_homogeneous (a j), fun j => torusCoaction_homogeneous (h j _ (a j)), map_monomial]
theorem coeff_torusCoaction_homogeneous (f : T.R) (j : ℕ) : T.extendedDegree j ((T.indicatorWeight f).coeff j) := by
  obtain ⟨N, g, a, rfl⟩ := T.inducedMap f
  simp only [map_sum, fun j => torusCoaction_homogeneous (a j), finset_sum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs
  exacts [a j, fun s x => by simp]
theorem coeff_torusCoaction_mem_invariants (h : f ∈ T.fixedPoints A) (j : ℕ) : (T.indicatorWeight f).coeff j ∈ T.fixedPoints A := fun g m =>
  (coeff_map (T.ρ g : T.R →+* T.R) j).symm.trans (by rw [← torusCoaction_map _ fun _ _ => homogeneous_rho]; exact congrArg (fun a => (T.indicatorWeight a).coeff j) (h g m))
def IsTrivialOn (A : Subgroup T.G) : Subalgebra AlgNumbers T.R where
  carrier := T.fixedPoints A
  mul_mem' a b g m := by rw [map_mul, a g m, b g m]
  add_mem' a b g m := by rw [map_add, a g m, b g m]
  algebraMap_mem' c g _ := (T.ρ g).commutes c

namespace termModel
variable (m : T.termModel) (V : ValuationSubring ℂ) {K : IntermediateField ℚ ℂ}
theorem z_mem_invariants (i : m.κ) : m.z i ∈ T.fixedPoints m.Γ := (m.full _).2 (Algebra.subset_adjoin ⟨i, rfl⟩)
theorem z_mem2 (i : m.κ) : m.z i ∈ m.A V K := Subring.subset_closure (.inr ⟨i, rfl⟩)
theorem constantLift_le_coordRing : T.constantLift V K ≤ m.A V K := fun _ h => Subring.subset_closure (.inl h)
theorem monomial_mem2 (c : m.κ →₀ ℕ) : m.generatorMonomial c ∈ m.A V K := prod_mem fun i _ => pow_mem (m.z_mem2 V i) _
variable {V}
theorem algebraMap_mem5 {c : AlgNumbers} (h : (c : ℂ) ∈ V) : algebraMap AlgNumbers T.R c ∈ m.A V ⊤ := m.constantLift_le_coordRing V ⟨c, ⟨h, trivial⟩, rfl⟩
theorem aLeM {S : Subring T.R} (c : ∀ c : AlgNumbers, (c : ℂ) ∈ V → algebraMap AlgNumbers T.R c ∈ S) (z : ∀ i, m.z i ∈ S) : m.A V K ≤ S :=
  Subring.closure_le.2 (by rintro _ (⟨b, a, rfl⟩ | ⟨i, rfl⟩); exacts [c b a.1, z i])
theorem A_le_A_top : m.A V K ≤ m.A V ⊤ := m.aLeM (fun _ => m.algebraMap_mem5) (m.z_mem2 V)
theorem mem_invariants_of_mem_A (h : f ∈ m.A V K) : f ∈ T.fixedPoints m.Γ :=
  m.aLeM (S := (IsTrivialOn m.Γ).toSubring) (fun c _ => (IsTrivialOn m.Γ).algebraMap_mem c) m.z_mem_invariants h
theorem mem_integral_iff : f ∈ m.B V A ↔ f ∈ T.fixedPoints A ∧ IsIntegral (m.A V ⊤) f :=
  ⟨fun h => (Subring.closure_le (t := (IsTrivialOn A).toSubring ⊓ (integralClosure (m.A V ⊤) T.R).toSubring)).2 (fun _ => id) h,
    fun h => Subring.subset_closure h⟩
theorem A_top_le_B (l : A ≤ m.Γ) : m.A V ⊤ ≤ m.B V A := fun f h =>
  m.mem_integral_iff.2 ⟨fun g a => m.mem_invariants_of_mem_A h g (l a), isIntegral_algebraMap (x := (⟨f, h⟩ : m.A V ⊤))⟩
theorem mem_of_isIntegral {L : Type} [Field L] (ψ : T.R →+* L) (O : ValuationSubring L) (h : ∀ a ∈ m.A V K, ψ a ∈ O)
    (i : IsIntegral (m.A V K) f) : ψ f ∈ O :=
  mem_valuation_subring_of_integral3 (R := O) (i.map_of_comp_eq ((ψ.comp (m.A V K).subtype).codRestrict O fun a => h a a.2) ψ rfl) O fun a => a.2
theorem ev_mem_of_coords_mem {x : T.X} (h : ∀ i, T.ev x (m.z i) ∈ V) : ∀ a ∈ m.A V K, T.ev x a ∈ V :=
  m.aLeM (S := V.toSubring.comap (T.ev x : T.R →+* ℂ)) (fun c a => show T.ev x _ ∈ V by rw [AlgHom.commutes]; exact a) h
theorem isIntegral_map {m' : T.termModel} (Φ : T.R →+* T.R) (h : ∀ a ∈ m.A V K, IsIntegral (m'.A V K) (Φ a)) (i : IsIntegral (m.A V K) f) :
    IsIntegral (m'.A V K) (Φ f) := isIntegral_trans (A := integralClosure (m'.A V K) T.R) _
  (i.map_of_comp_eq ((Φ.comp (m.A V K).subtype).codRestrict (integralClosure (m'.A V K) T.R) fun a => h a a.2) Φ rfl)
theorem isIntegral_rho (a : g ∈ m.Γ) (i : IsIntegral (m.A V K) f) : IsIntegral (m.A V K) (T.ρ g f) :=
  i.map_of_comp_eq (.id _) (T.ρ g : T.R →+* T.R) (RingHom.ext fun b => (m.mem_invariants_of_mem_A b.2 g a).symm)
theorem coeff_torusCoaction_mem_A (h : f ∈ m.A V ⊤) (j : ℕ) : (T.indicatorWeight f).coeff j ∈ m.A V ⊤ := by
  obtain ⟨P, e⟩ := m.aLeM (S := (mapRingHom (m.A V ⊤).subtype).range.comap (T.indicatorWeight : T.R →+* T.R[X]))
    (fun c a => ⟨monomial 0 ⟨_, m.algebraMap_mem5 a⟩, (map_monomial _).trans (torusCoaction_homogeneous (homogeneous_algebraMap c)).symm⟩)
    (fun i => ⟨monomial 1 ⟨_, m.z_mem2 V i⟩, (map_monomial _).trans (torusCoaction_homogeneous (m.hOneLeZ2 i)).symm⟩) h
  exact (congrArg (coeff · j) e).symm.trans (coeff_map _ j) ▸ (P.coeff j).2
theorem monomial_homogeneous (c : m.κ →₀ ℕ) : T.extendedDegree c.degree (m.generatorMonomial c) := fun s x => by
  simp only [generatorMonomial, Finsupp.prod, map_prod, map_pow, fun i => m.hOneLeZ2 i s x, mul_pow, pow_one, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]; rfl

structure logT (A : Subgroup T.G) : Prop where
  op : A ∈ T.Op
  le : A ≤ m.Γ
  norm2 : (A.subgroupOf m.Γ).Normal
abbrev IsCompatible7 (A : Subgroup T.G) := m.Γ ⧸ A.subgroupOf m.Γ
theorem levelQuotient_finite (h : A ∈ T.Op) : Finite (m.IsCompatible7 A) :=
  haveI : (A.subgroupOf m.Γ).FiniteIndex := ⟨m.op.2 A h⟩
  Subgroup.finite_quotient_of_finiteIndex
theorem inf_iInf_mem_open {ι : Type} [Finite ι] (B : ι → Subgroup T.G) (h : ∀ i, B i ∈ T.Op) : m.Γ ⊓ ⨅ i, B i ∈ T.Op := by
  haveI := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, m.Γ ⊓ s.inf B ∈ T.Op by simpa only [Finset.inf_univ_eq_iInf] using this Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simpa using m.op.1
  | cons i s _ a => rw [Finset.inf_cons, inf_left_comm]; exact (T.up _ (h i)).2.1 _ a
theorem exists_normal_level_subgroup (h : A ∈ T.Op) : ∃ B ≤ A, m.logT B := by
  haveI := m.levelQuotient_finite h
  refine ⟨(A.subgroupOf m.Γ).normalCore.map m.Γ.subtype, ?_, (T.up _ (m.inf_iInf_mem_open (fun q : m.IsCompatible7 A => A.map (MulAut.conj q.out.1).toMonoidHom)
    fun q => (T.up A h).2.2 _)).1 _ fun g a => ⟨⟨g, a.1⟩, fun b => ?_, rfl⟩, Subgroup.map_subtype_le _, ?_⟩
  · rintro _ ⟨g, a, rfl⟩; exact Subgroup.normalCore_le (A.subgroupOf m.Γ) a
  · obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf m.Γ) b⁻¹
    obtain ⟨u, c, rfl⟩ := Subgroup.mem_iInf.1 a.2 (b⁻¹ : m.Γ)
    simpa [Subgroup.mem_subgroupOf, e, mul_assoc] using A.mul_mem t.2 (A.mul_mem c (A.inv_mem t.2))
  · rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective m.Γ.subtype_injective]; infer_instance
theorem level_bound {ι : Type} [Finite ι] (f : ι → T.R) : ∃ A, m.logT A ∧ ∀ i, f i ∈ T.fixedPoints A := by
  choose B a b using fun i => T.exists_finite_valuation_conditions (f i)
  obtain ⟨A, l, h⟩ := m.exists_normal_level_subgroup (m.inf_iInf_mem_open B a)
  exact ⟨A, h, fun i g k => b i g (Subgroup.mem_iInf.1 (l k).2 i)⟩
theorem norm (P : T.R[X]) : ∃ (ι : Type) (_ : Fintype ι) (g : ι → m.Γ), (∃ i, P.map (T.ρ (g i) : T.R →+* T.R) = P) ∧
    ∀ n, (∏ i, P.map (T.ρ (g i) : T.R →+* T.R)).coeff n ∈ T.fixedPoints m.Γ := by
  obtain ⟨A, l, h⟩ := m.level_bound fun n : P.support => P.coeff n
  haveI := m.levelQuotient_finite l.op
  haveI := Fintype.ofFinite (m.IsCompatible7 A)
  have o : ∀ g : m.Γ, P.map (T.ρ (g : m.IsCompatible7 A).out : T.R →+* T.R) = P.map (T.ρ g : T.R →+* T.R) := fun g => Polynomial.ext fun n => by
    obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf m.Γ) g
    by_cases c : n ∈ P.support
    · simp only [coeff_map, e]; exact (rho_mul_apply _ _ _).trans (congrArg _ (h ⟨n, c⟩ _ t.2))
    · simp only [coeff_map, notMem_support_iff.1 c, map_zero]
  refine ⟨m.IsCompatible7 A, inferInstance, Quotient.out, ⟨_, (o 1).trans (Polynomial.ext fun n => by simp)⟩, fun n g a =>
    (coeff_map (T.ρ g : T.R →+* T.R) n).symm.trans (congrArg (coeff · n) ?_)⟩
  rw [Polynomial.map_prod]
  refine Fintype.prod_equiv (MulAction.toPerm (⟨g, a⟩ : m.Γ)) _ _ fun q => ?_
  rw [MulAction.toPerm_apply, ← MulAction.Quotient.coe_smul_out, o, Polynomial.map_map]
  exact congrArg P.map (RingHom.ext fun f => (rho_mul_apply _ _ f).symm)
theorem exists_polynomial_simple_root (f : T.R) : ∃ P : T.R[X], P.Monic ∧ P.eval f = 0 ∧ ∀ n, P.coeff n ∈ T.fixedPoints m.Γ ∧
    ∀ S : Subring T.R, (∀ g ∈ m.Γ, T.ρ g f ∈ S) → P.coeff n ∈ S := by
  obtain ⟨ι, _, g, ⟨i, e⟩, h⟩ := m.norm (Polynomial.X - C f)
  refine ⟨_, monic_prod_of_monic _ _ fun i _ => (monic_X_sub_C f).map _, ?_, fun n => ⟨h n, fun S k => ?_⟩⟩
  · rw [eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [e])]
  · have : (∏ i, (Polynomial.X - C (⟨_, k _ (g i).2⟩ : S))).map S.subtype = ∏ i, (Polynomial.X - C f).map (T.ρ (g i) : T.R →+* T.R) := by
      simp [Polynomial.map_prod]
    exact this ▸ coeff_map S.subtype n ▸ Subtype.property _
theorem mem_top_of_mem (h : f ∈ T.fixedPoints m.Γ) : f ∈ m.A ⊤ ⊤ := by
  induction (m.full f).1 h using Algebra.adjoin_induction with
  | mem x a => exact Subring.subset_closure (.inr a)
  | algebraMap c => exact m.algebraMap_mem5 trivial
  | add a b i j p q => exact add_mem (p ((m.full _).2 i)) (q ((m.full _).2 j))
  | mul a b i j p q => exact mul_mem (p ((m.full _).2 i)) (q ((m.full _).2 j))
theorem isIntegral_over_A_top (f : T.R) : IsIntegral (m.A ⊤ ⊤) f := let ⟨_, a, b, c⟩ := m.exists_polynomial_simple_root f; isIntegral_of_monic_coeffs_mem2 _ a (fun n => m.mem_top_of_mem (c n).1) b

variable {m} (l : m.logT A) (V)
include l
theorem logT.diagonal_equalizer_stable (a : g ∈ m.Γ) (h : f ∈ m.B V A) : T.ρ g f ∈ m.B V A := m.mem_integral_iff.2 ⟨fun t k => by
  have := (m.mem_integral_iff.1 h).1 _ (l.norm2.conj_mem' ⟨t, l.le k⟩ k ⟨g, a⟩)
  rw [← rho_rho_inv g (T.ρ t _), ← rho_mul_apply g⁻¹, ← rho_mul_apply (g⁻¹ * t)]; exact congrArg _ this, m.isIntegral_rho a (m.mem_integral_iff.1 h).2⟩
@[reducible] def logT.instGroup : Group (m.IsCompatible7 A) := haveI := l.norm2; inferInstance
@[reducible] def logT.act2 : letI := l.instGroup; MulSemiringAction (m.IsCompatible7 A) (m.B V A) :=
  haveI := l.norm2
  .compHom _ (QuotientGroup.lift (A.subgroupOf m.Γ) (⟨⟨fun g => (T.ρ g : T.R →+* T.R).restrict _ _ fun _ => l.diagonal_equalizer_stable V g.2,
    RingHom.ext fun f => Subtype.ext (by simp)⟩, fun g g' => RingHom.ext fun f => Subtype.ext (rho_mul_apply _ _ _)⟩ :
      m.Γ →* (m.B V A →+* m.B V A)) fun g a => RingHom.ext fun f => Subtype.ext ((m.mem_integral_iff.1 f.2).1 _ a))
theorem logT.embedInterval : ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : MulSemiringAction G (m.B V A)) (q : m.Γ →* G),
    Function.Surjective q ∧ (∀ g, q g = 1 ↔ g.1 ∈ A) ∧ Nat.card G = A.relIndex m.Γ ∧
      ∀ (g : m.Γ) (b : m.B V A), q g • b = ⟨_, l.diagonal_equalizer_stable V g.2 b.2⟩ :=
  haveI := l.norm2; haveI := m.levelQuotient_finite l.op
  ⟨_, l.instGroup, .ofFinite _, l.act2 V, QuotientGroup.mk' _, QuotientGroup.mk'_surjective _, QuotientGroup.eq_one_iff, rfl, fun _ _ => rfl⟩
theorem logT.conj {S k : Type} [CommRing S] [CommRing k] [IsDomain k] (i : S →+* m.B V A) (φ : m.B V A →+* k) (ψ : S →+* k)
    (z : ∀ s, i s = 0 → ψ s = 0) (h : ∀ b : m.B V A, b.1 ∈ T.fixedPoints m.Γ → ∃ s, i s = b ∧ ψ s = φ b) :
    ∃ g, ∃ a : g ∈ m.Γ, ∀ s, ψ s = φ ⟨_, l.diagonal_equalizer_stable V a (i s).2⟩ := by
  letI := l.instGroup; letI := l.act2 V; haveI := m.levelQuotient_finite l.op
  obtain ⟨q, e⟩ := AsympMonotone.T.conj (G := m.IsCompatible7 A) i φ ψ z fun b k => h b fun g a => congrArg Subtype.val (k (⟨g, a⟩ : m.Γ))
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨g, g.2, e⟩
omit l
variable (m)
theorem exists_point4 {S : Type} [CommRing S] [Algebra AlgNumbers S] (i : S →ₐ[AlgNumbers] T.R) (ψ : S →ₐ[AlgNumbers] ℂ) (o : A ∈ T.Op) (a : ∀ s, i s ∈ T.fixedPoints A)
    (z : ∀ s, i s = 0 → ψ s = 0) (y : m.κ → S) (e : ∀ k, i (y k) = m.z k) (c : ∃ c ∈ m.χ, ∀ k ∈ c.support, ψ (y k) ≠ 0) :
    ∃ x, ∀ s, ψ s = T.ev x (i s) := by
  have e' : ∀ P, i (MvPolynomial.aeval y P) = MvPolynomial.aeval m.z P := fun P => by
    rw [MvPolynomial.comp_aeval_apply]; simp only [e]
  obtain ⟨x, hx⟩ := (m.periodPoints2 fun k => ψ (y k)).2 ⟨c, fun P h => (MvPolynomial.comp_aeval_apply _ _ _).symm.trans (z _ ((e' P).trans h))⟩
  obtain ⟨B, b, l⟩ := m.exists_normal_level_subgroup o
  obtain ⟨g, r, h⟩ := l.conj ⊤ (i.toRingHom.codRestrict _ fun s => m.mem_integral_iff.2 ⟨fun g k => a s g (b k), m.isIntegral_over_A_top _⟩)
    ((T.ev x : T.R →+* ℂ).comp (Subring.subtype _)) ψ.toRingHom (fun s h => z s (congrArg Subtype.val h)) fun f h => by
      obtain ⟨P, q⟩ := (Algebra.adjoin_range_eq_range_aeval _ _).le ((m.full _).1 h)
      refine ⟨_, Subtype.ext ((e' P).trans q), (MvPolynomial.comp_aeval_apply _ _ _).trans (.trans ?_ (congrArg (T.ev x) q))⟩
      rw [hx]; exact (MvPolynomial.comp_aeval_apply _ _ _).symm
  exact ⟨g⁻¹ • x, fun s => (h s).trans (ev_rho g x _)⟩
include m in
theorem bound_of_combined_polynomial_families (I : Ideal T.R) (h : f ∉ I.radical) : ∃ ψ : T.R →ₐ[AlgNumbers] ℂ, ψ f ≠ 0 ∧ ∀ a ∈ I, ψ a = 0 := by
  have i : (MvPolynomial.aeval (R := AlgNumbers) m.z).toRingHom.IsIntegral := fun a => by
    obtain ⟨P, p, q, r⟩ := m.exists_polynomial_simple_root a
    obtain ⟨Q, rfl, -, k⟩ := lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts (f := (MvPolynomial.aeval (R := AlgNumbers) m.z).toRingHom) P).2
      fun n => (Algebra.adjoin_range_eq_range_aeval _ _).le ((m.full _).1 (r n).1)) p
    exact ⟨Q, k, (eval_map _ _).symm.trans q⟩
  haveI := isJacobsonRing_of_isIntegral' _ i
  rw [Ideal.radical_eq_jacobson, Ideal.jacobson, Ideal.mem_sInf] at h
  push Not at h
  obtain ⟨M, ⟨a, b⟩, c⟩ := h
  haveI := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' _ i M
  haveI : Algebra.IsIntegral AlgNumbers (T.R ⧸ M) := ⟨by
    letI := Ideal.Quotient.field (M.comap (MvPolynomial.aeval (R := AlgNumbers) m.z).toRingHom)
    haveI := finite_of_finite_type_of_isJacobsonRing AlgNumbers (_ ⧸ M.comap (MvPolynomial.aeval (R := AlgNumbers) m.z).toRingHom)
    have := ((algebraMap_isIntegral_iff (R := AlgNumbers)).2 inferInstance).trans _ _ (i.quotient (I := M))
    rwa [show RingHom.comp _ _ = algebraMap AlgNumbers (T.R ⧸ M) from RingHom.ext fun c =>
      congrArg (Ideal.Quotient.mk M) ((MvPolynomial.aeval m.z).commutes c)] at this⟩
  letI := Ideal.Quotient.field M
  obtain ⟨φ⟩ := nonempty_algHom_complex (T.R ⧸ M)
  exact ⟨φ.comp (Ideal.Quotient.mkₐ AlgNumbers M), (map_ne_zero φ).2 (mt Ideal.Quotient.eq_zero_iff_mem.1 c), fun x k =>
    (map_eq_zero φ).2 (Ideal.Quotient.eq_zero_iff_mem.2 (a k))⟩
theorem map_monomial_ne_zero_iff {L : Type} [Field L] (ψ : T.R →+* L) {c : m.κ →₀ ℕ} : ψ (m.generatorMonomial c) ≠ 0 ↔ ∀ i ∈ c.support, ψ (m.z i) ≠ 0 := by
  rw [generatorMonomial, Finsupp.prod, map_prod, Finset.prod_ne_zero_iff]
  exact forall₂_congr fun i a => by rw [map_pow, pow_ne_zero_iff (Finsupp.mem_support_iff.1 a)]
theorem radius2 (o : A ∈ T.Op) (s : Set T.R) (a : s ⊆ T.fixedPoints A) (b : f ∈ T.fixedPoints A) (h : ∀ x, (∀ u ∈ s, T.ev x u = 0) → T.ev x f = 0)
    {c : m.κ →₀ ℕ} (k : c ∈ m.χ) : m.generatorMonomial c * f ∈ (Ideal.span s).radical := by_contra fun n => by
  obtain ⟨ψ, p, q⟩ := m.bound_of_combined_polynomial_families _ n
  rw [map_mul, mul_ne_zero_iff] at p
  obtain ⟨x, e⟩ := m.exists_point4 (IsTrivialOn (A ⊓ m.Γ)).val (ψ.comp (Subalgebra.val _)) ((T.up A o).2.1 _ m.op.1) (fun s => s.2)
    (fun s z => (congrArg ψ z).trans (map_zero ψ)) (fun i => ⟨_, fun g r => m.z_mem_invariants i g r.2⟩) (fun _ => rfl)
    ⟨c, k, (m.map_monomial_ne_zero_iff ψ.toRingHom).1 p.1⟩
  exact p.2 ((e ⟨f, fun g r => b g r.1⟩).trans (h x fun u r => (e ⟨u, fun g t => a r g t.1⟩).symm.trans (q u (Ideal.subset_span r))))
theorem mem_of_ev_invariant (o : A ∈ T.Op) (le : A ≤ m.Γ) (a : g ∈ m.Γ) {x : T.X} (h : ∀ f ∈ T.fixedPoints A, T.ev (g • x) f = T.ev x f) : g ∈ A := by
  obtain ⟨t, b, e⟩ := m.sep A o le x _ h
  rwa [← inv_mul_eq_one.1 (m.free (t⁻¹ * g) (mul_mem (inv_mem (le b)) a) x 1 (by rw [mul_smul, e, inv_smul_smul, one_smul]))]

end termModel
end PureShimura2.MatrixGroup.AuxiliaryBounds
