module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.PolynomialRepresentations.StructureConstants
public import AbcConjecture.Foundations.WittJets.WittPolynomials.DistributionDefs

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials.PolyRep
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

omit [Fact p.Prime] in
theorem eq_of_ev [Infinite K] {P Q : O K dep} (h : ∀ y : Pt p ι K, ev K dep y P = ev K dep y Q) : P = Q := by
  refine MvPolynomial.funext fun x => ?_
  let y : Pt p ι K := fun l => WittVector.mk p fun j => if h : j < dep l then x ⟨(l, j), h⟩ else 0
  have hy : ev K dep y = aeval x := by
    refine algHom_ext fun v => ?_
    rw [ev_X, aeval_X]
    simp only [y, WittVector.coeff_mk, v.2, dite_true]
    rfl
  have := h y
  rwa [hy] at this

section rep
variable {E : Type} [Ring E] [Algebra K E] {t : Mon dep →₀ E}

def pol (t : Mon dep →₀ E) (φ : Module.Dual K E) : O K dep := ∑ I ∈ t.support, monomial I (φ (t I))

theorem coeff_pol (φ : Module.Dual K E) (I : Mon dep) : (pol t φ).coeff I = φ (t I) := by
  classical
  rw [pol, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.mp h, map_zero]

theorem support_pol (φ : Module.Dual K E) : (pol t φ).support ⊆ t.support := fun I hI => by
  rw [mem_support_iff, coeff_pol] at hI
  exact Finsupp.mem_support_iff.mpr fun h => hI (by rw [h, map_zero])

omit [Fact p.Prime] in
theorem ev_pol (φ : Module.Dual K E) (y : Pt p ι K) : ev K dep y (pol t φ) = φ (val t y) := by
  rw [ev_eq_sum y _ (support_pol φ), val, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun I _ => by rw [coeff_pol, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

theorem map_algebraMap_self (y : Pt p ι K) : Pt.map (algebraMap K K) y = y := by
  funext l
  ext j
  simp [Pt.map]

theorem exists_lift {A : Type} [CommRing A] (t : Mon dep →₀ E) (f : A →+* E) (hf : Function.Injective f)
    (h : ∀ I, ∃ a, f a = t I) : ∃ T : O A dep, T.support ⊆ t.support ∧ ∀ I, f (T.coeff I) = t I := by
  classical
  choose a ha using h
  have hT : ∀ I, f ((∑ L ∈ t.support, monomial L (a L) : O A dep).coeff I) = t I := fun I => by
    rw [coeff_sum]
    simp only [coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hI
    · exact ha I
    · rw [Finsupp.notMem_support_iff.mp hI, map_zero]
  refine ⟨_, fun I hI => Finsupp.mem_support_iff.mpr fun h0 => mem_support_iff.mp hI (hf ?_), hT⟩
  rw [hT, h0, map_zero]

variable [Infinite K]

theorem tr_pol (h : IsRep p K t) (φ : Module.Dual K E) (y : Pt p ι K) :
    tr dep K y (pol t φ) = pol t (φ ∘ₗ LinearMap.mulLeft K (val t y)) :=
  eq_of_ev (p := p) fun x => by
    rw [ev_tr, map_algebraMap_self, ev_pol, ev_pol, h.add]
    rfl

theorem D_pol (h : IsRep p K t) (φ : Module.Dual K E) (J : Mon dep) :
    D p K J (pol t φ) = pol t (φ ∘ₗ LinearMap.mulRight K (t J)) :=
  eq_of_ev (p := p) fun y => by
    rw [← coeff_tr, tr_pol h, coeff_pol, ev_pol]
    rfl

theorem mul_eq_sum (h : IsRep p K t) (I J : Mon dep) : t I * t J = ∑ L ∈ t.support, sc p I J L • t L := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro φ
  have h1 := coeff_D (p := p) I J (pol t φ) (support_pol φ)
  rw [D_pol h, coeff_pol] at h1
  rw [map_sub, map_sum, sub_eq_zero]
  refine h1.trans (Finset.sum_congr rfl fun L _ => ?_)
  rw [coeff_pol, map_zsmul]

end rep

section regular
variable [Fintype ι] [DecidableEq ι]

theorem D_dLt {γ : ℝ} {Q : O K dep} (I : Mon dep) (h : Q ∈ weightedDegreeLT p dep K 1 γ) :
    D p K I Q ∈ weightedDegreeLT p dep K 1 (γ - deg p 1 I) := by
  refine mem_dLt.mpr fun a ha => ?_
  obtain ⟨b, hb, hw⟩ := tw_D ha
  have hdeg : deg p 1 b = deg p 1 a + deg p 1 I := by
    rw [← deg_add, deg_eq_tw, deg_eq_tw, hw]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [tw, map_add, Pi.add_apply]
  have := mem_dLt.mp h b hb
  linarith

theorem D_mem_truncatedPoly {N : ℝ} (I : Mon dep) (Q : O K dep) (h : Q ∈ PolynomialsDegreeLT p dep K N) : D p K I Q ∈ PolynomialsDegreeLT p dep K N := by
  refine mem_dLt.mpr fun a ha => ?_
  have h1 := mem_dLt.mp (D_dLt I h) a ha
  have h2 : 0 ≤ deg p 1 I := deg_nonneg (fun _ => zero_le_one) I
  linarith

theorem D_eq_zero_of_lt {N : ℝ} {I : Mon dep} (hI : N < deg p 1 I) {Q : O K dep} (h : Q ∈ PolynomialsDegreeLT p dep K N) :
    D p K I Q = 0 := by
  rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  have h1 := mem_dLt.mp (D_dLt I h) a ha
  have h2 : 0 ≤ deg p 1 a := deg_nonneg (fun _ => zero_le_one) a
  linarith

variable (p dep K) in
def reg (N : ℝ) : Mon dep →₀ Module.End K (PolynomialsDegreeLT p dep K N) :=
  Finsupp.ofSupportFinite (fun I => (D p K I).restrict (D_mem_truncatedPoly I)) <|
    (finite_deg_le (p := p) N).subset fun I hI => by
      by_contra hlt
      exact hI (LinearMap.ext fun Q => Subtype.ext (D_eq_zero_of_lt (not_le.mp hlt) Q.2))

theorem reg_apply {N : ℝ} (I : Mon dep) (Q : PolynomialsDegreeLT p dep K N) : (reg p dep K N I Q : O K dep) = D p K I Q := rfl

theorem reg_pow_apply {N : ℝ} (I : Mon dep) (k : ℕ) (Q : PolynomialsDegreeLT p dep K N) :
    ((reg p dep K N I ^ k) Q : O K dep) = (D p K I ^ k) Q := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, reg_apply, ih]

theorem val_reg {N : ℝ} (y : Pt p ι K) (Q : PolynomialsDegreeLT p dep K N) :
    (val (reg p dep K N) y Q : O K dep) = tr dep K y Q := by
  have hs : (cop p dep K (Q : O K dep)).support ⊆ (reg p dep K N).support := fun I hI => by
    rw [mem_support_iff, ← D_apply, ← reg_apply] at hI
    exact Finsupp.mem_support_iff.mpr fun h => hI (by rw [h]; rfl)
  rw [tr, add_comm, taylor _ _ _ hs, val, Finsupp.sum, LinearMap.sum_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [ev_uni, ← algebraMap_eq, ev_map_monomial, LinearMap.smul_apply, Submodule.coe_smul, reg_apply, mul_comm,
    Algebra.smul_def]

theorem isRep_reg (N : ℝ) : IsRep p K (reg p dep K N) where
  zero := LinearMap.ext fun Q => Subtype.ext (by rw [reg_apply, D_zero]; rfl)
  add y y' := LinearMap.ext fun Q => Subtype.ext (by rw [Module.End.mul_apply, val_reg, val_reg, val_reg, tr_add])

omit [Fintype ι] [DecidableEq ι] [Fact p.Prime] in
theorem exists_mem_truncatedPoly (Q : O K dep) : ∃ N : ℝ, Q ∈ PolynomialsDegreeLT p dep K N := by
  obtain ⟨M, hM⟩ := (Q.support.image (deg p 1)).bddAbove
  refine ⟨M + 1, fun a ha => ?_⟩
  have : deg p 1 a ≤ M := hM (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha))
  exact lt_of_le_of_lt this (lt_add_one M)

end regular

end AbcFoundations.WittJets.WittPolynomials.PolyRep
