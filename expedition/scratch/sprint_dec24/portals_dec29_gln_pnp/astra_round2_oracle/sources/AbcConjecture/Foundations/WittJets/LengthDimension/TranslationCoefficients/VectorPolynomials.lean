module

public import AbcConjecture.Foundations.WittJets.WittPolynomials.HopfTaylorExpansion

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.AutomorphicFormDictionary.TranslationCoeffs
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]
  {V V' : Type} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

abbrev mv (ξ : WittPolynomials.Pt p ι K) (I : WittPolynomials.Mon dep) : K := WittPolynomials.ev K dep ξ (monomial I 1)

def vl (ξ : WittPolynomials.Pt p ι K) : (WittPolynomials.Mon dep →₀ V) →ₗ[K] V := Finsupp.lsum K fun I => mv ξ I • LinearMap.id

omit [Fact p.Prime] in
theorem vectorEval_apply (ξ : WittPolynomials.Pt p ι K) (x : WittPolynomials.Mon dep →₀ V) : vl ξ x = x.sum fun I v => mv ξ I • v := rfl

omit [Fact p.Prime] in
theorem vectorPolyValue_single (ξ : WittPolynomials.Pt p ι K) (I : WittPolynomials.Mon dep) (v : V) : vl ξ (Finsupp.single I v) = mv ξ I • v := by
  rw [vectorEval_apply]
  exact Finsupp.sum_single_index (smul_zero _)

omit [Fact p.Prime] in
theorem vectorPolyValue_onFinset (ξ : WittPolynomials.Pt p ι K) (s : Finset (WittPolynomials.Mon dep)) (f : WittPolynomials.Mon dep → V) (h : ∀ I, f I ≠ 0 → I ∈ s) :
    vl ξ (Finsupp.onFinset s f h) = ∑ I ∈ s, mv ξ I • f I := by
  rw [vectorEval_apply, Finsupp.onFinset_sum _ fun _ => smul_zero _]

omit [Fact p.Prime] in
theorem map_vectorEval (φ : V →ₗ[K] V') (ξ : WittPolynomials.Pt p ι K) (x : WittPolynomials.Mon dep →₀ V) :
    φ (vl ξ x) = vl ξ (Finsupp.mapRange φ (map_zero φ) x) := by
  rw [vectorEval_apply, vectorEval_apply, Finsupp.sum_mapRange_index fun _ => smul_zero _, map_finsuppSum]
  simp only [map_smul]

omit [Fact p.Prime] in
theorem map_vectorEval_mem {N : Submodule K V} (φ : V' →ₗ[K] V) {x : WittPolynomials.Mon dep →₀ V'} (h : ∀ I, φ (x I) ∈ N)
    (ξ : WittPolynomials.Pt p ι K) : φ (vl ξ x) ∈ N := by
  rw [vectorEval_apply, map_finsuppSum]
  exact N.sum_mem fun I _ => by simpa only [map_smul] using N.smul_mem _ (h I)

theorem vectorEval_zero (x : WittPolynomials.Mon dep →₀ V) : vl (0 : WittPolynomials.Pt p ι K) x = x 0 := by
  classical
  rw [vectorEval_apply, Finsupp.sum_eq_single 0]
  · rw [mv, WittPolynomials.ev_zero, constantCoeff_monomial, ite_eq_left rfl, one_smul]
  · intro I _ hI
    rw [mv, WittPolynomials.ev_zero, constantCoeff_monomial, ite_eq_right hI, zero_smul]
  · intro _
    exact smul_zero _

def sm (Q : WittPolynomials.O K dep) (v : V) : WittPolynomials.Mon dep →₀ V :=
  Finsupp.onFinset Q.support (fun I => Q.coeff I • v) fun _ h => mem_support_iff.2 (left_ne_zero_of_smul h)

theorem polySmulVector_apply (Q : WittPolynomials.O K dep) (v : V) (I : WittPolynomials.Mon dep) : sm Q v I = Q.coeff I • v := rfl

omit [Fact p.Prime] in
theorem vectorPolyValue_sm_eq_ev_smul (ξ : WittPolynomials.Pt p ι K) (Q : WittPolynomials.O K dep) (v : V) : vl ξ (sm Q v) = WittPolynomials.ev K dep ξ Q • v := by
  rw [sm, vectorPolyValue_onFinset]
  conv_rhs => rw [Q.as_sum, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [smul_smul, mul_comm, ← smul_eq_mul (Q.coeff I), ← map_smul, smul_monomial, smul_eq_mul, mul_one]

def shift (p : ℕ) [Fact p.Prime] (a : WittPolynomials.Mon dep) (Q : WittPolynomials.O K dep) (v : V) : WittPolynomials.Mon dep →₀ WittPolynomials.Mon dep →₀ V :=
  Finsupp.onFinset (WittPolynomials.cop p dep K Q).support (fun J => sm (monomial a 1 * WittPolynomials.D p K J Q) v) fun J h =>
    mem_support_iff.2 fun h0 => h (by ext I; simp [polySmulVector_apply, WittPolynomials.D_apply, h0])

theorem shift_apply (a J I : WittPolynomials.Mon dep) (Q : WittPolynomials.O K dep) (v : V) :
    shift p a Q v J I = (monomial a 1 * WittPolynomials.D p K J Q).coeff I • v := rfl

theorem vectorPolyValue_shift (ξ ε : WittPolynomials.Pt p ι K) (a : WittPolynomials.Mon dep) (Q : WittPolynomials.O K dep) (v : V) :
    vl ξ (vl ε (shift p a Q v)) = (mv ξ a * WittPolynomials.ev K dep (ξ + ε) Q) • v := by
  rw [shift, vectorPolyValue_onFinset, map_sum, WittPolynomials.taylor ξ ε Q subset_rfl, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_smul, vectorPolyValue_sm_eq_ev_smul, smul_smul, map_mul]
  congr 1
  ring

omit [Fact p.Prime] in
theorem tw_add [DecidableEq ι] (a b : WittPolynomials.Mon dep) : WittPolynomials.tw p (a + b) = WittPolynomials.tw p a + WittPolynomials.tw p b :=
  funext fun _ => map_add _ _ _

theorem tw_shift [DecidableEq ι] {a b J I : WittPolynomials.Mon dep} {v : V} (h : shift p a (monomial b (1 : K)) v J I ≠ 0) :
    WittPolynomials.tw p a + WittPolynomials.tw p b = WittPolynomials.tw p I + WittPolynomials.tw p J := by
  have h1 : I ∈ (monomial a (1 : K) * WittPolynomials.D p K J (monomial b 1)).support :=
    mem_support_iff.2 (left_ne_zero_of_smul h)
  obtain ⟨a', ha', I', hI', rfl⟩ := Finset.mem_add.1 (support_mul _ _ h1)
  obtain ⟨b', hb', e⟩ := WittPolynomials.tw_D hI'
  rw [Finset.mem_singleton.1 (support_monomial_subset ha'), tw_add, add_assoc, ← e,
    Finset.mem_singleton.1 (support_monomial_subset hb')]

variable [Infinite K]

omit [Fact p.Prime] in
private theorem eq_zero_of_ev {Q : WittPolynomials.O K dep} (h : ∀ ξ : WittPolynomials.Pt p ι K, WittPolynomials.ev K dep ξ Q = 0) : Q = 0 := by
  refine MvPolynomial.funext fun x => ?_
  let ξ : WittPolynomials.Pt p ι K := fun l => WittVector.mk p fun j => if h : j < dep l then x ⟨(l, j), h⟩ else 0
  have hξ : WittPolynomials.ev K dep ξ = aeval x := by
    refine algHom_ext fun v => ?_
    rw [WittPolynomials.ev_X, aeval_X]
    simp only [ξ, WittVector.coeff_mk, v.2, dite_true]
    rfl
  have := h ξ
  rw [hξ] at this
  rw [map_zero]
  exact this

omit [Fact p.Prime] in
theorem coeff_eq_zero (φ : V →ₗ[K] V') {x : WittPolynomials.Mon dep →₀ V} (h : ∀ ξ : WittPolynomials.Pt p ι K, φ (vl ξ x) = 0)
    (I : WittPolynomials.Mon dep) : φ (x I) = 0 := by
  classical
  rw [← Module.forall_dual_apply_eq_zero_iff K]
  intro ℓ
  have h0 : (∑ L ∈ x.support, monomial L (ℓ (φ (x L))) : WittPolynomials.O K dep) = 0 := by
    refine eq_zero_of_ev (p := p) fun ξ => ?_
    rw [← map_zero ℓ, ← h ξ, vectorEval_apply, Finsupp.sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
  have h1 := congrArg (fun Q : WittPolynomials.O K dep => Q.coeff I) h0
  simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
  split_ifs at h1 with hI
  · exact h1
  · rw [Finsupp.notMem_support_iff.1 hI, map_zero, map_zero]

omit [Fact p.Prime] in
theorem coeff_mem {N : Submodule K V} (φ : V' →ₗ[K] V) {x : WittPolynomials.Mon dep →₀ V'}
    (h : ∀ ξ : WittPolynomials.Pt p ι K, φ (vl ξ x) ∈ N) (I : WittPolynomials.Mon dep) : φ (x I) ∈ N :=
  (Submodule.Quotient.mk_eq_zero N).1 <|
    coeff_eq_zero (N.mkQ ∘ₗ φ) (fun ξ => (Submodule.Quotient.mk_eq_zero N).2 (h ξ)) I

omit [Fact p.Prime] in
theorem eq_of_vectorEval_eq {x y : WittPolynomials.Mon dep →₀ V} (h : ∀ ξ : WittPolynomials.Pt p ι K, vl ξ x = vl ξ y) : x = y := by
  refine sub_eq_zero.1 (Finsupp.ext fun I => ?_)
  exact coeff_eq_zero (p := p) (LinearMap.id (R := K)) (x := x - y)
    (fun ξ => by rw [map_sub, h, sub_self, map_zero]) I

end AbcFoundations.WittJets.AutomorphicFormDictionary.TranslationCoeffs
