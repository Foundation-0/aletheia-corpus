module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsNormBounds.Charts

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

namespace ThetaRealize

open MvPolynomial MeasureTheory Filter Topology

section Analytic

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F}
  {hM : 0 < M}

noncomputable abbrev polyValue (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (P : MvPolynomial (Characteristic g M) L) : (Fin g → ℂ) → ℂ :=
  twistedThetaValue i τ (Equiv.refl _) (fun _ => 1) P

noncomputable abbrev realizeFun (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F) (k : F) : (Fin g → ℂ) → ℂ :=
  thetaRealize i τ (Equiv.refl _) (fun _ => 1) ρ k

theorem polyValue_mul (P Q : MvPolynomial (Characteristic g M) L) (z : Fin g → ℂ) :
    polyValue i τ (P * Q) z = polyValue i τ P z * polyValue i τ Q z := by
  simp [polyValue, twistedThetaValue, MvPolynomial.eval₂_mul]

theorem polyValue_add (P Q : MvPolynomial (Characteristic g M) L) (z : Fin g → ℂ) :
    polyValue i τ (P + Q) z = polyValue i τ P z + polyValue i τ Q z := by
  simp [polyValue, twistedThetaValue, MvPolynomial.eval₂_add]

theorem polyValue_eq_zero (hρ : IsThetaCone L i τ M F ρ)
    {P : MvPolynomial (Characteristic g M) L} (h : ρ P = 0) (z : Fin g → ℂ) :
    polyValue i τ P z = 0 := by
  have hP : P ∈ thetaRelations L i τ M := by
    rw [← show RingHom.ker ρ = thetaRelations L i τ M from hρ]
    exact h
  have h1 := congrFun (RingHom.mem_ker.1 hP) z
  rw [Pi.zero_apply, MvPolynomial.coe_eval₂Hom] at h1
  have h2 := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => thetaFunction M τ z c) P
  have h3 : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) = i := RingHom.ext fun _ => rfl
  rw [h3] at h2
  simp only [polyValue, twistedThetaValue, Equiv.refl_apply, one_mul]
  rw [show (fun c => thetaFunction M τ z c) = (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z) ∘
    (fun c z => thetaFunction M τ z c) from rfl, ← h2]
  simpa using h1

theorem differentiable_polyValue
    (hθ : ∀ c, Differentiable ℂ fun z => thetaFunction M τ z c)
    (P : MvPolynomial (Characteristic g M) L) : Differentiable ℂ (polyValue i τ P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : polyValue i τ (MvPolynomial.C a : MvPolynomial (Characteristic g M) L) =
        fun _ => i a :=
      funext fun z => by simp [twistedThetaValue]
    rw [this]
    exact differentiable_const _
  | add p q hp hq =>
    have : polyValue i τ (p + q) = fun z => polyValue i τ p z + polyValue i τ q z :=
      funext fun z => polyValue_add p q z
    rw [this]
    exact hp.add hq
  | mul_X p c hp =>
    have : polyValue i τ (p * MvPolynomial.X c) =
        fun z => polyValue i τ p z * thetaFunction M τ z c := by
      funext z
      rw [polyValue_mul]
      simp [polyValue, twistedThetaValue]
    rw [this]
    exact hp.mul (hθ c)

theorem exists_quotient {hM : 0 < M} (k : thetaFunctionField hM ρ) :
    ∃ P Q : MvPolynomial (Characteristic g M) L, ρ Q ≠ 0 ∧ (k : F) = ρ P / ρ Q := by
  obtain ⟨k, hk⟩ := k
  simp only
  induction hk using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    by_cases h0 : ρ (MvPolynomial.X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0
    · exact ⟨0, 1, by simp, by simp [h0]⟩
    · exact ⟨MvPolynomial.X c, _, h0, rfl⟩
  | algebraMap x => exact ⟨MvPolynomial.C x, 1, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    obtain ⟨P', Q', hQ', rfl⟩ := hy
    exact ⟨P * Q' + P' * Q, Q * Q', by simp [hQ, hQ'], by
      rw [div_add_div _ _ hQ hQ']; simp only [map_add, map_mul]; ring⟩
  | inv x _ hx =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    by_cases hP : ρ P = 0
    · exact ⟨0, 1, by simp, by simp [hP]⟩
    · exact ⟨Q, P, hP, by rw [inv_div]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    obtain ⟨P', Q', hQ', rfl⟩ := hy
    exact ⟨P * P', Q * Q', by simp [hQ, hQ'], by rw [map_mul, map_mul, mul_div_mul_comm]⟩

structure Setting (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F) : Prop where
  cone : IsThetaCone L i τ M F ρ
  differentiable : ∀ c, Differentiable ℂ fun z => thetaFunction M τ z c
  ae_ne_zero : ∀ Q, Q ∉ thetaRelations L i τ M →
    ∀ᵐ z, MvPolynomial.eval₂ i (fun c => thetaFunction M τ z c) Q ≠ 0

def openFull (g : ℕ) : Filter (Fin g → ℂ) where
  sets := {s | ∃ U, IsOpen U ∧ volume Uᶜ = 0 ∧ U ⊆ s}
  univ_sets := ⟨Set.univ, isOpen_univ, by simp, subset_rfl⟩
  sets_of_superset := fun ⟨U, hU, h0, hs⟩ hst => ⟨U, hU, h0, hs.trans hst⟩
  inter_sets := fun ⟨U, hU, h0, hs⟩ ⟨V, hV, h0', ht⟩ =>
    ⟨U ∩ V, hU.inter hV, by rw [Set.compl_inter]; exact measure_union_null h0 h0',
      Set.inter_subset_inter hs ht⟩

theorem openFull_nhds {p : (Fin g → ℂ) → Prop} (h : ∀ᶠ z in openFull g, p z) :
    ∀ᶠ z in openFull g, ∀ᶠ w in 𝓝 z, p w := by
  obtain ⟨U, hU, h0, hs⟩ := h
  exact ⟨U, hU, h0, fun z hz => Filter.mem_of_superset (hU.mem_nhds hz) hs⟩

theorem ae_of_openFull {p : (Fin g → ℂ) → Prop} (h : ∀ᶠ z in openFull g, p z) :
    ∀ᵐ z, p z := by
  obtain ⟨U, _, h0, hs⟩ := h
  exact measure_mono_null (fun z hz => fun hU => hz (hs hU)) h0

theorem polyValue_openFull_ne_zero (hS : Setting i τ ρ)
    {Q : MvPolynomial (Characteristic g M) L} (hQ : ρ Q ≠ 0) :
    ∀ᶠ z in openFull g, polyValue i τ Q z ≠ 0 := by
  have hrel : Q ∉ thetaRelations L i τ M := by
    rw [← show RingHom.ker ρ = thetaRelations L i τ M from hS.cone]
    exact hQ
  have hae := hS.ae_ne_zero Q hrel
  have heq : ∀ z, polyValue i τ Q z =
      MvPolynomial.eval₂ i (fun c => thetaFunction M τ z c) Q := fun z => by
    simp [polyValue, twistedThetaValue]
  refine ⟨{z | polyValue i τ Q z ≠ 0}, ?_, ?_, subset_rfl⟩
  · exact isOpen_ne_fun (differentiable_polyValue hS.differentiable Q).continuous continuous_const
  · rw [ae_iff] at hae
    convert hae using 2
    ext z
    simp [heq]

theorem realizeFun_eq_div (hS : Setting i τ ρ) {k : F}
    {P Q : MvPolynomial (Characteristic g M) L} (hQ : ρ Q ≠ 0) (hk : k = ρ P / ρ Q) :
    ∀ᶠ z in openFull g, polyValue i τ Q z ≠ 0 ∧
      realizeFun i τ ρ k z = polyValue i τ P z / polyValue i τ Q z := by
  classical
  have hex : ∃ PQ : MvPolynomial (Characteristic g M) L × MvPolynomial (Characteristic g M) L,
      ρ PQ.2 ≠ 0 ∧ k = ρ PQ.1 / ρ PQ.2 := ⟨(P, Q), hQ, hk⟩
  have hspec := hex.choose_spec
  have hR : ∀ z, realizeFun i τ ρ k z =
      polyValue i τ hex.choose.1 z / polyValue i τ hex.choose.2 z := by
    intro z
    simp only [realizeFun, thetaRealize]
    split_ifs
    rfl
  have hρ : ρ (hex.choose.1 * Q - P * hex.choose.2) = 0 := by
    have h2 : ρ hex.choose.1 / ρ hex.choose.2 = ρ P / ρ Q := hspec.2.symm.trans hk
    rw [div_eq_div_iff hspec.1 hQ] at h2
    rw [map_sub, map_mul, map_mul, h2, sub_self]
  have key : ∀ z, polyValue i τ hex.choose.1 z * polyValue i τ Q z =
      polyValue i τ P z * polyValue i τ hex.choose.2 z := by
    intro z
    have h0 := polyValue_eq_zero hS.cone hρ z
    rw [← polyValue_mul, ← polyValue_mul]
    rw [← sub_eq_zero]
    simpa [polyValue, twistedThetaValue, MvPolynomial.eval₂_sub] using h0
  filter_upwards [polyValue_openFull_ne_zero hS hQ, polyValue_openFull_ne_zero hS hspec.1]
    with z hz hz'
  refine ⟨hz, ?_⟩
  rw [hR z, div_eq_div_iff hz' hz]
  exact key z

abbrev realizeK (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (a : thetaFunctionField hM ρ) : (Fin g → ℂ) → ℂ :=
  thetaRealize i τ (Equiv.refl _) (fun _ => 1) ρ (a : F)

theorem polyValue_neg (P : MvPolynomial (Characteristic g M) L) (z : Fin g → ℂ) :
    polyValue i τ (-P) z = -polyValue i τ P z := by
  simp [polyValue, twistedThetaValue, MvPolynomial.eval₂_neg]

theorem polyValue_C (l : L) (z : Fin g → ℂ) :
    polyValue i τ (MvPolynomial.C l : MvPolynomial (Characteristic g M) L) z = i l := by
  simp [polyValue, twistedThetaValue]

theorem realizeK_add (hS : Setting i τ ρ) (a b : thetaFunctionField hM ρ) :
    ∀ᶠ z in openFull g, realizeK i τ (a + b) z = realizeK i τ a z + realizeK i τ b z := by
  obtain ⟨P, Q, hQ, ha⟩ := exists_quotient a
  obtain ⟨P', Q', hQ', hb⟩ := exists_quotient b
  have hQQ : ρ (Q * Q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ hQ'
  have hab : ((a + b : thetaFunctionField hM ρ) : F) = ρ (P * Q' + P' * Q) / ρ (Q * Q') := by
    change (a : F) + (b : F) = _
    rw [ha, hb, div_add_div _ _ hQ hQ']
    simp only [map_add, map_mul]
    ring
  filter_upwards [realizeFun_eq_div hS hQ ha, realizeFun_eq_div hS hQ' hb,
    realizeFun_eq_div hS hQQ hab] with z h1 h2 h3
  change realizeFun i τ ρ _ z = realizeFun i τ ρ _ z + realizeFun i τ ρ _ z
  rw [h1.2, h2.2, h3.2, polyValue_add, polyValue_mul, polyValue_mul, polyValue_mul]
  have := h1.1
  have := h2.1
  field_simp

theorem realizeK_mul (hS : Setting i τ ρ) (a b : thetaFunctionField hM ρ) :
    ∀ᶠ z in openFull g, realizeK i τ (a * b) z = realizeK i τ a z * realizeK i τ b z := by
  obtain ⟨P, Q, hQ, ha⟩ := exists_quotient a
  obtain ⟨P', Q', hQ', hb⟩ := exists_quotient b
  have hQQ : ρ (Q * Q') ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ hQ'
  have hab : ((a * b : thetaFunctionField hM ρ) : F) = ρ (P * P') / ρ (Q * Q') := by
    change (a : F) * (b : F) = _
    rw [ha, hb, map_mul, map_mul, mul_div_mul_comm]
  filter_upwards [realizeFun_eq_div hS hQ ha, realizeFun_eq_div hS hQ' hb,
    realizeFun_eq_div hS hQQ hab] with z h1 h2 h3
  change realizeFun i τ ρ _ z = realizeFun i τ ρ _ z * realizeFun i τ ρ _ z
  rw [h1.2, h2.2, h3.2, polyValue_mul, polyValue_mul, mul_div_mul_comm]

theorem realizeK_neg (hS : Setting i τ ρ) (a : thetaFunctionField hM ρ) :
    ∀ᶠ z in openFull g, realizeK i τ (-a) z = -realizeK i τ a z := by
  obtain ⟨P, Q, hQ, ha⟩ := exists_quotient a
  have hna : ((-a : thetaFunctionField hM ρ) : F) = ρ (-P) / ρ Q := by
    change -(a : F) = _
    rw [ha, map_neg, neg_div]
  filter_upwards [realizeFun_eq_div hS hQ ha, realizeFun_eq_div hS hQ hna] with z h1 h2
  change realizeFun i τ ρ _ z = -realizeFun i τ ρ _ z
  rw [h1.2, h2.2, polyValue_neg, neg_div]

theorem realizeK_inv (hS : Setting i τ ρ) (a : thetaFunctionField hM ρ) :
    ∀ᶠ z in openFull g, realizeK i τ a⁻¹ z = (realizeK i τ a z)⁻¹ := by
  obtain ⟨P, Q, hQ, ha⟩ := exists_quotient a
  by_cases hP : ρ P = 0
  · have ha0 : (a : F) = 0 := by rw [ha, hP, zero_div]
    have hia : ((a⁻¹ : thetaFunctionField hM ρ) : F) = ρ 0 / ρ 1 := by
      change (a : F)⁻¹ = _
      rw [ha0, map_zero, zero_div, inv_zero]
    have h10 : ρ (1 : MvPolynomial (Characteristic g M) L) ≠ 0 := by simp
    have ha' : (a : F) = ρ 0 / ρ 1 := by rw [ha0, map_zero, zero_div]
    filter_upwards [realizeFun_eq_div hS h10 ha', realizeFun_eq_div hS h10 hia] with z h1 h2
    change realizeFun i τ ρ _ z = (realizeFun i τ ρ _ z)⁻¹
    rw [h1.2, h2.2]
    simp [polyValue, twistedThetaValue]
  · have hia : ((a⁻¹ : thetaFunctionField hM ρ) : F) = ρ Q / ρ P := by
      change (a : F)⁻¹ = _
      rw [ha, inv_div]
    filter_upwards [realizeFun_eq_div hS hQ ha, realizeFun_eq_div hS hP hia] with z h1 h2
    change realizeFun i τ ρ _ z = (realizeFun i τ ρ _ z)⁻¹
    rw [h1.2, h2.2, inv_div]

theorem realizeK_algebraMap (hS : Setting i τ ρ) (l : L) :
    ∀ᶠ z in openFull g,
      realizeK i τ (algebraMap L (thetaFunctionField hM ρ) l) z = i l := by
  have h10 : ρ (1 : MvPolynomial (Characteristic g M) L) ≠ 0 := by simp
  have hl : ((algebraMap L (thetaFunctionField hM ρ) l : thetaFunctionField hM ρ) : F) =
      ρ (MvPolynomial.C l) / ρ 1 := by
    rw [map_one, div_one, MvPolynomial.algHom_C]
    rfl
  filter_upwards [realizeFun_eq_div hS h10 hl] with z h1
  change realizeFun i τ ρ _ z = _
  rw [h1.2, polyValue_C]
  simp [polyValue, twistedThetaValue]

theorem realizeK_ne_zero (hS : Setting i τ ρ) {a : thetaFunctionField hM ρ} (ha : a ≠ 0) :
    ∀ᶠ z in openFull g, realizeK i τ a z ≠ 0 := by
  obtain ⟨P, Q, hQ, hPQ⟩ := exists_quotient a
  have hP : ρ P ≠ 0 := by
    intro hP
    apply ha
    apply Subtype.ext
    change (a : F) = 0
    rw [hPQ, hP, zero_div]
  filter_upwards [realizeFun_eq_div hS hQ hPQ, polyValue_openFull_ne_zero hS hP] with z h1 h2
  change realizeFun i τ ρ _ z ≠ 0
  rw [h1.2]
  exact div_ne_zero h2 h1.1

theorem realizeK_differentiableAt (hS : Setting i τ ρ) (a : thetaFunctionField hM ρ) :
    ∀ᶠ z in openFull g, DifferentiableAt ℂ (realizeK i τ a) z := by
  obtain ⟨P, Q, hQ, hPQ⟩ := exists_quotient a
  filter_upwards [openFull_nhds (realizeFun_eq_div hS hQ hPQ)] with z hz
  have hd : DifferentiableAt ℂ (fun w => polyValue i τ P w * (polyValue i τ Q w)⁻¹) z :=
    ((differentiable_polyValue hS.differentiable P) z).mul
      (((differentiable_polyValue hS.differentiable Q) z).inv hz.self_of_nhds.1)
  exact hd.congr_of_eventuallyEq (hz.mono fun w hw => by
    change realizeFun i τ ρ _ w = polyValue i τ P w * (polyValue i τ Q w)⁻¹
    rw [← div_eq_mul_inv]; exact hw.2)

theorem realizeK_sum (hS : Setting i τ ρ) {ι : Type} (s : Finset ι)
    (f : ι → thetaFunctionField hM ρ) :
    ∀ᶠ z in openFull g, realizeK i τ (∑ j ∈ s, f j) z = ∑ j ∈ s, realizeK i τ (f j) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [realizeK_algebraMap (hM := hM) hS 0] with z hz
    simpa using hz
  | @insert j s hj ih =>
    filter_upwards [ih, realizeK_add hS (f j) (∑ j ∈ s, f j)] with z h1 h2
    rw [Finset.sum_insert hj, Finset.sum_insert hj, h2, h1]

theorem realizeK_prod (hS : Setting i τ ρ) {ι : Type} (s : Finset ι)
    (f : ι → thetaFunctionField hM ρ) :
    ∀ᶠ z in openFull g, realizeK i τ (∏ j ∈ s, f j) z = ∏ j ∈ s, realizeK i τ (f j) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [realizeK_algebraMap (hM := hM) hS 1] with z hz
    simpa using hz
  | @insert j s hj ih =>
    filter_upwards [ih, realizeK_mul hS (f j) (∏ j ∈ s, f j)] with z h1 h2
    rw [Finset.prod_insert hj, Finset.prod_insert hj, h2, h1]

theorem realizeK_pow (hS : Setting i τ ρ) (a : thetaFunctionField hM ρ) (n : ℕ) :
    ∀ᶠ z in openFull g, realizeK i τ (a ^ n) z = realizeK i τ a z ^ n := by
  filter_upwards [realizeK_prod hS (Finset.range n) (fun _ => a)] with z hz
  simpa [Finset.prod_const, Finset.card_range] using hz

theorem realizeK_det (hS : Setting i τ ρ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (thetaFunctionField hM ρ)) :
    ∀ᶠ z in openFull g,
      realizeK i τ A.det z = (Matrix.of fun j k => realizeK i τ (A j k) z).det := by
  classical
  have hP : ∀ᶠ z in openFull g, ∀ σ : Equiv.Perm (Fin n),
      realizeK i τ (Equiv.Perm.sign σ • ∏ j, A (σ j) j) z =
        Equiv.Perm.sign σ • ∏ j, realizeK i τ (A (σ j) j) z := by
    rw [Filter.eventually_all]
    intro σ
    filter_upwards [realizeK_prod hS Finset.univ (fun j => A (σ j) j),
      realizeK_neg hS (∏ j, A (σ j) j)] with z h1 h2
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · rw [h, one_smul, one_smul, h1]
    · rw [h, Units.neg_smul, one_smul, Units.neg_smul, one_smul, h2, h1]
  filter_upwards [hP, realizeK_sum hS Finset.univ
    (fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ • ∏ j, A (σ j) j)] with z h1 h2
  rw [Matrix.det_apply, Matrix.det_apply, h2]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [h1 σ]
  simp only [Matrix.of_apply]

end Analytic

end ThetaRealize

end AbcNumberFields.ThetaHeights
