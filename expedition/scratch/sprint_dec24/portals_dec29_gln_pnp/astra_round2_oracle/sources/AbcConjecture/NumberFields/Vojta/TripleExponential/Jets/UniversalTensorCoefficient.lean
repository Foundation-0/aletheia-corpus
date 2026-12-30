module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets.LinearSubstitutions

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four.TensorSection
open MvPolynomial WittJetsTheory AbcFoundations.WittJets.WittPolynomials AbcNumberFields.SharpDiscriminant.Aux AbcNumberFields.SharpDiscriminant.Forms AbcNumberFields.V.EffectiveHeightInequalities
open AbcNumberFields.SharpDiscriminant.Rat (Jet wittEval)
open AbcNumberFields.SharpDiscriminant.Core (Eqn)
open Fintype (card)

section Section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

def baseColumns {σ S : Type} [DecidableEq σ] [CommRing S] {r' r : ℕ}
    (x : Pt p (σ ⊕ Fin r) S) (ν : (σ ⊕ Fin r) × Fin r' → WittVector p S) :
    σ ⊕ Fin r → Fin r' ⊕ Fin r → S :=
  fun l => Sum.elim (fun a => (x l).coeff 0 * (ν (l, a)).coeff 0)
    fun k => if l = .inr k then (x (.inr k)).coeff 0 else 0

def univPoint (K σ : Type) [Field K] (r' r : ℕ) :
    Pt p (σ ⊕ Fin r) (O K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) :=
  fun l => uni p _ K (.inl l)

def univTangent (K σ : Type) [Field K] (r' r : ℕ) :
    (σ ⊕ Fin r) × Fin r' → WittVector p (O K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) :=
  fun la => uni p _ K (.inr la)

def tensorCoeff (K σ : Type) [Field K] [DecidableEq σ] (r' r w : ℕ) (Q : Jet K (m + 1) (σ ⊕ Fin r))
    (I : Mon fun _ : Fin r' ⊕ Fin r => m + 1) :
    O K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1 :=
  (lin p m (baseColumns (univPoint (p := p) (m := m) K σ r' r) (univTangent K σ r' r))
    (part p m w (shift p m (univPoint K σ r' r) Q))).coeff I

lemma ev_tensorCoeff {K Ω σ : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq σ]
    {r' r : ℕ} (w : ℕ) (Q : Jet K (m + 1) (σ ⊕ Fin r)) (I : Mon fun _ : Fin r' ⊕ Fin r => m + 1)
    (x : Pt p (σ ⊕ Fin r) Ω) (ν : (σ ⊕ Fin r) × Fin r' → WittVector p Ω) :
    ev K _ (Sum.elim x ν) (tensorCoeff (p := p) (m := m) K σ r' r w Q I) =
      (lin p m (baseColumns x ν) (part p m w (shift p m x Q))).coeff I := by
  classical
  set φ := ev K (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) (Sum.elim x ν) with hφ
  have hu : ∀ (v : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r') (j : ℕ), j < m + 1 →
      φ ((uni p (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) K v).coeff j) =
        (Sum.elim x ν v).coeff j := by
    intro v j hj
    have hX : (uni p (fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) K v).coeff j =
        X (⟨(v, j), hj⟩ : Var fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) := by
      simp only [AbcFoundations.WittJets.WittPolynomials.uni, WittVector.coeff_mk, hj, ↓reduceDIte]
      rfl
    rw [hX, hφ]
    exact AbcFoundations.WittJets.WittPolynomials.ev_X (p := p) (K := K) (Sum.elim x ν) _
  have hcols : (fun l k => (φ : _ →+* Ω)
      (baseColumns (univPoint (p := p) (m := m) K σ r' r) (univTangent K σ r' r) l k)) =
      baseColumns x ν := by
    funext l k
    rcases k with a | k
    · simp only [baseColumns, Sum.elim_inl, univPoint, univTangent, RingHom.coe_coe, map_mul]
      rw [hu _ 0 (Nat.succ_pos m), hu _ 0 (Nat.succ_pos m)]
      rfl
    · simp only [baseColumns, Sum.elim_inr, univPoint, RingHom.coe_coe]
      split_ifs
      · rw [hu _ 0 (Nat.succ_pos m)]
        rfl
      · exact map_zero _
  have hshift : shift p m (Pt.map (φ : _ →+* Ω) (univPoint (p := p) (m := m) K σ r' r)) Q =
      shift p m x Q := by
    refine shift_congr (fun l j hj => ?_) Q
    simp only [Pt.map, univPoint, WittVector.map_coeff, RingHom.coe_coe]
    rw [hu _ j hj]
    rfl
  have h1 : φ (tensorCoeff (p := p) (m := m) K σ r' r w Q I) =
      ((lin p m (baseColumns (univPoint (p := p) (m := m) K σ r' r) (univTangent K σ r' r))
        (part p m w (shift p m (univPoint K σ r' r) Q))).map (φ : _ →+* Ω)).coeff I :=
    (coeff_map _ _ _).symm
  rw [h1, map_lin, map_part, map_shift φ, hshift, hcols]

lemma dLe_mono_of_le {ι K : Type} [CommRing K] {dep : ι → ℕ} {γ γ' : ℝ} (h : γ ≤ γ')
    {f : O K dep} (hf : f ∈ weightedDegreeLE p dep K 1 γ) : f ∈ weightedDegreeLE p dep K 1 γ' := by
  rw [mem_dLe] at hf ⊢
  exact fun a ha => (hf a ha).trans h

omit [Fact p.Prime] in
lemma deg_one_nonneg {ι : Type} {dep : ι → ℕ} (a : Mon dep) :
    0 ≤ deg p (1 : ι → ℝ) a := by
  rw [deg, Finsupp.weight_apply]
  exact Finset.sum_nonneg fun v _ => by
    simp only [Pi.one_apply, one_mul, dv, nsmul_eq_mul]
    positivity

lemma one_mem_dLe {ι K : Type} [CommRing K] {dep : ι → ℕ} :
    (1 : O K dep) ∈ weightedDegreeLE p dep K 1 0 := by
  rw [mem_dLe]
  intro a ha
  have : a = 0 := by
    have h1 : (1 : O K dep) = monomial 0 1 := rfl
    rw [h1] at ha
    simpa using support_monomial_subset ha
  subst this
  simp [deg]

lemma pow_mem_dLe {ι K : Type} [CommRing K] {dep : ι → ℕ} {γ : ℝ} {f : O K dep}
    (hf : f ∈ weightedDegreeLE p dep K 1 γ) (n : ℕ) : f ^ n ∈ weightedDegreeLE p dep K 1 (n * γ) := by
  induction n with
  | zero => simpa using one_mem_dLe
  | succ n ih =>
    rw [pow_succ]
    have := dLe_mul ih hf
    convert this using 2
    push_cast
    ring

lemma X_zero_mem_dLe {ι K : Type} [CommRing K] (v : Var fun _ : ι => m + 1)
    (hv : v.1.2 = 0) : (X v : O K fun _ : ι => m + 1) ∈ weightedDegreeLE p _ K 1 (1 / (p : ℝ) ^ m) := by
  rw [mem_dLe]
  intro a ha
  have : a = Finsupp.single v 1 := by simpa using support_monomial_subset ha
  subst this
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [deg, Finsupp.weight_apply, Finsupp.sum_single_index, Pi.one_apply, one_mul, dv, hv,
    one_smul, zero_add, pow_one, zero_smul]
  rw [pow_succ]
  field_simp
  rfl

lemma coeff_mul_mem {ι κ K : Type} [CommRing K] {dep : ι → ℕ}
    {F G : O (O K dep) fun _ : κ => m + 1} {γ γ' : ℝ} (hF : ∀ b, F.coeff b ∈ weightedDegreeLE p dep K 1 γ)
    (hG : ∀ b, G.coeff b ∈ weightedDegreeLE p dep K 1 γ') : ∀ b, (F * G).coeff b ∈ weightedDegreeLE p dep K 1 (γ + γ') := by
  classical
  intro b
  rw [coeff_mul]
  exact Submodule.sum_mem _ fun x _ => dLe_mul (hF _) (hG _)

lemma coeff_one_mem {ι κ K : Type} [CommRing K] {dep : ι → ℕ} :
    ∀ b, (1 : O (O K dep) fun _ : κ => m + 1).coeff b ∈ weightedDegreeLE p dep K 1 0 := by
  classical
  intro b
  rw [coeff_one]
  split_ifs
  · exact one_mem_dLe
  · exact Submodule.zero_mem _

lemma coeff_pow_mem {ι κ K : Type} [CommRing K] {dep : ι → ℕ}
    {F : O (O K dep) fun _ : κ => m + 1} {γ : ℝ} (hF : ∀ b, F.coeff b ∈ weightedDegreeLE p dep K 1 γ) (n : ℕ) :
    ∀ b, (F ^ n).coeff b ∈ weightedDegreeLE p dep K 1 (n * γ) := by
  induction n with
  | zero => simpa using coeff_one_mem (p := p) (m := m)
  | succ n ih =>
    rw [pow_succ]
    intro b
    have := coeff_mul_mem ih hF b
    convert this using 2
    push_cast
    ring

lemma coeff_prod_mem {ι κ K α : Type} [CommRing K] {dep : ι → ℕ}
    (s : Finset α) (F : α → O (O K dep) fun _ : κ => m + 1) (γ : α → ℝ)
    (hF : ∀ i ∈ s, ∀ b, (F i).coeff b ∈ weightedDegreeLE p dep K 1 (γ i)) :
    ∀ b, (∏ i ∈ s, F i).coeff b ∈ weightedDegreeLE p dep K 1 (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using coeff_one_mem (p := p) (m := m)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact coeff_mul_mem (hF i (Finset.mem_insert_self i s))
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

lemma ev_univPoint_mem {K σ : Type} [Field K] {r' r : ℕ} {γ : ℝ}
    {f : O K fun _ : σ ⊕ Fin r => m + 1} (hf : f ∈ weightedDegreeLE p _ K 1 γ) :
    ev K _ (univPoint (p := p) (m := m) K σ r' r) f ∈ weightedDegreeLE p _ K 1 γ := by
  let φ : (Var fun _ : σ ⊕ Fin r => m + 1) →
      Var fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1 :=
    fun v => ⟨(.inl v.1.1, v.1.2), v.2⟩
  have hφ : Function.Injective φ := by
    intro v w h
    apply Subtype.ext
    have h' := congrArg Subtype.val h
    simp only [φ, Prod.mk.injEq, Sum.inl.injEq] at h'
    exact Prod.ext h'.1 h'.2
  have he : ev K _ (univPoint (p := p) (m := m) K σ r' r) f = rename φ f := by
    have : ev K _ (univPoint (p := p) (m := m) K σ r' r) = rename φ := by
      apply MvPolynomial.algHom_ext
      intro v
      rw [AbcFoundations.WittJets.WittPolynomials.ev_X, rename_X]
      simp only [univPoint, AbcFoundations.WittJets.WittPolynomials.uni, WittVector.coeff_mk]
      split_ifs with h
      · rfl
      · exact absurd v.2 h
    rw [this]
  classical
  rw [he, mem_dLe]
  rw [mem_dLe] at hf
  intro a ha
  rw [support_rename_of_injective hφ, Finset.mem_image] at ha
  obtain ⟨c, hc, rfl⟩ := ha
  refine le_trans (le_of_eq ?_) (hf c hc)
  simp only [deg, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_smul])]
  rfl

lemma taylorCoeff_mem {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] (d : ℕ)
    (Q : O K fun _ : ι => m + 1) (hQ : ∀ b ∈ Q.support, ∀ l, tw p b l ≤ (d + 1) * p ^ m)
    (a : Mon fun _ : ι => m + 1) :
    AbcFoundations.WittJets.WittPolynomials.D p K a Q ∈
      weightedDegreeLE p _ K 1 (((card ι * (d + 1) : ℕ) : ℝ) - deg p 1 a) := by
  rw [mem_dLe]
  intro c hc
  obtain ⟨b, hb, htw⟩ := tw_D hc
  rw [deg_eq_tw, deg_eq_tw]
  have hsum : ∑ i, tw p b i = ∑ i, tw p c i + ∑ i, tw p a i := by
    rw [htw]; simp [Finset.sum_add_distrib]
  have hb' : ∑ i, tw p b i ≤ card ι * ((d + 1) * p ^ m) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset ι) (tw p b) ((d + 1) * p ^ m)
      (fun i _ => hQ b hb i)
    simpa using this
  have hp : (0 : ℝ) < (p : ℝ) ^ m := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  rw [div_le_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
  have h1 : ((∑ i, tw p c i : ℕ) : ℝ) + ((∑ i, tw p a i : ℕ) : ℝ) ≤
      ((card ι * ((d + 1) * p ^ m) : ℕ) : ℝ) := by
    exact_mod_cast hsum ▸ hb'
  push_cast at h1 ⊢
  nlinarith

lemma uni_coeff_zero_mem {ι K : Type} [Field K] (i : ι) :
    (uni p (fun _ : ι => m + 1) K i).coeff 0 ∈ weightedDegreeLE p _ K 1 (1 / (p : ℝ) ^ m) := by
  have : (uni p (fun _ : ι => m + 1) K i).coeff 0 = X ⟨(i, 0), Nat.succ_pos m⟩ := by
    simp [AbcFoundations.WittJets.WittPolynomials.uni, WittVector.coeff_mk]
  rw [this]
  exact X_zero_mem_dLe _ rfl

lemma baseColumns_mem {K σ : Type} [Field K] [DecidableEq σ] {r' r : ℕ}
    (l : σ ⊕ Fin r) (k : Fin r' ⊕ Fin r) :
    baseColumns (univPoint (p := p) (m := m) K σ r' r) (univTangent K σ r' r) l k ∈
      weightedDegreeLE p _ K 1 (2 / (p : ℝ) ^ m) := by
  rcases k with a | k
  · have := dLe_mul (uni_coeff_zero_mem (p := p) (m := m) (K := K) (Sum.inl l))
      (uni_coeff_zero_mem (p := p) (m := m) (K := K) (Sum.inr (l, a)))
    refine dLe_mono_of_le (le_of_eq ?_) this
    ring
  · simp only [baseColumns, Sum.elim_inr]
    split_ifs
    · refine dLe_mono_of_le ?_ (uni_coeff_zero_mem (p := p) (m := m) (K := K) _)
      have : (0 : ℝ) ≤ 1 / (p : ℝ) ^ m := by positivity
      have h2 : 2 / (p : ℝ) ^ m = 2 * (1 / (p : ℝ) ^ m) := by ring
      linarith
    · exact Submodule.zero_mem _

omit [Fact p.Prime] in
lemma coeff_C_mul_X_mem {ι κ K : Type} [CommRing K] {dep : ι → ℕ} {γ : ℝ} {c : O K dep}
    (hc : c ∈ weightedDegreeLE p dep K 1 γ) (w : Var fun _ : κ => m + 1) (b : Mon fun _ : κ => m + 1) :
    (C c * X w : O (O K dep) fun _ : κ => m + 1).coeff b ∈ weightedDegreeLE p dep K 1 γ := by
  classical
  rw [coeff_C_mul, coeff_X]
  split_ifs
  · rw [mul_one]; exact hc
  · rw [mul_zero]; exact Submodule.zero_mem _

lemma lin_X_coeff_mem {K σ : Type} [Field K] [DecidableEq σ] {r' r : ℕ}
    (v : Var fun _ : σ ⊕ Fin r => m + 1) (b : Mon fun _ : Fin r' ⊕ Fin r => m + 1) :
    (∑ k, C (baseColumns (univPoint (p := p) (m := m) K σ r' r) (univTangent K σ r' r) v.1.1 k ^
        p ^ v.1.2) * (X ⟨(k, v.1.2), v.2⟩ : O _ fun _ : Fin r' ⊕ Fin r => m + 1)).coeff b ∈
      weightedDegreeLE p _ K 1 (2 * dv p v) := by
  rw [coeff_sum]
  refine Submodule.sum_mem _ fun k _ => coeff_C_mul_X_mem ?_ _ _
  refine dLe_mono_of_le (le_of_eq ?_) (pow_mem_dLe (baseColumns_mem v.1.1 k) _)
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [dv]
  push_cast
  rw [pow_succ, pow_succ]
  field_simp

lemma lin_coeff_mem {K σ : Type} [Field K] [DecidableEq σ] {r' r : ℕ} {θ : ℝ}
    (F : O (O K fun _ : (σ ⊕ Fin r) ⊕ (σ ⊕ Fin r) × Fin r' => m + 1) fun _ : σ ⊕ Fin r => m + 1)
    (hF : ∀ a, F.coeff a ∈ weightedDegreeLE p _ K 1 (θ - deg p 1 a)) (hdeg : ∀ a ∈ F.support, deg p 1 a ≤ θ)
    (I : Mon fun _ : Fin r' ⊕ Fin r => m + 1) :
    (lin p m (baseColumns (univPoint (p := p) (m := m) K σ r' r) (univTangent K σ r' r))
      F).coeff I ∈
      weightedDegreeLE p _ K 1 (2 * θ) := by
  classical
  rw [F.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [lin, aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  have hprod := coeff_prod_mem (p := p) (m := m) (K := K) a.support _ (fun v => a v * (2 * dv p v))
    (fun v _ => coeff_pow_mem (lin_X_coeff_mem (K := K) (σ := σ) (r' := r') (r := r) v) (a v))
  have hC : ∀ b, (C (F.coeff a) : O _ fun _ : Fin r' ⊕ Fin r => m + 1).coeff b ∈
      weightedDegreeLE p _ K 1 (θ - deg p 1 a) := by
    intro b
    rw [coeff_C]
    split_ifs
    · exact hF a
    · exact Submodule.zero_mem _
  have := coeff_mul_mem hC hprod I
  refine dLe_mono_of_le ?_ this
  have hsum : ∑ v ∈ a.support, (a v : ℝ) * (2 * dv p v) = 2 * deg p 1 a := by
    simp only [deg, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, nsmul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hsum]
  have := hdeg a ha
  linarith

lemma tensorCoeff_mem {K σ : Type} [Field K] [Fintype σ] [DecidableEq σ] {r' r : ℕ}
    (D w : ℕ) (Q : Jet K (m + 1) (σ ⊕ Fin r))
    (hQ : ∀ a ∈ Q.support, ∀ l, tw p a l ≤ (D + 1) * p ^ m)
    (I : Mon fun _ : Fin r' ⊕ Fin r => m + 1) :
    tensorCoeff (p := p) (m := m) K σ r' r w Q I ∈
      weightedDegreeLE p _ K 1 (3 * (card (σ ⊕ Fin r) * (D + 1)) : ℕ) := by
  classical
  have hθ0 : (0 : ℝ) ≤ ((card (σ ⊕ Fin r) * (D + 1) : ℕ) : ℝ) := by positivity
  have hF : ∀ a, (part p m w (shift p m (univPoint (p := p) (m := m) K σ r' r) Q)).coeff a ∈
      weightedDegreeLE p _ K 1 (((card (σ ⊕ Fin r) * (D + 1) : ℕ) : ℝ) - deg p 1 a) := by
    intro a
    rw [part, coeff_weightedHomogeneousComponent]
    split_ifs
    · rw [coeff_shift]
      exact ev_univPoint_mem (taylorCoeff_mem D Q hQ a)
    · exact Submodule.zero_mem _
  have hdeg : ∀ a ∈ (part p m w (shift p m (univPoint (p := p) (m := m) K σ r' r) Q)).support,
      deg p 1 a ≤ ((card (σ ⊕ Fin r) * (D + 1) : ℕ) : ℝ) := by
    intro a ha
    have hne := mem_support_iff.mp ha
    have h := hF a
    rw [mem_dLe] at h
    obtain ⟨c, hc⟩ : ((part p m w (shift p m (univPoint (p := p) (m := m) K σ r' r) Q)).coeff
        a).support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr fun h => hne (support_eq_empty.mp h)
    have := h c hc
    have := deg_one_nonneg (p := p) c
    linarith
  refine dLe_mono_of_le ?_ (lin_coeff_mem _ hF hdeg I)
  push_cast
  push_cast at hθ0
  linarith

lemma lin_id {ι S : Type} [Fintype ι] [DecidableEq ι] [CommRing S]
    (P : O S fun _ : ι => m + 1) :
    lin p m (fun l k : ι => if l = k then (1 : S) else 0) P = P := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h : lin p m (fun l k : ι => if l = k then (1 : S) else 0) = AlgHom.id S _ := by
    apply MvPolynomial.algHom_ext
    intro v
    simp only [lin, aeval_X, AlgHom.id_apply]
    rw [Finset.sum_eq_single v.1.1]
    · simp
      rfl
    · intro k _ hk
      simp [Ne.symm hk, hp]
    · simp
  rw [h]
  rfl

lemma tensor_ne_zero (hInv : Invariance) {K Ω σ κ : Type} [Field K] [CharP K p] [Field Ω]
    [Algebra K Ω] [Finite σ] [DecidableEq σ] [Fintype κ] {r' r : ℕ}
    (Q : Jet K (m + 1) (σ ⊕ Fin r)) (x : Pt p (σ ⊕ Fin r) Ω) (A : σ ⊕ Fin r → κ → Ω)
    (ν : (σ ⊕ Fin r) × Fin r' → WittVector p Ω) (w : ℕ) (hx : ∀ l, (x l).coeff 0 ≠ 0)
    (hw : Above p m w (shift p m x Q)) (hsl : Slides p m K x fun l k => (x l).coeff 0 * A l k)
    (hspan : ∀ z : σ → Ω, ∃ (b : κ → Ω) (b' : Fin r' → Ω),
      ∀ s, z s = ∑ k, A (.inl s) k * b k + ∑ a, (ν (.inl s, a)).coeff 0 * b' a)
    (hP : part p m w (shift p m x Q) ≠ 0) :
    lin p m (baseColumns x ν) (part p m w (shift p m x Q)) ≠ 0 := by
  have := Fintype.ofFinite σ
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  intro hT
  apply hP
  choose bb bb' hbb using fun l' : σ ⊕ Fin r => hspan fun s =>
    (if (Sum.inl s : σ ⊕ Fin r) = l' then (1 : Ω) else 0) / (x (.inl s)).coeff 0
  let Cm : Fin r' ⊕ Fin r → σ ⊕ Fin r → Ω := fun a l' => Sum.elim (fun a => bb' l' a)
    (fun k => (if (Sum.inr k : σ ⊕ Fin r) = l' then (1 : Ω) else 0) / (x (.inr k)).coeff 0 -
      ∑ a, (ν (.inr k, a)).coeff 0 * bb' l' a - ∑ k', A (.inr k) k' * bb l' k') a
  let b : κ → σ ⊕ Fin r → Ω := fun k l' => bb l' k
  have claim : ∀ l l', (if l = l' then (1 : Ω) else 0) = ∑ a, baseColumns x ν l a * Cm a l' +
      ∑ k, algebraMap Ω Ω ((x l).coeff 0 * A l k) * b k l' := by
    intro l l'
    rcases l with s | k
    · have h := hbb l' s
      have hx0 := hx (.inl s)
      simp only [baseColumns, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Cm, b,
        reduceCtorEq, ite_false, zero_mul, Finset.sum_const_zero, add_zero,
        Algebra.algebraMap_self, RingHom.id_apply]
      have e1 : ∑ a, (x (.inl s)).coeff 0 * (ν (.inl s, a)).coeff 0 * bb' l' a +
          ∑ k, (x (.inl s)).coeff 0 * A (.inl s) k * bb l' k = (x (.inl s)).coeff 0 *
          (∑ k, A (.inl s) k * bb l' k + ∑ a, (ν (.inl s, a)).coeff 0 * bb' l' a) := by
        simp only [mul_add, Finset.mul_sum, mul_assoc]
        ring
      rw [e1, ← h]
      field_simp
    · have hx0 := hx (.inr k)
      simp only [baseColumns, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Cm, b,
        Algebra.algebraMap_self, RingHom.id_apply, Sum.inr.injEq, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      field_simp
      simp only [Finset.mul_sum, mul_assoc]
      ring
  have key := hInv p m K Ω (σ ⊕ Fin r) κ (σ ⊕ Fin r) Q x (fun l k => (x l).coeff 0 * A l k) w hw
    hsl Ω (fun l l' => ∑ a, baseColumns x ν l a * Cm a l') b
  have hfun : (fun l a => ∑ a', baseColumns x ν l a' * Cm a' a +
      ∑ k, algebraMap Ω Ω ((fun l k => (x l).coeff 0 * A l k) l k) * b k a) =
      fun l k => if l = k then (1 : Ω) else 0 := by
    funext l a
    exact (claim l a).symm
  rw [hfun, Algebra.algebraMap_self, MvPolynomial.map_id, lin_id, ← lin_lin, hT, map_zero] at key
  exact key
end Section

end AbcNumberFields.V.Four.TensorSection
