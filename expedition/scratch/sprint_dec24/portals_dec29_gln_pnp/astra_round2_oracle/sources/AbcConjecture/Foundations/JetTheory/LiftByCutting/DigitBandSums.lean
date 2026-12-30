module

public import AbcConjecture.Foundations.JetTheory.LiftByCutting.NegativeParts
public import AbcConjecture.Foundations.JetTheory.DigitBandCharts

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.CutLift
open HCone Hadamard

section Prod
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
def tens (x : (NameSampleSpace → Γ) → W.M.F) (y : (NameSampleSpace → Δ) → W.M.F) (e : NameSampleSpace → Γ × Δ) : W.M.F :=
  x (Prod.fst ∘ e) ⊞₂ y (Prod.snd ∘ e)

theorem unif_parts {e : NameSampleSpace → Γ × Δ} (he : Unif e) :
    Unif (Prod.fst ∘ e) ∧ Unif (Prod.snd ∘ e) ∧ Indep (Prod.fst ∘ e) (Prod.snd ∘ e) := unif_pair_iff.1 he

variable [W.IsDense]
theorem inInvariantPolarCone_box_pair {x : (NameSampleSpace → Γ) → W.M.F} {y : (NameSampleSpace → Δ) → W.M.F} (hx : IsNormalPoint x) (hy : IsNormalPoint y) {e : NameSampleSpace → Γ}
    {e' : NameSampleSpace → Δ} (he : Unif (pair e e')) : InInvariantPolarCone (x e ⊞₂ y e') :=
  let ⟨u, u', i⟩ := unif_pair_iff.1 he
  (N_box_var i (hx.inN e u) (hx.eqv.fix u) (hy.eqv.fix u')).2 (hy.inN e' u')
omit [W.IsDense] in
theorem fix_pair {x : (NameSampleSpace → Γ) → W.M.F} {y : (NameSampleSpace → Δ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {e : NameSampleSpace → Γ}
    {e' : NameSampleSpace → Δ} (he : Unif (pair e e')) : Fix (pair e e') (x e ⊞₂ y e') :=
  let ⟨u, u', _⟩ := unif_pair_iff.1 he
  (cone_fix _).1.box _ ((hx.fix u).mono (funOf_fst e e')) _ ((hy.fix u').mono (funOf_snd e e'))

theorem isNormalPoint_tens {x : (NameSampleSpace → Γ) → W.M.F} {y : (NameSampleSpace → Δ) → W.M.F} (hx : IsNormalPoint x) (hy : IsNormalPoint y) : IsNormalPoint (tens x y) where
  eqv g e he := by
    rw [tens, g_box, hx.eqv g _ (unif_parts he).1, hy.eqv g _ (unif_parts he).2.1]; rfl
  inN e he := inInvariantPolarCone_box_pair hx hy he
omit [W.IsDense] in
theorem isNormalPoint_smul {x : (NameSampleSpace → Γ) → W.M.F} (hx : IsNormalPoint x) (c : ℝ≥0) : IsNormalPoint fun e => c • x e where
  eqv g e he := by rw [smul_comm, hx.eqv g e he]
  inN e he := (hx.inN e he).smul c

variable [AddCommGroup Γ] [AddCommGroup Δ]
theorem le_tens {x x' : (NameSampleSpace → Γ) → W.M.F} {y y' : (NameSampleSpace → Δ) → W.M.F} (hx : IsNormalPoint x) (hx' : IsNormalPoint x') (hy : Eqv y)
    (hy' : Eqv y') (h : ShiftLe x x') (h' : ShiftLe y y') : ShiftLe (tens x y) (tens x' y') := by
  have shuffle : ∀ e e', Unif (pair e e') → tens x y e ⊞₂ tens x' y' e' =
      (x (Prod.fst ∘ e) ⊞₂ x' (Prod.fst ∘ e')) ⊞₂ (y (Prod.snd ∘ e) ⊞₂ y' (Prod.snd ∘ e')) ∧
      Unif (pair (Prod.fst ∘ e) (Prod.fst ∘ e')) ∧ Unif (pair (Prod.snd ∘ e) (Prod.snd ∘ e')) := fun e e' he => by
    obtain ⟨u, u', i⟩ := unif_parts (he.comp (balanced_equiv (Equiv.prodProdProdComm Γ Δ Γ Δ)))
    change Unif (pair (Prod.fst ∘ e) (Prod.fst ∘ e')) at u
    change Unif (pair (Prod.snd ∘ e) (Prod.snd ∘ e')) at u'
    exact ⟨(N_prod_var i (hx.inN _ (unif_parts u).1) (hx'.inN _ (unif_parts u).2.1) (inInvariantPolarCone_box_pair hx hx' u)
      ((hx.eqv.fix (unif_parts u).1).mono (funOf_comp _ _)) ((hx'.eqv.fix (unif_parts u).2.1).mono (funOf_comp _ _))
      ((hy.fix (unif_parts u').1).mono (funOf_comp _ _))
      ((hy'.fix (unif_parts u').2.1).mono (funOf_comp _ _))).2.2, u, u'⟩
  intro e e' he
  obtain ⟨u, u', i⟩ := unif_pair_iff.1 he
  have sh := Indep.shear u i fun z => Equiv.addRight z
  obtain ⟨e₂, u₁, u₂⟩ := shuffle e e' he
  rw [e₂, (shuffle (fun ω => e ω + e' ω) e' (unif_pair_iff.2 ⟨sh.1, u', sh.2⟩)).1, ← h _ _ u₁, ← h' _ _ u₂]
  rfl

theorem NegData.tens {θ : ℝ≥0} {M P : (NameSampleSpace → Γ) → W.M.F} {M' P' : (NameSampleSpace → Δ) → W.M.F} (h : NegData θ M P)
    (h' : NegData θ M' P') : NegData θ (tens M M') (tens P P') := by
  have top : ∀ e : NameSampleSpace → Γ × Δ, Unif e → CutLift.tens (fun e => θ • FZ W e) (fun e => θ • FZ W e) e = θ • FZ W e :=
    fun e he => by rw [CutLift.tens, ← smul_box, ← (varFiltration_pair (unif_parts he).2.2).1]; rfl
  refine ⟨isNormalPoint_tens h.nM h'.nM, isNormalPoint_tens h.nP h'.nP, fun e he => ?_, fun e e' he => ?_, fun e he => ?_⟩
  · obtain ⟨u, u', i⟩ := unif_parts he
    rw [← top e he, CutLift.tens, CutLift.tens, CutLift.tens, ← h.sum _ u, ← h'.sum _ u']
    exact (N_prod_var i (h.nP.inN _ u) (h.nM.inN _ u) (h.sum _ u ▸ (inInvariantPolarCone_variableFiltration u.1).smul θ) (h.nP.eqv.fix u)
      (h.nM.eqv.fix u) (h'.nP.eqv.fix u') (h'.nM.eqv.fix u')).2.2
  · beta_reduce
    rw [← top e' (unif_parts he).2.1]
    exact le_tens h.nM (isNormalPoint_smul isNormalPoint_FZ θ) h'.nM.eqv (isNormalPoint_smul isNormalPoint_FZ θ).eqv h.le h'.le e e' he
  · rw [CutLift.tens, CutLift.tens, ← h.neg _ (unif_parts he).1, ← h'.neg _ (unif_parts he).2.1]; rfl
end Prod

variable {p : ℕ} [Fact p.Prime] {W : ResData p} {n : ℕ}
def digitVectorEquiv (p : ℕ) [Fact p.Prime] (n : ℕ) : ZMod (p ^ n) ≃ (Fin n → ZMod p) := Equiv.ofBijective _ (bijective_digits n)
def pl (c c' : ZMod p) (L L' : NameSampleSpace → ZMod (p ^ n)) : NameSampleSpace → ZMod (p ^ n) := fun ω =>
  (digitVectorEquiv p n).symm (c • digitVectorEquiv p n (L ω) + c' • digitVectorEquiv p n (L' ω))

theorem digit_digitVectorEquiv_symm (v : Fin n → ZMod p) {i : ℕ} (hi : i < n) : dig p i ((digitVectorEquiv p n).symm v) = v ⟨i, hi⟩ :=
  congrFun ((digitVectorEquiv p n).apply_symm_apply v) ⟨i, hi⟩
theorem digit_comp_pl (c c' : ZMod p) (L L' : NameSampleSpace → ZMod (p ^ n)) {i : ℕ} (hi : i < n) :
    dig p i ∘ pl c c' L L' = fun ω => c * dig p i (L ω) + c' * dig p i (L' ω) :=
  funext fun _ => digit_digitVectorEquiv_symm _ hi
theorem uniform_carryFreeForm {c : ZMod p} (hc : c ≠ 0) (c' : ZMod p) {L L' : NameSampleSpace → ZMod (p ^ n)} (h : Unif (pair L L')) :
    Unif (pair (pl c c' L L') L') :=
  unif_bij h (f := fun x => ((digitVectorEquiv p n).symm (c • digitVectorEquiv p n x.1 + c' • digitVectorEquiv p n x.2), x.2))
    (Finite.injective_iff_bijective.1 fun x y e => by
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      replace e₂ : x.2 = y.2 := e₂
      have e₃ := (digitVectorEquiv p n).symm.injective e₁
      rw [e₂, add_left_inj] at e₃
      exact Prod.ext ((digitVectorEquiv p n).injective (smul_right_injective _ hc e₃)) e₂)
theorem unif_swap {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {e : NameSampleSpace → Γ} {e' : NameSampleSpace → Δ} (h : Unif (pair e e')) :
    Unif (pair e' e) := unif_bij h Prod.swap_bijective
theorem uniform_digit_pair {L L' : NameSampleSpace → ZMod (p ^ n)} (h : Unif (pair L L')) {i : ℕ} (hi : i < n) :
    Unif (pair (dig p i ∘ L) (dig p i ∘ L')) :=
  let ⟨u, u', ind⟩ := unif_pair_iff.1 h
  unif_pair_iff.2 ⟨u.comp (balanced_digit hi), u'.comp (balanced_digit hi), ind.mono (funOf_comp _ _) (funOf_comp _ _)⟩
theorem unif_vec {Γ : Type} [Fintype Γ] {e e' : NameSampleSpace → Γ} (h : Unif (pair e e')) :
    Unif fun ω (α : Fin 2) => ![e, e'] α ω := by
  convert h.comp (balanced_equiv (finTwoArrowEquiv Γ).symm) using 2 with ω
  funext α
  fin_cases α <;> rfl

variable [W.IsDense] (D : Digits W) {γ γ' δ δ' : ℕ → ℝ → ℝ≥0} {L L' : NameSampleSpace → ZMod (p ^ n)}
theorem band_box_band_shear {γ γ' : ℝ → ℝ≥0} (hγ : IsBoundedBorelProfile p γ) (hγ' : IsBoundedBorelProfile p γ')
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) {e e' : NameSampleSpace → ZMod p} (he : Unif (pair e e')) {c : ZMod p} (hc : c ≠ 0)
    (c' : ZMod p) : D.band γ (fun ω => c * e ω + c' * e' ω) ⊞₂ D.band γ' e' = D.band γ e ⊞₂ D.band γ' e' := by
  obtain ⟨u, u', i⟩ := unif_pair_iff.1 he
  have sh := Indep.shear u i fun _ => Equiv.mulLeft₀ c hc
  have := (D.le hγ hγ' h).nsmul (D.eqv γ hγ) (D.eqv γ' hγ') c'.val (unif_pair_iff.2 ⟨sh.1, u', sh.2⟩)
  simpa [D.unit hγ u hc] using this

theorem digitSum_box (hγ : ∀ i, IsBoundedBorelProfile p (γ i)) (hγ' : ∀ i, IsBoundedBorelProfile p (γ' i)) (h : Unif (pair L L')) :
    digitSum D n γ L ⊞₂ digitSum D n γ' L' =
      finsetBoxSum (Finset.range n) fun i => D.band (γ i) (dig p i ∘ L) ⊞₂ D.band (γ' i) (dig p i ∘ L') := by
  have u := h.comp (balanced_equiv (((digitVectorEquiv p n).prodCongr (digitVectorEquiv p n)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _).symm))
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (σ := Fin n ⊕ Fin n)
    (E := Sum.elim (fun i => dig p i ∘ L) fun i => dig p i ∘ L') (by
      convert u using 2 with ω
      funext α
      cases α <;> rfl)
  exact finsetBox_box flat (fun i hi => mem _ (.inl ⟨i, Finset.mem_range.1 hi⟩) (hγ i))
    fun i hi => mem _ (.inr ⟨i, Finset.mem_range.1 hi⟩) (hγ' i)

theorem digitSum_shear (hγ : ∀ i, IsBoundedBorelProfile p (γ i)) (hγ' : ∀ i, IsBoundedBorelProfile p (γ' i))
    (hle : ∀ i, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ i μ ≤ γ' i μ) (h : Unif (pair L L')) {c : ZMod p} (hc : c ≠ 0)
    (c' : ZMod p) : digitSum D n γ (pl c c' L L') ⊞₂ digitSum D n γ' L' = digitSum D n γ L ⊞₂ digitSum D n γ' L' := by
  rw [digitSum_box D hγ hγ' h, digitSum_box D hγ hγ' (uniform_carryFreeForm hc c' h)]
  refine finsetBox_congr₂ fun i hi => ?_
  rw [digit_comp_pl c c' L L' (Finset.mem_range.1 hi)]
  exact band_box_band_shear D (hγ i) (hγ' i) (hle i) (uniform_digit_pair h (Finset.mem_range.1 hi)) hc c'

theorem digitSum_congr (hγ : ∀ i, IsBoundedBorelProfile p (γ i)) (hγ' : ∀ i, IsBoundedBorelProfile p (γ' i))
    (h : ∀ i < n, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ i μ = γ' i μ) (hL : Unif L) : digitSum D n γ L = digitSum D n γ' L := by
  refine finsetBox_congr₂ fun i hi => D.congr (hγ i) (hγ' i) (hL.comp (balanced_digit (Finset.mem_range.1 hi))) ?_
  filter_upwards [show Set.Ico (1 : ℝ) p ∈ ae D.m from D.m_mass.2.1] with μ hμ using h i (Finset.mem_range.1 hi) μ hμ

theorem digitSum_single₂ {m : ℕ} (hm : m < n) (a : ℝ → ℝ≥0) (hL : Unif L) :
    digitSum D n (fun i => if i = m then a else 0) L = D.band a (dig p m ∘ L) := by
  rw [digitSum, finsetBox_single (Finset.mem_range.2 hm) fun i hi hne => by
    rw [ite_eq_right hne, D.zero (hL.comp (balanced_digit (Finset.mem_range.1 hi)))], ite_eq_left rfl]

theorem digitSum_zero₂ (hL : Unif L) : digitSum D n 0 L = 0 :=
  finsetBox_zero fun _ hi => D.zero (hL.comp (balanced_digit (Finset.mem_range.1 hi)))

theorem digitSum_const (θ : ℝ≥0) (hL : Unif L) : digitSum D n (fun _ _ => θ) L = θ • FZ W L := by
  have one : ∀ _ : ℕ, IsBoundedBorelProfile p 1 := fun _ => IsBoundedBorelProfile.const 1
  rw [← digitSum_one (D := D) hL, ← (digitSum_add one one θ hL).2.1]
  congr 1
  funext i μ
  simp

theorem two_add (hγ : ∀ i, IsBoundedBorelProfile p (γ i)) (hγ' : ∀ i, IsBoundedBorelProfile p (γ' i)) (hδ : ∀ i, IsBoundedBorelProfile p (δ i))
    (hδ' : ∀ i, IsBoundedBorelProfile p (δ' i)) (h : Unif (pair L L')) :
    digitSum D n (γ + δ) L ⊞₂ digitSum D n (γ' + δ') L' =
      (digitSum D n γ L ⊞₂ digitSum D n γ' L') ⊞₂ (digitSum D n δ L ⊞₂ digitSum D n δ' L') ∧
    ip (digitSum D n γ L ⊞₂ digitSum D n γ' L') (digitSum D n δ L ⊞₂ digitSum D n δ' L') =
      ip (digitSum D n γ L) (digitSum D n δ L) + ip (digitSum D n γ' L') (digitSum D n δ' L') := by
  obtain ⟨u, u', i⟩ := unif_pair_iff.1 h
  have e := (digitSum_add (D := D) hγ hδ 1 u).1
  have := N_prod_var i ((isNormalPoint_digitSum hγ).inN L u) ((isNormalPoint_digitSum hδ).inN L u)
    (e ▸ (isNormalPoint_digitSum (γ := γ + δ) fun i => (hγ i).add (hδ i)).inN L u) ((isNormalPoint_digitSum (D := D) hγ).eqv.fix u)
    ((isNormalPoint_digitSum (D := D) hδ).eqv.fix u) ((isNormalPoint_digitSum (D := D) hγ').eqv.fix u') ((isNormalPoint_digitSum (D := D) hδ').eqv.fix u')
  exact ⟨by rw [this.2.2, e, (digitSum_add hγ' hδ' 1 u').1], this.2.1⟩

def dS (D : Digits W) (γ : ℕ → ℝ → ℝ≥0) (e : NameSampleSpace → Fin n → ZMod p) : W.M.F := digitSum D n γ ((digitVectorEquiv p n).symm ∘ e)

theorem isNormalPoint_digitBandSum (hγ : ∀ i, IsBoundedBorelProfile p (γ i)) : IsNormalPoint (dS (n := n) D γ) :=
  ⟨(isNormalPoint_digitSum hγ).eqv.comp (balanced_equiv _), fun _ he => (isNormalPoint_digitSum hγ).inN _ (he.comp (balanced_equiv _))⟩

theorem negData_digitSum (hγ : ∀ i, IsBoundedBorelProfile p (γ i)) (θ : ℝ≥0) :
    NegData θ (dS (n := n) D (γ ⊓ fun _ _ => θ)) (dS D ((fun _ _ => θ) - γ)) := by
  have hM : ∀ i, IsBoundedBorelProfile p ((γ ⊓ fun _ _ => θ) i) := fun i => (hγ i).min measurable_const
  have hP : ∀ i, IsBoundedBorelProfile p (((fun _ _ => θ) - γ : ℕ → ℝ → ℝ≥0) i) := fun i => (IsBoundedBorelProfile.const θ).sub (hγ i).1
  have top : ∀ e : NameSampleSpace → Fin n → ZMod p, Unif e → digitSum D n (fun _ _ => θ) ((digitVectorEquiv p n).symm ∘ e) = θ • FZ W e :=
    fun e he => by
      rw [digitSum_const D θ (he.comp (balanced_equiv _)),
        varFiltration_congr (funOf_comp e _) fun _ _ h => (digitVectorEquiv p n).symm.injective h]
  refine ⟨isNormalPoint_digitBandSum D hM, isNormalPoint_digitBandSum D hP, fun e he => ?_, fun e e' he => ?_, fun e he => ?_⟩
  · rw [dS, dS, ← (digitSum_add hP hM 1 (he.comp (balanced_equiv _))).1, ← top e he]
    congr 1
    funext i μ
    simp [min_comm (γ i μ), tsub_add_min]
  · have := digitSum_shear D (L := (digitVectorEquiv p n).symm ∘ e) (L' := (digitVectorEquiv p n).symm ∘ e') hM (fun _ => IsBoundedBorelProfile.const θ)
      (fun _ _ _ => inf_le_right)
      (he.comp (balanced_equiv ((digitVectorEquiv p n).symm.prodCongr (digitVectorEquiv p n).symm))) one_ne_zero 1
    rwa [top e' (unif_parts he).2.1, show pl 1 1 ((digitVectorEquiv p n).symm ∘ e) ((digitVectorEquiv p n).symm ∘ e') =
      (digitVectorEquiv p n).symm ∘ fun ω => e ω + e' ω from funext fun ω => by simp [pl]] at this
  · refine finsetBox_congr₂ fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [← D.unit (hM i) ((he.comp (balanced_equiv (digitVectorEquiv p n).symm)).comp (balanced_digit hi))
      (neg_ne_zero.2 one_ne_zero)]
    congr 1
    funext ω
    simp [digit_digitVectorEquiv_symm _ hi]

end AbcFoundations.JetTheory.CutLift
