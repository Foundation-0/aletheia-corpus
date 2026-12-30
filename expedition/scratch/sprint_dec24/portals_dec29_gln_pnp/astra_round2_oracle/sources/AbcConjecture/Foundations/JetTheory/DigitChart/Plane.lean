module

public import AbcConjecture.Foundations.JetTheory.DigitChart.RemovingCarries
public import AbcConjecture.Foundations.Preliminaries.RationalNodes.Basic

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} [W.IsDense]

section Curve
variable (D : Digits W) {e e' : NameSampleSpace → ZMod p} {γ γ' : ℝ → ℝ≥0}

omit [W.IsDense] in
private theorem unif_form (ι : ℕ ↪ ℕ) {d : Vec p} (hd : d ≠ 0) : Unif (form p ι d) :=
  (unif_pi_iff.1 (unif_forms_prime ι (fun _ : Unit => d) (linearIndependent_unique_iff.2 hd))).1 ()

private theorem keptAll_inv (ι : ℕ ↪ ℕ) {u : W.M.F} (hu : IsRenamingInvariant u) : (D.B ι).KeptAll u := by
  refine (D.B ι).keptAll_of_inner_nonneg (fun d hd => ?_) fun φ hφ => ?_
  · have unif := unif_form ι hd
    rw [D.link ι 1 d (IsBoundedBorelProfile.const 1) hd, D.one _ unif, coneInner_comm,
      (inInvariantPolarCone_variableFiltration unif.1).inner_eq_zero_of_invariant ((fix_varFiltration unif.1).onFin unif.1) hu]
  · obtain ⟨i, hi⟩ := eventually_atTop.1 hφ.2
    have dep : DependsOn (hypVar ι i φ) (nms p ι i : Set Name) := fun _ _ e =>
      funext fun d => form_dependsOn ι d.2.1 e
    let B := Blk.names (nms p ι i)
    have on : B.LivesOnBlock (FZ W (hypVar ι i φ)) := (fix_varFiltration ⟨_, dep⟩).on (dependsOn_iff_on.1 dep)
    have neg : B.neg W = negCoordinateFiltration W (nms p ι i) := one_smul _ _
    have inN := (N'_shift B.opp ⟨B.inN.1, B.on_top.1.onFin⟩ ⟨B.inN.2, B.on_top.2.onFin⟩ (inInvariantPolarCone_variableFiltration ⟨_, dep⟩)
      (Blk.keeps_on on) 1).2
    rw [one_smul] at inN
    rw [D.oneH ι φ i hi hφ.1, ← neg, coneInner_comm, inN.inner_eq_zero_of_invariant ((cone_on B).1.box _ on _ B.on_top.2).onFin hu]

omit [W.IsDense] in
private theorem indep_basis :
    LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : Vec p), Finsupp.single 1 1] := by
  refine LinearIndependent.pair_iff.2 fun a b h => ?_
  simpa using And.intro (DFunLike.congr_fun h 0) (DFunLike.congr_fun h 1)

private theorem exists_plane (he : Unif (pair e e')) : ∃ (g : Ren) (B : Bands p W.M), B.m = D.m ∧
    (∀ u, IsRenamingInvariant u → B.KeptAll u) ∧ ∀ γ, IsBoundedBorelProfile p γ → ∀ C s, hR p C (fun v => D.band γ (planeLine e e' v)) s =
      g • hR p C (fun v => B.F γ (planeLine₂ p (Finsupp.single 0 1) (Finsupp.single 1 1) v)) s := by
  let ι := Function.Embedding.refl ℕ
  have hc : Unif (pair (coord p 0) (coord p 1)) := unif_two.1 (by
    convert unif_coord (Fact.out : p.Prime).two_le (Fin.valEmbedding (n := 2)) using 3 with ω α
    fin_cases α <;> rfl)
  obtain ⟨g, hg⟩ := conj' hc.1 he.1 fun c => (hc.2 c).trans (he.2 c).symm
  obtain rfl : variableMap₂ g (coord p 0) = e := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  obtain rfl : variableMap₂ g (coord p 1) = e' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨g, D.B ι, D.m_eq ι, fun u => keptAll_inv D ι, fun γ hγ C s => ?_⟩
  rw [smul_rationalNodeFiber]
  refine strongFiber_congr (fun v _ => ?_) s
  have line : form p ι (planeLine₂ p (Finsupp.single 0 1) (Finsupp.single 1 1) v) = planeLine (coord p 0) (coord p 1) v := by
    cases v with
    | infty => exact form_single ι 1
    | coe s => simp only [planeLine₂, planeLine, form_add, form_smul, form_single, ZMod.natCast_zmod_val]; rfl
  have ne : planeLine₂ p (Finsupp.single 0 1 : Vec p) (Finsupp.single 1 1) v ≠ 0 := by
    cases v with
    | infty => simp [planeLine₂]
    | coe s => exact fun h => by simpa [planeLine₂] using DFunLike.congr_fun h 0
  rw [D.link ι γ _ hγ ne, line, D.eqv γ hγ g _ (unif_pair_iff.1 (unif_line hc v).1).1]
  cases v <;> rfl

variable (he : Unif (pair e e')) (hγ : IsBoundedBorelProfile p γ) (C : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p))
include he hγ
theorem curve_nrm : nrm (hR p C (fun v => D.band γ (planeLine e e' v)) s) ^ 2 =
    ∫ μ, (curve_formula_nrm C).choose μ (γ μ) ∂D.m := by
  obtain ⟨g, B, hm, -, h⟩ := exists_plane D he
  rw [h γ hγ, ← coneInner_self, inner_smul_invariant, coneInner_self, (curve_formula_nrm C).choose_spec.2.2 _ B _ _ indep_basis γ hγ, hm]
theorem curve_add (hγ' : IsBoundedBorelProfile p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    hR p C (fun v => D.band (γ + γ') (planeLine e e' v)) s =
      hR p C (fun v => D.band γ (planeLine e e' v)) s ⊞₂ hR p C (fun v => D.band γ' (planeLine e e' v)) s := by
  obtain ⟨g, B, -, -, h⟩ := exists_plane D he
  rw [h γ hγ, h γ' hγ', h _ (hγ.add hγ'), B.curve_formula_add indep_basis hγ hγ' h0, g_box]
theorem inInvariantPolarCone_curve : InInvariantPolarCone (hR p C (fun v => D.band γ (planeLine e e' v)) s) := by
  classical
  obtain ⟨g, B, -, kept, h⟩ := exists_plane D he
  rw [h γ hγ]
  refine InInvariantPolarCone.g (fun u hu => ?_) g
  rcases C.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · rw [strongFiber_empty, coneInner_zero_left]
  have := (B.curve_formula indep_basis hγ C (fun v => if v = a then u else 0) (fun v _ => by
    split_ifs
    exacts [kept u hu, B.fibCone_keptAll.cone.zero]) s).2
  rw [strongFiber_single ha fun v _ hv => ite_eq_right hv, ite_eq_left rfl] at this
  exact this.le
omit [W.IsDense] in
theorem fix_pair_band_lineV (v : OnePoint (ZMod p)) : Fix (pair e e') (D.band γ (planeLine e e' v)) :=
  ((D.eqv γ hγ).fix (unif_pair_iff.1 (unif_line he v).1).1).mono fun ω ω' h =>
    congrArg Prod.fst ((unif_line he v).2.1 ω ω' h)
omit [W.IsDense] in
theorem curve_fix : Fix (pair e e') (hR p C (fun v => D.band γ (planeLine e e' v)) s) :=
  (fibCone_fix _).fib C _ s fun v _ => fix_pair_band_lineV D he hγ v
theorem band_line_box_band_coline : D.band γ (planeLine e e' s) ⊞₂ D.band γ (colineVar e e' s) = D.band γ e ⊞₂ D.band γ e' := by
  cases s with
  | infty => exact box_comm _ _
  | coe s =>
    simpa only [planeLine, colineVar, nsmul_eq_mul] using
      ShiftLe.nsmul (D.eqv γ hγ) (D.eqv γ hγ) (D.le hγ hγ fun _ _ => le_rfl) s.val he
end Curve

section Frames
variable {n : ℕ}
omit [W.IsDense] in
theorem IsDigitCone.digitSum_pair_mem {D : Digits W} {E₁ E₂ : NameSampleSpace → ZMod (p ^ n)} {𝒦 : Set W.M.F} (h : IsDigitCone D ![E₁, E₂] 𝒦)
    {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, IsBoundedBorelProfile p (γ i)) : JetTheory.digitSum D n γ E₁ ∈ 𝒦 ∧ JetTheory.digitSum D n γ E₂ ∈ 𝒦 :=
  ⟨h.digitSum hγ 0, h.digitSum hγ 1⟩
def frameMat (R : Type) [CommRing R] : OnePoint (ZMod p) → Matrix (Fin 2) (Fin 2) R
  | OnePoint.infty => !![0, 1; 1, 0]
  | (s : ZMod p) => !![1, s.val; 0, 1]
def flatLine (E₁ E₂ : NameSampleSpace → ZMod (p ^ n)) (s : OnePoint (ZMod p)) : NameSampleSpace → ZMod (p ^ n) :=
  flatLin (frameMat _ s 0) ![E₁, E₂]

omit [Fact p.Prime] in
theorem isUnit_frameMat (R : Type) [CommRing R] (s : OnePoint (ZMod p)) : IsUnit (frameMat R s) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  cases s <;> simp [frameMat]
omit [Fact p.Prime] in
theorem lin_frameMat {R : Type} [CommRing R] (E₁ E₂ : NameSampleSpace → R) (s : OnePoint (ZMod p)) :
    lin (frameMat R s 0) ![E₁, E₂] = planeLine E₁ E₂ s ∧ lin (frameMat R s 1) ![E₁, E₂] = colineVar E₁ E₂ s := by
  cases s <;> constructor <;> funext ω <;> simp [lin, frameMat, planeLine, colineVar]

variable (E₁ E₂ : NameSampleSpace → ZMod (p ^ (n + 1))) (s : OnePoint (ZMod p))
private theorem digitOfLinearForm_frameMat (i : ℕ) (α : Fin 2) :
    digitOfLinearForm i (frameMat _ s α) ![E₁, E₂] = lin (frameMat _ s α) ![dig p i ∘ E₁, dig p i ∘ E₂] := by
  funext ω
  cases s <;> fin_cases α <;> simp [-ZMod.castHom_apply, digitOfLinearForm, lin, frameMat, digit_zero_eq_castHom]
theorem digit_comp_flatLine {i : ℕ} (hi : i < n + 1) :
    dig p i ∘ flatLine E₁ E₂ s = planeLine (dig p i ∘ E₁) (dig p i ∘ E₂) s := by
  rw [flatLine, digit_comp_flatLin _ _ hi, digitOfLinearForm_frameMat, (lin_frameMat _ _ s).1]
omit [Fact p.Prime] in
theorem digit_comp_colineVar (i : ℕ) : dig p i ∘ colineVar E₁ E₂ s = colineVar (dig p i ∘ E₁) (dig p i ∘ E₂) s := by
  cases s <;> rfl
private theorem flatLin_frameMat :
    (fun α => flatLin (frameMat _ s α) ![E₁, E₂]) = ![flatLine E₁ E₂ s, colineVar E₁ E₂ s] := by
  refine funext (Fin.forall_fin_two.2 ⟨rfl, funext fun ω => (bijective_digits _).1 (funext fun i => ?_)⟩)
  have := digit_comp_flatLin (frameMat _ s 1) ![E₁, E₂] i.2
  rw [digitOfLinearForm_frameMat, (lin_frameMat _ _ s).2, ← digit_comp_colineVar] at this
  exact congrFun this ω
theorem sameLow_flatLine : SameLow ![E₁, E₂] ![flatLine E₁ E₂ s, colineVar E₁ E₂ s] :=
  flatLin_frameMat E₁ E₂ s ▸ sameLow_flatLin _ (isUnit_frameMat _ s)

variable {E₁ E₂} {D : Digits W} (hE : Unif (pair E₁ E₂))
include hE
theorem unif_flatLine : Unif (pair (flatLine E₁ E₂ s) (colineVar E₁ E₂ s)) :=
  unif_two.1 ((sameLow_flatLine E₁ E₂ s).unif (unif_two.2 hE))
theorem unif_digit_pair {i : ℕ} (hi : i < n + 1) : Unif (pair (dig p i ∘ E₁) (dig p i ∘ E₂)) := by
  obtain ⟨h₁, h₂, ind⟩ := unif_pair_iff.1 hE
  exact unif_pair_iff.2 ⟨h₁.comp (balanced_digit hi), h₂.comp (balanced_digit hi),
    ind.mono (fun _ _ => congrArg _) fun _ _ => congrArg _⟩
theorem chart_line (hp : 3 ≤ p) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, IsBoundedBorelProfile p (γ i)) (hγ' : ∀ i, IsBoundedBorelProfile p (γ' i))
    {x y : W.M.F} (hx : Fix (planeLine E₁ E₂ s) x) (hy : Fix (colineVar E₁ E₂ s) y)
    (nx : Near (ResidueFiltrationSum W _ (planeLine E₁ E₂ s)) x (digitSum D _ γ (planeLine E₁ E₂ s)))
    (ny : Near (ResidueFiltrationSum W _ (colineVar E₁ E₂ s)) y (digitSum D _ γ' (colineVar E₁ E₂ s))) :
    Near (XiV W _ ![E₁, E₂]) (x ⊞₂ y) (digitSum D _ γ (flatLine E₁ E₂ s) ⊞₂ digitSum D _ γ' (colineVar E₁ E₂ s)) := by
  obtain ⟨l₀, l₁⟩ := lin_frameMat E₁ E₂ s
  have := chart_flatLin (D := D) (unif_two.2 hE) (isUnit_frameMat _ s) (γ := ![γ, γ']) (x := ![x, y])
    (Fin.forall_fin_two.2 ⟨hγ, hγ'⟩) (Fin.forall_fin_two.2 ⟨l₀ ▸ hx, l₁ ▸ hy⟩)
    (Fin.forall_fin_two.2 ⟨l₀ ▸ nx, l₁ ▸ ny⟩) hp
  rwa [finsetBoxSum_fin_two, finsetBoxSum_fin_two, congrFun (flatLin_frameMat E₁ E₂ s) 1] at this
theorem digitSum_plane {δ : ℕ → ℝ → ℝ≥0} (hδ : ∀ i, IsBoundedBorelProfile p (δ i)) :
    digitSum D _ δ (flatLine E₁ E₂ s) ⊞₂ digitSum D _ δ (colineVar E₁ E₂ s) = digitSum D _ δ E₁ ⊞₂ digitSum D _ δ E₂ := by
  have split : ∀ {L₁ L₂ : NameSampleSpace → ZMod (p ^ (n + 1))}, Unif (pair L₁ L₂) → digitSum D _ δ L₁ ⊞₂ digitSum D _ δ L₂ =
      finsetBoxSum (Finset.range (n + 1)) fun i => D.band (δ i) (dig p i ∘ L₁) ⊞₂ D.band (δ i) (dig p i ∘ L₂) := fun hL => by
    obtain ⟨𝒦, h⟩ := exists_digitCone D (unif_two.2 hL)
    exact (h.flat.finsetBoxSum_box₂ (fun i hi => h.band (hδ i) 0 i (Finset.mem_range.1 hi))
      fun i hi => h.band (hδ i) 1 i (Finset.mem_range.1 hi)).symm
  rw [split hE, split (unif_flatLine s hE)]
  refine finsetBoxSum_congr₃ fun i hi => ?_
  rw [digit_comp_flatLine _ _ _ (Finset.mem_range.1 hi), digit_comp_colineVar,
    band_line_box_band_coline D (unif_digit_pair hE (Finset.mem_range.1 hi)) (hδ i)]
end Frames

end AbcFoundations.JetTheory
