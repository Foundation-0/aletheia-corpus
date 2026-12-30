import AbcConjecture.NumberFields.AllDegrees.SingleScale.Implications
import AbcConjecture.NumberFields.AllDegrees.SingleScale.UnitArithmetic
import AbcConjecture.NumberFields.Effective.IntegerVariables.Main

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality
open AbcNumberFields.E (IVar Off mvF HatAt)
open AbcNumberFields.E.Scale (app)

private theorem exists_matrix_of_onto {α β : Type} [Fintype α] [DecidableEq β]
    {φ : (α → ℤ) → β → ℤ} (h : Onto φ) :
    ∃ (L : Matrix β α ℤ) (R : Matrix α β ℤ), L * R = 1 ∧ ∀ v, φ v = L.mulVec v := by
  classical
  let f : (α → ℤ) →+ (β → ℤ) := AddMonoidHom.mk' φ h.1
  have hf : ∀ v, φ v = (Matrix.of fun b a => φ (Pi.single a 1) b).mulVec v := by
    intro v
    have hv : v = ∑ a, v a • Pi.single a (1 : ℤ) := by
      ext b
      simp [Finset.sum_apply, Pi.single_apply]
    have hs : φ v = ∑ a, v a • φ (Pi.single a 1) := by
      conv_lhs => rw [hv]
      change f _ = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun a _ => map_zsmul f (v a) (Pi.single a 1)
    rw [hs]
    ext b
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  choose u hu using fun b : β => h.2 (Pi.single b 1)
  refine ⟨Matrix.of fun b a => φ (Pi.single a 1) b, Matrix.of fun a b => u b a, ?_, hf⟩
  ext b b'
  have hb := congrFun ((hf (u b')).symm.trans (hu b')) b
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at hb
  simp only [Matrix.mul_apply, Matrix.of_apply, hb, Matrix.one_apply, Pi.single_apply]

private theorem rows_eq_mul {R 𝒜 𝒜' σ : Type} [CommRing R] [Fintype 𝒜] [Fintype 𝒜']
    {φ : (𝒜' → ℤ) → 𝒜 → ℤ} {w : σ → 𝒜 → R} {w' : σ → 𝒜' → R}
    (h : Pulls φ w w') {L : Matrix 𝒜 𝒜' ℤ} (hL : ∀ v, φ v = L.mulVec v) (α : σ) (l' : 𝒜') :
    w' α l' = ∑ l, w α l * (L l l' : R) := by
  classical
  have hα := h.2 α (Pi.single l' 1)
  simp only [form, hL] at hα
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hα

private theorem isFrame_of_mul {p : ℕ} [Fact p.Prime] {σ 𝒜 𝒜' : Type} [Fintype 𝒜]
    (M : Matrix σ 𝒜 (Witt p)) (N : Matrix 𝒜 𝒜' (Witt p)) (h : IsFrame (M * N)) : IsFrame M := by
  have key : (fun α l' => ((M * N) α l').coeff 0) =
      (Matrix.vecMulLinear (N.map WittVector.constantCoeff)) ∘ fun α l => (M α l).coeff 0 := by
    ext α l'
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, ← WittVector.constantCoeff_apply, map_sum]
  unfold IsFrame at h ⊢
  rw [key] at h
  exact h.of_comp _

private theorem map_mul_eq_one {R' : Type} [Ring R'] {α β : Type} [Fintype α] [DecidableEq β]
    {L : Matrix β α ℤ} {R : Matrix α β ℤ} (h : L * R = 1) :
    L.map (Int.cast : ℤ → R') * R.map (Int.cast : ℤ → R') = 1 := by
  have hmap := Matrix.map_mul (L := L) (M := R) (f := Int.castRingHom R')
  rw [Int.coe_castRingHom] at hmap
  rw [← hmap, h]
  simp

private def resMap (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) :
    (α → ZMod q) →+ (β → ZMod q) :=
  (L.map (Int.cast : ℤ → ZMod q)).mulVecLin.toAddMonoidHom

private theorem resMap_surjective (q : ℕ) {α β : Type} [Fintype α] [Finite β] [DecidableEq β]
    {L : Matrix β α ℤ} {R : Matrix α β ℤ} (h : L * R = 1) : Function.Surjective (resMap q L) := by
  have := Fintype.ofFinite β
  intro y
  refine ⟨(R.map (Int.cast : ℤ → ZMod q)).mulVec y, ?_⟩
  change (L.map (Int.cast : ℤ → ZMod q)).mulVec ((R.map (Int.cast : ℤ → ZMod q)).mulVec y) = y
  rw [Matrix.mulVec_mulVec, map_mul_eq_one h, Matrix.one_mulVec]

private theorem resMap_apply (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) (x : α → ℤ) :
    resMap q L (fun a => (x a : ZMod q)) = fun b => (L.mulVec x b : ZMod q) := by
  ext b
  simp [resMap, Matrix.mulVec, dotProduct]

private theorem resMap_apply' (q : ℕ) {α β : Type} [Fintype α] (L : Matrix β α ℤ) (x : α → ZMod q)
    (b : β) : resMap q L x b = ∑ a, (L b a : ZMod q) * x a := by
  simp [resMap, Matrix.mulVec, dotProduct]

private theorem rowsAt_eq_mul {A : Host} (P : A.FieldPair) {𝒜 𝒜' σ : Type} [Fintype 𝒜] [Fintype 𝒜']
    {φ : (𝒜' → ℤ) → 𝒜 → ℤ} {w : σ → 𝒜 → A.O} {w' : σ → 𝒜' → A.O} (h : Pulls φ w w')
    {L : Matrix 𝒜 𝒜' ℤ} (hL : ∀ v, φ v = L.mulVec v) :
    (Matrix.of fun α l' => P.2 (w' α l')) =
      (Matrix.of fun α l => P.2 (w α l)) * L.map (Int.cast : ℤ → Witt P.1) := by
  ext α l'
  simp [Matrix.mul_apply, rows_eq_mul h hL α l', map_sum]

theorem representativeMoveLawsOf_holds : RepresentativeMoveLawsOf₂ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hMvComp, -, -, -, -, -, -, hOff, hMv, hHom, -, -, hHLe,
    hLimitIsoSymmetric, -, hMono, -, -, -, -⟩ := AbcNumberFields.E.varTop
  intro A n S P 𝒜 σ _ _ _ _ Z w a y e p hP hR
  obtain ⟨hF, hR⟩ := hR
  have hc := S.cont P hP
  have hred : ∀ (g : GG) (x : A.M.F), A.reduceFiltration₂ P (g • x) = g • A.reduceFiltration₂ P x :=
    fun g x => Host.reduceFiltration_renaming P g x
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y' e' p' he hp'
    refine ⟨hF, fun E hE => ?_⟩
    have h1 := hR E (hMono _ Z E p' p hE hp')
    have h2 : dist (A.reduceFiltration₂ P y') (A.reduceFiltration₂ P y) ≤ dist y' y := by
      simpa using (Host.lipschitzWith_reduceFiltration P).dist_le_mul y' y
    linarith [dist_triangle (A.reduceFiltration₂ P y') (A.reduceFiltration₂ P y) (S.pt w a P E)]
  · intro x
    refine ⟨hF, fun E hE => ?_⟩
    have h1 : dist (A.reduceFiltration₂ P y) (S.ξ P.1 E _ a) ≤ e := hR E hE
    change dist (A.reduceFiltration₂ P (x • y)) (S.ξ P.1 E _ (x • a)) ≤ x * e
    rw [Host.reduceFiltration_smul, hc.jets.smul _ _ _ _ hE.1 hF, HCone.dist_smul]
    exact mul_le_mul_of_nonneg_left h1 x.coe_nonneg
  · intro b y' e' t hb ht
    refine ⟨hF, fun E hE => ?_⟩
    have h1 : dist (A.reduceFiltration₂ P y) (S.ξ P.1 E _ a) ≤ e := hR E hE
    have h2 : dist (A.reduceFiltration₂ P y') (S.ξ P.1 E _ b) ≤ e' := hb.2 E hE
    change dist (A.reduceFiltration₂ P (y ⊞₂ y')) (S.ξ P.1 E _ (a + b)) ≤ e + e' + t
    rw [hc.jets.add _ _ _ _ hE.1 hF]
    set u := S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) a
    set v := S.ξ P.1 E (Matrix.of fun α l => P.2 (w α l)) b
    have h3 := dist_box (A.reduceFiltration₂ P y) (A.reduceFiltration₂ P y') u v
    linarith [dist_triangle (A.reduceFiltration₂ P (y ⊞₂ y')) (A.reduceFiltration₂ P y ⊞₂ A.reduceFiltration₂ P y') (u ⊞₂ v)]
  · intro 𝒜' _ _ Z' φ w' g p' hZ hoff hpull
    obtain ⟨L, R, hLR, hL⟩ := exists_matrix_of_onto hpull.1
    have hW := rowsAt_eq_mul P hpull hL
    have hF' : FrameAt P w' := by
      refine isFrame_of_mul _ (R.map (Int.cast : ℤ → Witt P.1)) ?_
      rw [hW, Matrix.mul_assoc, map_mul_eq_one hLR, Matrix.mul_one]
      exact hF
    refine ⟨hF', fun E' hE' => ?_⟩
    have hq : ∀ ω, resMap _ L (fun l => (Z' l ω : ZMod ((P.1 : ℕ) ^ n))) =
        fun β => (app φ Z' β ω : ZMod ((P.1 : ℕ) ^ n)) := by
      intro ω
      rw [resMap_apply]
      ext β
      simp [app, hL]
    have h1 := hHom _ Z' E' (p - p') (app φ Z') (resMap _ L) hE' (resMap_surjective _ hLR) hq
    have h2 := hOff _ _ _ _ _ _ h1 (hLimitIsoSymmetric _ _ _ hoff)
    rw [sub_add_cancel] at h2
    have h3 := hMv _ _ _ _ h2 (fun α => (hZ α).variableMap₅ g) g⁻¹
    have hZZ : mvF g⁻¹ (mvF g Z) = Z := by
      rw [← hMvComp, inv_mul_cancel]
      rfl
    rw [hZZ] at h3
    have h4 : dist (A.reduceFiltration₂ P y) (S.ξ P.1 _ (Matrix.of fun α l => P.2 (w α l)) a) ≤ e := hR _ h3
    have hΦ : (fun α ω => resMap _ L (fun l => E' l ω) α) =
        fun α ω => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E' β ω := by
      funext α ω
      exact resMap_apply' _ L _ α
    have hback : (fun α => JetTheory.variableMap₂ g (JetTheory.variableMap₂ g⁻¹
        (fun ω => resMap ((P.1 : ℕ) ^ n) L (fun l => E' l ω) α))) =
        fun α ω => resMap _ L (fun l => E' l ω) α := by
      funext α
      exact funext fun ω => congrArg (fun ω => resMap ((P.1 : ℕ) ^ n) L (fun l => E' l ω) α)
        (g.1.apply_symm_apply ω)
    have hU : JetTheory.Unif fun ω α => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E' β ω := by
      simpa only [resMap_apply'] using h1.1
    change dist (A.reduceFiltration₂ P (g • y)) (S.ξ P.1 E' _ a) ≤ e
    rw [hW, ← hc.jets.pull E' L _ a hE'.1 hU hF, ← hΦ, ← hback, ← hc.jets.frameRuleEquivariant _ _ a g h3.1 hF,
      hred, _root_.dist_smul]
    exact h4
  · intro 𝒜' _ _ Z' φ w' g p' p'' hZ ⟨E₀, hE₀⟩ hoff hpull hs
    obtain ⟨L, R, hLR, hL⟩ := exists_matrix_of_onto hpull.1
    have hW := rowsAt_eq_mul P hpull hL
    have hF' : FrameAt P w' := isFrame_of_mul _ (L.map (Int.cast : ℤ → Witt P.1)) (hW ▸ hF)
    refine ⟨hF', fun E' hE' => ?_⟩
    have hq : ∀ ω, resMap _ L (fun l => (Z l ω : ZMod ((P.1 : ℕ) ^ n))) =
        fun β => (app φ Z β ω : ZMod ((P.1 : ℕ) ^ n)) := by
      intro ω
      rw [resMap_apply]
      ext β
      simp [app, hL]
    have h1 := hHom _ Z E₀ p (app φ Z) (resMap _ L) hE₀ (resMap_surjective _ hLR) hq
    have h2 := hMv _ _ _ _ h1 (fun β => (JetTheory.Loc.pi hZ).comp fun v => φ v β) g
    have h3 := hOff _ _ _ _ _ _ h2 hoff
    have hΦ : (fun α ω => resMap _ L (fun l => E₀ l ω) α) =
        fun α ω => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E₀ β ω := by
      funext α ω
      exact resMap_apply' _ L _ α
    have hU : JetTheory.Unif fun ω α => ∑ β, (L α β : ZMod ((P.1 : ℕ) ^ n)) * E₀ β ω := by
      simpa only [resMap_apply'] using h1.1
    have hfirst : dist (A.reduceFiltration₂ P (g • y))
        (S.ξ P.1 (fun α => JetTheory.variableMap₂ g fun ω => resMap _ L (fun l => E₀ l ω) α)
          (Matrix.of fun α l => P.2 (w' α l)) a) ≤ e := by
      rw [← hc.jets.frameRuleEquivariant _ _ a g h1.1 hF', hΦ, hc.jets.pull E₀ L _ a hE₀.1 hU hF', ← hW, hred,
        _root_.dist_smul]
      exact hR E₀ hE₀
    have hmod := hc.mod _ _ (Matrix.of fun α l => P.2 (w' α l)) a h3.1 hE'.1 hF'
    have hp : 0 ≤ p + p' := le_trans MeasureTheory.measureReal_nonneg h3.2
    have hp'' : 0 ≤ p'' := le_trans MeasureTheory.measureReal_nonneg hE'.2
    have hlog : Real.log (((P.1 : ℕ) ^ n : ℕ) : ℝ) ≤ n * S.lP := by
      rw [Nat.cast_pow, Real.log_pow]
      exact mul_le_mul_of_nonneg_left (S.hP P hP).2 (Nat.cast_nonneg n)
    have hH : ∀ α, √(JetTheory.H fun ω =>
        JetTheory.variableMap₂ g (fun ω => resMap _ L (fun l => E₀ l ω) α) ω - E' α ω) ≤
        √(Real.binEntropy (p + p' + p'') + (p + p' + p'') * (n * S.lP)) := by
      intro α
      refine Real.sqrt_le_sqrt ?_
      have h5 := hHLe _ Z' _ E' (p + p') p'' h3 hE' hs α
      have h6 := mul_le_mul_of_nonneg_left hlog (add_nonneg hp hp'')
      linarith
    have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => hH α
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hpos : 0 ≤ 4 * ((S.lam : ℝ) * n * ∑ x, (a x : ℝ)) := by positivity
    have hsecond := hmod.trans (mul_le_mul_of_nonneg_left hsum hpos)
    change dist (A.reduceFiltration₂ P (g • y)) (S.ξ P.1 E' _ a) ≤ _
    calc _ ≤ _ := dist_triangle _ _ _
      _ ≤ _ := add_le_add hfirst hsecond
      _ = _ := by
        rw [Window.fano]
        ring

end AbcNumberFields.DegreeFree.Layer
