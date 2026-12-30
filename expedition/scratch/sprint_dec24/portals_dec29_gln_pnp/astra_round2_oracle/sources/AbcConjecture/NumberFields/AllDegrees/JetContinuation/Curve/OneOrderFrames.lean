import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.PlaneStatement
import AbcConjecture.Foundations.WittJets.LevelOperators.PlaneCurves.FiberSymmetry
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.FibrePairSum
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.FibreGram

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcFoundations.JetTheory

open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcFoundations.JetTheory

namespace AbcNumberFields.DegreeFree.Continued.Curve.OneOrderFrames

section Xi
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : JetTheory.ResData p} {n : ℕ} {ζ : Comb W n} {ξ : CombOver W n}
  {κ : ℝ} {A : Type} [Fintype A] [DecidableEq A] (Z : A → NameSampleSpace → ZMod (p ^ n)) (α γ : A) (j : Fin n)

def planeVars : Unit × Bool → NameSampleSpace → ZMod (p ^ n) := fun x => if x.2 then Z γ else Z α

variable {Z α γ j}

omit [Fact p.Prime] in
theorem unif_planeVars (hZ : Unif (fun ω α => Z α ω)) (h : α ≠ γ) :
    Unif (fun ω x => planeVars Z α γ x ω) := by
  let f : (A → ZMod (p ^ n)) →+ (Unit × Bool → ZMod (p ^ n)) :=
    AddMonoidHom.pi fun x => Pi.evalAddMonoidHom (fun _ : A => ZMod (p ^ n)) (if x.2 then γ else α)
  have hf : Function.Surjective f := fun c =>
    ⟨fun a => if a = α then c ((), false) else c ((), true), by
      funext x
      rcases x with ⟨⟨⟩, b⟩
      cases b <;> simp [f, Ne.symm h]⟩
  convert hZ.comp (balanced_hom f hf) using 1
  funext ω x
  rcases x with ⟨⟨⟩, b⟩
  cases b <;> simp [f, planeVars]

omit [NeZero p] in
theorem isFrame_rowShear (h : α ≠ γ) (z : Witt p) : IsFrame (rowShear α γ z (1 : Matrix A A (Witt p))) := by
  have e : (fun a l => ((rowShear α γ z (1 : Matrix A A (Witt p))) a l).coeff 0) =
      Matrix.transvection α γ (z.coeff 0) := by
    funext a l
    simp only [rowShear, shearRows, Matrix.transvection, Finset.univ_unique, Finset.sum_singleton]
    rw [← WittVector.constantCoeff_apply]
    simp only [Matrix.one_apply, Matrix.single_apply, Matrix.add_apply]
    rw [map_add]
    split_ifs <;> simp_all [WittVector.constantCoeff_apply]
  unfold IsFrame
  rw [e]
  exact Matrix.linearIndependent_rows_of_det_ne_zero (by rw [Matrix.det_transvection_of_ne _ _ h]; exact one_ne_zero)

def lowWeight (γ : A) (j : Fin n) : A × Fin n → ℝ≥0 := fun x => if x.1 = γ ∧ (x.2 : ℕ) + 1 = j then 1 else 0

omit [NeZero p] in
theorem isFrame_one : IsFrame (1 : Matrix A A (Witt p)) := by
  have e : (fun a l => ((1 : Matrix A A (Witt p)) a l).coeff 0) = (1 : Matrix A A (Kb p)) := by
    funext a l
    simp only [Matrix.one_apply]
    split_ifs <;> simp
  unfold IsFrame
  rw [e]
  exact Matrix.linearIndependent_rows_of_det_ne_zero (by rw [Matrix.det_one]; exact one_ne_zero)

omit [NeZero p] in
theorem isFrame_lineRow (z : Witt p) : IsFrame (lineRow () z) := by
  unfold IsFrame
  rw [linearIndependent_unique_iff]
  intro e
  have := congrFun e ((), false)
  simp [lineRow] at this

omit [Fintype A] in
theorem orderWeight_eq : orderWeight α γ j = Pi.single (α, j) 1 + lowWeight γ j := by
  funext x
  rcases x with ⟨a, i⟩
  simp only [orderWeight, lowWeight, Pi.add_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases h1 : a = α ∧ i = j
  · obtain ⟨rfl, rfl⟩ := h1
    simp
  · simp only [h1, ↓reduceIte, zero_add]

theorem xi_rowShear (fr : IsFrameRule ζ ξ κ) (hZ : Unif (fun ω α => Z α ω)) (h : α ≠ γ) (z : Witt p) :
    ξ Z (rowShear α γ z 1) (orderWeight α γ j) =
      ξ (planeVars Z α γ) (lineRow () z) (Pi.single ((), j) 1) ⊞₂ ξ Z 1 (lowWeight γ j) := by
  have hw := isFrame_rowShear h z
  rw [orderWeight_eq, fr.add _ _ _ _ hZ hw]
  let iα : Unit ↪ A := ⟨fun _ => α, fun _ _ _ => rfl⟩
  let iγ : Unit ↪ A := ⟨fun _ => γ, fun _ _ _ => rfl⟩
  have hiα : ∀ u, iα u = α := fun _ => rfl
  have hiγ : ∀ u, iγ u = γ := fun _ => rfl
  have s1 := fr.sub Z (rowShear α γ z 1) iα (Pi.single (α, j) 1) hZ hw fun q hq => by
    simp only [Pi.single_apply]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), by rw [e]; rfl⟩ hq
  have s2 := fr.sub Z (rowShear α γ z 1) iγ (lowWeight γ j) hZ hw fun q hq => by
    simp only [lowWeight]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), e.1.symm⟩ hq
  have s3 := fr.sub Z 1 iγ (lowWeight γ j) hZ isFrame_one fun q hq => by
    simp only [lowWeight]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), e.1.symm⟩ hq
  let L : Matrix (Unit × Bool) A ℤ := fun x a => if a = (if x.2 then γ else α) then 1 else 0
  have hL : planeVars Z α γ = fun x ω => ∑ β, (L x β : ZMod (p ^ n)) * Z β ω := by
    funext x ω
    rcases x with ⟨_, b⟩
    cases b <;> simp [L, planeVars]
  have pl := fr.pull Z L (lineRow () z) (Pi.single ((), j) 1) hZ (by
    convert unif_planeVars hZ h using 3 with ω x
    exact (congrFun (congrFun hL x) ω).symm) (isFrame_lineRow z)
  rw [← hL] at pl
  rw [s1, s2, s3, pl]
  congr 1
  · congr 1
    · funext u l
      simp [hiα, rowShear, shearRows, lineRow, Matrix.mul_apply, L, Fintype.sum_prod_type, Matrix.one_apply,
        Matrix.map]
      by_cases hl : l = α
      · simp [hl, h, Ne.symm h]
      · by_cases hg : l = γ
        · simp [hg, h, Ne.symm h]
        · simp [hl, hg, Ne.symm hl, Ne.symm hg]
    · funext q
      rcases q with ⟨⟨⟩, i⟩
      simp [hiα, Pi.single_apply]
  · congr 1
    funext u l
    simp [hiγ, rowShear, shearRows, Matrix.one_apply, h]

omit [Fintype A] in
theorem lev_orderWeight (h : α ≠ γ) (m : ℕ) :
    Heights.lev (fun i => orderWeight α γ j (α, i)) (m + 1) ≤ Heights.lev (fun i => orderWeight α γ j (γ, i)) m := by
  have hα : ∀ i, orderWeight α γ j (α, i) = if i = j then 1 else 0 := fun i => by simp [orderWeight, h]
  have hγ : ∀ i, orderWeight α γ j (γ, i) = if (i : ℕ) + 1 = j then 1 else 0 := fun i => by
    simp [orderWeight, Ne.symm h]
  unfold Heights.lev
  simp only [hα, hγ]
  by_cases hm : m + 1 ≤ (j : ℕ)
  · rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp only [hm, ↓reduceIte]
    have hj : (j : ℕ) - 1 < n := by omega
    refine le_trans ?_ (Finset.single_le_sum (f := fun i : Fin n => if m ≤ (i : ℕ) then
      (if (i : ℕ) + 1 = j then (1 : ℝ≥0) else 0) else 0) (fun _ _ => zero_le) (Finset.mem_univ ⟨(j : ℕ) - 1, hj⟩))
    simp only
    simp only [show m ≤ (j : ℕ) - 1 by omega, show (j : ℕ) - 1 + 1 = j by omega, ↓reduceIte, le_refl]
  · rw [Finset.sum_eq_zero fun i _ => ?_]
    · exact zero_le
    by_cases hi : i = j
    · subst hi
      simp [hm]
    · simp [hi]

theorem xi_rowShear_teich (fr : IsFrameRule ζ ξ κ) (hZ : Unif (fun ω α => Z α ω)) (h : α ≠ γ) (z : Witt p) :
    ξ Z (rowShear α γ z 1) (orderWeight α γ j) =
      ξ Z (rowShear α γ (WittVector.teichmuller p (z.coeff 0)) 1) (orderWeight α γ j) := by
  set t := WittVector.teichmuller p (z.coeff 0)
  have hker : z - t ∈ RingHom.ker (WittVector.constantCoeff (p := p) (R := Kb p)) := by
    rw [RingHom.mem_ker, map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply]
    simp [t]
  rw [WittVector.ker_constantCoeff, Ideal.mem_span_singleton'] at hker
  obtain ⟨χ, hχ⟩ := hker
  have e : rowShear α γ z (1 : Matrix A A (Witt p)) = (rowShear α γ t (1 : Matrix A A (Witt p))).updateRow α
      (rowShear α γ t (1 : Matrix A A (Witt p)) α + ((p : Witt p) ^ 1 * χ) • rowShear α γ t 1 γ) := by
    funext a l
    by_cases ha : a = α
    · subst ha
      simp [rowShear, shearRows, Matrix.updateRow_self, Matrix.one_apply, h]
      have hz : z = t + (p : Witt p) * χ := by linear_combination (-1 : Witt p) * hχ
      rw [hz]
      split_ifs <;> ring
    · simp [rowShear, shearRows, Matrix.updateRow_ne ha, Ne.symm ha]
  rw [e, fr.shear Z _ _ α γ 1 χ h hZ (isFrame_rowShear h t) (lev_orderWeight h)]

theorem zeta_single (fr : IsFrameRule ζ ξ κ) (hZ : Unif (fun ω α => Z α ω)) (a : A) (i : Fin n) :
    ζ (fun _ : Unit => Z a) (Pi.single ((), i) 1) = ξ Z 1 (Pi.single (a, i) 1) := by
  have hu : Unif (fun ω (_ : Unit) => Z a ω) :=
    hZ.comp (balanced_hom (AddMonoidHom.pi fun _ : Unit => Pi.evalAddMonoidHom (fun _ : A => ZMod (p ^ n)) a)
      fun c => ⟨fun _ => c (), rfl⟩)
  let L : Matrix Unit A ℤ := fun _ l => if l = a then 1 else 0
  have hL : (fun (_ : Unit) ω => Z a ω) = fun u ω => ∑ β, (L u β : ZMod (p ^ n)) * Z β ω := by
    funext u ω
    simp [L]
  let ia : Unit ↪ A := ⟨fun _ => a, fun _ _ _ => rfl⟩
  have hia : ∀ u, ia u = a := fun _ => rfl
  have sb := fr.sub Z 1 ia (Pi.single (a, i) 1) hZ isFrame_one fun q hq => by
    simp only [Pi.single_apply]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), by rw [e]; rfl⟩ hq
  have pl := fr.pull Z L 1 (Pi.single ((), i) 1) hZ (by
    convert hu using 3 with ω x
    exact (congrFun (congrFun hL x) ω).symm) isFrame_one
  rw [← hL] at pl
  rw [← fr.base _ _ hu, pl, sb]
  congr 1
  · funext u l
    simp [hia, Matrix.one_apply, L, Matrix.map, eq_comm]
  · funext q
    rcases q with ⟨⟨⟩, k⟩
    simp [hia, Pi.single_apply]

def inftyWeight (α γ : A) (j : Fin n) : A × Fin n → ℝ≥0 := orderWeight γ α j

omit [Fintype A] in
theorem lowWeight_of_zero (a : A) (hj : (j : ℕ) = 0) : lowWeight a j = 0 := by
  funext x
  simp [lowWeight, hj]

omit [Fintype A] in
theorem lowWeight_of_succ (a : A) {k : ℕ} (hk : (j : ℕ) = k + 1) :
    lowWeight a j = Pi.single (a, ⟨k, by omega⟩) 1 := by
  funext x
  rcases x with ⟨l, i⟩
  simp only [lowWeight, Pi.single_apply, Prod.mk.injEq, Fin.ext_iff, hk]
  congr 1
  simp only [eq_iff_iff, and_congr_right_iff]
  intro
  omega

theorem xi_zero (fr : IsFrameRule ζ ξ κ) (hZ : Unif (fun ω α => Z α ω)) : ξ Z 1 (0 : A × Fin n → ℝ≥0) = 0 := by
  have := fr.smul Z 1 0 (0 : A × Fin n → ℝ≥0) hZ isFrame_one
  rwa [zero_smul, HCone.zero_smul] at this

def gramForm₂ (κ : ℝ) (a b : A × Fin n → ℝ≥0) : ℝ := ∑ x, ∑ y, (a x : ℝ) * gram A n κ x y * b y

theorem gramForm_add_left₂ (a a' c : A × Fin n → ℝ≥0) : gramForm₂ κ (a + a') c = gramForm₂ κ a c + gramForm₂ κ a' c := by
  simp only [gramForm₂, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]

theorem gramForm_add_right₂ (a c c' : A × Fin n → ℝ≥0) : gramForm₂ κ a (c + c') = gramForm₂ κ a c + gramForm₂ κ a c' := by
  simp only [gramForm₂, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem gramForm_zero_left (c : A × Fin n → ℝ≥0) : gramForm₂ κ 0 c = 0 := by simp [gramForm₂]

theorem gramForm_zero_right (a : A × Fin n → ℝ≥0) : gramForm₂ κ a 0 = 0 := by simp [gramForm₂]

theorem gramForm_single (x y : A × Fin n) : gramForm₂ κ (Pi.single x 1) (Pi.single y 1) = gram A n κ x y := by
  simp only [gramForm₂, Pi.single_apply, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem gram_top (fr : IsFrameRule ζ ξ κ) (hZ : Unif (fun ω α => Z α ω)) (h : α ≠ γ) :
    ip (ξ Z 1 (Pi.single (α, j) 1)) (ξ Z 1 (orderWeight α γ j)) = ((j : ℕ) + 1) * κ ∧
    ip (ξ Z 1 (Pi.single (α, j) 1)) (ξ Z 1 (inftyWeight α γ j)) = (j : ℕ) * κ ∧
    nrm (ξ Z 1 (orderWeight α γ j)) ^ 2 = (2 * (j : ℕ) + 1) * κ := by
  rw [← coneInner_self, fr.gram _ _ _ _ hZ isFrame_one, fr.gram _ _ _ _ hZ isFrame_one, fr.gram _ _ _ _ hZ isFrame_one]
  change gramForm₂ κ _ _ = _ ∧ gramForm₂ κ _ _ = _ ∧ gramForm₂ κ _ _ = _
  rw [inftyWeight, orderWeight_eq, orderWeight_eq]
  simp only [gramForm_add_left₂, gramForm_add_right₂, gramForm_single]
  by_cases hj : (j : ℕ) = 0
  · simp only [lowWeight_of_zero _ hj, gramForm_zero_left, gramForm_zero_right, gram, hj]
    simp [h]
  · obtain ⟨k, hk⟩ : ∃ k, (j : ℕ) = k + 1 := ⟨(j : ℕ) - 1, by omega⟩
    simp only [lowWeight_of_succ _ hk, gramForm_single, gram, hk]
    simp [h, Ne.symm h]
    ring

def planeRows (α γ : A) : Matrix Bool A (Witt p) := fun b l => (1 : Matrix A A (Witt p)) (if b then γ else α) l

def planeEmb (h : α ≠ γ) : Bool ↪ A :=
  ⟨fun b => if b then γ else α, fun b b' e => by cases b <;> cases b' <;> simp_all [Ne.symm h]⟩

omit [Fintype A] [DecidableEq A] in
theorem planeEmb_apply (h : α ≠ γ) (b : Bool) : planeEmb h b = if b then γ else α := rfl

omit [NeZero p] [Fintype A] in
theorem planeShear_eq (h : α ≠ γ) (z : Witt p) :
    planeShear z (planeRows α γ) = (rowShear α γ z (1 : Matrix A A (Witt p))).submatrix (planeEmb h) id := by
  funext b l
  cases b <;> simp [planeShear, rowShear, shearRows, planeRows, planeEmb_apply, Matrix.one_apply, h]

omit [NeZero p] in
theorem isFrame_planeShear (h : α ≠ γ) (z : Witt p) : IsFrame (planeShear z (planeRows α γ)) := by
  rw [planeShear_eq h]
  exact (isFrame_rowShear h z).comp _ (planeEmb h).injective

theorem xi_rowShear_plane (fr : IsFrameRule ζ ξ κ) (hZ : Unif (fun ω α => Z α ω)) (h : α ≠ γ) (z : Witt p) :
    ξ Z (rowShear α γ z 1) (orderWeight α γ j) = ξ Z (planeShear z (planeRows α γ)) (planeWeight j) := by
  rw [fr.sub Z _ (planeEmb h) _ hZ (isFrame_rowShear h z) fun q hq => ?_, planeShear_eq h]
  · congr 1
    funext q
    rcases q with ⟨b, i⟩
    cases b <;> simp [orderWeight, planeWeight, planeEmb_apply, h, Ne.symm h]
  · have hα : q.1 ≠ α := fun e => hq ⟨false, by simp [planeEmb_apply, e]⟩
    have hγ : q.1 ≠ γ := fun e => hq ⟨true, by simp [planeEmb_apply, e]⟩
    simp [orderWeight, hα, hγ]

theorem gram_pair (fr : IsFrameRule ζ ξ κ) (hZ : Unif (fun ω α => Z α ω)) (h : α ≠ γ) {a b : Kb p} (hab : a ≠ b) :
    ip (ξ Z (rowShear α γ (WittVector.teichmuller p a) 1) (orderWeight α γ j))
      (ξ Z (rowShear α γ (WittVector.teichmuller p b) 1) (orderWeight α γ j)) = 2 * (j : ℕ) * κ := by
  rw [xi_rowShear_plane fr hZ h, xi_rowShear_plane fr hZ h]
  set ta := WittVector.teichmuller p a
  set tb := WittVector.teichmuller p b
  have hu : IsUnit (ta - tb) := by
    refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
    rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply]
    simpa [ta, tb, sub_eq_zero] using hab
  have hw : IsFrame (planeRows α γ : Matrix Bool A (Witt p)) := isFrame_one.comp _ (planeEmb h).injective
  have P := fibrePairSum p W n ζ ξ κ fr Z (planeRows α γ) j ta tb ta hZ hw hu
  obtain ⟨G₁, G₂, -⟩ := fibreGram p W n ζ ξ κ fr Z (planeShear ta (planeRows α γ)) j hZ (isFrame_planeShear h ta)
  have box := ConeCalculus.inner_box_self₃ (ξ Z (planeShear ta (planeRows α γ)) (planeWeight j))
    (ξ Z (planeShear tb (planeRows α γ)) (planeWeight j))
  rw [P, G₂, G₁] at box
  linarith

omit [Fintype A] in
theorem mass_orderWeight (h : α ≠ γ) :
    mass n κ (fun i => orderWeight α γ j (α, i)) - mass n κ (fun i => orderWeight α γ j (γ, i)) = κ := by
  have hα : ∀ i, orderWeight α γ j (α, i) = if i = j then 1 else 0 := fun i => by simp [orderWeight, h]
  have hγ : ∀ i, orderWeight α γ j (γ, i) = if (i : ℕ) + 1 = j then 1 else 0 := fun i => by
    simp [orderWeight, Ne.symm h]
  simp only [Heights.mass, hα, hγ]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  by_cases hj : (j : ℕ) = 0
  · rw [Finset.sum_eq_zero fun i _ => by simp; omega]
    simp [hj]
  · have hj' : (j : ℕ) - 1 < n := by omega
    rw [Finset.sum_eq_single ⟨(j : ℕ) - 1, hj'⟩ (fun i _ hi => by
      have hne : ¬((i : ℕ) + 1 = j) := fun e => hi (Fin.ext (by simp; omega))
      simp [hne]) (by simp)]
    have e1 : (((⟨(j : ℕ) - 1, hj'⟩ : Fin n) : ℕ) + 1 = (j : ℕ)) := by simp only; omega
    simp only [e1, ↓reduceIte]
    have e2 : ((((⟨(j : ℕ) - 1, hj'⟩ : Fin n) : ℕ) : ℝ) + 1) = (j : ℕ) := by exact_mod_cast e1
    rw [e2]
    simp
    ring

variable (b : Blocks ζ κ (fun _ : Unit => (j : ℕ)) (planeVars Z α γ))

theorem filtrationMap_zeta_p_smul_basis (fr : IsFrameRule ζ ξ κ) (hZ : Unif (fun ω α => Z α ω)) (side : Bool) :
    homFiltration (b.lg ()) ((b.X ()).ζ (sp ((p : ZMod (p ^ ((j : ℕ) + 1))) • eA side.toNat))) =
      ξ Z 1 (lowWeight (if side then γ else α) j) := by
  by_cases hj : (j : ℕ) = 0
  · have hp0 : (p : ZMod (p ^ ((j : ℕ) + 1))) = 0 := by
      rw [hj, zero_add, pow_one]
      exact ZMod.natCast_self p
    rw [hp0, _root_.zero_smul, show sp (0 : AA p _) = ⊥ from Submodule.span_singleton_eq_bot.2 rfl,
      (b.X ()).laws.bot, lowWeight_of_zero _ hj,
      xi_zero fr hZ]
    exact FiniteLengthSystem.mapFiltration_zero₂ _ _
  · obtain ⟨k, hk⟩ : ∃ k, (j : ℕ) = k + 1 := ⟨(j : ℕ) - 1, by omega⟩
    have hkn : k < n := by omega
    have hln : ∀ a : AA p (j : ℕ), sp ((p : ZMod (p ^ ((j : ℕ) + 1))) • a) = ln a ((⟨k, hkn⟩ : Fin n) + 1) := by
      intro a
      simp only [WittJets.ln, sp]
      congr 2
      rw [show (j : ℕ) + 1 - ((k : ℕ) + 1) = 1 by omega, pow_one]
    rw [hln, lowWeight_of_succ _ hk]
    cases side
    · have e := b.lineZ () 0 ⟨k, hkn⟩ (by simp; omega)
      simp only [red, ZMod.val_zero, Nat.cast_zero, _root_.zero_smul, add_zero] at e
      refine e.trans ?_
      exact zeta_single fr hZ α _
    · have e := b.lineX () ⟨k, hkn⟩ (by simp; omega)
      refine e.trans ?_
      exact zeta_single fr hZ γ _

theorem filtrationMap_zeta_p_smul_basis_one (fr : IsFrameRule ζ ξ κ) (hZ : Unif (fun ω α => Z α ω)) :
    homFiltration (b.lg ()) ((b.X ()).ζ (sp ((p : ZMod (p ^ ((j : ℕ) + 1))) • eA 1))) = ξ Z 1 (lowWeight γ j) :=
  filtrationMap_zeta_p_smul_basis b fr hZ true

theorem filtrationMap_zeta_basis_zero (fr : IsFrameRule ζ ξ κ) (hZ : Unif (fun ω α => Z α ω)) :
    homFiltration (b.lg ()) ((b.X ()).ζ (sp (eA 0))) = ξ Z 1 (Pi.single (α, j) 1) := by
  have e := b.lineZ () 0 j le_rfl
  simp only [red, ZMod.val_zero, Nat.cast_zero, _root_.zero_smul, add_zero] at e
  have hln : sp (eA 0 : AA p (j : ℕ)) = WittJets.ln (eA 0) ((j : ℕ) + 1) := by
    simp [WittJets.ln, sp]
  rw [hln]
  exact e.trans (zeta_single fr hZ α j)

theorem filtrationMap_eq_inftyWeight (fr : IsFrameRule ζ ξ κ) (hZ : Unif (fun ω α => Z α ω)) :
    homFiltration (b.lg ()) ((b.X ()).ζ (sp (eA 1)) ⊞₂ (b.X ()).ζ (sp ((p : ZMod (p ^ ((j : ℕ) + 1))) • eA 0))) =
      ξ Z 1 (inftyWeight α γ j) := by
  rw [homFiltration, FiniteLengthSystem.mapFiltration_box]
  have e := b.lineX () j le_rfl
  have hln : sp (eA 1 : AA p (j : ℕ)) = WittJets.ln (eA 1) ((j : ℕ) + 1) := by
    simp [WittJets.ln, sp]
  rw [hln, e, show ζ (fun _ : Unit => planeVars Z α γ ((), true)) (Pi.single ((), j) 1) = ξ Z 1 (Pi.single (γ, j) 1)
    from zeta_single fr hZ γ j]
  have low := filtrationMap_zeta_p_smul_basis b fr hZ false
  simp only [Bool.toNat_false, Bool.false_eq_true, ite_false] at low
  rw [homFiltration] at low
  rw [low, inftyWeight, orderWeight_eq, fr.add _ _ _ _ hZ isFrame_one]
end Xi
end AbcNumberFields.DegreeFree.Continued.Curve.OneOrderFrames
