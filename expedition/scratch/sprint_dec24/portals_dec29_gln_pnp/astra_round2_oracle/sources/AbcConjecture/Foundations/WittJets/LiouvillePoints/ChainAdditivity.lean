module

public import AbcConjecture.Foundations.WittJets.LiouvillePoints.FiltrationEmbedding
import AbcConjecture.Foundations.WittJets.LiouvillePoints.ChainSums.Chain
import AbcConjecture.Foundations.Heights.TameOperations.Scale
import AbcConjecture.Foundations.Heights.DiagonalTruncation.Truncation
import AbcConjecture.Foundations.Heights.PlaceIncrements.Superadditivity

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AbcFoundations.Heights
open HCone ValLat

namespace Setup
variable {R : Regime} {S : Setup R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.SubobjectSeq}

theorem sum_step_box_comono {y y' : S.A.M.F} {ρ ρ' : ℕ} (h : HarderNarasimhan.IsIntegerLabel y ρ) (h' : HarderNarasimhan.IsIntegerLabel y' ρ')
    (hc : Comonotone y y') (φ : S.A.M.Sub Unit → ℝ) :
    HarderNarasimhan.IsIntegerLabel (y ⊞₂ y') (ρ + ρ') ∧ ∑ i ∈ Finset.Ioc (-((ρ + ρ' : ℕ) : ℤ)) (ρ + ρ' : ℕ), φ ((y ⊞₂ y').step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + ∑ i ∈ Finset.Ioc (-(ρ' : ℤ)) ρ', φ (y'.step i) :=
  ⟨h.box h', ChainSums.sum_step_box h h' hc φ⟩

theorem Rep.ht_box_comono (h : S.Rep y x.1) (h' : S.Rep y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), Comonotone (y i) (y' i)) : S.ht (fun i => y i ⊞₂ y' i) = S.ht y + S.ht y' := by
  obtain ⟨ρ, lab, -⟩ := h.1.range
  obtain ⟨ρ', lab', -⟩ := h'.1.range
  refine ultralimit_eq_of_tendsto₂ (((Adm.tendsto_ht h.1).1.add (Adm.tendsto_ht h'.1).1).congr' ?_)
  filter_upwards [hc] with i hi
  rw [ChainSums.D_box S.d (h.1.fin i) (h'.1.fin i) (lab i) (lab' i) hi, add_div]

private theorem Rep.exists_rep_clip_stepsIn (h : S.Rep y x.1) (a : ℕ) : ∃ w, S.Rep w (S.clip a x).1 ∧
    (∀ i, HarderNarasimhan.IsIntegerLabel (w i) (2 * a * S.lam i)) ∧ ∀ i, ChainSums.StepsIn (w i) (y i) := by
  obtain ⟨ρ, lab, -⟩ := h.1.range
  obtain ⟨v, hv, le, close, -⟩ := Rep.clip h a
  choose w fin hD near int steps using fun i => ChainSums.exists_clip S.d (h.1.fin i) (lab i) (a * S.lam i)
  have int' : ∀ i, HarderNarasimhan.IsIntegerLabel (w i) (2 * a * S.lam i) := fun i => by
    simpa only [NNReal.coe_mul, NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast, mul_assoc] using int i
  refine ⟨w, (ClipDiagonal.rep_of_near hv fin int' ?_ (TameOperations.tendsto_div_lam S (c := 5) (.of_forall fun i => ?_))
    (c := S.ht y) fun ε hε => ?_).1, int', steps⟩
  · simpa only [Nat.cast_mul] using (TameOperations.lam_isBigO_range S).const_mul_left ((2 : ℕ) * a : ℝ)
  · rw [abs_of_nonneg dist_nonneg]
    linarith [dist_triangle_right (v i) (w i) ((y i).clip (a * S.lam i)).ctr, close i, near i]
  · filter_upwards [(Adm.tendsto_ht h.1).1.eventually_le_const (lt_add_of_pos_right _ hε), TameOperations.scale_pos S]
      with i hi pos
    exact (div_le_div_of_nonneg_right (hD i) pos.le).trans hi

private theorem tendsto_bInf_u₀ {w : ℕ → S.A.M.F} (h : S.Rep y x.1) (hw : S.Rep w z.1) {ρ r : ℕ → ℕ} {c : ℕ}
    (int : ∀ i, HarderNarasimhan.IsIntegerLabel (y i) (ρ i)) (int' : ∀ i, HarderNarasimhan.IsIntegerLabel (w i) (r i)) (hρ : ∀ i, ρ i ≤ c * S.lam i)
    (hr : ∀ i, r i ≤ c * S.lam i) :
    Tendsto (fun i => S.d.bInf (y i) (w i) (ρ i) (r i) (u₀ R i) / ((S.lam i : ℝ) ^ 2 * Real.log (u₀ R i)))
      (R.U : Filter ℕ) (𝓝 (S.bν x z)) := by
  have ok : (P₀ R).IsAdmissiblePlace R := infinitePlace_admissible_and_depth_eq_one.1
  have lim := (S.infLink ok).bInf x z y w ρ r c (fun i => u₀ R i) 1 h hw ?_ (tendsto_const_nhds.congr' ?_)
  · rwa [one_smul] at lim
  · filter_upwards [ok.1] with i hi
    refine ⟨int i, int' i, by exact_mod_cast hρ i, by exact_mod_cast hr i, ?_⟩
    rw [Nat.abs_cast]
    exact_mod_cast one_le_two.trans hi
  · filter_upwards [ok.log_pos] with i hi
    rw [Rat.cast_natCast, Nat.abs_cast, NNReal.coe_one]
    exact (div_self hi.ne').symm

private theorem b_nu_box_clip_eq_add (h : S.Rep y x.1) (h' : S.Rep y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), Comonotone (y i) (y' i)) (z : S.X) (a : ℕ) :
    S.bν (S.clip a x ⊞ S.clip a x') (S.clip a z) =
      S.bν (S.clip a x) (S.clip a z) + S.bν (S.clip a x') (S.clip a z) := by
  obtain ⟨v, hv, int, steps⟩ := h.exists_rep_clip_stepsIn a
  obtain ⟨v', hv', int', steps'⟩ := h'.exists_rep_clip_stepsIn a
  obtain ⟨w, hw, intw, -⟩ := (S.rep_rep z).exists_rep_clip_stepsIn a
  have half : ∀ i, 2 * a * S.lam i ≤ 4 * a * S.lam i := fun i => by gcongr; norm_num
  have whole := tendsto_bInf_u₀ (x := S.clip a x ⊞ S.clip a x') (hv.box hv').1 hw (c := 4 * a)
    (fun i => (int i).box (int' i)) intw (fun i => le_of_eq (by ring)) half
  refine tendsto_nhds_unique whole (((tendsto_bInf_u₀ hv hw int intw half half).add
    (tendsto_bInf_u₀ hv' hw int' intw half half)).congr' ?_)
  filter_upwards [hc] with i hi
  rw [ChainSums.bInf_box S.d (int i) (int' i) ((steps i).comono (steps' i) hi), add_div]

theorem Rep.bν_box_comono (h : S.Rep y x.1) (h' : S.Rep y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), Comonotone (y i) (y' i)) (z : S.X) : S.bν (x ⊞ x') z = S.bν x z + S.bν x' z := by
  have laws := S.laws (infinitePlace_admissible_and_depth_eq_one (R := R)).1
  have clip : ∀ x : S.X, Tendsto (fun a : ℕ => S.clip a x) atTop (𝓝 x) := fun x =>
    (S.tendsto_clip_atTop x).comp tendsto_natCast_atTop_atTop
  have point := (laws.continuous_ν.tendsto z).comp (clip z)
  have box : Tendsto (fun a : ℕ => S.clip a x ⊞ S.clip a x') atTop (𝓝 (x ⊞ x')) :=
    (BoxCone.continuous_box.tendsto (x, x')).comp (f := fun a : ℕ => (S.clip a x, S.clip a x'))
      ((clip x).prodMk_nhds (clip x'))
  exact tendsto_nhds_unique (laws.tendsto_place_busemann box point)
    (((laws.tendsto_place_busemann (clip x) point).add (laws.tendsto_place_busemann (clip x') point)).congr fun a =>
      (b_nu_box_clip_eq_add h h' hc z a).symm)

private theorem tsum_supDef_nonneg (U U' : S.A.M.Sub Unit) :
    0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.supDef ℓ U U' :=
  tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

private theorem one_le_scale : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ S.lam i * R.J i :=
  S.one_le_scales.mono fun _ hi => one_le_mul_of_one_le_of_one_le hi.1 hi.2

theorem Tm.tendsto_iota (h : S.Tm T) (h' : S.Tm T') : Tendsto (fun i =>
    (∑' ℓ : Nat.Primes, Real.log ℓ * S.A.supDef ℓ (T i) (T' i)) / (S.lam i * R.J i)) (R.U : Filter ℕ)
    (𝓝 (S.iota T T')) := by
  obtain ⟨C, hC⟩ := h.deg
  obtain ⟨C', hC'⟩ := h'.deg
  refine tendsto_ultralimit_of_bounded R.U (C := C + C' + 4) ?_
  filter_upwards [hC, hC', one_le_scale (S := S)] with i hi hi' one
  have sup := S.d.sup_le (h.word i) (h'.word i)
  rw [Fintype.card_unit, Nat.cast_one] at sup
  rw [abs_of_nonneg (div_nonneg (tsum_supDef_nonneg _ _) (by linarith)), div_le_iff₀ (by linarith)]
  linarith [S.d.nonpos _ ((h.word i).sup (h'.word i)), S.d.nonpos _ ((h.word i).inf (h'.word i))]

theorem Tm.iota_nonneg (h : S.Tm T) (h' : S.Tm T') : 0 ≤ S.iota T T' :=
  ge_of_tendsto (h.tendsto_iota h') ((one_le_scale (S := S)).mono fun _ one =>
    div_nonneg (tsum_supDef_nonneg _ _) (by linarith))

private theorem Tm.tendsto_colInf (h : S.Tm T) (h' : S.Tm T') :
    Tendsto (fun i => S.d.colInf (S.centeredIndicator T i) (S.centeredIndicator T' i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.dg (T ⊔ T') + S.dg (T ⊓ T') - S.dg T - S.dg T' - S.iota T T')) := by
  refine ((((((h.sup h').tendsto_deg_div_limitDeg.add (h.inf h').tendsto_deg_div_limitDeg).sub h.tendsto_deg_div_limitDeg).sub h'.tendsto_deg_div_limitDeg).sub
    (h.tendsto_iota h'))).congr' ?_
  filter_upwards [S.one_le_lam] with i one
  rw [centeredIndicator, centeredIndicator, ChainSums.colInf_ind S.d (h.word i) (h'.word i), NNReal.coe_natCast, sq, mul_assoc,
    mul_div_mul_left _ _ (by linarith)]
  simp only [← add_div, ← sub_div, Pi.sup_apply, Pi.inf_apply]

private theorem comonotone_centeredIndicator (le : T' ≤ T) (i : ℕ) : Comonotone (S.centeredIndicator T i) (S.centeredIndicator T' i) :=
  ((ChainSums.stepsIn_smul _ _).addConst _).comono ((ChainSums.stepsIn_smul _ _).addConst _) (ChainSums.comono_ind (le i))

theorem Tm.Psi_super (h : S.Tm T) (h' : S.Tm T') (z : S.X) :
    S.Psi z T + S.Psi z T' + S.iota T T' ≤ S.Psi z (T ⊔ T') + S.Psi z (T ⊓ T') := by
  have col := real_le_of_colInf_le (c := 1) infinitePlace_admissible_and_depth_eq_one.1 rfl (S.data.ν (P₀ R) z) h.rep_cl h'.rep_cl
    (fun i => (one_mul (S.lam i)).symm ▸ isIntegerLabel_centeredIndicator T i) (fun i => (one_mul (S.lam i)).symm ▸ isIntegerLabel_centeredIndicator T' i)
    (.of_forall fun _ => le_rfl) (h.tendsto_colInf h')
  rw [infinitePlace_admissible_and_depth_eq_one.2, one_mul, h.cl_box h'] at col
  have chain := (h.sup h').rep_cl.bν_box_comono (h.inf h').rep_cl (.of_forall (comonotone_centeredIndicator inf_le_sup)) z
  change S.bν _ z + S.bν _ z - S.bν _ z ≤ _ at col
  simp only [Psi]
  linarith

theorem scale (S : Setup R) : S.data.Scale := by
  intro u u' ξ ξ' x z hu hu' e
  have size : R.sz (fun i => Real.log (u₀ R i / (1 : ℕ))) = 1 := by
    simp only [Nat.cast_one, div_one]
    exact infinitePlace_admissible_and_depth_eq_one.2
  have gain : ∀ {u : ℕ → ℕ} (ξ 𝔡 : ℝ≥0), (LimitPlaceIndex.inf u).IsAdmissiblePlace R → (𝔡 : ℝ) = (LimitPlaceIndex.inf u).depth R →
      (LimitPlaceIndex.inf u).depth R * (S.place _).auxiliaryFunction₃ x ((S.place (.inf u)).ν (ξ • z)) =
        S.realIncrement (fun _ => 1) (u₀ R) x ((ξ * 𝔡) • z) := fun {u} ξ 𝔡 hu h𝔡 => by
    have ne : 𝔡 ≠ 0 := (NNReal.coe_pos.1 (h𝔡 ▸ hu.2.2 u rfl)).ne'
    rw [S.realIncrement_eq_depth_mul_busemann (c := u₀ R) (fun i => ⟨one_pos, Nat.ceil_pos.2 (Real.exp_pos _)⟩) infinitePlace_admissible_and_depth_eq_one.1.2.1 u 𝔡⁻¹ x _ hu
      (by rw [size, ← h𝔡, ← NNReal.coe_mul, inv_mul_cancel₀ ne, NNReal.coe_one]), ← mul_smul, mul_comm ξ,
      inv_mul_cancel_left₀ ne]
  lift (LimitPlaceIndex.inf u).depth R to ℝ≥0 using (hu.2.2 u rfl).le with 𝔡 h𝔡
  lift (LimitPlaceIndex.inf u').depth R to ℝ≥0 using (hu'.2.2 u' rfl).le with 𝔡' h𝔡'
  rw [h𝔡, h𝔡']
  refine (gain ξ 𝔡 hu h𝔡).trans (Eq.trans ?_ (gain ξ' 𝔡' hu' h𝔡').symm)
  rw [show ξ * 𝔡 = ξ' * 𝔡' by exact_mod_cast e]

end Setup
end AbcFoundations.Heights
