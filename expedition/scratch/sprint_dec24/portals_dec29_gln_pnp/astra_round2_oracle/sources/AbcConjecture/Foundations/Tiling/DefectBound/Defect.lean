module

public import AbcConjecture.Foundations.Tiling.DefectBound.Orientation
public import AbcConjecture.Foundations.Tiling.ThickLiouville

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling.DeficitBound
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

section deficit
variable {P : Type}

def deficit (F : PFun P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ := F.val (at' T y) - cl F ℓ G T y

variable {F : PFun P} {ℓ : ℕ} {G : ℝ} {y : V → P} (hℓ : ℓ.Prime) (hG : F.g y ≤ G) (hG0 : 0 < G)
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
include hℓ hG hG0

theorem deficit_congr (h : ZEquiv S T) (hT : T ≠ 0) : deficit F ℓ G S y = deficit F ℓ G T y := by
  rw [deficit, deficit, F.congr h,
    le_antisymm (cl_mono hℓ hG hG0 h.1 (intEquiv_ne_zero h hT)) (cl_mono hℓ hG hG0 h.2 hT)]

theorem deficit_le_deficit_kronecker (hS : S ≠ 0) (hT : T ≠ 0) (hint : Integral T) :
    deficit F ℓ G S y ≤ deficit F ℓ G (kr S T) y := by
  rw [deficit, deficit, F.mul _ _ y hS hT]
  linarith [cl_kronecker_le_add hℓ hG hG0 hS hT, cl_le hℓ hG hG0 hint hT]

theorem deficit_le_prod {ι : Type} [Fintype ι] [DecidableEq ι] {z : ι → Cat V} {w : Cat V}
    (hw : ZEquiv w.unitTensorProduct (tensorProdFamily fun i => (z i).unitTensorProduct)) (hS : S ≠ 0) (i : ι) :
    deficit F ℓ G (kr S (z i).unitTensorProduct) y ≤ deficit F ℓ G (kr S w.unitTensorProduct) y := by
  let r := tensorProdFamily fun k : {k // k ≠ i} => (z k).unitTensorProduct
  have hr : r ≠ 0 := kroneckerPi_ne_zero fun k => (z k).unitTensorProduct_ne_zero
  have hsplit : ZEquiv (tensorProdFamily fun i => (z i).unitTensorProduct) (kr (z i).unitTensorProduct r) :=
    ZEquiv.of_equiv (fun _ => Equiv.piSplitAt i _) fun _ => Fintype.prod_eq_mul_prod_subtype_ne _ i
  have he : ZEquiv (kr (kr S (z i).unitTensorProduct) r) (kr S w.unitTensorProduct) := zequiv_trans (kronecker_tensor_assoc ..)
    (intEquiv_kronecker ⟨IsIntegerRestriction.refl S, IsIntegerRestriction.refl S⟩ (intEquiv_symm (zequiv_trans hw hsplit)))
  rw [← deficit_congr hℓ hG hG0 he (kronecker_ne_zero₂ hS w.unitTensorProduct_ne_zero)]
  exact deficit_le_deficit_kronecker hℓ hG hG0 (kronecker_ne_zero₂ hS (z i).unitTensorProduct_ne_zero) hr (Integral.integral_kroneckerPi fun k => (z k).integral)

end deficit

theorem val_cat_eq (F G : Flat) (z : Cat V) (y : V → E2) : F.val (at' z.unitTensorProduct y) = G.val (at' z.unitTensorProduct y) := by
  rw [Cat.unitTensorProduct, F.val_kroneckerPi _ fun _ => unitOn_ne_zero _, G.val_kroneckerPi _ fun _ => unitOn_ne_zero _]
  refine sum_congr rfl fun i _ => ?_
  rw [F.unitOn_eq, G.unitOn_eq]
  rcases isEmpty_or_nonempty (z.S i) with hS | hS
  · rw [PFun.g, PFun.g, F.onePlace _ _ fun u => hS.elim u, G.onePlace _ _ fun u => hS.elim u]
  · rw [F.g_eq_V1, G.g_eq_V1]

private theorem le_of_eventually_mul {a b c : ℝ} (h : ∀ᶠ n : ℕ in atTop, n * a ≤ n * b + c) : a ≤ b := by
  by_contra! hab
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) * (a - b)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 hab)
  obtain ⟨n, h1, h2⟩ := (h.and (hlim.eventually_gt_atTop c)).exists
  linarith

private theorem le_of_forall_small {D L c : ℝ} (h : ∀ κ ∈ Set.Ioo (0 : ℝ) 1, (1 - κ) * (D - κ * L) ≤ c) : D ≤ c := by
  have hlim : Tendsto (fun κ : ℝ => (1 - κ) * (D - κ * L)) (𝓝[>] 0) (𝓝 ((1 - 0) * (D - 0 * L))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) 0)
  simpa using le_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsGT one_pos) h)

private theorem exists_labels {x : ℝ} (hx : 0 ≤ x) :
    ∃ R : ℕ, 0 < R ∧ x ≤ Real.log R ∧ Real.log R ≤ x + Real.log 2 := by
  have h1 := Nat.le_ceil (Real.exp x)
  have h2 := (Nat.ceil_lt_add_one (Real.exp_pos x).le).le
  have hpos : (0 : ℝ) < ⌈Real.exp x⌉₊ := (Real.exp_pos x).trans_le h1
  refine ⟨⌈Real.exp x⌉₊, by exact_mod_cast hpos, (Real.le_log_iff_exp_le hpos).2 h1,
    (Real.log_le_iff_le_exp hpos).2 ?_⟩
  rw [Real.exp_add, Real.exp_log two_pos]
  linarith [Real.one_le_exp hx]

section oriented
variable {Zi Wo : V → Type} [∀ v, Fintype (Zi v)] [∀ v, Fintype (Wo v)] {O : (∀ v, Zi v × Wo v) → ℚ}
  {y : V → E2} {ord : V → ℕ} {η₀ h j c G : ℝ}

private def inOutLettersEquiv (n : ℕ) (v : V) : (Fin n → Zi v) × (Fin n → Wo v) ≃ (Fin n → Zi v × Wo v) :=
  (Equiv.arrowProdEquivProdArrow _ _ _).symm

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (Zi v)] [∀ v, Fintype (Wo v)] in
private theorem opw_eq_tensorPow (n : ℕ) (x) : orientedPower₂ n O x = pw n O fun v => inOutLettersEquiv n v (x v) := rfl

private theorem val_opw_eq_mul (F : PFun E2) (n : ℕ) : F.val (at' (orientedPower₂ n O) y) = n * F.val (at' O y) := by
  rw [F.congr (ZEquiv.of_equiv _ (opw_eq_tensorPow n)), F.pow]

private theorem thick_opw_val_sub {F : PFun E2} (h0 : O ≠ 0) (hη₀ : 0 < η₀) (hth : Thick O y (F.val (at' O y) - η₀) c)
    {n : ℕ} (hn : 1 ≤ n) : Thick (orientedPower₂ n O) y (F.val (at' (orientedPower₂ n O) y) - η₀) (n * c) := by
  intro G hG
  refine thickAt_of_equiv _ (opw_eq_tensorPow n) ((hth G ?_).pw h0 n)
  rw [val_opw_eq_mul, val_opw_eq_mul] at hG
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  by_contra! hlt
  nlinarith

omit [DecidableEq V] in
private theorem outNats_pow (n : ℕ) : outNats (fun v => Fin n → Wo v) = n * outNats Wo := by
  simp [outNats, mul_sum]

variable (C : LiouvilleClass) [Nonempty V] (hO : Integral O) (h0 : O ≠ 0) (hh : HasSequentialSubprobabilityBound O ord h) (hη₀ : 0 < η₀)
  (hj : 0 ≤ j) (hth : Thick O y (C.F.val (at' O y) - η₀) (outNats Wo - j)) (hG : Flat.V1 y ≤ G) (hG0 : 0 < G)
  {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime)
include hO h0 hh hη₀ hj hth hG hG0 hS

private theorem eventually_core {κ η : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hη : Flat.V1 y * Real.log 4 < κ * η) :
    ∀ᶠ n : ℕ in atTop, (1 - κ) * ∑ ℓ ∈ S, Real.log ℓ * (n * (deficit C.F.toPFun ℓ G O y - κ) - η) ≤
      n * (h + j) + Real.log 2 := by
  have hg : C.F.g y ≤ G := (C.F.g_eq_V1 y).trans_le hG
  have hall := (eventually_all_finset S).2 fun ℓ hℓ => Tiling.exists_congr (hS ℓ hℓ) hg hG0 hO h0 hκ.1
  filter_upwards [hall, eventually_ge_atTop 1] with n hn hn1
  choose! b U hU hcongr hb hval using fun ℓ hℓ => hn ℓ hℓ η
  obtain ⟨R, hR, hlow, hup⟩ := exists_labels (mul_nonneg n.cast_nonneg hj)
  have he := ZEquiv.of_equiv _ (opw_eq_tensorPow (O := O) n)
  have core := liouville_thick_oriented C (he.1.integral (hO.pw n)) (intEquiv_ne_zero he (tensorPow_ne_zero h0 n)) y (hh.orientedPower n) hη₀
    (thick_opw_val_sub h0 hη₀ hth hn1) hR ((outNats_pow n).trans_le (by linarith)) S hS
    (fun ℓ x => U ℓ fun v => inOutLettersEquiv n v (x v)) b (η := η)
    (fun ℓ hℓ => ⟨fun _ => hU ℓ hℓ _, fun _ => hcongr ℓ hℓ _, fun hne => ?_⟩) hκ hη
  · have hsum : ∑ ℓ ∈ S, Real.log ℓ * (n * (deficit C.F.toPFun ℓ G O y - κ) - η) ≤ ∑ ℓ ∈ S, b ℓ * Real.log ℓ :=
      sum_le_sum fun ℓ hℓ => (mul_le_mul_of_nonneg_left (hb ℓ hℓ) (Real.log_natCast_nonneg ℓ)).trans_eq (mul_comm ..)
    linarith [mul_le_mul_of_nonneg_left hsum (sub_pos.2 hκ.2).le]
  · have hU' : ZEquiv (fun x => U ℓ fun v => inOutLettersEquiv n v (x v)) (U ℓ) := ZEquiv.of_equiv _ fun _ => rfl
    rw [C.F.congr hU', val_opw_eq_mul]
    exact hval ℓ hℓ (hU'.1.res.ne_zero hne)

private theorem sum_deficit_le : ∑ ℓ ∈ S, Real.log ℓ * deficit C.F.toPFun ℓ G O y ≤ h + j := by
  refine le_of_forall_small (L := ∑ ℓ ∈ S, Real.log ℓ) fun κ hκ => ?_
  let η := (Flat.V1 y * Real.log 4 + 1) / κ
  have hη : Flat.V1 y * Real.log 4 < κ * η := by
    rw [mul_div_cancel₀ _ hκ.1.ne']
    exact lt_add_one _
  refine le_of_eventually_mul (c := Real.log 2 + (1 - κ) * (η * ∑ ℓ ∈ S, Real.log ℓ))
    ((eventually_core C hO h0 hh hη₀ hj hth hG hG0 hS hκ hη).mono fun n hn => ?_)
  have hsum : ∑ ℓ ∈ S, Real.log ℓ * (n * (deficit C.F.toPFun ℓ G O y - κ) - η) =
      n * (∑ ℓ ∈ S, Real.log ℓ * deficit C.F.toPFun ℓ G O y - κ * ∑ ℓ ∈ S, Real.log ℓ) -
        η * ∑ ℓ ∈ S, Real.log ℓ := by
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun ℓ _ => by ring
  rw [hsum] at hn
  linarith

end oriented

theorem Oriented.sum_deficit_le (C : LiouvilleClass) [Nonempty V] {T : (∀ v, X v) → ℚ} (hT : Integral T)
    (h0 : T ≠ 0) {y : V → E2} {ord : V → ℕ} {η₀ h j G : ℝ} (hη₀ : 0 < η₀) (hj : 0 ≤ j) (hG : Flat.V1 y ≤ G)
    (hG0 : 0 < G) (hor : Oriented T y ord h j {F | C.F.val (at' T y) - η₀ ≤ F.val (at' T y)})
    {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) : ∑ ℓ ∈ S, Real.log ℓ * deficit C.F.toPFun ℓ G T y ≤ h + j := by
  obtain ⟨Zi, Wo, _, _, O, he, hh, hth⟩ := hor
  have hth' : Thick O y (C.F.val (at' O y) - η₀) (outNats Wo - j) := fun F hF =>
    hth F (by rwa [C.F.congr he, F.congr he] at hF)
  refine le_of_eq_of_le (sum_congr rfl fun ℓ hℓ => ?_)
    (DeficitBound.sum_deficit_le C (he.1.integral hT) (intEquiv_ne_zero he h0) hh hη₀ hj hth' hG hG0 hS)
  rw [deficit_congr (hS ℓ hℓ) ((C.F.g_eq_V1 y).trans_le hG) hG0 he h0]

end AbcFoundations.Tiling.DeficitBound
