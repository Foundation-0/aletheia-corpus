module

public import AbcConjecture.Foundations.Tiling.TensorDecompositionCost.Defs
import AbcConjecture.Foundations.Tiling.TensorDecompositionCost.UnitTensorProducts
import AbcConjecture.Foundations.Tiling.TensorDecompositionCost.Congruence
import AbcConjecture.Foundations.Tiling.TensorDecompositionCost.Degeneration
import AbcConjecture.Foundations.Tiling.WeightedValues.Degenerations

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling
variable {V P : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem Cat.exists_prod {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → Cat V) :
    ∃ w : Cat V, ZEquiv w.unitTensorProduct (tensorProdFamily fun i => (z i).unitTensorProduct) := IsCat.isCatalyst_kroneckerPi fun i => .isCatalyst_unitTensorProduct (z i)

section cl
variable {F : PFun P} {ℓ : ℕ} {G : ℝ} {y : V → P} (hℓ : ℓ.Prime) (hG : F.g y ≤ G) (hG0 : 0 < G)
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}
include hℓ hG hG0

set_option linter.unusedSectionVars false

theorem cl_le (hT : Integral T) (h0 : T ≠ 0) : cl F ℓ G T y ≤ F.val (at' T y) := by
  have := Fact.mk hℓ
  refine HasDec.cl_le hG0 ?_ h0 one_pos
  simpa [F.pow] using HasDec.single (F := F) (G := G) (y := y) (PowDvdEntries.of_integral (ℓ := ℓ) (hT.pw 1))

theorem cl_mono (h : IsIntegerRestriction S T) (h0 : S ≠ 0) : cl F ℓ G S y ≤ cl F ℓ G T y := by
  have := Fact.mk hℓ
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨n, hn, hd⟩ := exists_hasDec hG0 (h.res.ne_zero h0) ha
  exact (hd.hasDecomposition_of_intRestriction hG0 (h.pw n)).cl_le hG0 h0 hn

theorem cl_kronecker_le_add (hS : S ≠ 0) (hT : T ≠ 0) : cl F ℓ G (kr S T) y ≤ cl F ℓ G S y + cl F ℓ G T y := by
  have := Fact.mk hℓ
  refine le_add_of_forall_lt fun a ha b hb => ?_
  obtain ⟨n, hn, h1, h2⟩ :=
    ((eventually_gt_atTop 0).and ((eventually_hasDec hG0 hS ha).and (eventually_hasDec hG0 hT hb))).exists
  exact HasDec.cl_le hG0 (mul_add (n : ℝ) a b ▸ (h1.kr hG0 h2).hasDecomposition_of_intRestriction hG0 (tensorPow_kronecker S T n).1) (kronecker_ne_zero₂ hS hT) hn

theorem cl_pow (h0 : T ≠ 0) {n : ℕ} (hn : 0 < n) : cl F ℓ G (pw n T) y = n * cl F ℓ G T y := by
  have := Fact.mk hℓ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine le_antisymm ?_ (le_of_forall_gt_imp_ge_of_dense fun a ha => ?_)
  · rw [← div_le_iff₀' hn']
    refine le_of_forall_gt_imp_ge_of_dense fun a ha => (div_le_iff₀' hn').2 ?_
    obtain ⟨m, hm, hd⟩ := exists_hasDec hG0 h0 ha
    refine HasDec.cl_le hG0 ?_ (tensorPow_ne_zero h0 n) hm
    rw [mul_left_comm]
    exact (hd.pw hG0 n).hasDecomposition_of_intRestriction hG0
      (IsIntegerRestriction.sub' (T := pw n (pw m T)) (fun _ x i j => x j i) fun _ => Finset.prod_comm)
  · obtain ⟨m, hm, hd⟩ := exists_hasDec hG0 (tensorPow_ne_zero h0 n) ha
    have := (hd.hasDecomposition_of_intRestriction hG0 (tensorPow_mul T m n).1).mul_cl_le hG0 h0
    rw [Nat.cast_mul, mul_assoc] at this
    exact le_of_mul_le_mul_left this (by exact_mod_cast hm)

private theorem cl_smul_le (h0 : T ≠ 0) {c : ℚ} (hc : c ≠ 0) :
    cl F ℓ G (c • T) y ≤ cl F ℓ G T y - padicValRat ℓ c := by
  have := Fact.mk hℓ
  rw [le_sub_iff_add_le]
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => le_sub_iff_add_le.1 ?_
  obtain ⟨n, hn, hd⟩ := exists_hasDec hG0 h0 ha
  refine HasDec.cl_le hG0 ?_ (smul_ne_zero hc h0) hn
  rw [show pw n (c • T) = c ^ n • pw n T from funext fun _ => by simp [pw, prod_mul_distrib], mul_sub]
  simpa [padicValRat.pow] using hd.smul hG0 (c ^ n)

theorem cl_smul (h0 : T ≠ 0) {c : ℚ} (hc : c ≠ 0) : cl F ℓ G (c • T) y = cl F ℓ G T y - padicValRat ℓ c := by
  have := Fact.mk hℓ
  refine le_antisymm (cl_smul_le hℓ hG hG0 h0 hc) ?_
  have := cl_smul_le hℓ hG hG0 (smul_ne_zero hc h0) (inv_ne_zero hc)
  rw [inv_smul_smul₀ hc, padicValRat.inv, Int.cast_neg] at this
  linarith

private theorem cl_degen {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (h : IsLowest A e S T) (h0 : S ≠ 0) :
    cl F ℓ G S y ≤ cl F ℓ G T y := by
  have := Fact.mk hℓ
  refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
  obtain ⟨n, hn, hd⟩ := exists_hasDec hG0 (h.ne_zero h0) ha
  have := hd.cl_le_of_isLowest hG hG0 (h.pw n) (tensorPow_ne_zero h0 n)
  rw [cl_pow hℓ hG hG0 h0 hn] at this
  exact le_of_mul_le_mul_left this (by exact_mod_cast hn)

theorem exists_congr (hT : Integral T) (h0 : T ≠ 0) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ η : ℝ,
    ∃ (b : ℕ) (U : (∀ v, Fin n → Y v) → ℚ), Integral U ∧ (∀ x, ∃ k : ℤ, pw n T x - U x = ℓ ^ b * k) ∧
      n * (F.val (at' T y) - cl F ℓ G T y - ε) - η ≤ b ∧
      (U ≠ 0 → F.val (at' U y) ≤ n * F.val (at' T y) - η) := by
  have := Fact.mk hℓ
  filter_upwards [eventually_hasDec (F := F) (ℓ := ℓ) (y := y) hG0 h0 (lt_add_of_pos_right _ hε)] with n hn η
  obtain ⟨b, U, hU, hc, hb, hv⟩ :=
    hn.exists_congr hG hG0 (hT.pw n) (n * (F.val (at' T y) - cl F ℓ G T y - ε) - η)
  exact ⟨b, U, hU, hc, hb, fun h => (hv h).trans_eq (by ring)⟩

private theorem cl_kronecker_kronecker_le_add_val (hS : S ≠ 0) (hT : T ≠ 0) (hU : IsCat U) :
    cl F ℓ G (kr S (kr T U)) y ≤ cl F ℓ G (kr S T) y + F.val (at' U y) :=
  (cl_mono hℓ hG hG0 (kronecker_tensor_assoc S T U).2 (kronecker_ne_zero₂ hS (kronecker_ne_zero₂ hT hU.ne_zero))).trans
    ((cl_kronecker_le_add hℓ hG hG0 (kronecker_ne_zero₂ hS hT) hU.ne_zero).trans
      (add_le_add le_rfl (cl_le hℓ hG hG0 hU.integral hU.ne_zero)))

omit hℓ hG hG0 in
private theorem le_cHat {a : ℝ} (h : ∀ z : Cat V, a ≤ cl F ℓ G (kr T z.unitTensorProduct) y - F.val (at' z.unitTensorProduct y)) :
    a ≤ decompositionValueHat F ℓ G T y :=
  le_csInf ⟨_, ⟨0, Fin.elim0, Fin.elim0⟩, rfl⟩ fun _ ⟨z, hz⟩ => hz ▸ h z

private theorem exists_common_cat {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → decompositionValueHat F ℓ G (T i) y < s) :
    ∃ w : Cat V, ∀ i, T i ≠ 0 → cl F ℓ G (kr (T i) w.unitTensorProduct) y - F.val (at' w.unitTensorProduct y) < s := by
  let d (i : ι) (z : Cat V) : ℝ := cl F ℓ G (kr (T i) z.unitTensorProduct) y - F.val (at' z.unitTensorProduct y)
  have hz (i : ι) : ∃ z : Cat V, T i ≠ 0 → d i z < s := by
    by_contra hno
    push Not at hno
    exact (h i (hno ⟨0, Fin.elim0, Fin.elim0⟩).1).not_ge (le_cHat fun z => (hno z).2)
  choose z hz using hz
  have key {z z' w : Cat V} (hw : ZEquiv w.unitTensorProduct (kr z.unitTensorProduct z'.unitTensorProduct)) (i : ι) (hi : T i ≠ 0) : d i w ≤ d i z := by
    have h1 := cl_mono hℓ hG hG0 ((IsIntegerRestriction.refl (T i)).kr hw.1) (kronecker_ne_zero₂ hi w.unitTensorProduct_ne_zero)
    have h2 := cl_kronecker_kronecker_le_add_val hℓ hG hG0 hi z.unitTensorProduct_ne_zero (.isCatalyst_unitTensorProduct z')
    have h3 := (F.congr hw y).trans (F.mul _ _ y z.unitTensorProduct_ne_zero z'.unitTensorProduct_ne_zero)
    simp only [d]
    linarith
  have : IsTrans (Cat V) fun z w => ∀ i, T i ≠ 0 → d i w ≤ d i z :=
    ⟨fun _ _ _ h h' i hi => (h' i hi).trans (h i hi)⟩
  have : Nonempty (Cat V) := ⟨⟨0, Fin.elim0, Fin.elim0⟩⟩
  have hdir : Directed (fun z w : Cat V => ∀ i, T i ≠ 0 → d i w ≤ d i z) id := fun z z' =>
    let ⟨w, hw⟩ := (IsCat.isCatalyst_unitTensorProduct z).kr (.isCatalyst_unitTensorProduct z')
    ⟨w, key hw, key ⟨hw.1.trans (kronecker_comm _ _).1, (kronecker_comm _ _).1.trans hw.2⟩⟩
  obtain ⟨w, hw⟩ := hdir.finite_le z
  exact ⟨w, fun i hi => (hw i i hi).trans_lt (hz i hi)⟩

variable (ht : Tame F ℓ G y)
include ht

theorem cHat_le_cl_sub_val (h0 : T ≠ 0) (z : Cat V) :
    decompositionValueHat F ℓ G T y ≤ cl F ℓ G (kr T z.unitTensorProduct) y - F.val (at' z.unitTensorProduct y) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine csInf_le ⟨-(padicValRat ℓ (T x) : ℝ), ?_⟩ ⟨z, rfl⟩
  rintro _ ⟨w, rfl⟩
  have h := cl_mono hℓ hG hG0 (S := T x • w.unitTensorProduct) (T := kr T w.unitTensorProduct) (IsIntegerRestriction.sub' (fun v a => (x v, a)) fun _ => rfl)
    (smul_ne_zero hx w.unitTensorProduct_ne_zero)
  rw [cl_smul hℓ hG hG0 w.unitTensorProduct_ne_zero hx] at h
  linarith [ht w]

private theorem cHat_le_of_isCat (h0 : T ≠ 0) (hU : IsCat U) :
    decompositionValueHat F ℓ G T y ≤ cl F ℓ G (kr T U) y - F.val (at' U y) := by
  obtain ⟨w, hw⟩ := hU
  rw [← F.congr hw y]
  exact (cHat_le_cl_sub_val hℓ hG hG0 ht h0 w).trans
    (sub_le_sub_right (cl_mono hℓ hG hG0 ((IsIntegerRestriction.refl T).kr hw.1) (kronecker_ne_zero₂ h0 w.unitTensorProduct_ne_zero)) _)

theorem cHat_le_val (hT : Integral T) (h0 : T ≠ 0) : decompositionValueHat F ℓ G T y ≤ F.val (at' T y) := by
  let z : Cat V := ⟨0, Fin.elim0, Fin.elim0⟩
  have h := cl_le hℓ hG hG0 (hT.kr z.integral) (kronecker_ne_zero₂ h0 z.unitTensorProduct_ne_zero)
  rw [F.mul _ _ y h0 z.unitTensorProduct_ne_zero] at h
  linarith [cHat_le_cl_sub_val hℓ hG hG0 ht h0 z]

theorem cHat_smul (h0 : T ≠ 0) : decompositionValueHat F ℓ G ((ℓ : ℚ) • T) y = decompositionValueHat F ℓ G T y - 1 := by
  have hc : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hℓ.ne_zero
  have key (z : Cat V) : cl F ℓ G (kr ((ℓ : ℚ) • T) z.unitTensorProduct) y = cl F ℓ G (kr T z.unitTensorProduct) y - 1 := by
    rw [show kr ((ℓ : ℚ) • T) z.unitTensorProduct = (ℓ : ℚ) • kr T z.unitTensorProduct from funext fun _ => mul_assoc _ _ _,
      cl_smul hℓ hG hG0 (kronecker_ne_zero₂ h0 z.unitTensorProduct_ne_zero) hc, padicValRat.self hℓ.one_lt, Int.cast_one]
  refine le_antisymm (le_sub_iff_add_le.2 (le_cHat fun z => ?_)) (le_cHat fun z => ?_)
  · linarith [cHat_le_cl_sub_val hℓ hG hG0 ht (smul_ne_zero hc h0) z, key z]
  · linarith [cHat_le_cl_sub_val hℓ hG hG0 ht h0 z, key z]

theorem cHat_mono (h : IsIntegerRestriction S T) (h0 : S ≠ 0) : decompositionValueHat F ℓ G S y ≤ decompositionValueHat F ℓ G T y :=
  le_cHat fun z => (cHat_le_cl_sub_val hℓ hG hG0 ht h0 z).trans
    (sub_le_sub_right (cl_mono hℓ hG hG0 (h.kr (IsIntegerRestriction.refl _)) (kronecker_ne_zero₂ h0 z.unitTensorProduct_ne_zero)) _)

theorem cHat_kronecker_le (hS : S ≠ 0) (hT : T ≠ 0) :
    decompositionValueHat F ℓ G (kr S T) y ≤ decompositionValueHat F ℓ G S y + decompositionValueHat F ℓ G T y := by
  refine sub_le_iff_le_add.1 (le_cHat fun z => sub_le_comm.1 (le_cHat fun w => ?_))
  have h1 := cHat_le_of_isCat hℓ hG hG0 ht (kronecker_ne_zero₂ hS hT) ((IsCat.isCatalyst_unitTensorProduct z).kr (.isCatalyst_unitTensorProduct w))
  have h2 := cl_mono hℓ hG hG0 (S := kr (kr S T) (kr z.unitTensorProduct w.unitTensorProduct)) (T := kr (kr S z.unitTensorProduct) (kr T w.unitTensorProduct))
    (IsIntegerRestriction.sub' (fun _ a => ((a.1.1, a.2.1), (a.1.2, a.2.2))) fun _ => mul_mul_mul_comm _ _ _ _)
    (kronecker_ne_zero₂ (kronecker_ne_zero₂ hS hT) (kronecker_ne_zero₂ z.unitTensorProduct_ne_zero w.unitTensorProduct_ne_zero))
  have h3 := cl_kronecker_le_add hℓ hG hG0 (kronecker_ne_zero₂ hS z.unitTensorProduct_ne_zero) (kronecker_ne_zero₂ hT w.unitTensorProduct_ne_zero)
  rw [F.mul _ _ y z.unitTensorProduct_ne_zero w.unitTensorProduct_ne_zero] at h1
  linarith

theorem cHat_tensorPow (n : ℕ) (h0 : T ≠ 0) : decompositionValueHat F ℓ G (pw n T) y = n * decompositionValueHat F ℓ G T y := by
  rcases n with _ | n
  · rw [Nat.cast_zero, zero_mul]
    refine le_antisymm ?_ (le_cHat fun z => sub_nonneg.2 ((ht z).trans (cl_mono hℓ hG hG0 ?_ z.unitTensorProduct_ne_zero)))
    · simpa [F.pow] using cHat_le_val hℓ hG hG0 ht (T := pw 0 T) (fun _ => ⟨1, by simp [pw]⟩) (tensorPow_ne_zero h0 0)
    · exact IsIntegerRestriction.sub' (fun _ a => (Fin.elim0, a)) fun _ => by simp [kr, pw]
  have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hp (z : Cat V) := cl_pow hℓ hG hG0 (kronecker_ne_zero₂ h0 z.unitTensorProduct_ne_zero) n.succ_pos
  refine le_antisymm ((div_le_iff₀' hn).1 (le_cHat fun z => (div_le_iff₀' hn).2 ?_)) (le_cHat fun z => ?_)
  ·
    have h1 := cHat_le_of_isCat hℓ hG hG0 ht (tensorPow_ne_zero h0 (n + 1)) ((IsCat.isCatalyst_unitTensorProduct z).pw (n + 1))
    have h2 := cl_mono hℓ hG hG0 (tensorPow_kronecker T z.unitTensorProduct (n + 1)).2
      (kronecker_ne_zero₂ (tensorPow_ne_zero h0 _) (tensorPow_ne_zero z.unitTensorProduct_ne_zero _))
    rw [F.pow] at h1
    linarith [hp z]
  ·
    have h1 := mul_le_mul_of_nonneg_left (cHat_le_cl_sub_val hℓ hG hG0 ht h0 z) hn.le
    have h2 := cl_mono hℓ hG hG0 (S := pw (n + 1) (kr T z.unitTensorProduct)) (T := kr (pw (n + 1) T) (kr z.unitTensorProduct (pw n z.unitTensorProduct)))
      ((tensorPow_kronecker T z.unitTensorProduct (n + 1)).1.trans ((IsIntegerRestriction.refl _).kr
        (IsIntegerRestriction.sub' (fun _ a => (a 0, fun i => a i.succ)) fun _ => Fin.prod_univ_succ _)))
      (tensorPow_ne_zero (kronecker_ne_zero₂ h0 z.unitTensorProduct_ne_zero) _)
    have h3 := cl_kronecker_kronecker_le_add_val hℓ hG hG0 (tensorPow_ne_zero h0 (n + 1)) z.unitTensorProduct_ne_zero ((IsCat.isCatalyst_unitTensorProduct z).pw n)
    rw [F.pow] at h3
    have h4 := hp z
    push_cast at h1 h4 ⊢
    linarith

theorem cHat_sum_le {ι : Type} [Fintype ι] (T : ι → (∀ v, X v) → ℚ) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → decompositionValueHat F ℓ G (T i) y ≤ s) (h0 : ∑ i, T i ≠ 0) :
    decompositionValueHat F ℓ G (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  have := Fact.mk hℓ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨w, hw⟩ := exists_common_cat hℓ hG hG0 T fun i hi => (h i hi).trans_lt (lt_add_of_pos_right s hε)
  have h1 := cHat_le_cl_sub_val hℓ hG hG0 ht h0 w
  have h2 := cl_sum_le (F := F) (ℓ := ℓ) (y := y) hG0 (fun i => kr (T i) w.unitTensorProduct) (s := s + ε + F.val (at' w.unitTensorProduct y))
    (fun i hi => (sub_lt_iff_lt_add.1 (hw i fun h => hi (funext fun _ => by simp [kr, h]))).le)
    (kronecker_sum_left T w.unitTensorProduct ▸ kronecker_ne_zero₂ h0 w.unitTensorProduct_ne_zero)
  rw [kronecker_sum_left] at h1
  linarith

theorem cHat_le_of_degeneration {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} (h : IsLowest A e S T) (h0 : S ≠ 0) :
    decompositionValueHat F ℓ G S y ≤ decompositionValueHat F ℓ G T y :=
  le_cHat fun z =>
    let ⟨_, hB⟩ := h.exists_isLowest_kronecker z.unitTensorProduct
    (cHat_le_cl_sub_val hℓ hG hG0 ht h0 z).trans
      (sub_le_sub_right (cl_degen hℓ hG hG0 hB (kronecker_ne_zero₂ h0 z.unitTensorProduct_ne_zero)) _)

theorem cHat_kronecker_unitOn {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (U : Finset V) (h0 : T ≠ 0) :
    decompositionValueHat F ℓ G (kr T (unitOn (A := M) U)) y =
      decompositionValueHat F ℓ G T y + (F.g fun v : U => y v) * Real.log (Fintype.card M) := by
  have hU : IsCat (unitOn (A := M) U) := .unitOn U
  rw [← F.unitOn_eq]
  refine le_antisymm ((cHat_kronecker_le hℓ hG hG0 ht h0 hU.ne_zero).trans
    (add_le_add le_rfl (cHat_le_val hℓ hG hG0 ht hU.integral hU.ne_zero))) (le_cHat fun z => ?_)
  have h1 := cHat_le_of_isCat hℓ hG hG0 ht h0 (hU.kr (.isCatalyst_unitTensorProduct z))
  have h2 := cl_mono hℓ hG hG0 (kronecker_tensor_assoc T (unitOn (A := M) U) z.unitTensorProduct).2
    (kronecker_ne_zero₂ h0 (kronecker_ne_zero₂ hU.ne_zero z.unitTensorProduct_ne_zero))
  rw [F.mul _ _ y hU.ne_zero z.unitTensorProduct_ne_zero] at h1
  linarith

def valueHatIntegralFunctional : IntegralFunctional V where
  val T := decompositionValueHat F ℓ G T y
  G := G
  g U := F.g fun v : U => y v
  g_nonneg _ := F.g_nonneg _
  g_le U := ((toIntegralFunctional F y).g_le U).trans hG
  mono := cHat_mono hℓ hG hG0 ht
  kroneckerLe := cHat_kronecker_le hℓ hG hG0 ht
  pow := cHat_tensorPow hℓ hG hG0 ht
  sum_le T _ := cHat_sum_le hℓ hG hG0 ht T
  degen := cHat_le_of_degeneration hℓ hG hG0 ht
  unit := cHat_kronecker_unitOn hℓ hG hG0 ht
end cl

end AbcFoundations.Tiling
