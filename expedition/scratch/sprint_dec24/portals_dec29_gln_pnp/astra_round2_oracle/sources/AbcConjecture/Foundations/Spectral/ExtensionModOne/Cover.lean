module

public import AbcConjecture.Foundations.Spectral.ExtensionModOne.SumBound
public import AbcConjecture.Foundations.Spectral.Extension.RandomPoints

@[expose] public section

open Finset

namespace AbcFoundations.ExtendMod
open Extend

theorem sum_eq_sum_subtype {ι M : Type} [Fintype ι] [AddCommMonoid M] (p : ι → Prop) [DecidablePred p] {f : ι → M}
    (h : ∀ j, f j ≠ 0 → p j) : ∑ j, f j = ∑ j : {j // p j}, f j := by
  rw [← sum_subtype (univ.filter p) (by simp) f, sum_filter_of_ne fun j _ => h j]

structure Setup (P Z Ω : Type) [Fintype Ω] where
  O : ThresholdClass
  F : PFun P
  w : Ω → ℝ
  σ : Ω → Z → P
  mod : F.Mod O
  nonneg : ∀ ω, 0 ≤ w ω
  total : ∑ ω, w ω = 1

namespace Setup
variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω] (D : Setup P Z Ω)
  {X X' : P → Type} {Y Y' Y'' : P ⊕ Z → Type} [∀ p, Fintype (X p)] [∀ p, Fintype (X' p)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Y' v)] [∀ v, Fintype (Y'' v)]

noncomputable def G : ℝ := D.F.g (id : P → P) + 1

noncomputable def φ (B : (∀ p, X p) → ℚ) : ℝ := Real.exp (D.F.val (at' B id) / D.G)

open Classical in
noncomputable def u (T : (∀ v, Y v) → ℚ) : ℝ := if T = 0 then 0 else Real.exp (mean D.F D.w D.σ (at' T id) / D.G)

omit [Fintype Z] [DecidableEq Z] in
theorem G_pos : 0 < D.G := by linarith [D.F.g_nonneg (id : P → P), show D.G = D.F.g (id : P → P) + 1 from rfl]

omit [Fintype Z] [DecidableEq Z] in
theorem φ_pos (B : (∀ p, X p) → ℚ) : 0 < D.φ B := Real.exp_pos _

omit [Fintype Z] [DecidableEq Z] in
theorem phi_kronecker {B : (∀ p, X p) → ℚ} {B' : (∀ p, X' p) → ℚ} (h : B ≠ 0) (h' : B' ≠ 0) :
    D.φ (kr B B') = D.φ B * D.φ B' := by
  rw [φ, D.F.mul B B' id h h', add_div, Real.exp_add]
  rfl

theorem u_zero : D.u (0 : (∀ v, Y v) → ℚ) = 0 := by simp [u]

theorem u_of_ne {T : (∀ v, Y v) → ℚ} (h : T ≠ 0) : D.u T = Real.exp (mean D.F D.w D.σ (at' T id) / D.G) := by
  simp [u, h]

theorem u_nonneg (T : (∀ v, Y v) → ℚ) : 0 ≤ D.u T := by
  unfold u
  split_ifs
  exacts [le_rfl, (Real.exp_pos _).le]

theorem u_mono {S : (∀ v, Y v) → ℚ} {T : (∀ v, Y' v) → ℚ} (h : Res S T) : D.u S ≤ D.u T := by
  rcases eq_or_ne S 0 with rfl | hS
  · exact D.u_zero.trans_le (D.u_nonneg T)
  rw [D.u_of_ne hS, D.u_of_ne (h.ne_zero hS), Real.exp_le_exp]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (PFun.res _ h id) (D.nonneg ω)) D.G_pos.le

theorem u_kronecker (S : (∀ v, Y v) → ℚ) (T : (∀ v, Y' v) → ℚ) : D.u (kr S T) = D.u S * D.u T := by
  rcases eq_or_ne S 0 with rfl | hS
  · rw [show kr (0 : (∀ v, Y v) → ℚ) T = 0 from funext fun _ => zero_mul _, u_zero, u_zero, zero_mul]
  rcases eq_or_ne T 0 with rfl | hT
  · rw [show kr S (0 : (∀ v, Y' v) → ℚ) = 0 from funext fun _ => mul_zero _, u_zero, u_zero, mul_zero]
  rw [D.u_of_ne (kronecker_ne_zero₂ hS hT), D.u_of_ne hS, D.u_of_ne hT, mean_kronecker _ _ hS hT, add_div, Real.exp_add]

omit [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] in
theorem mean_inl (x : Placed P) : mean D.F D.w D.σ (at' x.T (Sum.inl ∘ x.y)) = D.F.val x := by
  rw [← one_mul (D.F.val x), ← D.total, sum_mul]
  rfl

theorem u_push_inl {B : (∀ p, X p) → ℚ} (h : B ≠ 0) : D.u (push Sum.inl B) = D.φ B := by
  rw [D.u_of_ne (push_ne_zero h _), mean_push D.F D.σ (at' B Sum.inl), φ, ← D.mean_inl (at' B id)]
  rfl

def IsIntegerSumOfWeightLePrice (T : (∀ v, Y v) → ℚ) (r : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (S : ι → (∀ v, Y v) → ℚ), T = ∑ j, S j ∧ (∀ j, Integral (S j)) ∧ ∑ j, D.u (S j) ≤ r

variable {D} {T T' : (∀ v, Y v) → ℚ} {W : (∀ v, Y' v) → ℚ} {r r' : ℝ}

theorem IsIntegerSumOfWeightLePrice.self (h : Integral T) : D.IsIntegerSumOfWeightLePrice T (D.u T) :=
  ⟨Unit, inferInstance, fun _ => T, by simp, fun _ => h, by simp⟩

theorem IsIntegerSumOfWeightLePrice.mono (h : D.IsIntegerSumOfWeightLePrice T r) (hr : r ≤ r') : D.IsIntegerSumOfWeightLePrice T r' :=
  let ⟨ι, _, S, hT, hS, hu⟩ := h
  ⟨ι, _, S, hT, hS, hu.trans hr⟩

theorem IsIntegerSumOfWeightLePrice.nonneg (h : D.IsIntegerSumOfWeightLePrice T r) : 0 ≤ r :=
  let ⟨_, _, _, _, _, hu⟩ := h
  (sum_nonneg fun _ _ => D.u_nonneg _).trans hu

theorem IsIntegerSumOfWeightLePrice.integral (h : D.IsIntegerSumOfWeightLePrice T r) : Integral T := by
  obtain ⟨ι, _, S, rfl, hS, -⟩ := h
  intro x
  choose n hn using fun j => hS j x
  exact ⟨∑ j, n j, by simp [hn]⟩

theorem IsIntegerSumOfWeightLePrice.add (h : D.IsIntegerSumOfWeightLePrice T r) (h' : D.IsIntegerSumOfWeightLePrice T' r') : D.IsIntegerSumOfWeightLePrice (T + T') (r + r') := by
  obtain ⟨ι, _, S, rfl, hS, hu⟩ := h
  obtain ⟨ι', _, S', rfl, hS', hu'⟩ := h'
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim S S', by simp, Sum.forall.2 ⟨hS, hS'⟩, ?_⟩
  simpa using add_le_add hu hu'

theorem IsIntegerSumOfWeightLePrice.integerSum_of_intRestriction (h : D.IsIntegerSumOfWeightLePrice T r) (hW : IsIntegerRestriction W T) : D.IsIntegerSumOfWeightLePrice W r := by
  obtain ⟨ι, _, S, rfl, hS, hu⟩ := h
  obtain ⟨C, hC⟩ := hW
  have hres : ∀ j, IsIntegerRestriction (tensorImage (fun v a b => (C v a b : ℚ)) (S j)) (S j) := fun j => ⟨C, fun _ => rfl⟩
  exact ⟨ι, _, _, (funext hC).trans (tableImage_sum ..), fun j => (hres j).integral (hS j),
    (sum_le_sum fun j _ => D.u_mono (hres j).res).trans hu⟩

protected theorem IsIntegerSumOfWeightLePrice.kr (h : D.IsIntegerSumOfWeightLePrice T r) (hW : Integral W) : D.IsIntegerSumOfWeightLePrice (kr T W) (r * D.u W) := by
  obtain ⟨ι, _, S, rfl, hS, hu⟩ := h
  refine ⟨ι, inferInstance, fun j => kr (S j) W, funext fun z => by simp [kr, sum_mul], fun j => (hS j).kr hW, ?_⟩
  simp only [u_kronecker, ← sum_mul]
  exact mul_le_mul_of_nonneg_right hu (D.u_nonneg W)

variable [Nonempty P]

theorem IsIntegerSumOfWeightLePrice.le {B : (∀ p, X p) → ℚ} (h : D.IsIntegerSumOfWeightLePrice T r) (hB : B ≠ 0) (hle : TensorLeModOne D.O (push Sum.inl B) T) :
    D.φ B ≤ r := by
  classical
  obtain ⟨ι, _, S, rfl, hS, hu⟩ := h
  rw [sum_eq_sum_subtype (fun j => S j ≠ 0) fun _ h => h] at hle
  rw [sum_eq_sum_subtype (fun j => S j ≠ 0) fun _ h h0 => h (by rw [h0, u_zero])] at hu
  have hsum := exp_le_sum D.mod D.nonneg D.total (σ := D.σ) hB (S := fun j : {j // S j ≠ 0} => S j)
    (fun j => ⟨hS j.1, j.2⟩) hle (G := D.G) (le_add_of_nonneg_right zero_le_one) D.G_pos
  refine hsum.trans (le_trans (sum_le_sum fun j _ => ?_) hu)
  rw [D.u_of_ne j.2]
  rfl

theorem IsIntegerSumOfWeightLePrice.tLe_add {S S' : (∀ v, Y'' v) → ℚ} (h : D.IsIntegerSumOfWeightLePrice T r) (h' : D.IsIntegerSumOfWeightLePrice W r') (hT : T ≠ 0) (hW : W ≠ 0)
    (hS : TensorLeModOne D.O S T) (hS' : TensorLeModOne D.O S' W) :
    ∃ U : (∀ v, Σ _ : Bool, Y v × Y' v) → ℚ, TensorLeModOne D.O (S + S') U ∧ D.IsIntegerSumOfWeightLePrice U (r + r') := by
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hT
  obtain ⟨y', hy'⟩ := Function.ne_iff.1 hW
  let R : Bool → (∀ v, Y v × Y' v) → ℚ := fun b z => cond b (T fun v => (z v).1) (W fun v => (z v).2)
  have h₁ : D.IsIntegerSumOfWeightLePrice (R true) r := h.integerSum_of_intRestriction (IsIntegerRestriction.sub' (fun _ => Prod.fst) fun _ => rfl)
  have h₂ : D.IsIntegerSumOfWeightLePrice (R false) r' := h'.integerSum_of_intRestriction (IsIntegerRestriction.sub' (fun _ => Prod.snd) fun _ => rfl)
  have r₁ : Res T (R true) := Res.sub' (fun v a => (a, y' v)) fun _ => rfl
  have r₂ : Res W (R false) := Res.sub' (fun v a => (y v, a)) fun _ => rfl
  have hsum := TensorLeModOne.sum_le_tensorDirectSum (O := D.O) (S := fun b => cond b S S') (T := R)
    (Bool.forall_bool.2 ⟨⟨h₂.integral, r₂.ne_zero hW⟩, h₁.integral, r₁.ne_zero hT⟩)
    (Bool.forall_bool.2 ⟨hS'.res_right h₂.integral r₂, hS.res_right h₁.integral r₁⟩)
  obtain ⟨R', hR', hres⟩ := directSum_eq_sum_intRestriction (W := fun _ : Bool => fun v => Y v × Y' v) R
  rw [Fintype.sum_bool] at hsum hR'
  exact ⟨_, hsum, hR' ▸ (h₁.integerSum_of_intRestriction (hres true)).add (h₂.integerSum_of_intRestriction (hres false))⟩

end Setup

end AbcFoundations.ExtendMod
