module

public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.Balancing.Control
import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.Balancing.SortedDealing

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.nil

namespace WindowBalancing
variable {𝓛 : CellLayout} {Lg Tg Tw ι : Type} [Fintype Tg] [Fintype Tw]

lemma isValidWindowSystem_perm {Wi Ls Sl : Type} [Fintype Wi] {l : ℕ} {E : (Ls ⊕ Sl × Bits l → F) → WeightRing} {ls : Wi → Ls → F}
    {tg : Wi → Sl → Option (Lg ⊕ Tg × Bool)} {v : (Lg → BitWord l) → WeightRing} (h : IsValidWindowSystem E ls tg v) (τ : Equiv.Perm Wi) :
    IsValidWindowSystem E (fun j => ls (τ j)) (fun j => tg (τ j)) v := by
  have u : ∀ z, (∃! s : Wi × Sl, tg s.1 s.2 = z) → ∃! s : Wi × Sl, tg (τ s.1) s.2 = z := fun z =>
    ((τ.prodCongr (Equiv.refl Sl)).existsUnique_congr fun _ => Iff.rfl).2
  have n : ∀ t, (∀ b j s, tg (τ j) s ≠ some (.inr (t, b))) ↔ ∀ b j s, tg j s ≠ some (.inr (t, b)) := fun t =>
    forall_congr' fun b => (τ.surjective.forall (p := fun j => ∀ s, tg j s ≠ some (.inr (t, b)))).symm
  refine ⟨fun o => u _ (h.1 o), fun t => (h.2.1 t).imp (fun a b => u _ (a b)) (n t).2, fun x => ?_⟩
  rw [h.2.2]
  refine sum_congr rfl fun y _ => ?_
  simp only [n]
  exact congrArg _ (Equiv.prod_comp τ fun j => E (Sum.elim (ls j) fun p =>
    (tg j p.1).elim 0 (Sum.elim x fun t => y t.1) p.2)).symm

lemma tags_perm {Wi Sl : Type} [Fintype Wi] [Fintype Sl] (tg : Wi → Sl → Option (Lg ⊕ Tg × Bool))
    (τ : Equiv.Perm Wi) : #{s : Wi × Sl | ∃ t, tg (τ s.1) s.2 = some (.inr t)} =
      #{s : Wi × Sl | ∃ t, tg s.1 s.2 = some (.inr t)} :=
  card_equiv (τ.prodCongr (Equiv.refl Sl)) fun s => by simp

variable {ν : Lg ≃ In 𝓛} {cw : Option Tg ↪ (Option Tw → F)} {Gd : (ι → F) → Prop}
  {ls : (ι → F) → 𝓛.WindowIndex₃ → 𝓛.Ls → F} {tg : (ι → F) → 𝓛.WindowIndex₃ → 𝓛.Sl → Option (Lg ⊕ Tg × Bool)}
  {E : (𝓛.WindowVariable → F) → WeightRing} {v : (ι → F) → (Lg → BitWord (𝓛.l + 1)) → WeightRing} {s N q σ : ℕ}

lemma dealt (hF : Fn s fun x => windowControl (wordCode ν) cw (ls x) (tg x)) (h1 : Vol 𝓛 N) (h2 : 2 * (N * q) ≤ 2 ^ σ)
    (h3 : card Tw + σ + 2 * 𝓛.T + 10 ^ 5 ≤ q) : ∃ τ : (ι → F) → Equiv.Perm 𝓛.WindowIndex₃,
    Fn (s + N * q ^ 50) (fun x => windowControl (wordCode ν) cw (fun j => ls x (τ x j)) fun j => tg x (τ x j)) ∧
    ∀ x c, (𝓛.H + 1) * ∑ a : Bits 𝓛.T × 𝓛.Wc, wt (fun s => strand ν ((tg x (τ x (a.1, c, a.2)) s).bind Sum.getLeft?)) ≤
      ∑ p, wt (fun s => strand ν ((tg x (τ x p) s).bind Sum.getLeft?)) + (𝓛.H + 1) * card 𝓛.Sl := by
  have hr := h1.records (Tw := Tw) (q := q) (by omega)
  obtain ⟨τ, t1, t2⟩ := Fn.balanced (q := q ^ 2)
    ((Equiv.prodAssoc (Bits 𝓛.T) 𝓛.Wc (Fin (𝓛.H + 1))).trans ((Equiv.refl _).prodCongr (.prodComm ..)))
    (Rc := 𝓛.Ls ⊕ 𝓛.Sl × ((Bool ⊕ 𝓛.LayoutTagIndex) ⊕ Option Tw ⊕ Unit))
    ⟨fun s => .inr (s, .inl (.inl false)), fun _ _ h => by simpa using h⟩ hr h2 (by nlinarith)
  refine ⟨fun x => τ (windowControl (wordCode ν) cw (ls x) (tg x)), (hF.comp t2).le ?_ fun x => rfl, fun x c => ?_⟩
  · have : Fact (2 ≤ q) := ⟨by omega⟩
    have : N * q + N * q * (q ^ 2) ^ 20 ≤ N * q ^ 50 := by
      have : N * q ≤ N * q ^ 1 := by simp
      rw [← pow_mul]; nb
    rw [Fintype.card_prod]; omega
  · have := t1 (windowControl (wordCode ν) cw (ls x) (tg x)) c
    rw [Fintype.card_fin] at this
    rw [Equiv.sum_comp (τ _) fun p => wt fun s => strand ν ((tg x p s).bind Sum.getLeft?)]
    exact this

theorem exists_admissible_plans_of_good_indices (c0 : cw none = 0) (c1 : ∀ t, cw (some t) none = 1)
    (hF : Fn s fun x => windowControl (wordCode ν) cw (ls x) (tg x)) (hw : ∀ x, Gd x → IsValidWindowSystem E (ls x) (tg x) (v x))
    (hc : ∀ x, Gd x → #{p : 𝓛.WindowIndex₃ × 𝓛.Sl | ∃ t, tg x p.1 p.2 = some (.inr t)} ≤ 𝓛.Rt * 2 ^ 𝓛.T)
    (h1 : Vol 𝓛 N) (h2 : 2 * (N * q) ≤ 2 ^ σ) (h3 : card Tw + σ + 𝓛.b + 4 * 𝓛.T + 10 ^ 5 ≤ q)
    (h4 : card 𝓛.Sl ≤ 2 ^ 𝓛.T) : ∃ plan : (ι → F) → SlotAssignment 𝓛,
    (∀ x, Gd x → (plan x).IsBalancedSlotAssignment ∧ ∀ w, (plan x).val E w = v x fun o => w (ν o)) ∧
    FnOn Gd (s + N * q ^ 50 + N * q ^ 100) fun x (y : Bits 𝓛.T × Option _) => y.2.elim 1 ((plan x).raw y.1) := by
  obtain ⟨τ, t1, t2⟩ := dealt hF h1 h2 (by omega)
  have hw' := fun x hx => isValidWindowSystem_perm (hw x hx) (τ x)
  have hc' := fun x hx => (tags_perm (tg x) (τ x)).trans_le (hc x hx)
  have ho := fun x hx => isTagOccurrence_tagOccurrence (hw' x hx) (hc' x hx)
  exact ⟨_, fun x hx => ⟨windowPlan_admissible (ho x hx) (hw' x hx) h4 (t2 x), windowPlan_val_eq (ho x hx) (hw' x hx)⟩,
    control hw' c0 c1 t1 hc' h1 (le_trans (by nlinarith) h2) h3⟩

def gatherEquiv (𝓛 : CellLayout) : 𝓛.CopyInputBit × Bits 𝓛.T' ≃ In 𝓛 where
  toFun o := (𝓛.ε (o.2, o.1.1), o.1.2)
  invFun w := (((𝓛.ε.symm w.1).2, w.2), (𝓛.ε.symm w.1).1)
  left_inv o := by simp
  right_inv w := by simp

def words (𝓛 : CellLayout) : (Bits 𝓛.T → 𝓛.CopyInputBit → F) ≃ (Unit → 𝓛.CopyInputBit × Bits 𝓛.T' → BitWord (𝓛.l + 1)) where
  toFun y _ o := 𝓛.gatheredWords y (gatherEquiv 𝓛 o)
  invFun w g q := w () (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2
  left_inv y := by funext g q; simp [CellLayout.gatheredWords, gatherEquiv]
  right_inv w := by funext _ o j; simp [CellLayout.gatheredWords, gatherEquiv]

lemma refinement_one_cover {P : SplittingParameters} {k : ℕ} {R : Type} [Fintype R] {lab : R → Option (ℕ × Bool)}
    {f : (Bits 𝓛.T → 𝓛.CopyInputBit → F) → WeightRing} {V : (R → F) → (𝓛.CopyInputBit × Bits 𝓛.T' → BitWord (𝓛.l + 1)) → WeightRing}
    (h : Ref P k (fun w : 𝓛.CopyInputBit × Bits 𝓛.T' → BitWord (𝓛.l + 1) =>
      f fun g q => w (q, (𝓛.ε.symm g).1) (𝓛.ε.symm g).2) lab V) (hQ : 1 ≤ P.Q) (e : R ↪ Bits 𝓛.T × Fin 𝓛.k₀)
    (L : (Bits 𝓛.T → 𝓛.CopyInputBit → F) → WeightRing) (h1 : ∀ y, VariablesInRange 0 P.i₀ (L y)) (h2 : ∑ y, nrm P.Fr.D (L y) ≤ 2 ^ P.c) :
    Cong (2 * k / 2 ^ P.Fr.s) (kept P.Fr.H P.i₀ (∑ y, L y * f y)) (kept P.Fr.H (P.i₀ + k) (∑ y, L y *
      ∑ κ : Bits 𝓛.T × Fin 𝓛.k₀ → F, ind ((∀ p, (¬ ∃ r, e r = p) → κ p = 0) ∧ Splitting.Good P.σ lab fun r => κ (e r)) *
        V (fun r => κ (e r)) fun o => 𝓛.gatheredWords y (gatherEquiv 𝓛 o))) := by
  have H := h.2 Unit (by simpa) (fun w => L ((words 𝓛).symm w)) (fun _ => h1 _)
    (by rwa [(words 𝓛).symm.sum_comp fun y => nrm P.Fr.D (L y)])
  rw [← (words 𝓛).sum_comp, ← (words 𝓛).sum_comp] at H
  simp only [Equiv.symm_apply_apply, Fintype.prod_unique, Fintype.sum_unique] at H
  convert H using 4 with y _ y
  · exact congrArg f ((words 𝓛).left_inv y).symm
  simp only [← ind_mul, mul_assoc]
  rw [sum_place 0 e e.injective fun κ => ind (Splitting.Good P.σ lab κ) * V κ fun o => 𝓛.gatheredWords y (gatherEquiv 𝓛 o)]
  exact (Fintype.sum_equiv (Equiv.funUnique Unit _) _ _ fun _ => rfl).symm

lemma volume {k u A : ℕ} (hA : 𝓛.k₀ + k + 𝓛.Rt + 𝓛.qa +
    (𝓛.H + 1) * (𝓛.π + card 𝓛.Wc * (u + card 𝓛.Ls + card 𝓛.Sl) + 1) = A) :
    𝓛.k₀ + k + 1 ≤ A ∧ Vol 𝓛 (A * 2 ^ 𝓛.T) ∧ card 𝓛.WindowIndex₃ * u ≤ A * 2 ^ 𝓛.T := by
  have cW : card 𝓛.WindowIndex₃ = 2 ^ 𝓛.T * ((𝓛.H + 1) * card 𝓛.Wc) := by simp
  have e : A = 𝓛.k₀ + k + 𝓛.Rt + 𝓛.qa + (𝓛.H + 1) * 𝓛.π + (𝓛.H + 1) * card 𝓛.Wc * u +
      (𝓛.H + 1) * card 𝓛.Wc * (card 𝓛.Ls + card 𝓛.Sl) + (𝓛.H + 1) := by rw [← hA]; ring
  refine ⟨by omega, ?_, ?_⟩
  · rw [Vol, cW, mul_assoc, ← mul_add, mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [cW, mul_assoc, mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)

lemma addresses {A T q k₀ k : ℕ} (hA : k₀ + k + 1 ≤ A) (hq : 1 ≤ q) (h : A * q ^ 1030 ≤ 2 ^ T) :
    2 * (A * 2 ^ T * q) ≤ 2 ^ (2 * T + 1) ∧ A * 2 ^ T ≤ 2 ^ (2 * T) ∧ q ≤ 2 ^ (2 * T + 1) ∧
      k₀ * 2 ^ T + k + 1 ≤ A * 2 ^ T := by
  have hAq : A * q ≤ 2 ^ T := (Nat.mul_le_mul_left A (Nat.le_self_pow (by omega) q)).trans h
  have hA2 : A ≤ 2 ^ T := (Nat.le_mul_of_pos_right _ hq).trans hAq
  have hq2 : q ≤ 2 ^ T := (Nat.le_mul_of_pos_left _ (by omega)).trans hAq
  have e2 : 2 ^ (2 * T) = 2 ^ T * 2 ^ T := by rw [two_mul, pow_add]
  clear h
  refine ⟨?_, by rw [e2]; gcongr, hq2.trans (p2 (by omega)), ?_⟩
  · rw [pow_succ, e2, mul_right_comm A, mul_comm 2]; gcongr
  · have h1 := Nat.mul_le_mul_right (2 ^ T) hA
    have h2 := Nat.le_mul_of_pos_right (k + 1) (Nat.two_pow_pos T)
    rw [add_assoc, add_mul] at h1
    omega

lemma final_size {N q a b : ℕ} (hN : 1 ≤ N) (hq : 1000 ≤ q) (ha : a ≤ 150 * (N * q)) (hb : b ≤ 5 * (N * q)) :
    1 + (a + (10 * (N * q ^ 1020 + N * q ^ 50 + N * q ^ 100) + 10 * b)) ≤ N * q ^ 1030 := by
  have p : ∀ i j, i ≤ j → N * q ^ i ≤ N * q ^ j := fun i j h =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h)
  have h0 := p 0 1020 (by omega)
  have h1 := p 1 1020 (by omega)
  have h2 := p 50 1020 (by omega)
  have h3 := p 100 1020 (by omega)
  have h4 := p (1020 + 1) 1030 (by omega)
  have h5 := Nat.mul_le_mul_left (N * q ^ 1020) hq
  rw [pow_succ, ← mul_assoc] at h4
  rw [pow_zero] at h0
  rw [pow_one] at h1
  omega

end WindowBalancing
end
end AbcFoundations.Diagonal
