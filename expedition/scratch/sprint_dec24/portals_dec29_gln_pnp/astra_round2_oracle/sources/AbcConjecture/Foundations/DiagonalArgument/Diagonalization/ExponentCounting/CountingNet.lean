module

public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.ExponentCounting.Sums
public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.ExponentCounting.Weight
public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.ExponentCounting.TermValue

@[expose] public section

namespace AbcFoundations.Diagonal.ExponentCounting₂
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
noncomputable section
variable [Val]
variable {ι C R : Type} [Fintype C] {T r v w m D h₀ : ℕ} {H : ℕ → ℕ}

lemma rc_mask (hH : H r = H 0) (h0 : H 0 = h₀ * 2 ^ T + 1) (hw : 0 < w) (hm : 2 ^ T * (card C * m) < 2 ^ w)
    (hD : D ≤ m) (vr : C → Fin (r + 1)) {y : (ι → F) → C → Fin v → F} {ad : (ι → F) → Fin T → F}
    (hy : ∀ c i, Lit (y · c i)) (hd : ∀ i, Lit (ad · i)) :
    ∃ Θ : (Bits T → ι → F) → WeightRing, HasCoverNet (3000 * (card C * (v + 1) + (r + 1) * (T + r + 5) * (w + 1) + h₀)) Θ ∧
      ∀ x, (∀ g, ad (x g) = g) → (∀ g c, nv (y (x g) c) ≤ m) →
        Θ x = weight H D vr fun g c => nv (y (x g) c) := by
  let B := Fin (r + 1) × Fin w
  have : Nonempty B := ⟨(0, ⟨0, hw⟩)⟩
  have small : ∀ n : Bits T → C → ℕ, (∀ g c, n g c ≤ m) → ∀ j, psum vr n j < 2 ^ w := fun n hn j =>
    (psum_le vr hn j).trans_lt (by simpa using hm)
  let off := psum vr fun (_ : Bits T) _ => D
  have sums := rc_partial (T := T) (ι := ι ⊕ B) vr (o := fun x j i => x (.inr (j, i)))
    (fun c i => (hy c i).ren Sum.inl) fun _ _ => Lit.var _
  have wins := rc_loc_all (T := T) (isPlainNet_forall fun j : Fin (r + 1) =>
    plainNet_mem_window (ι := ι ⊕ B) (a := fun x i => x (.inr (j, i))) (fun _ => Lit.var _) (H 0) (off j) (H j))
  obtain ⟨Θ, hΘ, e⟩ := rc_weight (ι := ι ⊕ B) (a := fun x i => x (.inr (.last r, i))) (fun _ => Lit.var _)
    (fun i => (hd i).ren Sum.inl) h₀ (small _ (fun _ _ => hD) (.last r))
  refine ⟨_, rc.mono (rc_sum (rc_mul sums (rc_mul wins hΘ))) ?_, fun x hx hy => ?_⟩
  · simp only [B, Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (r * w), Nat.zero_le (r * T), Nat.zero_le (r * T * w), Nat.zero_le (T * w),
      Nat.zero_le (r * r), Nat.zero_le (r * r * w), Nat.zero_le (card C * (v + 1))]
  let n := fun g c => nv (y (x g) c)
  let b₀ : Bits T → B → F := fun _ p => vn w (psum vr n p.1) p.2
  have hb : ∀ g j, nv (fun i => b₀ g (j, i)) = psum vr n j := fun g j => nv_vn_of_lt_two_pow (small n hy j)
  have forced : ∀ b : Bits T → B → F, (∀ j g, nv (fun i => b g (j, i)) = psum vr n j) ↔ b = b₀ := fun b =>
    ⟨fun h => funext₂ fun g p => congrFun (eq_vn_of_nv_eq (h p.1 g)) p.2, fun h j g => h ▸ hb g j⟩
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine (sum_congr rfl fun b _ => congrArg (· * _) (ind_congr (forced b))).trans ((sum_ind' _ _).trans ?_)
  simp only [hb, forall_const]
  change ind (ExponentWindows H D vr n) * _ = ((weight H D vr n : ℤ) : WeightRing)
  rw [weight]
  split_ifs with hw
  · have := hw (.last r)
    rw [Fin.val_last, hH, h0] at this
    rw [ind_pos hw, one_mul, e _ (psum vr n (.last r)) hx (hb · _) (by omega) (by omega)]
    simp
  · simp [ind_neg hw]

structure Calls (C R : Type) (r v m : ℕ) where
  var : C → Fin r
  sg : C → (R → F) → SignType
  nb : C → (R → F) → Fin v → F
  isTableFreeNet_sign : ∀ c, IsTableFreeNet 1 fun x => (sg c x : WeightRing)
  isTableFreeNet_numberBit : ∀ c k, IsTableFreeNet 1 fun x : R ⊕ Unit → F => ind (x (.inr ()) = nb c (fun t => x (.inl t)) k)
  callValueLe : ∀ c x, nv (nb c x) ≤ m

lemma rc_term (hH : H r = H 0) (h0 : H 0 = h₀ * 2 ^ T + 1) (hw : 0 < w) (hm : 2 ^ T * (card C * m) < 2 ^ w)
    (hD : D ≤ m) (K : Calls C R (r + 1) v m) (arg : C → R → Bits T × ι) (ad : Fin T → ι) :
    ∃ Θ : (Bits T → ι → F) → WeightRing, HasCoverNet (3002 * (card C * (v + 1) + (r + 1) * (T + r + 5) * (w + 1) + h₀)) Θ ∧
      ∀ x, (∀ g i, x g (ad i) = g i) →
        Θ x = (((∏ g, ∏ c, (K.sg c fun t => x (g + (arg c t).1) (arg c t).2 : ℤ)) *
          weight H D K.var fun g c => nv (K.nb c fun t => x (g + (arg c t).1) (arg c t).2) : ℤ) : WeightRing) := by
  have signs := rc_of (isPlainNet_prod fun c => plainNet_rename (K.isTableFreeNet_sign c).lift (arg c))
  have copies := rc_of_all (isPlainNet_forall fun p : C × Fin v => plainNet_rename (κ := Bits T × (ι ⊕ C × Fin v))
    (K.isTableFreeNet_numberBit p.1 p.2).lift (Sum.elim (fun t => ((arg p.1 t).1, .inl (arg p.1 t).2)) fun _ => (0, .inr p)))
  obtain ⟨Θ, hΘ, e⟩ := rc_mask (ι := ι ⊕ C × Fin v) hH h0 hw hm hD K.var (y := fun x c i => x (.inr (c, i)))
    (ad := fun x i => x (.inl (ad i))) (fun _ _ => Lit.var _) fun _ => Lit.var _
  refine ⟨_, rc.mono (rc_mul signs (rc_sum (rc_mul copies hΘ))) ?_, fun x hx => ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le ((r + 1) * (T + r + 5) * (w + 1))]
  let b₀ : Bits T → C × Fin v → F := fun g p => K.nb p.1 (fun t => x (g + (arg p.1 t).1) (arg p.1 t).2) p.2
  have forced : ∀ b : Bits T → C × Fin v → F, (∀ g p, b g p = b₀ g p) ↔ b = b₀ := fun b => by
    simp only [funext_iff]
  simp only [Sum.elim_inl, Sum.elim_inr, add_zero]
  push_cast
  refine congrArg₂ (· * ·) (by simp) ?_
  refine (sum_congr rfl fun b _ => congrArg (· * _) (ind_congr (forced b))).trans ((sum_ind' _ _).trans ?_)
  exact e _ (fun g => funext (hx g)) fun g c => K.callValueLe c fun t => x (g + (arg c t).1) (arg c t).2

omit [Val] [Fintype C] in
def Calls.comap {C' : Type} (K : Calls C R r v m) (f : C' → C) : Calls C' R r v m :=
  ⟨fun c => K.var (f c), fun c => K.sg (f c), fun c => K.nb (f c), fun _ => K.isTableFreeNet_sign _, fun _ => K.isTableFreeNet_numberBit _,
    fun _ => K.callValueLe _⟩

omit [Val] in
theorem counter_of {V : Val} {s α : ℕ} {I : Type} {Φ : I → (Bits T → ι → F) → WeightRing} (hH : H r = H 0)
    (h0 : H 0 = h₀ * 2 ^ T + 1) (hw : 0 < w) (hm : 2 ^ T * (s * m) < 2 ^ w) (hD : D ≤ m)
    (K : Calls (@Fac V) (@Ar V) (r + 1) v m) (hK : ∀ f x, @Fac.ev V f x =
      AddMonoidAlgebra.single (Finsupp.single (K.var f : ℕ) ((nv (K.nb f x) : ℤ) - D)) (K.sg f x : ℤ))
    (h : @HasAdviceCoverNet V _ _ _ s α Φ) : ∃ Ψ : I → (Bits T → ι → F) → ℤ,
      @HasAdviceCoverNet Val.nil _ _ _ (3003 * (s * (v + 1) + (r + 1) * (T + r + 5) * (w + 1) + h₀)) (α + T)
        (fun i x => (Ψ i x : WeightRing)) ∧
      ∀ i x, (Ψ i x : ℚ) = 2 ^ H 0 * kept H (r + 1) (xp (Finsupp.single 0 (H 0)) * Φ i x) := by
  let _ := Val.nil
  obtain ⟨E, _, Θ, d, hE, ⟨A, C, _, _, arg, rel, hA, hC, hΘ⟩, hΦ⟩ := h
  let em : (E ⊕ ι) ⊕ A → ((E ⊕ Fin T) ⊕ ι) ⊕ A := Sum.map (Sum.map .inl id) id
  obtain ⟨Θ', hΘ', e⟩ := rc_term hH h0 hw (lt_of_le_of_lt (by gcongr) hm) hD (K.comap rel)
    (fun c t => ((arg c t).1, em (arg c t).2)) fun i => .inl (.inl (.inr i))
  let z : I → (Bits T → ι → F) → (Bits T → A → F) → Bits T → C → @Ar V → F := fun i x u g c t =>
    Sum.elim (Sum.elim (d i (g + (arg c t).1)) (x (g + (arg c t).1))) (u (g + (arg c t).1)) (arg c t).2
  refine ⟨fun i x => ∑ u, (∏ g, ∏ c, (K.sg (rel c) (z i x u g c) : ℤ)) *
    weight H D (fun c => K.var (rel c)) fun g c => nv (K.nb (rel c) (z i x u g c)),
    ⟨E ⊕ Fin T, inferInstance, _, fun i g => Sum.elim (d i g) g, by simpa using hE,
      rc.mono (rc_sum hΘ') ?_, fun i x => ?_⟩, fun i x => ?_⟩
  · have := Nat.mul_le_mul_right (v + 1) hC
    have : s ≤ s * (v + 1) := Nat.le_mul_of_pos_right s v.succ_pos
    omega
  · simp only [Int.cast_sum]
    refine sum_congr rfl fun u _ => (e _ fun _ _ => rfl).trans ?_
    have same : ∀ g c, (fun t => Sum.elim (Sum.elim (Sum.elim (d i (g + (arg c t).1)) (g + (arg c t).1))
        (x (g + (arg c t).1))) (u (g + (arg c t).1)) (em (arg c t).2)) = z i x u g c := fun g c => funext fun t => by
      simp only [z]
      rcases (arg c t).2 with (_ | _) | _ <;> rfl
    simp only [same, Calls.comap]
  · rw [← hΦ, hΘ, mul_sum, kept, keptValueOn_sum, mul_sum, Int.cast_sum]
    refine sum_congr rfl fun u _ => ?_
    simp only [hK]
    exact (kept_term hH _ _ _).symm

end
end AbcFoundations.Diagonal.ExponentCounting₂
