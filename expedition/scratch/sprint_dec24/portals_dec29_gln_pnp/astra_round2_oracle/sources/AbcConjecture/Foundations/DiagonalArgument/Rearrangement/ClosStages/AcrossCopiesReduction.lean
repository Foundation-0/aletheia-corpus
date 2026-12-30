module

public import AbcConjecture.Foundations.DiagonalArgument.Rearrangement.ClosStages.AcrossCopiesNets

@[expose] public section

namespace AbcFoundations.Diagonal.ClosStages
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.nil

variable {T η : ℕ} {Kt Kv : Type}

abbrev CopyNewBit (η : ℕ) (Kv : Type) := (Bool × Bool × F × Bits η) × (Option (Bool × Fin η) ⊕ Kv)
abbrev CopyBit (η : ℕ) (Kt Kv : Type) := Bits η × ((Bool ⊕ Kt) ⊕ Kv) ⊕ CopyNewBit η Kv
abbrev CopyControlBits (η : ℕ) (Kt : Type) := Bits η × (Bool ⊕ Kt) ⊕ Bool × (F × Bits η) × Option (Bool × Fin η)
def controlBit : CopyControlBits η Kt → CopyBit η Kt Kv :=
  Sum.map (fun p => (p.1, .inl p.2)) fun p => ((p.1, false, p.2.1), .inl p.2.2)

def copyInstances (x : CopyBit η Kt Kv → F) : Fin 3 → ((F × Bits η) ⊕ F × Bits η) × ((Bool ⊕ Option (Fin η)) ⊕ Kv) → F :=
  ![mkI (Sum.elim (fun n => if n.1 = 0 then x (.inl (n.2, .inl (.inl true))) else 0)
        fun n => x (.inr ((false, false, n), .inl none))) (Sum.elim (fun _ => 0) fun _ => 1)
      (Sum.elim code fun n => code (0, fun t => x (.inr ((false, false, n), .inl (some (false, t))))))
      (Sum.elim (fun n k => x (.inl (n.2, .inr k))) fun n k => x (.inr ((false, false, n), .inr k))),
    mkI (Sum.elim (fun n => x (.inr ((false, true, n), .inl none))) fun n => x (.inr ((true, false, n), .inl none)))
      (Sum.elim (fun _ => 0) fun _ => 1)
      (Sum.elim code fun n => code (n.1, fun t => x (.inr ((true, false, n), .inl (some (false, t))))))
      (Sum.elim (fun n k => x (.inr ((false, true, n), .inr k))) fun n k => x (.inr ((true, false, n), .inr k))),
    mkI (Sum.elim (fun _ => 0) fun n => x (.inr ((true, true, n), .inl none))) (Sum.elim (fun _ => 0) Prod.fst)
      (Sum.elim code fun n => code (0, fun t => x (.inr ((true, true, n), .inl (some (true, t))))))
      (Sum.elim (fun _ => 0) fun n k => x (.inr ((true, true, n), .inr k)))]

lemma lit_copyInstances (q p) : Lit fun x : CopyBit η Kt Kv → F => copyInstances x q p := by
  have : Nonempty (CopyBit η Kt Kv) := ⟨.inr ((true, true, 0, 0), .inl none)⟩
  fin_cases q <;> refine literal_mkI ?_ ?_ ?_ ?_ p <;> rintro (j | j) <;>
    first
    | exact .var _
    | exact .const _
    | exact Lit.dite (fun _ => .var _) fun _ => .const _
    | exact fun _ => .var _
    | exact fun _ => .const _
    | (rintro (_ | t); exacts [.const _, .var _])

variable [Fintype Kt] [Fintype Kv]

def IsShiftWiring (G : Geo T η) (y : Bits T × CopyBit η Kt Kv → F) : Prop := ∀ (s : Bool) (n : F × Bits η),
  (∀ k, y (0, .inr ((s, false, n), .inl none)) ≠ 1 → y (0, .inr ((s, false, n), .inr k)) = 0) ∧
    ∀ r, y (0, .inr ((s, true, n), r)) = y (G.sh s n.2, .inr ((s, false, n), r))

lemma plainNet_wire (G : Geo T η) :
    IsPlainNet (4 * 2 ^ η * (2 * card Kv + 2 * η + 1)) fun y : Bits T × CopyBit η Kt Kv → F => ind (IsShiftWiring G y) := by
  refine isPlainNet_mono (isPlainNet_forall fun s => isPlainNet_forall fun n => plainNet_and
    (isPlainNet_forall fun k => isPlainNet_one_ind (.var _) (.var _) (.var (0, .inr ((s, false, n), .inl none))) fun a b _ => a ≠ 1 → b = 0)
    (isPlainNet_forall fun r => isPlainNet_one_ind (.var _) (.var _) (.var (0, .inr ((s, false, n), .inl none))) fun a b _ => a = b)) ?_
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_bool, ZMod.card, Fintype.card_fun,
    Fintype.card_fin]
  exact le_of_eq (by ring)

lemma x_sum (G : Geo T η) (m : (CrossCopyItem T η → Bool ⊕ Kt → F) → Bool → CrossCopyItem T η → Bits η) (ok : ∀ c, IsValidPairControl c → G.Ok c (m c))
    (x : Bits T → Bits η × ((Bool ⊕ Kt) ⊕ Kv) → F) : PrX x = ∑ u : Bits T → CopyNewBit η Kv → F,
      (ind ((fun s (p : CrossCopySlot T η) t => u p.1 ((s, false, p.2), .inl t)) =
          G.crossCopySlotControls (fun j t => x j.1 (j.2, .inl t)) (m fun j t => x j.1 (j.2, .inl t)) ∧
          IsValidPairControl fun (j : CrossCopyItem T η) t => x j.1 (j.2, .inl t)) *
        ∏ g, ind (IsShiftWiring G fun p => Sum.elim (x (g + p.1)) (u (g + p.1)) p.2)) *
      PrT fun g p => copyInstances (Sum.elim (x g) (u g)) p.1 p.2 := by
  simp only [PrX, PrT, proj_auxMap_eq fun p : CrossCopyItem T η × _ => x p.1.1 (p.1.2, p.2), Fin.prod_univ_three, copyInstances, Matrix.cons_val,
    pairCheckIndicator_mkI, prod_ind, ind_mul, IsShiftWiring, Sum.elim_inl, Sum.elim_inr, add_zero, forall_and]
  generalize hc : (fun (j : CrossCopyItem T η) t => x j.1 (j.2, .inl t)) = c
  have hc' : ∀ g j t, x g (j, .inl t) = c (g, j) t := fun g j t => congrFun₂ hc (g, j) t
  simp only [hc']
  let v : CrossCopyItem T η → Kv → F := fun i k => x i.1 (i.2, .inr k)
  let full : Bool → CrossCopySlot T η → Option (Bool × Fin η) ⊕ Kv → F := fun s p =>
    Sum.elim (G.crossCopySlotControls c (m c) s p) (mv (Act c) (G.slot c (m c) s) v p)
  refine (NetAux.sum_ind (fun g p => cond p.1.2.1 (G.valueAfterStage p.1.1 (full p.1.1) g p.1.2.2) (full p.1.1 (g, p.1.2.2)) p.2)
    fun u => ?_).symm
  have key := fun h : IsValidPairControl c => Geo.x_iff h (ok c h) v fun s p k => u p.1 ((s, false, p.2), .inr k)
  constructor
  · rintro ⟨⟨⟨e, h⟩, z, w⟩, H⟩
    have e' : ∀ s g n t, u g ((s, false, n), .inl t) = G.crossCopySlotControls c (m c) s (g, n) t := fun s g n => congrFun₃ e s (g, n)
    simp only [w, e'] at z H
    obtain ⟨e1, e2⟩ := (key h).1 ⟨fun s p n => funext fun k => z p.1 s p.2 k n, H.1.1, H.1.2, H.2⟩
    have e3 : ∀ s g n r, u g ((s, false, n), r) = full s (g, n) r := by
      rintro s g n (t | k)
      exacts [e' s g n t, congrFun₂ (e1 s) (g, n) k]
    refine ⟨funext₂ ?_, h, e2⟩
    rintro g ⟨⟨s, _ | _, n⟩, r⟩
    exacts [e3 s g n r, (w g s n r).trans (e3 ..)]
  · rintro ⟨rfl, h, e2⟩
    obtain ⟨z, H1, H2, H3⟩ := (key h).2 ⟨fun _ => rfl, e2⟩
    exact ⟨⟨⟨rfl, h⟩, fun g s n k a => congrFun (z s (g, n) a) k, fun _ _ _ _ => rfl⟩, ⟨H1, H2⟩, H3⟩

lemma x_core (hc : ColourSt) (Kt Kv : Type) [Fintype Kt] [Fintype Kv] (hT : 10 ^ 8 ≤ T) (h1 : T / 2 + 1 ≤ η)
    (h2 : η ≤ T) {x : ℕ} (h3 : 10 ^ 16 * 2 ^ η * (card Kt + T) ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) :
    CRed (x * T ^ 4 + 4 * 2 ^ η * (2 * card Kv + 2 * η + 1)) (x * T ^ 2) (8 * 2 ^ η * (2 * η + 1 + card Kv))
      (PrX (T := T) (J := Bits η) (Kt := Kt) (Kv := Kv))
      (PrT (Q := Fin 3) (J := (F × Bits η) ⊕ F × Bits η) (Kt := Option (Fin η)) (Kv := Kv)) := by
  obtain ⟨G⟩ := geo_ex h1
  obtain ⟨m, ok, hm⟩ := G.plainNet_control_across_copies hc Kt (by omega) h2
  have net := hm (Bits T × CopyControlBits η Kt) (fun y j t => y (j.1, .inl (j.2, t))) (fun y s p t => y (p.1, .inr (s, p.2, t)))
    (fun _ _ => .var _) fun _ _ _ => .var _
  have hx : card (CopyControlBits η Kt) < x := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_bool, ZMod.card,
      Fintype.card_fun, Fintype.card_fin]
    have a : card Kt + T ≤ (card Kt + T) ^ 5 := Nat.le_self_pow (by omega) _
    have b : 1 ≤ 2 ^ η := Nat.one_le_two_pow
    generalize 2 ^ η = n, (card Kt + T) ^ 5 = y at *
    nlinarith [Nat.mul_le_mul_left n a, Nat.mul_le_mul_left n h2, Nat.mul_le_mul_left n hT, Nat.zero_le (n * card Kt)]
  have ra := ((HasAdviceCoverNet.plain (I := Unit) hT (fun _ => isPlainNet_mono net (by nlinarith [Nat.mul_le_mul_right (2 ^ T) h3])) hx h4).adviceCoverNet_rename
    (controlBit (Kv := Kv))).mul (HasAdviceCoverNet.of (rc_of (plainNet_wire (Kt := Kt) (Kv := Kv) G)))
  refine ⟨CopyNewBit η Kv, inferInstance, _, fun y p => copyInstances y p.1 p.2, ?_, ra,
    fun y => (IsSignOrZero.ind _).mul (IsSignOrZero.prod fun _ => IsSignOrZero.ind _), fun p => lit_copyInstances _ _, x_sum G m ok⟩
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_bool, ZMod.card, Fintype.card_fun,
    Fintype.card_fin]
  exact le_of_eq (by ring)

theorem closAcross_of_coloring (hc : ColourSt) (T N : ℕ) (J Kt Kv : Type) [Fintype J] [Fintype Kt] [Fintype Kv] (hT : 10 ^ 8 ≤ T)
    (hJ : card J ≤ N) (h1 : 2 ^ (T / 2 + 1) ≤ N) (h2 : N * (card Kt + T) ^ 8 ≤ 2 ^ T) :
    CRed (100 * N * (card Kv + (card Kt + T) ^ 12)) (N * (card Kt + T) ^ 10) (100 * N * (card Kv + card Kt + T))
      (PrX (T := T) (J := J) (Kt := Kt) (Kv := Kv))
      (PrT (Q := Fin 3) (J := Fin (16 * N)) (Kt := Fin T) (Kv := Kv)) := by
  have hN : 1 ≤ N := Nat.one_le_two_pow.trans h1
  obtain ⟨η, e1, e2⟩ : ∃ η, N < 2 ^ η ∧ 2 ^ η ≤ 2 * N := ⟨Nat.log 2 N + 1, Nat.lt_pow_succ_log_self one_lt_two N, by
    have := Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
    omega⟩
  generalize hy : card Kt + T = y at h2 ⊢
  have y1 : 10 ^ 8 ≤ y := by omega
  have y8 : y ≤ y ^ 8 := Nat.le_self_pow (by omega) _
  have e3 : T / 2 + 1 ≤ η := ((Nat.pow_lt_pow_iff_right one_lt_two).1 (h1.trans_lt e1)).le
  have e4 : η < T := (Nat.pow_lt_pow_iff_right one_lt_two).1 (by nlinarith [Nat.mul_le_mul_left N (y1.trans y8)])
  have e5 : 10 ^ 16 * 2 ^ η * y ^ 5 ≤ N * y ^ 8 :=
    calc 10 ^ 16 * 2 ^ η * y ^ 5 ≤ 10 ^ 16 * (2 * N) * y ^ 5 := by gcongr
      _ = N * (2 * 10 ^ 16 * y ^ 5) := by ring
      _ ≤ N * (y ^ 3 * y ^ 5) := by
        gcongr
        exact le_trans (by norm_num) (Nat.pow_le_pow_left y1 3)
      _ = _ := by ring
  have H := ((cred_prX_of_card_le (J' := Bits η) (hJ.trans (by simpa using e1.le))).trans
    (x_core hc Kt Kv hT e3 e4.le (hy ▸ e5) h2)).trans
    (cred_prT_of_card_le (J' := Fin (16 * N)) (Kt' := Fin T) (by simp; omega) (by simp; omega))
  have t : ∀ a, N * y ^ 8 * T ^ a ≤ N * y ^ (8 + a) := fun a => by
    rw [pow_add, mul_assoc]
    gcongr
    omega
  have y12 : y ≤ y ^ 12 := Nat.le_self_pow (by omega) _
  refine H.mono ?_ (by simpa using t 2) ?_
  · have a : N * y ^ 8 * T ^ 4 ≤ N * y ^ 12 := t 4
    have b : 2 ^ η * (2 * card Kv + 2 * η + 1) ≤ 2 * N * (2 * card Kv + 2 * y ^ 12) := Nat.mul_le_mul e2 (by omega)
    have c : 1 * 1 ≤ N * y ^ 12 := Nat.mul_le_mul hN (by omega)
    rw [mul_assoc 4]
    generalize N * y ^ 8 * T ^ 4 = p, 2 ^ η * (2 * card Kv + 2 * η + 1) = q, y ^ 12 = z at a b c ⊢
    nlinarith [Nat.zero_le (N * card Kv)]
  · have b : 2 ^ η * (2 * η + 1 + card Kv) ≤ 2 * N * (2 * T + card Kv) := Nat.mul_le_mul e2 (by omega)
    have c : 1 * 1 ≤ N * T := Nat.mul_le_mul hN (by omega)
    nlinarith [Nat.zero_le (N * card Kv), Nat.zero_le (N * card Kt)]

end
end AbcFoundations.Diagonal.ClosStages
