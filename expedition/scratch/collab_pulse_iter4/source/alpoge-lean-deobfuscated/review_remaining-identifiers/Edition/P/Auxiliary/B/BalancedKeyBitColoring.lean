/- Reading edition
Lifts a key-respecting partner pairing to doubled indices, encodes keys in binary, and
builds a low-complexity bit assignment that is constant on equal keys and roughly balances
each key class.
-/

module
public import P.Auxiliary.R.RankByPackedKeyVerification
public import P.Auxiliary.C.CycleLabelColoringVerification
public import P.Auxiliary.S.SignMatrixAndSortingCircuits

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.LocalFactors
open Finset FiniteConstructions Classical
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.empty2

variable {J CodeBit Kg : Type} [Fintype J]

def liftedPartner (d : J → Bool ⊕ CodeBit → F) (π : J → J) (z : J × Bool) : J × Bool :=
  if d z.1 (.inl true) = 1 then (π z.1, z.2) else (z.1, !z.2)
def liftedRole (d : J → Bool ⊕ CodeBit → F) (z : J × Bool) : F :=
  if d z.1 (.inl true) = 1 then d z.1 (.inl false) else cond z.2 1 0
def liftedKey (w : ℕ) (d : J → Bool ⊕ CodeBit → F) (z : J × Bool) : CodeBit ⊕ Fin w → F :=
  Sum.elim (fun k => d z.1 (.inr k)) fun i =>
    if d z.1 (.inl true) = 1 then binaryDecode w (cond z.2 1 0) i else binaryDecode w (finiteIndex z.1 + 2) i

lemma lifted_key_role_pairing {w : ℕ} (hw : card J + 2 ≤ 2 ^ w) {d : J → Bool ⊕ CodeBit → F} {π : J → J} (h : isPairingInvolution d π) :
    SquareMatrix (liftedKey w d) (liftedRole d) (liftedPartner d π) := by
  obtain ⟨tag, htv⟩ : ∃ tag : J × Bool → ℕ,
      ∀ z, tag z = if d z.1 (.inl true) = 1 then cond z.2 1 0 else finiteIndex z.1 + 2 := ⟨_, fun _ => rfl⟩
  have hlt : ∀ z, tag z < 2 ^ w := by
    intro z
    have := finiteIndex_lt_card z.1
    rw [htv]
    split_ifs
    · cases z.2 <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
    · omega
  have hdt : ∀ z, liftedKey w d z = Sum.elim (fun k => d z.1 (.inr k)) (binaryDecode w (tag z)) := by
    intro z
    funext u
    rcases u with k | i
    · rfl
    · simp only [liftedKey, htv, Sum.elim_inr]
      split_ifs <;> rfl
  have hEqIff : ∀ x y, liftedKey w d x = liftedKey w d y ↔ (∀ k, d x.1 (.inr k) = d y.1 (.inr k)) ∧ tag x = tag y := by
    intro x y
    rw [hdt, hdt]
    constructor
    · intro e
      refine ⟨fun k => congrFun e (.inl k), ?_⟩
      rw [← binaryEncode_binaryDecode (hlt x), ← binaryEncode_binaryDecode (hlt y)]
      exact congrArg binaryEncode (funext fun i => congrFun e (.inr i))
    · rintro ⟨h1, h2⟩
      rw [h2]
      funext u
      rcases u with k | i
      · exact h1 k
      · rfl
  unfold SquareMatrix
  rintro ⟨i, a⟩ ⟨j, b⟩
  rw [hEqIff, htv, htv]
  obtain ⟨-, -, hact⟩ := h i
  by_cases hDi : d i (.inl true) = 1 <;> by_cases hDj : d j (.inl true) = 1 <;>
    simp only [liftedRole, liftedPartner, hDi, hDj, ↓reduceIte]
  · obtain ⟨hr, hm⟩ := hact hDi
    have hc : cond a 1 0 = cond b 1 0 ↔ a = b := by cases a <;> cases b <;> decide
    rw [hc, Prod.mk.injEq]
    have hmj := hm j
    simp only [sameActiveKey, hDi, hDj, true_and] at hmj
    constructor
    · rintro ⟨⟨ht, rfl⟩, hNonzero⟩
      rcases hmj.1 ht with rfl | rfl
      · exact absurd rfl hNonzero
      · exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨hmj.2 (Or.inr rfl), rfl⟩, hr⟩
  · have hpi : d (π i) (.inl true) = 1 := (((hact hDi).2 (π i)).2 (Or.inr rfl)).2.1
    constructor
    · rintro ⟨⟨-, hc⟩, -⟩
      cases a <;> simp only [Bool.cond_true, Bool.cond_false] at hc <;> omega
    · intro e
      rw [Prod.mk.injEq] at e
      rw [e.1] at hDj
      exact absurd hpi hDj
  · constructor
    · rintro ⟨⟨-, hc⟩, -⟩
      cases b <;> simp only [Bool.cond_true, Bool.cond_false] at hc <;> omega
    · intro e
      rw [Prod.mk.injEq] at e
      rw [e.1] at hDj
      exact absurd hDj hDi
  · constructor
    · rintro ⟨⟨-, hix⟩, hr⟩
      obtain rfl := finiteIndex_injective (by omega : finiteIndex i = finiteIndex j)
      refine Prod.ext rfl ?_
      cases a <;> cases b <;> simp_all
    · intro e
      rw [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine ⟨⟨fun _ => rfl, rfl⟩, ?_⟩
      cases a <;> decide

omit [Fintype J] in
lemma binary_tail_parity_pairing {X : Type} {w : ℕ} {p : X → Fin (w + 1) → F} {n : X → ℕ} {σ : X → X} (hp : ∀ z, binaryEncode (p z) = n z)
    (h : ∀ x y, n x / 2 = n y / 2 ∧ n x % 2 ≠ n y % 2 ↔ y = σ x) :
    SquareMatrix (fun z (i : Fin w) => p z i.succ) (fun z => p z 0) σ := by
  unfold SquareMatrix
  intro x y
  show (fun i : Fin w => p x i.succ) = (fun i => p y i.succ) ∧ p x 0 ≠ p y 0 ↔ y = σ x
  have e1 : (fun i : Fin w => p x i.succ) = (fun i => p y i.succ) ↔
      binaryEncode (fun i : Fin w => p x i.succ) = binaryEncode (fun i => p y i.succ) := binaryEncode_injective.eq_iff.symm
  have e2 : p x 0 ≠ p y 0 ↔ (p x 0).val ≠ (p y 0).val := (ZMod.val_injective 2).ne_iff.symm
  have hx := binaryEncode_succ (p x)
  have hy := binaryEncode_succ (p y)
  rw [hp] at hx hy
  have hxLt := ZMod.val_lt (p x 0)
  have ay := ZMod.val_lt (p y 0)
  rw [e1, e2, ← h x y]
  omega

omit [Fintype J] in
lemma twice_color_class_card_le {A C : Finset J} {σ : J × Bool → J × Bool} {s : J × Bool → F} {v : F} (hσ : σ.Injective)
    (hs : ∀ z, s (σ z) = s z + 1) (hC : ∀ j ∈ C, (σ (j, false)).1 ∈ C)
    (h1 : ∀ i ∈ C, ∀ j ∈ C, (σ (i, false)).2 = true → (σ (j, false)).2 = true → i = j)
    (hA : ∀ j ∈ A, j ∈ C ∧ s (j, false) = v) : 2 * #A ≤ #C + 1 := by
  have hNonzero : ∀ a : F, a + 1 ≠ a := by decide
  have hsub : A ⊆ C := fun j hj => (hA j hj).1
  have ht : #(A.filter fun j => (σ (j, false)).2 = true) ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    simp only [Finset.mem_filter] at hi hj
    exact h1 i (hA i hi.1).1 j (hA j hj.1).1 hi.2 hj.2
  have hf : #(A.filter fun j => ¬ (σ (j, false)).2 = true) ≤ #(C \ A) := by
    refine Finset.card_le_card_of_injOn (fun j => (σ (j, false)).1) ?_ ?_
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter] at hj
      have e : σ (j, false) = ((σ (j, false)).1, false) := Prod.ext rfl (Bool.eq_false_iff.2 hj.2)
      refine Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨hC j (hA j hj.1).1, fun hm => hNonzero v ?_⟩)
      have := hs (j, false)
      rw [e, (hA _ hm).2, (hA j hj.1).2] at this
      exact this.symm
    · intro i hi j hj hij
      simp only [Finset.mem_coe, Finset.mem_filter] at hi hj
      have e : σ (i, false) = σ (j, false) :=
        Prod.ext hij ((Bool.eq_false_iff.2 hi.2).trans (Bool.eq_false_iff.2 hj.2).symm)
      exact (Prod.mk.inj (hσ e)).1
  have e1 := Finset.card_sdiff_add_card_eq_card hsub
  have e2 := Finset.card_filter_add_card_filter_not (s := A) (fun j => (σ (j, false)).2 = true)
  omega

variable [Fintype CodeBit] [Fintype Kg]

def change_support_weight_bound (c : J × ((Bool ⊕ CodeBit) ⊕ Kg) → F) (j : J) (i : Fin (card (Bool ⊕ Kg))) : F :=
  c (j, Sum.map .inl id ((Fintype.equivFin _).symm i))
omit [Fintype J] [Fintype CodeBit] in
lemma encoded_class_eq_iff (c : J × ((Bool ⊕ CodeBit) ⊕ Kg) → F) (i j : J) : binaryEncode (change_support_weight_bound c i) = binaryEncode (change_support_weight_bound c j) ↔
    (∀ b, c (i, .inl (.inl b)) = c (j, .inl (.inl b))) ∧ ∀ t, c (i, .inr t) = c (j, .inr t) := by
  rw [binaryEncode_injective.eq_iff]
  constructor
  · intro h
    refine ⟨fun b => ?_, fun t => ?_⟩
    · simpa [change_support_weight_bound] using congrFun h (Fintype.equivFin _ (.inl b))
    · simpa [change_support_weight_bound] using congrFun h (Fintype.equivFin _ (.inr t))
  · rintro ⟨h1, h2⟩
    funext u
    obtain ⟨v, rfl⟩ := (Fintype.equivFin (Bool ⊕ Kg)).surjective u
    rcases v with b | t <;> simp [change_support_weight_bound, h1, h2]

def doubledIndex (z : J × Bool) : ℕ := cond z.2 (card J) 0 + finiteIndex z.1
lemma doubledIndex_injective : (doubledIndex : J × Bool → ℕ).Injective := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have hi := finiteIndex_lt_card i
  have hj := finiteIndex_lt_card j
  cases a <;> cases b <;> simp only [doubledIndex, Bool.cond_true, Bool.cond_false] at h
  · rw [finiteIndex_injective (by omega : finiteIndex i = finiteIndex j)]
  · omega
  · omega
  · rw [finiteIndex_injective (by omega : finiteIndex i = finiteIndex j)]
lemma doubledIndex_lt_twice_card (z : J × Bool) : doubledIndex z < 2 * card J := by
  have := finiteIndex_lt_card z.1
  cases h : z.2 <;> simp [doubledIndex, h] <;> omega

lemma width_params_exist {n σ : ℕ} (h : n ≤ 2 ^ σ) : 2 * n < 2 ^ (σ + 2) ∧ n + 2 ≤ 2 ^ (σ + 2) := by
  have h1 := Nat.one_le_two_pow (n := σ)
  rw [pow_add]
  generalize 2 ^ σ = m at *
  norm_num
  omega

lemma balanced_bit_verification_size_bound {σ : ℕ} (hIndexJ : card J ≤ 2 ^ σ) (π : (J × ((Bool ⊕ CodeBit) ⊕ Kg) → F) → J → J)
    (ν : (J × ((Bool ⊕ CodeBit) ⊕ Kg) → F) → J × Bool → J × Bool)
    (hν : ∀ c x y, rank (fun z => binaryEncode (change_support_weight_bound c z.1) * 2 ^ (σ + 2) + doubledIndex z) x / 2 =
      rank (fun z => binaryEncode (change_support_weight_bound c z.1) * 2 ^ (σ + 2) + doubledIndex z) y / 2 ∧
      rank (fun z => binaryEncode (change_support_weight_bound c z.1) * 2 ^ (σ + 2) + doubledIndex z) x % 2 ≠
      rank (fun z => binaryEncode (change_support_weight_bound c z.1) * 2 ^ (σ + 2) + doubledIndex z) y % 2 ↔ y = ν c x) :
    SubmoduleModel (fun x : J × ((Bool ⊕ CodeBit) ⊕ Kg) ⊕ J → F => isPairingInvolution (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i)))
      (5 * 10 ^ 6 * card J * (card CodeBit + card Kg + σ + 1) ^ 3) fun x => (fun j => x (.inr j)) = fun j =>
      cycleColor (liftedPartner (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i))) (ν fun i => x (.inl i)) (j, false) +
        x (.inl (j, .inl (.inl false))) := by
  have hr := width_params_exist hIndexJ
  have hX : card (J × Bool) < 2 ^ (σ + 2) := by
    rw [Fintype.card_prod, Fintype.card_bool, mul_comm]; exact hr.1
  have hdl : ∀ y : J × Bool, doubledIndex y < 2 ^ (σ + 2) := fun y => (doubledIndex_lt_twice_card y).trans hr.1
  have h1 := indicator_forall (ι := (J × ((Bool ⊕ CodeBit) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)))
    (p := fun (y : J × Bool) (z : ((J × ((Bool ⊕ CodeBit) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inr (y, .inl false)) =
      liftedRole (fun j k => z (.inl (.inl (j, .inl k)))) y) fun y =>
    atom_relation (f := fun (z : ((J × ((Bool ⊕ CodeBit) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inr (y, .inl false))) (g := fun (z : ((J × ((Bool ⊕ CodeBit) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inl (.inl (y.1, .inl (.inl true)))))
      (k := fun (z : ((J × ((Bool ⊕ CodeBit) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inl (.inl (y.1, .inl (.inl false))))) ⟨_, id, fun _ => rfl⟩ ⟨_, id, fun _ => rfl⟩
      ⟨_, id, fun _ => rfl⟩ fun a g k => a = if g = 1 then k else cond y.2 1 0
  have h2 := rank_check_plain_size_bound (ι := (J × ((Bool ⊕ CodeBit) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)))
    (h := card (Bool ⊕ Kg)) hX doubledIndex_injective hdl (k := fun (z : ((J × ((Bool ⊕ CodeBit) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y => change_support_weight_bound (fun i => z (.inl (.inl i))) y.1)
    (p := fun (z : ((J × ((Bool ⊕ CodeBit) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y t => z (.inr (y, .inr t))) (fun _ _ => ⟨_, id, fun _ => rfl⟩) (fun _ _ => ⟨_, id, fun _ => rfl⟩)
  have h3 := color_verification_size_bound (ι := (J × ((Bool ⊕ CodeBit) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)))
    (CodeBit := CodeBit ⊕ Fin (σ + 2)) (AuxIndex5 := Fin (σ + 1)) hX
    (T := fun (z : ((J × ((Bool ⊕ CodeBit) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y => liftedKey (σ + 2) (fun j k => z (.inl (.inl (j, .inl k)))) y)
    (S := fun (z : ((J × ((Bool ⊕ CodeBit) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y i => z (.inr (y, .inr i.succ))) (r := fun (z : ((J × ((Bool ⊕ CodeBit) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y => z (.inr (y, .inl false)))
    (r' := fun (z : ((J × ((Bool ⊕ CodeBit) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y => z (.inr (y, .inr 0))) (o := fun (z : ((J × ((Bool ⊕ CodeBit) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y => z (.inr (y, .inl true)))
    (fun y k => by
      rcases k with k | i
      · exact ⟨_, id, fun _ => rfl⟩
      · exact ⟨_, fun a => if a = 1 then binaryDecode (σ + 2) (cond y.2 1 0) i else binaryDecode (σ + 2) (finiteIndex y.1 + 2) i,
          fun _ => rfl⟩)
    (fun _ _ => ⟨_, id, fun _ => rfl⟩) (fun _ => ⟨_, id, fun _ => rfl⟩) (fun _ => ⟨_, id, fun _ => rfl⟩)
    (fun _ => ⟨_, id, fun _ => rfl⟩)
    (fun (z : ((J × ((Bool ⊕ CodeBit) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => liftedPartner (fun j k => z (.inl (.inl (j, .inl k)))) (π fun i => z (.inl (.inl i))))
    (fun (z : ((J × ((Bool ⊕ CodeBit) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => ν fun i => z (.inl (.inl i)))
  have h4 := indicator_forall (ι := (J × ((Bool ⊕ CodeBit) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)))
    (p := fun (j : J) (z : ((J × ((Bool ⊕ CodeBit) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inl (.inr j)) = z (.inr ((j, false), .inl true)) +
      z (.inl (.inl (j, .inl (.inl false))))) fun j =>
    atom_relation (f := fun (z : ((J × ((Bool ⊕ CodeBit) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inl (.inr j))) (g := fun (z : ((J × ((Bool ⊕ CodeBit) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inr ((j, false), .inl true)))
      (k := fun (z : ((J × ((Bool ⊕ CodeBit) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inl (.inl (j, .inl (.inl false))))) ⟨_, id, fun _ => rfl⟩ ⟨_, id, fun _ => rfl⟩
      ⟨_, id, fun _ => rfl⟩ fun a b c => a = b + c
  have Reduction25 := SubmoduleModel.of_dist_le2 (P := fun (z : ((J × ((Bool ⊕ CodeBit) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => isPairingInvolution (fun j k => z (.inl (.inl (j, .inl k)))) (π fun i => z (.inl (.inl i))))
    (indicator_and h1 h2) fun _ _ => Iff.rfl
  have hMono := h3.mono le_rfl (P' := fun (z : ((J × ((Bool ⊕ CodeBit) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => isPairingInvolution (fun j k => z (.inl (.inl (j, .inl k)))) (π fun i => z (.inl (.inl i))) ∧
      ((∀ y : J × Bool, z (.inr (y, .inl false)) = liftedRole (fun j k => z (.inl (.inl (j, .inl k)))) y) ∧
      ∀ y, binaryEncode (fun t => z (.inr (y, .inr t))) = rank (fun y => binaryEncode (change_support_weight_bound (fun i => z (.inl (.inl i))) y.1) * 2 ^ (σ + 2) + doubledIndex y) y))
    (fun z hz => by
      refine ⟨?_, binary_tail_parity_pairing (fun y => hz.2.2 y) (hν _)⟩
      have e : (fun y => z (.inr (y, .inl false))) = liftedRole (fun j k => z (.inl (.inl (j, .inl k)))) := funext hz.2.1
      simp only [e]
      exact lifted_key_role_pairing hr.2 hz.1) fun _ _ => Iff.rfl
  have hApplied := SubmoduleModel.of_dist_le2 (P := fun (z : ((J × ((Bool ⊕ CodeBit) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => (isPairingInvolution (fun j k => z (.inl (.inl (j, .inl k)))) (π fun i => z (.inl (.inl i))) ∧
      ((∀ y : J × Bool, z (.inr (y, .inl false)) = liftedRole (fun j k => z (.inl (.inl (j, .inl k)))) y) ∧
      ∀ y, binaryEncode (fun t => z (.inr (y, .inr t))) = rank (fun y => binaryEncode (change_support_weight_bound (fun i => z (.inl (.inl i))) y.1) * 2 ^ (σ + 2) + doubledIndex y) y)) ∧
      ∀ y, z (.inr (y, .inl true)) = cycleColor (liftedPartner (fun j k => z (.inl (.inl (j, .inl k)))) (π fun i => z (.inl (.inl i))))
        (ν fun i => z (.inl (.inl i))) y) h4 fun _ _ => Iff.rfl
  have A := SubmoduleModel.conj2 Reduction25 (SubmoduleModel.conj2 hMono hApplied)
  have E := SubmoduleModel.elim (P := fun x : J × ((Bool ⊕ CodeBit) ⊕ Kg) ⊕ J → F => isPairingInvolution (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i)))
    (B := (J × Bool) × (Bool ⊕ Fin (σ + 2))) (q := fun x : J × ((Bool ⊕ CodeBit) ⊕ Kg) ⊕ J → F => (fun j => x (.inr j)) = fun j =>
      cycleColor (liftedPartner (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i))) (ν fun i => x (.inl i)) (j, false) +
        x (.inl (j, .inl (.inl false)))) A
    (fun (x : J × ((Bool ⊕ CodeBit) ⊕ Kg) ⊕ J → F) (u : (J × Bool) × (Bool ⊕ Fin (σ + 2))) => Sum.elim (fun b => cond b (cycleColor (liftedPartner (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i)))
        (ν fun i => x (.inl i)) u.1) (liftedRole (fun j k => x (.inl (j, .inl k))) u.1))
      (fun t => binaryDecode (σ + 2) (rank (fun y => binaryEncode (change_support_weight_bound (fun i => x (.inl i)) y.1) * 2 ^ (σ + 2) + doubledIndex y) u.1) t) u.2)
    (by
      intro x b hx
      constructor
      · rintro ⟨⟨e1, e2⟩, hFst, hSnd⟩
        refine ⟨funext fun idx => ?_, funext fun j => ?_⟩
        · obtain ⟨y, (_ | _) | t⟩ := idx
          · exact e1 y
          · exact hFst y
          · exact congrFun (eq_binaryDecode_of_encode_eq (e2 y)) t
        · exact (hSnd j).trans (congrArg (· + x (.inl (j, .inl (.inl false)))) (hFst (j, false)))
      · rintro ⟨rfl, hq⟩
        exact ⟨⟨fun y => rfl, fun y => binaryEncode_binaryDecode ((rank_le_card _ _).trans_lt hX)⟩, fun y => rfl,
          fun j => congrFun hq j⟩)
  refine E.mono ?_ (fun _ h => h) fun _ _ => Iff.rfl
  have key : ∀ a g s : ℕ, 2 * (s + 4) + 3 + 6000 * (g + 2 * s + 7) * (s + 4) ^ 2 +
      40000 * (a + 3 * s + 6) * (s + 4) ^ 2 ≤ 5 * 10 ^ 6 * (a + g + s + 1) ^ 3 := by
    intro a g s
    have hb : 1 ≤ a + g + s + 1 := by omega
    have h4 : s + 4 ≤ 4 * (a + g + s + 1) := by omega
    have h7 : g + 2 * s + 7 ≤ 7 * (a + g + s + 1) := by omega
    have hIneq : a + 3 * s + 6 ≤ 6 * (a + g + s + 1) := by omega
    generalize a + g + s + 1 = β at *
    have hq : (s + 4) ^ 2 ≤ 16 * β ^ 2 := by nlinarith
    have hMulLe := Nat.mul_le_mul h7 hq
    have hMulLeAux := Nat.mul_le_mul hIneq hq
    have hb2 : β ≤ β ^ 3 := by nlinarith
    nlinarith
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin]
  have := Nat.mul_le_mul_left (card J) (key (card CodeBit) (card Kg) σ)
  nlinarith

lemma exists_balanced_key_labeling {σ : ℕ} (hIndexJ : card J ≤ 2 ^ σ) : ∃ t : (J × ((Bool ⊕ CodeBit) ⊕ Kg) → F) → J → F,
    hasGraphSizeBound (10 ^ 8 * card J * (card CodeBit + card Kg + σ + 1) ^ 3) t ∧ ∀ c, hasOppositePairs (fun j k => c (j, .inl k)) →
      (∀ i j, sameActiveKey (fun j k => c (j, .inl k)) i j → t c i = t c j) ∧ ∀ (γ : Kg → F) (ρ v : F),
        2 * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ k, c (j, .inr k) = γ k) ∧ t c j = v} ≤
        #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ k, c (j, .inr k) = γ k} + 1 := by
  rcases Nat.eq_zero_or_pos (card J) with h0 | hpos
  · have : IsEmpty J := Fintype.card_eq_zero_iff.1 h0
    refine ⟨fun _ _ => 0, ?_, fun c _ => ⟨fun i => isEmptyElim i, fun γ ρ v => by simp⟩⟩
    unfold hasGraphSizeBound
    refine auxiliarySpace_iff.2 ⟨Empty, Empty, inferInstance, inferInstance, Empty.elim, Empty.elim, by simp, by simp,
      fun x => ?_⟩
    simp [indicator2, funext_iff]
  have hr := width_params_exist hIndexJ
  choose π hπ using fun c : J × ((Bool ⊕ CodeBit) ⊕ Kg) → F => inv2 (fun j k => c (j, .inl k))
  have hdl : ∀ y : J × Bool, doubledIndex y < 2 ^ (σ + 2) := fun y => (doubledIndex_lt_twice_card y).trans hr.1
  have hb : ∀ i j : J, doubledIndex (i, false) < doubledIndex (j, true) := by
    intro i j
    have := finiteIndex_lt_card i
    simp only [doubledIndex, Bool.cond_true, Bool.cond_false]
    omega
  choose ν hInvol5 hNuSq hNuPow2 using fun c : J × ((Bool ⊕ CodeBit) ⊕ Kg) → F =>
    exists_key_preserving_rank_pairing (fun j => binaryEncode (change_support_weight_bound c j)) doubledIndex_injective hdl hb
  have hpp := balanced_bit_verification_size_bound hIndexJ π ν hInvol5
  have hBound : hasPlainSizeBound (1002 * (card J * (card CodeBit + card Empty + 2 * σ + 4) * (σ + 1) ^ 2))
      fun c : J × ((Bool ⊕ CodeBit) ⊕ Kg) → F => indicator2 (hasOppositePairs fun j k => c (j, .inl k)) := by
    refine congr_fun2 (reindex_vars (flagged_consistency_cost_bound (J := J) (CodeBit := CodeBit) (Kv := Empty) le_rfl hIndexJ le_rfl)
      fun p => (p.1, Sum.elim Sum.inl Empty.elim p.2)) fun c => ?_
    simp only [pairConsistencyIndicator]
    congr 1
    exact propext ⟨fun h => ⟨h, fun _ _ _ k => k.elim⟩, And.left⟩
  have hApplied2 := SubmoduleModel.total_layout_size_le (P := fun c : J × ((Bool ⊕ CodeBit) ⊕ Kg) → F => hasOppositePairs fun j k => c (j, .inl k))
    (g := fun c j => cycleColor (liftedPartner (fun j k => c (j, .inl k)) (π c)) (ν c) (j, false) + c (j, .inl (.inl false)))
    hBound (hpp.mono le_rfl (fun z hz => hπ _ hz) fun _ _ => Iff.rfl)
  refine ⟨_, graph_size_mono hApplied2 ?_, fun c hc2 => ?_⟩
  · have key : ∀ n a g s : ℕ, 1 ≤ n → 10 * (1002 * (n * (a + 0 + 2 * s + 4) * (s + 1) ^ 2) +
        5 * 10 ^ 6 * n * (a + g + s + 1) ^ 3 + n) + 3 ≤ 10 ^ 8 * n * (a + g + s + 1) ^ 3 := by
      intro n a g s hn
      have h4 : a + 0 + 2 * s + 4 ≤ 4 * (a + g + s + 1) := by omega
      have h1 : s + 1 ≤ a + g + s + 1 := by omega
      have hb : 1 ≤ a + g + s + 1 := by omega
      generalize a + g + s + 1 = β at *
      have hq : (s + 1) ^ 2 ≤ β ^ 2 := Nat.pow_le_pow_left h1 2
      have e := Nat.mul_le_mul h4 hq
      have hBetaPos : 1 ≤ β ^ 3 := Nat.one_le_pow _ _ hb
      have hnb : n ≤ n * β ^ 3 := Nat.le_mul_of_pos_right n hBetaPos
      have e2 : n * (a + 0 + 2 * s + 4) * (s + 1) ^ 2 ≤ n * (4 * β ^ 3) := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left n (by nlinarith)
      nlinarith
    rw [Fintype.card_empty]
    exact key _ _ _ _ hpos
  simp only [hc2, ↓reduceIte]
  have hI := hπ c hc2
  have hmt := lifted_key_role_pairing hr.2 hI
  have hNoFixed : ∀ z, ν c z ≠ z := fun z e => ((hInvol5 c z (ν c z)).2 rfl).2 (by rw [e])
  have hInvolutive : Function.Involutive (ν c) := fun x =>
    ((hInvol5 c (ν c x) x).1 (let h := (hInvol5 c x (ν c x)).2 rfl; ⟨h.1.symm, Ne.symm h.2⟩)).symm
  have hApplied3 := color_flips_under_both_involutions (fun x => hmt.pairing_involutive x) hmt.apply_ne_self hInvolutive hNoFixed
  refine ⟨fun i j hij => ?_, fun γ ρ v => ?_⟩
  · obtain ⟨-, -, hact⟩ := hI i
    rcases ((hact hij.1).2 j).1 hij with rfl | rfl
    · rfl
    · have hd : liftedPartner (fun j k => c (j, .inl k)) (π c) (i, false) = (π c i, false) := by
        simp [liftedPartner, hij.1]
      have hs := (hApplied3 (i, false)).1
      rw [hd] at hs
      have two : ∀ a b : F, a ≠ b → b = a + 1 := by decide
      have hTwo2 := two _ _ (hact hij.1).1
      have hAddEq : ∀ a b : F, a + b = a + 1 + (b + 1) := by decide
      rw [hs]
      exact (hAddEq _ _).trans (congrArg _ hTwo2.symm)
  · have hRow : ∀ i j, (c (i, .inl (.inl true)) = 1 ∧ c (i, .inl (.inl false)) = ρ ∧ ∀ k, c (i, .inr k) = γ k) →
        (binaryEncode (change_support_weight_bound c i) = binaryEncode (change_support_weight_bound c j) ↔
          c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ k, c (j, .inr k) = γ k) := by
      rintro i j ⟨a, r, g⟩
      rw [encoded_class_eq_iff]
      constructor
      · rintro ⟨hb, ht⟩
        exact ⟨(hb true).symm.trans a, (hb false).symm.trans r, fun k => (ht k).symm.trans (g k)⟩
      · rintro ⟨a', r', g'⟩
        refine ⟨fun b => ?_, fun k => (g k).trans (g' k).symm⟩
        cases b
        · exact r.trans r'.symm
        · exact a.trans a'.symm
    refine twice_color_class_card_le (σ := ν c) (s := cycleColor (liftedPartner (fun j k => c (j, .inl k)) (π c)) (ν c)) (v := v - ρ)
      hInvolutive.injective (fun z => (hApplied3 z).2) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact (hRow j _ hj).1 (hNuSq c (j, false)).symm
    · intro i hi j hj hti hTj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact hNuPow2 c i j ((hRow i j hi).2 hj) hti hTj
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      refine ⟨hj.1, ?_⟩
      rw [← hj.2, hj.1.2.1]
      ring

end
end AuxiliaryTheory.SignedSumProduct.LocalFactors
