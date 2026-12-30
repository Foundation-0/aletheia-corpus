module

public import AbcConjecture.Foundations.DiagonalArgument.Rearrangement.ClosStages.ControlNets
public import AbcConjecture.Foundations.DiagonalArgument.Rearrangement.ClosStages.Padding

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

variable {Kt Kv : Type} {η : ℕ}

abbrev GroupItemIndex (η : ℕ) := Bits η × Bits η
abbrev GroupRoleColorSlot (η : ℕ) := Bits η × F × Bits η
lemma card_groupItemIndex : card (GroupItemIndex η) = 2 ^ (2 * η) := by simp [two_mul, pow_add]
lemma card_Sl : card (GroupRoleColorSlot η) = 2 * 2 ^ (2 * η) := by
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fun, Fintype.card_fin, two_mul η, pow_add]
  ring
def slot (c : GroupItemIndex η → Bool ⊕ Kt → F) (m : GroupItemIndex η → Bits η) (i : GroupItemIndex η) : GroupRoleColorSlot η := (i.1, auxiliaryAssignment c i, m i)
def groupSlotControls (c : GroupItemIndex η → Bool ⊕ Kt → F) (m : GroupItemIndex η → Bits η) : GroupRoleColorSlot η → Option (Bool × Fin η) → F :=
  mv (Act c) (slot c m) fun i => prependFlag (rcd i.2 (lead c Prod.fst i))

lemma slot_inj {c : GroupItemIndex η → Bool ⊕ Kt → F} {m : GroupItemIndex η → Bits η} (h : DeterminesActiveItem c Prod.fst m) (i j : GroupItemIndex η) (a : Act c i)
    (b : Act c j) (e : slot c m i = slot c m j) : i = j :=
  h i j a b (congrArg (·.1) e) (congrArg (·.2.1) e) (congrArg (·.2.2) e)

lemma in_iff {V : Type} [Zero V] {c : GroupItemIndex η → Bool ⊕ Kt → F} {m : GroupItemIndex η → Bits η} (h : IsValidPairControl c)
    (hm : ∀ i, Act c i → m (mt c i) = m i) (hn : DeterminesActiveItem c Prod.fst m) (v : GroupItemIndex η → V) (u : GroupRoleColorSlot η → V) :
    ((∀ s, groupSlotControls c m s none ≠ 1 → u s = 0) ∧
      (∀ μ : Bits η, PrP (fun n : Bits η ⊕ F × Bits η =>
          Sum.elim (fun _ => 0) (fun n => groupSlotControls c m (n.2, n.1, μ) none) n = 1)
        (Sum.elim (fun _ => 0) Prod.fst) (Sum.elim (fun _ => 0) fun n t => groupSlotControls c m (n.2, n.1, μ) (some (true, t)))
        (Sum.elim (fun _ => 0) fun n => u (n.2, n.1, μ))) ∧
      ∀ a : Bits η, PrP (fun n => Sum.elim (fun n => c (a, n) (.inl true)) (fun n => groupSlotControls c m (a, n) none) n = 1)
        (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim id fun n t => groupSlotControls c m (a, n) (some (false, t)))
        (Sum.elim (fun n => v (a, n)) fun n => u (a, n))) ↔
    u = mv (Act c) (slot c m) v ∧ ∀ i, Act c i → v i = v (mt c i) := by
  have fl : ∀ s, groupSlotControls c m s none = 1 ↔ ∃ i, Act c i ∧ slot c m i = s := mv_flag (r := none) fun _ => rfl
  have at' : ∀ i, Act c i → groupSlotControls c m (slot c m i) = prependFlag (rcd i.2 (lead c Prod.fst i)) := fun i a =>
    mv_at (slot_inj hn) a
  rw [pairCheck_last_stage_iff h m Prod.fst Prod.fst, pairCheck_hop_iff (ac := Act c) Prod.fst Prod.snd fun i => (auxiliaryAssignment c i, m i),
    eq_mv (slot_inj hn)]
  · simp only [ne_eq, fl]
    constructor
    · rintro ⟨z, e1, e2⟩
      exact ⟨⟨fun i a => (e2 i a).symm, z⟩, fun i a => (e2 i a).trans ((e1 i a).trans (e2 _ (active_chosenMate h a)).symm)⟩
    · rintro ⟨⟨e2, z⟩, e1⟩
      exact ⟨z, fun i a => (e2 i a).trans ((e1 i a).trans (e2 _ (active_chosenMate h a)).symm), fun i a => (e2 i a).symm⟩
  · exact fun g n => ⟨fun a => ⟨(g, n), a, rfl, rfl⟩, by rintro ⟨i, a, rfl, rfl⟩; exact a⟩
  · exact fun g n => (fl _).trans (by simp only [slot, Prod.ext_iff])
  · exact fun i a => funext fun t => congrFun (at' i a) (some (false, t))
  · exact fun i j _ _ e e' => Prod.ext e e'
  · exact fun g n => (fl _).trans (exists_congr fun i => by simp only [slot, Prod.ext_iff]; tauto)
  · exact hm
  · exact fun i a => funext fun t => congrFun (at' i a) (some (true, t))
  · exact fun i j a b e r g => hn i j a b g r e

variable [Fintype Kt] [Fintype Kv]

lemma plainNet_control_inside_instance (hc : ColourSt) (Kt : Type) [Fintype Kt] (η : ℕ) : ∃ col : (GroupItemIndex η → Bool ⊕ Kt → F) → GroupItemIndex η → Bits η,
    (∀ c, IsValidPairControl c → (∀ i, Act c i → col c (mt c i) = col c i) ∧ DeterminesActiveItem c Prod.fst (col c)) ∧
    ∀ (ι : Type) (c : (ι → F) → GroupItemIndex η → Bool ⊕ Kt → F) (o : (ι → F) → GroupRoleColorSlot η → Option (Bool × Fin η) → F),
      (∀ j t, Lit (c · j t)) → (∀ s t, Lit (o · s t)) →
      IsPlainNet (3 * 10 ^ 14 * 2 ^ (2 * η) * (card Kt + η + 1) ^ 5) fun x => ind (o x = groupSlotControls (c x) (col (c x)) ∧ IsValidPairControl (c x)) := by
  have hJ : card (GroupItemIndex η) = 2 ^ (2 * η) := card_groupItemIndex
  obtain ⟨col, h1, h2⟩ := names_col_of_names hc (GroupItemIndex η) Kt (Fin η) (σ := 2 * η) (η := η) hJ.le (by omega)
  have h3 := fun c (h : IsValidPairControl c) => (h2 c Prod.fst h).2 Prod.snd fun i j _ _ e _ e' => Prod.ext e e'
  refine ⟨fun c => col c Prod.fst, fun c h => ⟨(h2 c _ h).1, h3 c h⟩, fun ι c o lc lo => ?_⟩
  have : Nonempty ι := ⟨(lo (0, 0, 0) none).choose⟩
  have lb : ∀ b j t, Lit fun x : ι ⊕ Bool × GroupItemIndex η × Fin η → F => x (.inr (b, j, t)) := fun _ _ _ => .var _
  have lc' : ∀ j t, Lit fun x : ι ⊕ Bool × GroupItemIndex η × Fin η → F => c (fun i => x (.inl i)) j t :=
    fun j t => (lc j t).ren Sum.inl
  have hM : 3 * 2 ^ (2 * η) ≤ 2 ^ (2 * η + 2) := by rw [pow_add]; omega
  refine isPlainNet_mono (plainNet_elim_forced (plainNet_and (plainNet_and (h1 _ _ (fun _ => Prod.fst) _ lc' (fun _ _ => .const _) (lb false))
    (isPlainNet_lead (M := 3 * 2 ^ (2 * η)) (b := 9 * (card Kt + η + 1)) (lab := fun _ => Prod.fst) lc' (fun _ _ => .const _)
      (lb true) (card_groupItemIndex.le.trans (by omega)) hM (by simp; omega)))
    (plainNet_isScatter (M := 3 * 2 ^ (2 * η)) (b := 9 * (card Kt + η + 1))
      (ν := fun x => slot (c fun i => x (.inl i)) fun j t => x (.inr (false, j, t)))
      (val := fun x i => rcd i.2 fun t => x (.inr (true, i, t))) nm3 (fun j => lc' j (.inl true))
      (fun j => literal_nm3 (fun _ => .const _) (lc' j _) (lb false j)) (fun j => literal_record (fun _ => .const _) (lb true j))
      (fun s t => (lo s t).ren Sum.inl) ((congrArg₂ (· + ·) card_groupItemIndex card_Sl).le.trans (by omega)) hM (by simp; omega)))
    (fun x p => cond p.1 (lead (c x) Prod.fst p.2.1 p.2.2) (col (c x) Prod.fst p.2.1 p.2.2)) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, lead_iff]
    constructor
    · rintro ⟨⟨e1, e2, h⟩, e3⟩
      rw [e1, isScatter_iff nm3_injective (slot_inj (h3 _ h))] at e3
      refine ⟨funext ?_, ?_, h⟩
      · rintro ⟨_ | _, j, t⟩
        exacts [congrFun₂ e1 j t, congrFun₂ e2 j t]
      · simpa only [groupSlotControls, ← e2] using e3
    · rintro ⟨rfl, e, h⟩
      exact ⟨⟨rfl, rfl, h⟩, (isScatter_iff nm3_injective (slot_inj (h3 _ h))).2 e⟩
  · simp only [Fintype.card_prod (Bool), Fintype.card_prod (GroupItemIndex η), hJ, Fintype.card_bool, Fintype.card_fin]
    have a1 : (card Kt + η + 2 * η + 1) ^ 5 ≤ (3 * (card Kt + η + 1)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have a2 : (card Kt + η + 1) ^ 3 ≤ (card Kt + η + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have a3 : η ≤ (card Kt + η + 1) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by omega) _)
    rw [mul_pow] at a1
    rw [mul_pow]
    generalize (card Kt + η + 1) ^ 5 = y, (card Kt + η + 1) ^ 3 = z, (card Kt + η + 2 * η + 1) ^ 5 = w,
      2 ^ (2 * η) = n at *
    nlinarith [Nat.mul_le_mul_left n a1, Nat.mul_le_mul_left n a2, Nat.mul_le_mul_left n a3]

abbrev New (η : ℕ) (Kv : Type) := GroupRoleColorSlot η × (Option (Bool × Fin η) ⊕ Kv)

def inst (x : GroupItemIndex η × ((Bool ⊕ Kt) ⊕ Kv) ⊕ New η Kv → F) (p : Bool × Bits η) :
    (Bits η ⊕ F × Bits η) × ((Bool ⊕ Fin η) ⊕ Kv) → F :=
  cond p.1
    (mkI (Sum.elim (fun _ => 0) fun n => x (.inr ((n.2, n.1, p.2), .inl none))) (Sum.elim (fun _ => 0) Prod.fst)
      (Sum.elim (fun _ => 0) fun n t => x (.inr ((n.2, n.1, p.2), .inl (some (true, t)))))
      (Sum.elim (fun _ => 0) fun n k => x (.inr ((n.2, n.1, p.2), .inr k))))
    (mkI (Sum.elim (fun n => x (.inl ((p.2, n), .inl (.inl true)))) fun n => x (.inr ((p.2, n), .inl none)))
      (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim id fun n t => x (.inr ((p.2, n), .inl (some (false, t)))))
      (Sum.elim (fun n k => x (.inl ((p.2, n), .inr k))) fun n k => x (.inr ((p.2, n), .inr k))))

lemma literal_inst (p n) : Lit fun x : GroupItemIndex η × ((Bool ⊕ Kt) ⊕ Kv) ⊕ New η Kv → F => inst x p n := by
  have : Nonempty (GroupItemIndex η × ((Bool ⊕ Kt) ⊕ Kv) ⊕ New η Kv) := ⟨.inr ((0, 0, 0), .inl none)⟩
  rcases p with ⟨_ | _, a⟩ <;> refine literal_mkI ?_ ?_ ?_ ?_ n <;> rintro (j | j) <;> intros <;>
    first | exact .var _ | exact .const _

lemma in_one (hc : ColourSt) (Kt Kv : Type) [Fintype Kt] [Fintype Kv] (η : ℕ) :
    ∃ L : (GroupItemIndex η × ((Bool ⊕ Kt) ⊕ Kv) ⊕ New η Kv → F) → WeightRing,
      IsPlainNet (3 * 10 ^ 14 * 2 ^ (2 * η) * (card Kt + η + 1) ^ 5 + 2 * 2 ^ (2 * η) * card Kv) L ∧ (∀ x, IsSignOrZero (L x)) ∧
      ∀ x, PairCheckIndicator x = ∑ a, L (Sum.elim x a) * ∏ p, PairCheckIndicator (inst (Sum.elim x a) p) := by
  obtain ⟨col, h1, h2⟩ := plainNet_control_inside_instance hc Kt η
  refine ⟨_, isPlainNet_mono (plainNet_and (h2 _ (fun x j t => x (.inl (j, .inl t))) (fun x s t => x (.inr (s, .inl t)))
    (fun _ _ => .var _) fun _ _ => .var _) (isPlainNet_forall fun s : GroupRoleColorSlot η => isPlainNet_forall fun k : Kv => isPlainNet_one_ind
      (.var (.inr (s, .inl none))) (.var (.inr (s, .inr k))) (.var (.inr (s, .inr k))) fun a b _ => a ≠ 1 → b = 0))
    (by rw [card_Sl, mul_one]), fun x => IsSignOrZero.ind _, fun x => ?_⟩
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, inst, Bool.cond_true, Bool.cond_false, pairCheckIndicator_mkI, prod_ind,
    ind_mul, proj_auxMap_eq x, Sum.elim_inl, Sum.elim_inr]
  generalize hc : (fun j t => x (j, .inl t)) = c
  simp only [congrFun₂ hc]
  let v : GroupItemIndex η → Kv → F := fun i k => x (i, .inr k)
  refine (NetAux.sum_ind (fun p => p.2.elim (groupSlotControls c (col c) p.1) (mv (Act c) (slot c (col c)) v p.1)) fun a => ?_).symm
  have key := fun h : IsValidPairControl c => in_iff h (h1 c h).1 (h1 c h).2 v fun s k => a (s, .inr k)
  constructor
  · rintro ⟨⟨⟨e, h⟩, z⟩, H⟩
    simp only [congrFun₂ e] at z H
    obtain ⟨e1, e2⟩ := (key h).1 ⟨fun s n => funext fun k => z s k n, H⟩
    refine ⟨funext ?_, h, e2⟩
    rintro ⟨s, t | k⟩
    exacts [congrFun₂ e s t, congrFun₂ e1 s k]
  · rintro ⟨rfl, h, e2⟩
    obtain ⟨z, H⟩ := (key h).2 ⟨rfl, e2⟩
    exact ⟨⟨⟨rfl, h⟩, fun s k n => congrFun (z s n) k⟩, H⟩

theorem closStage_reduction_of_coloring (hc : ColourSt) (T η : ℕ) (Q J Kt Kv : Type) [Fintype Q] [Fintype J] [Fintype Kt] [Fintype Kv]
    (hJ : card J ≤ 2 ^ (2 * η)) :
    CRed (10 ^ 15 * card Q * 2 ^ (2 * η) * (card Kv + (card Kt + η + 1) ^ 5)) 0
      (20 * card Q * 2 ^ (2 * η) * (card Kv + card Kt + η + 1)) (PrT (T := T) (Q := Q) (J := J) (Kt := Kt) (Kv := Kv))
      (PrT (Q := Q × Bool × Bits η) (J := Fin 3 × Bits η) (Kt := Fin η) (Kv := Kv)) := by
  rcases isEmpty_or_nonempty Q with _ | _
  · exact ⟨Empty, inferInstance, _, fun _ p => isEmptyElim p.1.1, by simp, HasAdviceCoverNet.loc plainNet_one,
      fun x => IsSignOrZero.prod fun _ => IsSignOrZero.one, fun p => isEmptyElim p.1.1, fun x => by simp [PrT]⟩
  obtain ⟨L, l1, l2, l3⟩ := in_one hc Kt Kv η
  have H := ((cred_prT_of_card_le (T := T) (Q := Q) (Kv := Kv) (hJ.trans card_groupItemIndex.ge) (le_refl (card Kt))).trans
    (cred_batch inst l1 l2 literal_inst l3)).trans
    (cred_prT_of_card_le (Q := Q × Bool × Bits η) (J' := Fin 3 × Bits η) (Kt' := Fin η) (by simp; omega) le_rfl)
  have hq : 1 ≤ card Q := Fintype.card_pos
  have hn : 1 ≤ 2 ^ (2 * η) := Nat.one_le_two_pow
  have hy : 1 ≤ (card Kt + η + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
  refine H.mono ?_ le_rfl ?_
  · generalize (card Kt + η + 1) ^ 5 = y, 2 ^ (2 * η) = n, card Q = q, card Kv = v at *
    nlinarith [Nat.mul_le_mul (Nat.mul_le_mul hq hn) hy, Nat.zero_le (q * n * v)]
  · rw [Fintype.card_prod, card_Sl]
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    generalize 2 ^ (2 * η) = n, card Q = q, card Kv = v, card Kt = τ at *
    nlinarith [Nat.mul_le_mul hq hn, Nat.zero_le (q * n * v), Nat.zero_le (q * n * τ), Nat.zero_le (q * n * η)]

end
end AbcFoundations.Diagonal.ClosStages
