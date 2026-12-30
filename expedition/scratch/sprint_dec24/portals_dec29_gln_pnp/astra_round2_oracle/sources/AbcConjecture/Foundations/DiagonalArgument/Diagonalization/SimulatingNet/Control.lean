module

public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.SimulatingNet.LocalControl

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.nil

lemma plainNet_eq_bit {ι : Type} {n : ℕ} {a b : (ι → F) → Fin n → F} {v o : (ι → F) → F} (ha : ∀ i, Lit (a · i))
    (hb : ∀ i, Lit (b · i)) (hv : Lit v) (ho : Lit o) :
    IsPlainNet (10 * n + 5) fun x => ind (o x = ind (v x = 1 ∧ a x = b x)) := by
  have w : ∀ t, Lit fun x : ι ⊕ Bool → F => x (.inr t) := fun t => Lit.var _
  have cmp := fun {ci : (ι ⊕ Bool → F) → F} (h : Lit ci) t => Diagonal.NetAux.cmp_aux n (fun i => (ha i).ren Sum.inl)
    (fun i => (hb i).ren Sum.inl) h (w t)
  refine isPlainNet_mono (plainNet_elim_forced (plainNet_and (plainNet_and (cmp (Lit.const 0) false) (cmp (hv.ren Sum.inl) true))
    (isPlainNet_one_ind (ho.ren Sum.inl) (w false) (w true) fun a b c => a = 1 ↔ b ≠ 1 ∧ c = 1))
    (fun x t => ind (nv (a x) < nv (b x) ∨ nv (a x) = nv (b x) ∧ cond t (v x) 0 = 1)) fun x u => ?_) (by simp; omega)
  simp only [Sum.elim_inl, Sum.elim_inr, funext_iff (f := u), Bool.forall_bool, cond, eq_ind,
    ← binaryValue_injective.eq_iff (a := a x)]
  refine and_congr_right fun h => ?_
  simp only [ne_eq, h.1, h.2]
  generalize nv (a x) = A, nv (b x) = B
  have : ¬ (0 : F) = 1 := zero_ne_one
  grind

namespace CellLayout
variable (𝓛 : CellLayout)
abbrev Cy := Fin 𝓛.k₀ ⊕ Fin (𝓛.H + 1) × 𝓛.CellControlIndex ⊕ 𝓛.StrandWordIndex × Fin 𝓛.b ⊕ Fin 𝓛.Rt
abbrev ExtendedControlNetVariable := ((𝓛.Cy ⊕ Option 𝓛.Raw) ⊕ 𝓛.Arr) ⊕ Fin 𝓛.T

def LocalControlCheck (y : 𝓛.Cy → F) (ok : F) (rw : 𝓛.Raw → F) (ar : 𝓛.Arr → F) (ad : Bits 𝓛.T) : Prop :=
  ok = 1 ∧ (∀ c k, y (.inr (.inl (c, k))) =
      𝓛.rule c rw (𝓛.itemRecord c rw ad ar) (fun k => y (.inr (.inl (c, k)))) k) ∧
    (∀ q t, y (.inr (.inr (.inl (q, t)))) = rw (.inr (.inl q, some t))) ∧
    ∀ r, y (.inr (.inr (.inr r))) = rw (.inr (.inr (.inl (r, false)), none))
def psiIn (rw : 𝓛.Raw → F) (ar : 𝓛.Arr → F) (ad : Bits 𝓛.T) :
    𝓛.StrandWordIndex × Fin 𝓛.b ⊕ (𝓛.StrandWordIndex ⊕ 𝓛.StrandWordIndex ⊕ Fin 𝓛.Rm) × 𝓛.Rec → F :=
  Sum.elim (fun k => rw (.inr (.inl k.1, some k.2))) fun k =>
    k.1.elim (fun q => 𝓛.nameRec rw ad (.inl q) k.2) fun a => ar (a, k.2)

section
variable {𝓛} {ι : Type} [Nonempty ι] {y : (ι → F) → 𝓛.Cy → F} {ok : (ι → F) → F} {rw : (ι → F) → 𝓛.Raw → F}
  {ar : (ι → F) → 𝓛.Arr → F} {ad : (ι → F) → Bits 𝓛.T}

lemma literal_nameRec (hrw : ∀ k, Lit (rw · k)) (had : ∀ k, Lit (ad · k)) (u k) :
    Lit fun x => 𝓛.nameRec (rw x) (ad x) u k := by
  rcases k with o | t | t
  exacts [hrw _, had _, Lit.const (𝓛.cn u t)]
lemma lit_itemRecord (hrw : ∀ k, Lit (rw · k)) (har : ∀ k, Lit (ar · k)) (had : ∀ k, Lit (ad · k)) (c i k) :
    Lit fun x => 𝓛.itemRecord c (rw x) (ad x) (ar x) i k := by
  rcases i with s | q | r | u
  · rcases k with (_ | t) | t
    exacts [hrw _, Lit.const _, hrw _]
  exacts [har _, har _, literal_nameRec hrw had _ _]
lemma literal_psiIn (hrw : ∀ k, Lit (rw · k)) (har : ∀ k, Lit (ar · k)) (had : ∀ k, Lit (ad · k)) (k) :
    Lit fun x => 𝓛.psiIn (rw x) (ar x) (ad x) k := by
  rcases k with k | ⟨q | a, k⟩
  exacts [hrw _, literal_nameRec hrw had _ _, har _]

lemma plainNet_local_rule (c) {d : (ι → F) → 𝓛.CellPairCheckItem → 𝓛.Rec → F} {z : (ι → F) → 𝓛.CellControlIndex → F} (hrw : ∀ k, Lit (rw · k))
    (hd : ∀ i k, Lit (d · i k)) (hz : ∀ k, Lit (z · k)) (k) :
    IsPlainNet (10 * 𝓛.b + 5) fun x => ind (z x k = 𝓛.rule c (rw x) (d x) (z x) k) := by
  rcases k with k | ⟨i, (_ | _) | t⟩
  · exact isPlainNet_mono (isPlainNet_one_ind (hz _) (hrw _) (hz (.inl k)) fun a b _ => a = b) (by omega)
  · exact isPlainNet_mono (isPlainNet_one_ind (hz _) (hz _) (hz (.inr (i, .inl true))) fun a b _ => a = ind i.isLeft * b) (by omega)
  · exact plainNet_eq_bit (fun t => hd i (.inl (some t))) (fun t => Lit.const (vn 𝓛.b c t)) (hd _ _) (hz _)
  · exact isPlainNet_mono (isPlainNet_one_ind (hz _) (hz _) (hd _ _) fun a b c => a = b * c) (by omega)

lemma plainNet_localControlCheck (hy : ∀ k, Lit (y · k)) (hok : Lit ok) (hrw : ∀ k, Lit (rw · k)) (har : ∀ k, Lit (ar · k))
    (had : ∀ k, Lit (ad · k)) :
    IsPlainNet (1 + ((𝓛.H + 1) * (card 𝓛.CellControlIndex * (10 * 𝓛.b + 5)) + (card 𝓛.StrandWordIndex * 𝓛.b + 𝓛.Rt)))
      fun x => ind (𝓛.LocalControlCheck (y x) (ok x) (rw x) (ar x) (ad x)) :=
  isPlainNet_mono (plainNet_and (isPlainNet_one_ind hok hok hok fun a _ _ => a = 1) (plainNet_and
    (isPlainNet_forall fun c => isPlainNet_forall fun k =>
      plainNet_local_rule c hrw (lit_itemRecord hrw har had c) (fun k => hy (.inr (.inl (c, k)))) k) (plainNet_and
    (isPlainNet_forall fun q => isPlainNet_forall fun t => isPlainNet_one_ind (hy _) (hrw _) hok fun a b _ => a = b)
    (isPlainNet_forall fun r => isPlainNet_one_ind (hy _) (hrw _) hok fun a b _ => a = b)))) (by simp)
end
end CellLayout

namespace SlotAssignment
variable {𝓛 : CellLayout} {p : SlotAssignment 𝓛} (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (ok : p.IsBalancedSlotAssignment)
include hb ok

lemma localControlCheck_iff (hψ : 𝓛.IsValidPlacement) (g : Bits 𝓛.T) (y : 𝓛.Cy → F) :
    𝓛.LocalControlCheck y 1 (p.raw g) (p.arr g) g ↔ (∀ c k, y (.inr (.inl (c, k))) = p.cellControl c g k) ∧
      (∀ q t, y (.inr (.inr (.inl (q, t)))) = p.key (g, q) t) ∧
      ∀ r, y (.inr (.inr (.inr r))) = ind (p.cellOf (g, .inr (.inl (r, false))) ≠ none) := by
  have tag : ∀ u, p.raw g (.inr (u, none)) = ind (p.cellOf (g, u) ≠ none) := fun u => by
    simp only [raw, Sum.elim_inr]
    rcases p.cellOf (g, u) with _ | c <;> simp
  simp only [CellLayout.LocalControlCheck, true_and, raw_eq_key ok, tag]
  exact and_congr_left' (forall_congr' fun c => p.rule_iff (carries_itemRecord hb ok hψ c g) fun k => y (.inr (.inl (c, k))))

lemma placement_net_forces_moved_records {Θ : (Bits 𝓛.T → 𝓛.StrandWordIndex × Fin 𝓛.b ⊕ (𝓛.StrandWordIndex ⊕ 𝓛.StrandWordIndex ⊕ Fin 𝓛.Rm) × 𝓛.Rec → F) → WeightRing}
    (hΘ : ∀ x, (∀ γ : Fin (𝓛.H + 1),
      #{o : Bits 𝓛.T × 𝓛.StrandWordIndex | nv (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T) →
      (∀ o : Bits 𝓛.T × 𝓛.StrandWordIndex, nv (fun t => x o.1 (.inl (o.2, t))) < 𝓛.H + 1) →
      Θ x = ind (∀ g p v, x g (.inr (.inr p, v)) = moved (fun _ => 1) (𝓛.ψ fun o t => x o.1 (.inl (o.2, t)))
        (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)))
    (ar : Bits 𝓛.T → 𝓛.Arr → F) : Θ (fun g => 𝓛.psiIn (p.raw g) (ar g) g) = ind (ar = p.arr) := by
  have key : ∀ (o : Bits 𝓛.T × 𝓛.StrandWordIndex) t, 𝓛.psiIn (p.raw o.1) (ar o.1) o.1 (.inl (o.2, t)) = p.key o t :=
    fun o t => raw_eq_key ok ..
  rw [hΘ _ (by simpa only [key] using card_key_eq_le hb ok) (by simpa only [key] using key_lt hb ok)]
  simp only [key, funext_iff, Prod.forall]
  rfl
end SlotAssignment

lemma CellLayout.card_raw_le_mul_card_control (𝓛 : CellLayout) (h6 : 𝓛.b ≤ 𝓛.T) : card 𝓛.Raw ≤ (𝓛.H + 1) * card 𝓛.CellControlIndex := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
  generalize card 𝓛.Wc = w, card 𝓛.Ls = l, card 𝓛.Sl = s
  have a1 : ((𝓛.H + 1) * 𝓛.π + (𝓛.Rt * 2 + 𝓛.qa)) * (𝓛.b + 1) ≤
      (𝓛.H + 1) * (𝓛.π + (𝓛.Rm + (𝓛.Rt * 2 + 𝓛.qa))) * (2 + (𝓛.T + 𝓛.T)) :=
    Nat.mul_le_mul (by nlinarith [Nat.zero_le (𝓛.H * (𝓛.Rm + (𝓛.Rt * 2 + 𝓛.qa)))]) (by omega)
  nlinarith [Nat.zero_le ((𝓛.H + 1) * w * s)]
lemma CellLayout.ports_add_tags_le_card_control (𝓛 : CellLayout) : 𝓛.Rm + 𝓛.Rt ≤ card 𝓛.CellControlIndex := by
  have : card 𝓛.CellPairCheckItem * 1 ≤ card 𝓛.CellPairCheckItem * card (Bool ⊕ 𝓛.LayoutTagIndex) := Nat.mul_le_mul_left _ Fintype.card_pos
  have : 𝓛.Rm + 𝓛.Rt ≤ card 𝓛.CellPairCheckItem := by simp; omega
  rw [Fintype.card_sum, Fintype.card_prod 𝓛.CellPairCheckItem]; omega

lemma CellLayout.cell_control_net_sizes_le {𝓛 : CellLayout} {x c : ℕ} (h5 : 10 ^ 8 ≤ 𝓛.T) (h6 : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.CellControlIndex + 1) + (c + 1) * (card 𝓛.StrandWordIndex + 1)) * 𝓛.T ^ 5 ≤ x) :
    card (Fin 𝓛.k₀) + card (Option 𝓛.Raw) < x ∧ card 𝓛.Arr ≤ x ∧
      c * card 𝓛.StrandWordIndex * (card 𝓛.Rec + (𝓛.T + 1) ^ 4) ≤ x ∧
      1 + ((𝓛.H + 1) * (card 𝓛.CellControlIndex * (10 * 𝓛.b + 5)) + (card 𝓛.StrandWordIndex * 𝓛.b + 𝓛.Rt)) ≤ x := by
  have raw := 𝓛.card_raw_le_mul_card_control h6
  have auxiliaryFunction₃ : 𝓛.Rm + 𝓛.Rt ≤ (𝓛.H + 1) * card 𝓛.CellControlIndex := 𝓛.ports_add_tags_le_card_control.trans (Nat.le_mul_of_pos_left _ 𝓛.H.succ_pos)
  have rec' : card 𝓛.Rec ≤ 4 * 𝓛.T := by simp; omega
  have arr : card 𝓛.Arr = (card 𝓛.StrandWordIndex + 𝓛.Rm) * card 𝓛.Rec := by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  have p4 : (𝓛.T + 1) ^ 4 ≤ 16 * 𝓛.T ^ 4 :=
    (Nat.pow_le_pow_left (by omega : _ ≤ 2 * 𝓛.T) 4).trans (by rw [mul_pow]; rfl)
  have p1 : 𝓛.T ≤ 𝓛.T ^ 4 := Nat.le_self_pow four_ne_zero _
  have p5 : 20 * 𝓛.T ^ 4 ≤ 𝓛.T ^ 5 := by rw [pow_succ' _ 4]; exact Nat.mul_le_mul_right _ (by omega)
  have all : ∀ a e, a ≤ 𝓛.k₀ + (𝓛.H + 1) * card 𝓛.CellControlIndex + c * card 𝓛.StrandWordIndex + card 𝓛.StrandWordIndex + 2 → e ≤ 20 * 𝓛.T ^ 4 → a * e ≤ x :=
    fun a e ha he => (Nat.mul_le_mul (ha.trans (by rw [mul_add, add_mul c, mul_add]; omega)) (he.trans p5)).trans h7
  rw [Fintype.card_fin, Fintype.card_option, arr, ← mul_assoc]
  refine ⟨(mul_one _).ge.trans (all _ _ (by omega) (by omega)), all _ _ (by omega) (by omega),
    all _ _ (by omega) (by omega), le_trans ?_ (all ((𝓛.H + 1) * card 𝓛.CellControlIndex + card 𝓛.StrandWordIndex + 1) (10 * 𝓛.b + 6)
      (by omega) (by omega))⟩
  generalize (𝓛.H + 1) * card 𝓛.CellControlIndex = n, card 𝓛.StrandWordIndex = w at *
  nlinarith [Nat.zero_le (w * 𝓛.b)]

theorem exists_coverNet_cell_control_aux {𝓛 : CellLayout} {x c : ℕ} (hψ : 𝓛.IsValidPlacement) (hn : 𝓛.PsiNet c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T)
    (h6 : 𝓛.b ≤ 𝓛.T) (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.CellControlIndex + 1) + (c + 1) * (card 𝓛.StrandWordIndex + 1)) * 𝓛.T ^ 5 ≤ x)
    (h8 : x ≤ 2 ^ 𝓛.T) : HasAdviceCoverNet (10 * x * 𝓛.T ^ 4) (2 * x * 𝓛.T ^ 2) fun (P : Prog 𝓛 x) (y : Bits 𝓛.T → 𝓛.Cy → F) =>
      ind (P.good (fun g k => y g (.inl k)) ∧ ∀ g,
        (∀ c k, y g (.inr (.inl (c, k))) = (P.plan fun g k => y g (.inl k)).cellControl c g k) ∧
        (∀ q t, y g (.inr (.inr (.inl (q, t)))) = (P.plan fun g k => y g (.inl k)).key (g, q) t) ∧
        ∀ r, y g (.inr (.inr (.inr r))) =
          ind ((P.plan fun g k => y g (.inl k)).cellOf (g, .inr (.inl (r, false))) ≠ none)) := by
  obtain ⟨s1, s2, s3, s4⟩ := CellLayout.cell_control_net_sizes_le h5 h6 h7
  obtain ⟨Θ, hΘ, eΘ⟩ := hn 𝓛.Rec
  have hrw : ∀ k, Lit fun z : 𝓛.ExtendedControlNetVariable → F => z (.inl (.inl (.inr (some k)))) := fun _ => Lit.var _
  have har : ∀ k, Lit fun z : 𝓛.ExtendedControlNetVariable → F => z (.inl (.inr k)) := fun _ => Lit.var _
  have had : ∀ k, Lit fun z : 𝓛.ExtendedControlNetVariable → F => z (.inr k) := fun _ => Lit.var _
  have loc := HasAdviceCoverNet.loc (T := 𝓛.T) (I := Prog 𝓛 x) (isPlainNet_mono (CellLayout.plainNet_localControlCheck (y := fun z k => z (.inl (.inl (.inl k))))
    (fun _ => Lit.var _) (Lit.var (.inl (.inl (.inr none)))) hrw har had) s4)
  have psi := (HasAdviceCoverNet.of (I := Prog 𝓛 x) (rc.mono hΘ s3)).comp _ (CellLayout.literal_psiIn hrw har had)
  refine (HasAdviceCoverNet.fn h5 ((psi.mul loc).pin fun _ g => g).sum Sum.inl _ (fun P => P.fn) s1 h8).mono ?_ ?_ fun P y => ?_
  · have : x * 1 ≤ x * 𝓛.T ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    rw [mul_assoc]; omega
  · have : 1 * 𝓛.T ≤ x * 𝓛.T ^ 2 := Nat.mul_le_mul (by omega) (Nat.le_self_pow two_ne_zero _)
    rw [mul_assoc, Fintype.card_fin]; omega
  simp only [Sum.elim_inl, Sum.elim_inr, prod_ind, Option.elim]
  by_cases hg : P.good fun g k => y g (.inl k)
  · simp only [hg, ind_true, one_mul, SlotAssignment.placement_net_forces_moved_records hb (P.ok _ hg) eΘ, sum_ind', SlotAssignment.localControlCheck_iff hb (P.ok _ hg) hψ,
      true_and]
  · simp only [hg, ind_false, zero_mul, false_and]
    exact sum_eq_zero fun ar _ => by rw [ind_neg fun h => zero_ne_one (h 0).1, mul_zero]

end
end AbcFoundations.Diagonal
