module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.Transfer.GreedyMatching

@[expose] public section

namespace AbcFoundations.Diagonal.Transfer
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J Kt L : Type} [Fintype J] [Fintype Kt] [Fintype L] {t n : ℕ} (g : ℕ → Equiv.Perm J) (D : ℕ)
  (e₄ : Kt ↪ Fin t) (e₅ : Fin n ↪ Fin t)

def arity (D : ℕ) : ℕ := (D + 1) * (2 * 6 ^ D + 2 * 6 ^ D) + (D + 1) + 5

abbrev View (D : ℕ) := ((Fin (D + 1) → Prop) × (Fin (D + 1) → F)) × (Bool → Prop) × F × F

lemma pc_of_node_view {κ : Type} (ρ : J × (Bool ⊕ Kt) → κ) (o : κ) (y : J) {v : (κ → F) → J → F} {u : (κ → F) → F}
    (hv : ∀ j, Lit (v · j)) (hu : Lit u) (ψ : View D → F) : IsPlainNet (8 * 2 ^ arity D) fun z => ind (z o =
      ψ ((hl g (ty fun p => z (ρ p)) D y, fun s => v z ((mv g D s)⁻¹ y)), ty (fun p => z (ρ p)) y, v z y, u z)) := by
  have l : ∀ {f : (κ → F) → F}, Lit f → Dep 1 f := fun ⟨i, φ, h⟩ => funext h ▸ Dep.one i φ
  have t : ∀ j, Dep 2 fun z : κ → F => ty (fun p => z (ρ p)) j := fun j => (Dep.var _).two (.var _) fun a b t =>
    a = 1 ∧ (b = 1 ↔ t = true)
  have f := fun (s : Fin (D + 1)) j => (dep_fr g t s j).mono
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) s.is_le))
  have hold := dep_pi fun s => (f s ((mv g D s)⁻¹ y)).two (f s y) fun a b =>
    a.1 false ∧ a.2 ∧ b.2 ∧ (s.1 ≠ D → b.1 true)
  have view := (hold.two (dep_pi fun s => l (hv ((mv g D s)⁻¹ y))) Prod.mk).two
    ((t y).two ((l (hv y)).two (l hu) Prod.mk) Prod.mk) fun a b => ψ (a, b)
  exact plainNet_of_dep (((Dep.var o).two view fun a b => ind (a = b)).mono (by simp [arity]; omega))

def View.fs {D : ℕ} (b : Bool) (p : View D) : Prop := cond b (p.1.1 (.last D)) (p.2.1 true ∧ ¬ ∃ s, p.1.1 s)
def View.ld {D : ℕ} (b : Bool) (p : View D) : F := cond b (ind (p.2.1 true) * p.2.2.1) (sel p.1.1 p.1.2)

variable {ι : Type} [Nonempty ι] (ρ : J × (Bool ⊕ Kt) → ι) (ρ' : J × L → ι)

lemma fn_fs : Fn (card (Bool × J) * (8 * 2 ^ arity D))
    fun (z : ι → F) (p : Bool × J) => ind (fs g D (fun p => z (ρ p)) p.1 p.2) := by
  let _ := Val.nil
  exact plainNet_congr (isPlainNet_forall fun p : Bool × J => pc_of_node_view g D (fun p => .inl (ρ p)) (.inr p) p.2 (fun _ => .const 0)
    (.const 0) fun u => ind (u.fs p.1)) fun z => ind_congr funext_iff

lemma tableFree_counters (hk : card J < 2 ^ n) (r : Bool × J → ι) : Fn (card Bool * ((card J + 1) * (6 * n + 1)))
    fun (z : ι → F) (p : Bool × Fin (card J + 1) × Fin n) => vn n (ct (fun j => z (r (p.1, j)) = 1) p.2.1) p.2.2 := by
  let _ := Val.nil
  refine plainNet_congr (isPlainNet_forall fun b => plainNet_running_counts (act := fun z j => z (.inl (r (b, j))))
    (r := fun z t i => z (.inr (b, t, i))) (fun _ => .var _) fun _ _ => .var _) fun z => ind_congr ?_
  simp only [funext_iff, Prod.forall]
  exact forall₂_congr fun b t => ⟨fun h => by rw [funext h]; exact nv_vn_of_lt_two_pow ((card_le_univ _).trans_lt hk),
    fun h => congrFun (eq_vn_of_nv_eq h)⟩

def legs (c : J × (Bool ⊕ Kt) → F) (ν : Bool → J → Fin n → F) (z : J × L → F) (j : J) : NodeLeg (t + 1) L → F :=
  Sum.elim (cc g D e₄ e₅ c ν j) fun p => ld g D c (fun y => z (y, p.2)) p.1 j

lemma fn_legs (r : Bool → J → Fin n → ι) : Fn (card (J × NodeLeg (t + 1) L) * (8 * 2 ^ arity D))
    fun (z : ι → F) (p : J × NodeLeg (t + 1) L) =>
      legs g D e₄ e₅ (fun p => z (ρ p)) (fun b y i => z (r b y i)) (fun p => z (ρ' p)) p.1 p.2 := by
  let _ := Val.nil
  let κ := ι ⊕ J × NodeLeg (t + 1) L
  refine plainNet_congr (isPlainNet_forall ?_) fun z => ind_congr funext_iff
  rintro ⟨y, (_ | ⟨b, i⟩) | i⟩
  · exact pc_of_node_view g D (κ := κ) (fun p => .inl (ρ p)) _ y (fun _ => .const 0) (.const 0)
      fun u => ind (u.2.1 true ∨ u.fs true)
  · refine i.cases (pc_of_node_view g D (κ := κ) (fun p => .inl (ρ p)) _ y (fun _ => .const 0) (.const 0)
      fun u => ind (u.fs b)) fun j => ?_
    exact pc_of_node_view g D (κ := κ) (fun p => .inl (ρ p)) _ y
      (fun y => lit_extend₂ e₄ (fun i => Sum.inl (ρ (y, .inr i))) j) (lit_extend₂ e₅ (fun i => Sum.inl (r b y i)) j)
      fun u => if u.fs b then u.2.2.2 else u.ld b
  · exact pc_of_node_view g D (κ := κ) (fun p => .inl (ρ p)) _ y (fun y => .var (.inl (ρ' (y, i.2)))) (.const 0)
      (View.ld i.1)

lemma net_comp_legs [Nonempty J] (hk : card J < 2 ^ n) {s : ℕ} {Φ : (ι ⊕ J × NodeLeg (t + 1) L → F) → WeightRing} (h : IsPlainNet s Φ) :
    IsPlainNet (card J * (50 * 2 ^ arity D * (n + card (NodeLeg (t + 1) L) + 1)) + s) fun z : ι → F => Φ (Sum.elim z fun p =>
      legs g D e₄ e₅ (fun p => z (ρ p)) (rn g D (fun p => z (ρ p)) n) (fun p => z (ρ' p)) p.1 p.2) := by
  have f := (fn_fs g D ρ).use ((tableFree_counters hk Sum.inr).use
    ((fn_legs g D e₄ e₅ (fun p => .inl (.inl (ρ p))) (fun p => .inl (.inl (ρ' p)))
      fun b y i => .inr (b, (Fintype.equivFin J y).castSucc, i)).use
      (plainNet_rename h (Sum.map (fun i => .inl (.inl i)) id))))
  refine isPlainNet_mono (plainNet_congr f fun z => congrArg Φ ?_) ?_
  · ext (i | i)
    · rfl
    · simp only [Sum.map_inr, id, Sum.elim_inl, Sum.elim_inr, ind_eq_one]; congr!
  · have n0 : 1 ≤ card J := Fintype.card_pos
    have l2 : 1 ≤ 2 ^ arity D := Nat.one_le_two_pow
    simp only [Fintype.card_prod J, Fintype.card_prod Bool, Fintype.card_prod (Fin _), Fintype.card_fin,
      Fintype.card_bool]
    clear f h
    generalize card J = N, 2 ^ arity D = a, card (NodeLeg (t + 1) L) = l at *
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le n0
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le l2
    ring_nf
    omega

end
end AbcFoundations.Diagonal.Transfer
