module

public import AbcConjecture.Foundations.DiagonalArgument.Splitting.CrossingRouterGadget.RouterBlockNet

@[expose] public section

namespace AbcFoundations.Diagonal.WordRouter
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable [Val] {H G Bl Nm L Y P ι : Type} [Fintype H] [Fintype G] [Fintype Bl] [Fintype Nm] [Fintype L] [Fintype Y]
  [Fintype P] [Nonempty ι] {κ σ R : ℕ}

structure Fit (H G Bl Nm L Y : Type) [Fintype H] [Fintype G] [Fintype Bl] [Fintype Nm] [Fintype L] [Fintype Y]
    (κ σ R : ℕ) : Prop where
  pos : 0 < card Bl
  slots : 2 * κ ≤ card Bl
  log : 2 * card Bl ≤ 2 ^ σ
  bits : card (BlockStateFlag ⊕ Nm) + card (H × L) + card L + card ((H × G) × Y) + card H + 1 ≤ R

def unit (m R σ : ℕ) : ℕ := m * (R + σ + 1) * (σ + 1) ^ 2

omit [Val] in
lemma le_unit (m R σ : ℕ) : m * R + m * (σ + 1) ≤ unit m R σ := by
  rw [unit, ← mul_add, add_assoc]
  exact Nat.le_mul_of_pos_right _ (by positivity)

variable {T : Tabs H G Nm L Y} (hd : IsPlainNet 1 T.Td) (hv : ∀ v, IsPlainNet 1 (T.VertexTable₂ v)) (hF : Fit H G Bl Nm L Y κ σ R)
include hF

lemma pc_ind_allowedCount_unit {c : (ι → F) → Bl → BlockStateFlag ⊕ Nm → F} (hc : ∀ j k, Lit (c · j k)) (s : UseState) :
    IsPlainNet (400 * unit (card Bl) R σ) fun x => ind (AllowedCodes κ s (c x)) := by
  refine isPlainNet_mono (pc_ind_allowedCount (w := σ) hc (by have := hF.log; have := hF.pos; omega) s) ?_
  have := le_unit (card Bl) R σ
  have := Nat.mul_le_mul_right (σ + 1) (show card Bl + 1 ≤ 2 * card Bl by have := hF.pos; omega)
  nlinarith [Nat.zero_le (card Bl * R)]

lemma pc_ind_eq_pack {K : Type} [Fintype K] (hK : card K ≤ R) {act : (ι → F) → Bl → F} {val : (ι → F) → Bl → K → F}
    {out : (ι → F) → Fin (2 * κ) → K → F} (ha : ∀ j, Lit (act · j)) (h1 : ∀ j k, Lit (val · j k))
    (h2 : ∀ j k, Lit (out · j k)) : IsPlainNet (200000 * unit (card Bl) R σ) fun x =>
      ind (∀ i : Fin (2 * κ), out x i = pack (act x · = 1) (val x) i) := by
  have := hF.slots
  refine isPlainNet_mono (pack_plainNet ι Bl K σ (2 * κ) act val out (by have := hF.log; omega) ha h1 h2) ?_
  calc _ ≤ 10 ^ 5 * (2 * card Bl) * (R + σ + 1) * (σ + 1) ^ 2 := by gcongr; omega
    _ = _ := by rw [unit]; ring

include hd in
lemma pc_dig_unit {c : (ι → F) → Bl → BlockStateFlag ⊕ Nm → F} {sl : (ι → F) → Fin (2 * κ) → H × L → F} (hc : ∀ j k, Lit (c · j k))
    (hs : ∀ j k, Lit (sl · j k)) : IsPlainNet (200003 * unit (card Bl) R σ) fun x => T.dig (c x) (sl x) := by
  have hb := hF.bits
  have w : ∀ t, Lit fun x : ι ⊕ Bl × H × L → F => x (.inr t) := fun t => Lit.var _
  refine isPlainNet_mono (isPlainNet_sum (B := Bl × H × L) ((plainNet_and
    (isPlainNet_forall fun q : Bl × H × L => isPlainNet_one_ind ((hc q.1 fail).ren Sum.inl) (w q) (w q) fun a b _ => a ≠ 1 → b = 0)
    (pc_ind_eq_pack hF (K := H × L) (by omega) (fun j => (hc j fail).ren Sum.inl) (fun j k => w (j, k))
      fun j k => (hs j k).ren Sum.inl)).mul (isPlainNet_prod fun b : Bl => hd.comp
        (g := fun x => Sum.elim (c (fun i => x (.inl i)) b) fun p => x (.inr (b, p))) ?_))) ?_
  · rintro (k | k); exacts [(hc b k).ren Sum.inl, w _]
  · have := le_unit (card Bl) R σ
    have := Nat.mul_le_mul_left (card Bl) (show card (H × L) ≤ R by omega)
    have := Nat.mul_le_mul_left (card Bl) (show 1 ≤ R by omega)
    rw [Fintype.card_prod Bl]
    omega

include hd in
lemma pc_root_unit (e : BroadcastWordLayout κ H Bl Nm L P) {Θ : (ι → F) → P → F} (hΘ : ∀ p, Lit (Θ · p)) :
    IsPlainNet (card P + 200403 * unit (card Bl) R σ) fun x => T.root e (Θ x) :=
  isPlainNet_mono ((isPlainNet_forall fun p : P => isPlainNet_one_ind (hΘ p) (hΘ p) (hΘ p) fun a _ _ => (¬ ∃ a, e a = p) → a = 0).mul
    ((pc_ind_allowedCount_unit hF (fun _ _ => hΘ _) none).mul (pc_dig_unit hd hF (fun _ _ => hΘ _) fun _ _ => hΘ _))) (by omega)

include hv in
lemma isPlainNet_router_node (e : BroadcastWordLayout κ H Bl Nm L P) (v : H) {Θ : (ι → F) → P → F} {x : (ι → F) → Bl → L → F}
    {w : (ι → F) → Bl → (Bool × G) × Y → F} (hΘ : ∀ p, Lit (Θ · p)) (hx : ∀ b l, Lit (x · b l))
    (hw : ∀ b l, Lit (w · b l)) : IsPlainNet (200001 * unit (card Bl) R σ) fun a => T.node e v (Θ a) (x a) (w a) := by
  have hb := hF.bits
  refine isPlainNet_mono ((pc_ind_eq_pack hF (K := L) (by omega) (fun j => hΘ _) hx fun j k => hΘ _).mul
    (isPlainNet_prod fun b : Bl => (hv v).comp
      (g := fun a => Sum.elim (fun k => Θ a (e (.inl (b, k)))) (Sum.elim (x a b) (w a b))) ?_)) ?_
  · rintro (k | k | k); exacts [hΘ _, hx _ _, hw _ _]
  · have := le_unit (card Bl) R σ
    have := Nat.mul_le_mul_left (card Bl) (show 1 ≤ R by omega)
    omega

omit hF in
include hd hv in
lemma pc_sum_block (fl : G → Equiv.Perm H) {c : (ι → F) → BlockStateFlag ⊕ Nm → F} {x : (ι → F) → H × L → F} (hc : ∀ k, Lit (c · k))
    (hx : ∀ k, Lit (x · k)) : IsPlainNet (card ((H × G) × Y) + (1 + card H * 1)) fun a => ∑ u, T.blk fl (c a) (x a) u := by
  refine isPlainNet_sum (B := (H × G) × Y) ((hd.comp
    (g := fun a => Sum.elim (c fun i => a (.inl i)) (x fun i => a (.inl i))) ?_).mul (isPlainNet_prod fun v : H => (hv v).comp
      (g := fun a => Sum.elim (c fun i => a (.inl i)) (Sum.elim (fun l => x (fun i => a (.inl i)) (v, l))
        fun p => a (.inr (inc fl v p.1, p.2)))) ?_))
  · rintro (k | k); exacts [(hc k).ren Sum.inl, (hx k).ren Sum.inl]
  · rintro (k | k | k); exacts [(hc k).ren Sum.inl, (hx _).ren Sum.inl, Lit.var _]

include hd hv in
lemma isPlainNet_router_net (fl : G → Equiv.Perm H) (s : UseState) {X : (ι → F) → Bl → H × L → F} (hX : ∀ b k, Lit (X · b k)) :
    IsPlainNet (402 * unit (card Bl) R σ) fun a => T.net fl κ s (X a) := by
  have hb := hF.bits
  have w : ∀ t, Lit fun x : ι ⊕ Bl × (BlockStateFlag ⊕ Nm) → F => x (.inr t) := fun t => Lit.var _
  refine (isPlainNet_sum (B := Bl × (BlockStateFlag ⊕ Nm)) ((pc_ind_allowedCount_unit hF (fun j k => w (j, k)) s).mul
    (isPlainNet_prod fun b : Bl => pc_sum_block hd hv fl (fun k => w (b, k)) fun k => (hX b k).ren Sum.inl))).mono ?_ fun a => ?_
  · have := le_unit (card Bl) R σ
    have := Nat.mul_le_mul_left (card Bl) (show card (BlockStateFlag ⊕ Nm) ≤ R by omega)
    have := Nat.mul_le_mul_left (card Bl) (show card ((H × G) × Y) + (1 + card H * 1) ≤ R by omega)
    rw [Fintype.card_prod Bl]
    omega
  · rw [Tabs.net, ← sum_curry]; rfl

end
end AbcFoundations.Diagonal.WordRouter
