module

public import AbcConjecture.Foundations.DiagonalArgument.Splitting.CrossingRouterGadget.RouterCodes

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

variable {H G Bl Nm L Y P : Type} [Fintype H] [Fintype G] [Fintype Bl] [Fintype Nm] [Fintype L] [Fintype Y]
  [Fintype P] {κ : ℕ}

def inc (fl : G → Equiv.Perm H) (v : H) (p : Bool × G) : H × G := (cond p.1 ((fl p.2)⁻¹ v) v, p.2)

structure Tabs (H G Nm L Y : Type) where
  Td : ((BlockStateFlag ⊕ Nm) ⊕ H × L → F) → WeightRing
  VertexTable₂ : H → ((BlockStateFlag ⊕ Nm) ⊕ L ⊕ (Bool × G) × Y → F) → WeightRing
  good : ∀ c y, c fail ≠ 1 → Td (Sum.elim c y) = 1

variable (T : Tabs H G Nm L Y) (fl : G → Equiv.Perm H)

def Tabs.blk (c : BlockStateFlag ⊕ Nm → F) (x : H × L → F) (u : (H × G) × Y → F) : WeightRing :=
  T.Td (Sum.elim c x) * ∏ v, T.VertexTable₂ v (Sum.elim c (Sum.elim (fun l => x (v, l)) fun p => u (inc fl v p.1, p.2)))
def Tabs.net (κ : ℕ) (s : UseState) (X : Bl → H × L → F) : WeightRing :=
  ∑ c : Bl → BlockStateFlag ⊕ Nm → F, ind (AllowedCodes κ s c) * ∏ b, ∑ u, T.blk fl (c b) (X b) u

def Tabs.dig (c : Bl → BlockStateFlag ⊕ Nm → F) (sl : Fin (2 * κ) → H × L → F) : WeightRing :=
  ∑ y : Bl × H × L → F, ind ((∀ q : Bl × H × L, c q.1 fail ≠ 1 → y q = 0) ∧
    ∀ i : Fin (2 * κ), sl i = pack (fun b => c b fail = 1) (fun b p => y (b, p)) i) *
      ∏ b, T.Td (Sum.elim (c b) fun p => y (b, p))

lemma Tabs.digit_pack {c : Bl → BlockStateFlag ⊕ Nm → F} (h : AllowedCodes κ none c) (X : Bl → H × L → F) :
    T.dig (κ := κ) c (fun i => pack (fun b => c b fail = 1) X i) = ∏ b, T.Td (Sum.elim (c b) (X b)) := by
  let := Val.nil
  let y₀ : Bl × H × L → F := fun q => if c q.1 fail = 1 then X q.1 q.2 else 0
  have key : ∀ y : Bl × H × L → F, ((∀ q : Bl × H × L, c q.1 fail ≠ 1 → y q = 0) ∧ ∀ i : Fin (2 * κ),
      pack (fun b => c b fail = 1) X i = pack (fun b => c b fail = 1) (fun b p => y (b, p)) i) ↔ y = y₀ := by
    refine fun y => ⟨fun ⟨h1, h2⟩ => funext fun q => ?_, ?_⟩
    · by_cases hq : c q.1 fail = 1
      · have hlt : rk (fun b => c b fail = 1) q.1 < 2 * κ :=
          (rk_lt (S := fun b => c b fail = 1) hq).trans_le (by convert h.fail_le)
        have := h2 ⟨_, hlt⟩
        rw [pack_rk (S := fun b => c b fail = 1) hq, pack_rk (S := fun b => c b fail = 1) hq] at this
        simp only [y₀, hq, ite_true, this]
      · simp only [y₀, hq, ite_false, h1 q hq]
    · rintro rfl
      refine ⟨fun q hq => ite_eq_right hq, fun i => ?_⟩
      unfold pack
      split_ifs with q
      · exact funext fun p => (ite_eq_left q.choose_spec.1).symm
      · rfl
  simp only [Tabs.dig, key, sum_ind']
  refine prod_congr rfl fun b _ => ?_
  by_cases hb : c b fail = 1
  · simp only [y₀, hb, ite_true]
  · rw [T.good _ _ hb, T.good _ _ hb]

abbrev BroadcastWordLayout (κ : ℕ) (H Bl Nm L P : Type) := Bl × (BlockStateFlag ⊕ Nm) ⊕ Fin (2 * κ) × H × L ↪ P

variable (e : BroadcastWordLayout κ H Bl Nm L P)
def Tabs.root (Θ : P → F) : WeightRing :=
  ind (∀ p, (¬ ∃ a, e a = p) → Θ p = 0) * (ind (AllowedCodes κ none fun b k => Θ (e (.inl (b, k)))) *
    T.dig (fun b k => Θ (e (.inl (b, k)))) fun i p => Θ (e (.inr (i, p))))
def Tabs.node (v : H) (Θ : P → F) (x : Bl → L → F) (w : Bl → (Bool × G) × Y → F) : WeightRing :=
  ind (∀ i : Fin (2 * κ), (fun l => Θ (e (.inr (i, v, l)))) = pack (fun b => Θ (e (.inl (b, fail))) = 1) x i) *
    ∏ b, T.VertexTable₂ v (Sum.elim (fun k => Θ (e (.inl (b, k)))) (Sum.elim (x b) (w b)))

lemma Tabs.ring (X : Bl → H × L → F) :
    ∑ u : Bl → (H × G) × Y → F, ∑ Θ : P → F, T.root e Θ *
      ∏ v, T.node e v Θ (fun b l => X b (v, l)) (fun b p => u b (inc fl v p.1, p.2)) = T.net fl κ none X := by
  rw [sum_comm]
  let Φ : (Bl × (BlockStateFlag ⊕ Nm) ⊕ Fin (2 * κ) × H × L → F) → WeightRing := fun a =>
    ind (∀ i : Fin (2 * κ), (fun p => a (.inr (i, p))) = pack (fun b => a (.inl (b, fail)) = 1) X i) *
      (ind (AllowedCodes κ none fun b k => a (.inl (b, k))) * T.dig (fun b k => a (.inl (b, k))) (fun i p => a (.inr (i, p))) *
        ∑ u : Bl → (H × G) × Y → F, ∏ b, ∏ v, T.VertexTable₂ v (Sum.elim (fun k => a (.inl (b, k)))
          (Sum.elim (fun l => X b (v, l)) fun p => u b (inc fl v p.1, p.2))))
  have h1 : ∀ Θ : P → F, ∑ u : Bl → (H × G) × Y → F, T.root e Θ *
      ∏ v, T.node e v Θ (fun b l => X b (v, l)) (fun b p => u b (inc fl v p.1, p.2)) =
      ind (∀ p, (¬ ∃ a, e a = p) → Θ p = 0) * Φ fun a => Θ (e a) := fun Θ => by
    simp only [Tabs.root, Tabs.node, Φ, prod_mul_distrib, prod_ind, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [prod_comm, ind_congr (p := ∀ (v : H) (i : Fin (2 * κ)), _) (q := ∀ i : Fin (2 * κ),
      (fun p => Θ (e (.inr (i, p)))) = pack (fun b => Θ (e (.inl (b, fail))) = 1) X i)]
    · ring
    · have pa : ∀ (S : Bl → Prop) i v l, pack S (fun b l => X b (v, l)) i l = pack S X i (v, l) := fun S i v l => by
        unfold pack; split_ifs <;> rfl
      simp only [funext_iff, Prod.forall, pa]
      exact forall_comm
  simp only [h1]
  rw [sum_place 0 e e.injective Φ, sum_sum_pi, Tabs.net, ← sum_curry]
  refine sum_congr rfl fun c _ => ?_
  simp only [Φ, Sum.elim_inl, Sum.elim_inr]
  rw [sum_curry fun sl : Fin (2 * κ) → H × L → F => ind (∀ i : Fin (2 * κ), sl i =
    pack (fun b => c (b, fail) = 1) X i) * (ind (AllowedCodes κ none fun b k => c (b, k)) * T.dig (fun b k => c (b, k)) sl * _)]
  simp only [← funext_iff (g := fun i : Fin (2 * κ) => pack (fun b => c (b, fail) = 1) X i), sum_ind']
  by_cases hc : AllowedCodes κ none fun b k => c (b, k)
  · rw [T.digit_pack hc, mul_assoc, sum_pi_prod fun b (u : (H × G) × Y → F) => ∏ v, T.VertexTable₂ v
      (Sum.elim (fun k => c (b, k)) (Sum.elim (fun l => X b (v, l)) fun p => u (inc fl v p.1, p.2))),
      ← prod_mul_distrib]
    simp only [Tabs.blk, mul_sum]
  · simp only [ind_neg hc, zero_mul]

def Conn (fl : G → Equiv.Perm H) : Prop := ∀ Q : H → Prop, (∀ v i, Q (fl i v) ↔ Q v) → ∀ v v', Q v → Q v'

lemma sum_cast {Z : Type} [Fintype Z] [Nonempty H] {fl : G → Equiv.Perm H} (h : Conn fl) (i₀ : G) (f : H → Z → WeightRing) :
    ∑ θ : H × G → Z, ∏ v, (ind (∀ p, θ (inc fl v p) = θ (inc fl v (false, i₀))) * f v (θ (inc fl v (false, i₀)))) =
      ∑ y, ∏ v, f v y := by
  obtain ⟨v₀⟩ := ‹Nonempty H›
  refine (Fintype.sum_of_injective (fun (y : Z) (_ : H × G) => y) (fun a b e => congrFun e (v₀, i₀)) _ _
    (fun θ hθ => ?_) fun y => by simp).symm
  by_contra hne
  have h1 : ∀ v p, θ (inc fl v p) = θ (v, i₀) := fun v =>
    ind_ne (left_ne_zero_of_mul fun h0 => hne (prod_eq_zero (mem_univ v) h0))
  have h2 : ∀ v, θ (v, i₀) = θ (v₀, i₀) := fun v => by
    refine h (fun v => θ (v, i₀) = θ (v₀, i₀)) (fun v i => ?_) v₀ v rfl
    have := h1 (fl i v) (true, i)
    simp only [inc, cond, Equiv.Perm.coe_inv, Equiv.symm_apply_apply] at this
    rw [← this, ← h1 v (false, i)]; rfl
  exact hθ ⟨θ (v₀, i₀), funext fun q => ((h1 q.1 (false, q.2)).trans (h2 q.1)).symm⟩

end
end AbcFoundations.Diagonal.WordRouter
