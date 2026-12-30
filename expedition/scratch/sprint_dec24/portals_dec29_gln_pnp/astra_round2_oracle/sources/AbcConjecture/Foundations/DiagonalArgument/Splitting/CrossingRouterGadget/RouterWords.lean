module

public import AbcConjecture.Foundations.DiagonalArgument.Splitting.CrossingRouterGadget.RouterSizes
public import AbcConjecture.Foundations.DiagonalArgument.Splitting.Defs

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

variable {H G Bl Nm N : Type} [Fintype H] [Fintype G] [Fintype Bl] [Fintype Nm] [Fintype N] {κ σ R l β ld r : ℕ}
  (T : Tabs H G Nm ((Bool × Fin β) × N) (Fin ld × N)) (fl : G → Equiv.Perm H) (ε : Bl × N ≃ Bits l) (v₀ : H) (i₀ : G)
  (e : BroadcastWordLayout κ H Bl Nm ((Bool × Fin β) × N) (Bits l)) (e' : H × Bool × Fin β ≃ Fin r)

def lanes (x : H → Bool × Fin β → BitWord l) (b : Bl) (p : H × (Bool × Fin β) × N) : F := x p.1 p.2.1 (ε (b, p.2.2))

def light (v : H) (a : Bool × Fin β ⊕ (Bool × G) × Fin (ld + 1) → BitWord l) : WeightRing :=
  ind (∀ p, a (.inr (p, 0)) = a (.inr ((false, i₀), 0))) *
    ((if v = v₀ then T.root e (a (.inr ((false, i₀), 0))) else 1) * T.node e v (a (.inr ((false, i₀), 0)))
      (fun b p => a (.inl p.1) (ε (b, p.2))) fun b p => a (.inr (p.1, p.2.1.succ)) (ε (b, p.2.2)))

def heavy (κ : ℕ) (s : UseState) (v : H) (a : Bool × Fin β ⊕ (Bool × G) × Fin r → BitWord l) : WeightRing :=
  ind (∀ p, (fun t => a (.inr (p, t))) = fun t => a (.inr ((false, i₀), t))) *
    (ind (∀ t, a (.inr ((false, i₀), e' (v, t))) = a (.inl t)) *
      if v = v₀ then T.net fl κ s (lanes ε fun u t => a (.inr ((false, i₀), e' (u, t)))) else 1)

def edgeEquiv : ((Bl → (H × G) × Fin ld × N → F) × (H × G → BitWord l)) ≃ (H × G → Fin (ld + 1) → BitWord l) where
  toFun u q := Fin.cons (u.2 q) fun t p => u.1 (ε.symm p).1 (q, t, (ε.symm p).2)
  invFun θ := (fun b p => θ p.1 p.2.1.succ (ε (b, p.2.2)), fun q => θ q 0)
  left_inv u := by simp
  right_inv θ := by
    funext q t
    induction t using Fin.cases <;> simp

variable {fl} in
lemma sum_light (h : Conn fl) (x : H → Bool × Fin β → BitWord l) :
    ∑ θ : H × G → Fin (ld + 1) → BitWord l, ∏ v, light T ε v₀ i₀ e v (Sum.elim (x v) fun q => θ (inc fl v q.1) q.2) =
      T.net fl κ none (lanes ε x) := by
  have : Nonempty H := ⟨v₀⟩
  rw [← (edgeEquiv ε).sum_comp, Fintype.sum_prod_type, ← T.ring fl e]
  refine sum_congr rfl fun u _ => ?_
  simp only [light, edgeEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_succ,
    Equiv.symm_apply_apply]
  rw [sum_cast h i₀ fun v Θ => (if v = v₀ then T.root e Θ else 1) * T.node e v Θ
    (fun b p => x v p.1 (ε (b, p.2))) fun b p => u b (inc fl v p.1, p.2)]
  refine sum_congr rfl fun Θ _ => ?_
  rw [prod_mul_distrib, prod_ite_eq', ite_eq_left (mem_univ _)]
  rfl

variable {fl} in
lemma sum_heavyStateVertex (h : Conn fl) (s : UseState) (x : H → Bool × Fin β → BitWord l) :
    ∑ θ : H × G → Fin r → BitWord l, ∏ v, heavy T fl ε v₀ i₀ e' κ s v (Sum.elim (x v) fun q => θ (inc fl v q.1) q.2) =
      T.net fl κ s (lanes ε x) := by
  have : Nonempty H := ⟨v₀⟩
  simp only [heavy, Sum.elim_inl, Sum.elim_inr]
  rw [sum_cast h i₀ fun v (Θ : Fin r → BitWord l) => ind (∀ t, Θ (e' (v, t)) = x v t) *
    if v = v₀ then T.net fl κ s (lanes ε fun u t => Θ (e' (u, t))) else 1]
  have key : ∀ Θ : Fin r → BitWord l, (∀ v t, Θ (e' (v, t)) = x v t) ↔ Θ = fun k => x (e'.symm k).1 (e'.symm k).2 :=
    fun Θ => ⟨fun H => funext fun k => by rw [← H]; simp, fun H v t => by simp [H]⟩
  simp only [prod_mul_distrib, prod_ind, prod_ite_eq', mem_univ, ite_true, key, sum_ind', Equiv.symm_apply_apply]

variable [Val] {T} (hd : IsPlainNet 1 T.Td) (hv : ∀ v, IsPlainNet 1 (T.VertexTable₂ v))
  (hF : Fit H G Bl Nm ((Bool × Fin β) × N) (Fin ld × N) κ σ R)

lemma isPlainNet_ite_one {ι : Type} {s : ℕ} {Φ : (ι → F) → WeightRing} (h : IsPlainNet s Φ) (p : Prop) [Decidable p] :
    IsPlainNet s fun x => if p then Φ x else 1 := by
  by_cases hp : p <;> simp only [hp, ite_true, ite_false]
  exacts [h, plainNet_one]

include hd hv hF
lemma pw_light_size (v : H) :
    HasWordNet ((2 * card G + 1) * 2 ^ l + 400404 * unit (card Bl) R σ) (light T ε v₀ i₀ e v) := by
  have : Nonempty ((Bool × Fin β ⊕ (Bool × G) × Fin (ld + 1)) × Bits l) := ⟨(.inr ((false, i₀), 0), 0)⟩
  refine isPlainNet_mono ((isPlainNet_forall fun p : Bool × G => isPlainNet_eq (K := Bits l) (fun _ => Lit.var _) fun _ => Lit.var _).mul
    ((isPlainNet_ite_one (pc_root_unit hd hF e fun _ => Lit.var _) _).mul
      (isPlainNet_router_node hv hF e v (fun _ => Lit.var _) (fun _ _ => Lit.var _) fun _ _ => Lit.var _))) (le_of_eq ?_)
  simp
  ring

lemma pw_heavy_size (t₀ : Fin β) (s : UseState) (v : H) :
    HasWordNet ((2 * card G * r + 2 * β) * 2 ^ l + 402 * unit (card Bl) R σ) (heavy T fl ε v₀ i₀ e' κ s v) := by
  have : Nonempty ((Bool × Fin β ⊕ (Bool × G) × Fin r) × Bits l) := ⟨(.inl (false, t₀), 0)⟩
  refine ((isPlainNet_forall fun p : Bool × G => isPlainNet_forall fun t : Fin r => isPlainNet_eq (K := Bits l)
      (fun k => Lit.var (Sum.inr (p, t), k)) fun k => Lit.var (Sum.inr ((false, i₀), t), k)).mul
    ((isPlainNet_forall fun t : Bool × Fin β => isPlainNet_eq (K := Bits l) (fun k => Lit.var (Sum.inr ((false, i₀), e' (v, t)), k))
      fun k => Lit.var (Sum.inl t, k)).mul (isPlainNet_ite_one (isPlainNet_router_net hd hv hF fl s (X := fun a => lanes ε fun u t k =>
        a (Sum.inr ((false, i₀), e' (u, t)), k)) fun _ _ => Lit.var _) (v = v₀)))).mono (le_of_eq ?_) fun a => ?_
  · simp
    ring
  · simp only [heavy, funext_iff (β := fun _ : Fin r => BitWord l)]

include ε v₀ i₀ e in
lemma router_on_words {fl} (h : Conn fl) (hβ : 0 < β) : ∃ A : Splitting.RouterTable (BitWord l) H G β ld,
    (∀ (x : H → Bool × Fin β → BitWord l) s, ∑ θ : H × G → Fin (Splitting.routerLoad (card H) β ld s) → BitWord l,
      ∏ v, A s v (Sum.elim (x v) fun q => θ (inc fl v q.1) q.2) = T.net fl κ s (lanes ε x)) ∧
    ∀ s v, HasWordNet ((2 * card G * (2 * β * card H + 1) + 2 * β + 1) * 2 ^ l + 400404 * unit (card Bl) R σ) (A s v) := by
  let e' : H × Bool × Fin β ≃ Fin (2 * β * card H) := Fintype.equivFinOfCardEq (by simp; ring)
  refine ⟨fun s => match s with
    | none => light T ε v₀ i₀ e
    | some c => heavy T fl ε v₀ i₀ e' κ (some c), ?_, ?_⟩
  · rintro x (_ | c)
    exacts [sum_light T ε v₀ i₀ e h x, sum_heavyStateVertex T ε v₀ i₀ e' h _ x]
  · rintro (_ | c) v
    · exact isPlainNet_mono (pw_light_size ε v₀ i₀ e hd hv hF v) (by gcongr; nlinarith [Nat.zero_le (card G * (2 * β * card H))])
    · exact isPlainNet_mono (pw_heavy_size fl ε v₀ i₀ e' hd hv hF ⟨0, hβ⟩ _ v)
        (Nat.add_le_add (Nat.mul_le_mul_right _ (by nlinarith)) (by omega))

end
end AbcFoundations.Diagonal.WordRouter
