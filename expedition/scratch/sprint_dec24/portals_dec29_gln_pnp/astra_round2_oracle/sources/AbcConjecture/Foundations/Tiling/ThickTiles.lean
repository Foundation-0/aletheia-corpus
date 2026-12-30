module

public import AbcConjecture.Foundations.Tiling.Thickening.Defs
import AbcConjecture.Foundations.Tiling.Thickening.Thickness

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling
open Flat (V1)
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

section thicken
variable {A : Type} [Fintype A]

open Classical in
private theorem thicken_apply (T : (∀ v, X v) → ℚ) (a₀ : A) (z : ∀ p : V × A, X p.1) :
    thicken T A z = if ∀ v a, z (v, a) = z (v, a₀) then T fun v => z (v, a₀) else 0 := by
  rw [thicken, sum_eq_single fun v => z (v, a₀)]
  · exact Thickening.ite_iff Prod.forall
  · exact fun x _ hx => ite_eq_right fun hz => hx (funext fun v => (hz (v, a₀)).symm)
  · simp

private theorem thicken_ne_zero [Nonempty A] {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) : thicken T A ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  refine Function.ne_iff.2 ⟨fun p => x p.1, ?_⟩
  simpa [thicken_apply T (Classical.arbitrary A)] using hx

private theorem thicken_product [Nonempty A] (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) :
    thicken (kr S T) A = kr (thicken S A) (thicken T A) := by
  funext z
  simp only [kr, thicken_apply _ (Classical.arbitrary A), ite_zero_mul_ite_zero]
  exact Thickening.ite_iff ⟨fun h => ⟨fun v a => congrArg Prod.fst (h v a), fun v a => congrArg Prod.snd (h v a)⟩,
    fun h v a => Prod.ext (h.1 v a) (h.2 v a)⟩

private theorem thicken_power [Nonempty A] (n : ℕ) (T : (∀ v, X v) → ℚ) : thicken (pw n T) A = pw n (thicken T A) := by
  funext z
  simp only [pw, thicken_apply _ (Classical.arbitrary A), prod_ite_zero]
  exact Thickening.ite_iff ⟨fun h i _ v a => congrFun (h v a) i, fun h v a => funext fun i => h i (mem_univ i) v a⟩

end thicken

private theorem prod_boole_iff {ι : Type} [Fintype ι] {p : ι → Prop} {_ : DecidablePred p} {q : Prop}
    {_ : Decidable q} (h : (∀ i, p i) ↔ q) : (∏ i, if p i then (1 : ℚ) else 0) = if q then 1 else 0 :=
  Fintype.prod_boole.trans (Thickening.ite_iff h)

theorem ThickAt.kr {G : Flat} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → E2} {c c' : ℝ} (hS : S ≠ 0)
    (hT : T ≠ 0) (h : ThickAt G S y c) (h' : ThickAt G T y c') : ThickAt G (kr S T) y (c + c') := by
  intro A _ _ _ k
  rw [thicken_product, G.mul _ _ _ hS hT, G.mul _ _ _ (thicken_ne_zero hS) (thicken_ne_zero hT)]
  linarith [h A k, h' A k]

theorem ThickAt.pw {G : Flat} {T : (∀ v, X v) → ℚ} {y : V → E2} {c : ℝ} (hT : T ≠ 0) (h : ThickAt G T y c)
    (n : ℕ) : ThickAt G (pw n T) y (n * c) := by
  have _ := hT
  intro A _ _ _ k
  rw [thicken_power, G.pow, G.pow]
  linarith [mul_le_mul_of_nonneg_left (h A k) n.cast_nonneg]

theorem thickAt_unitOn (G : Flat) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] {S : Finset V}
    (hS : S.Nonempty) (y : V → E2) :
    ThickAt G (unitOn (A := M) S) y ((1 + #Sᶜ) * Real.log (Fintype.card M)) := by
  intro A _ _ _ k
  let D : Option ↥Sᶜ → Finset V := fun i => i.elim S fun v => {v.1}
  have hD : ∀ i, (D i).Nonempty := by rintro (_ | v); exacts [hS, singleton_nonempty _]
  let idx : V → Option ↥Sᶜ := fun v => if hv : v ∈ S then none else some ⟨v, mem_compl.2 hv⟩
  have hidx : ∀ i v, v ∈ D i ↔ idx v = i := by
    rintro (_ | u) v <;> by_cases hv : v ∈ S <;> simp [D, idx, hv, Subtype.ext_iff]
    exact fun h => mem_compl.1 u.2 (h ▸ hv)
  have block : ∀ i, G.val (at' (unitOn (A := M) (D i ×ˢ univ)) fun p : V × A => y p.1 + k p.2) =
      (Thickening.vol y (D i) + V1 k) * Real.log (Fintype.card M) := fun i => by
    rw [G.unitOn_eq, Thickening.g_eq_vol G (fun p : V × A => y p.1 + k p.2) ((hD i).product univ_nonempty),
      Thickening.vol_product y k (hD i) univ_nonempty, V1_eq_halfPerimeter, ← Set.image_univ, ← coe_univ]
    rfl
  have res : Res (tensorProdFamily (X := fun _ _ => M) fun i => unitOn (A := M) (D i ×ˢ (univ : Finset A)))
      (thicken (unitOn (A := M) S) A) := Res.sub' (fun p z => z (idx p.1)) fun z => by
    obtain ⟨a₀⟩ := ‹Nonempty A›
    simp only [tensorProdFamily, thicken_apply _ a₀, unitOn, ← ite_and]
    refine prod_boole_iff ⟨fun h => ⟨fun v a => ?_, fun u hu v hv => ?_⟩, fun h i p hp p' hp' => ?_⟩
    · exact h (idx v) _ (by simp [hidx]) _ (by simp [hidx])
    · rw [(hidx none u).1 hu, (hidx none v).1 hv]
      exact h none _ (by simpa) _ (by simpa)
    · have hi := (hidx i _).1 (mem_product.1 hp).1
      have hi' := (hidx i _).1 (mem_product.1 hp').1
      have h1 := h.1 p.1 p.2
      have h2 := h.1 p'.1 p'.2
      rw [hi] at h1
      rw [hi'] at h2
      rw [h1, h2]
      rcases i with _ | u
      · simpa only [hi, hi'] using h.2 _ (mem_product.1 hp).1 _ (mem_product.1 hp').1
      · rw [mem_singleton.1 (mem_product.1 hp).1, mem_singleton.1 (mem_product.1 hp').1]
  refine le_trans (le_of_eq ?_) (G.res res _)
  have hpoint : ∀ v, Thickening.vol y {v} = 0 := fun v => by rw [Thickening.vol, coe_singleton, Set.image_singleton, firstIntrinsicVolume_singleton]
  rw [G.val_kroneckerPi _ fun i => unitOn_ne_zero _, G.unitOn_eq, Thickening.g_eq_vol G y hS, sum_congr rfl fun i _ => block i]
  simp only [Fintype.sum_option, D, Option.elim, hpoint, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  ring

theorem ThickAt.extend {G : Flat} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → E2} {c : ℝ}
    (e : ∀ v, Y v → X v) (he : ∀ v, Function.Injective (e v)) (h : ∀ z, S (fun v => e v (z v)) = T z)
    (h0 : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v)) : ThickAt G S y c ↔ ThickAt G T y c := by
  classical
  have base := G.congr ⟨IsIntegerRestriction.extend e he h h0, IsIntegerRestriction.sub' e fun z => (h z).symm⟩ y
  refine forall₄_congr fun A _ _ _ => forall_congr' fun k => ?_
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have h' : ∀ z : ∀ p : V × A, Y p.1, thicken S A (fun p => e p.1 (z p)) = thicken T A z := fun z => by
    simp only [thicken_apply _ a₀, h]
    exact Thickening.ite_iff (forall₂_congr fun v _ => (he v).eq_iff)
  have h0' : ∀ z, thicken S A z ≠ 0 → ∀ p, z p ∈ Set.range (e p.1) := fun z hz p => by
    rw [thicken_apply _ a₀, ne_eq, ite_eq_right_iff, Classical.not_imp] at hz
    exact (hz.1 p.1 p.2).symm ▸ h0 _ hz.2 p.1
  have thick : ZEquiv (thicken S A) (thicken T A) := ⟨IsIntegerRestriction.extend (fun p : V × A => e p.1) (fun p => he p.1) h' h0',
    IsIntegerRestriction.sub' (fun p : V × A => e p.1) fun z => (h' z).symm⟩
  rw [base, G.congr thick]

section chain
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
variable {T : (∀ v, X v) → ℚ} {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem ChainTile.le_out (h : ChainTile T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 1 ≤ L) :
    G.val (at' T (chainPlace ξ L)) ≤ (L - 1) * legLog T (.inl true) + legLog T (.inl false) + latArea T ξ +
      legLog T (.inl false) * Y ^ 2 / 4 := Thickening.val_le_out h G hL

theorem ChainTile.thick (h : ChainTile T ξ Y Γ ρ) {L D δ Q : ℝ} (hL : 2 ≤ L) (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hio : legLog T (.inl false) ≤ legLog T (.inl true) + δ) (hQ : ∀ s, legLog T (.inl s) * Y ^ 2 ≤ Q) :
    Thick T (chainPlace ξ L) (L * legLog T (.inl true) + latArea T ξ - D)
      (legLog T (.inl true) - 4 * (D + δ + Q) / L) := fun G hf => Thickening.thickAt_chain h G hL hio hQ hf hD hδ
end chain

end AbcFoundations.Tiling
