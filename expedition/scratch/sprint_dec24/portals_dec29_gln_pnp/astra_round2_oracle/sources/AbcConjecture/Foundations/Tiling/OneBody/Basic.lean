module

public import AbcConjecture.Foundations.Tiling.Nodes
public import AbcConjecture.Foundations.Tiling.Thickening.Defs

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.OneBody
open Flat (V1)
variable {V P A B : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

open Classical in
theorem thicken_apply (T : (∀ v, X v) → ℚ) (a₀ : A) (z : ∀ p : V × A, X p.1) :
    thicken T A z = if ∀ v a, z (v, a) = z (v, a₀) then T fun v => z (v, a₀) else 0 := by
  rw [thicken, sum_eq_single fun v => z (v, a₀)]
  · exact if_congr Prod.forall rfl rfl
  · exact fun x _ hx => ite_eq_right fun hz => hx (funext fun v => (hz (v, a₀)).symm)
  · simp

def oneBodyTensor (h : V × A → P) (T : (∀ v, X v) → ℚ) (x : P → ∀ v, X v) : ℚ := thicken T A fun p => x (h p) p.1

theorem held_ne_zero_of_ne_zero [Nonempty A] (h : V × A → P) {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) : oneBodyTensor h T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hT
  refine Function.ne_iff.2 ⟨fun _ => x, ?_⟩
  simpa [oneBodyTensor, thicken_apply T (Classical.arbitrary A)] using hx

theorem val_thicken_le_val_held {Q : Type} (F : PFun Q) [Fintype A] [DecidableEq A] [Nonempty A] [Fintype P] [DecidableEq P]
    (h : V × A → P) (T : (∀ v, X v) → ℚ) (y : P → Q) :
    F.val (at' (thicken T A) (y ∘ h)) ≤ F.val (at' (oneBodyTensor h T) y) := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hσ : ∀ p v, ∃ s : A, ∀ a, h (v, a) = p → h (v, s) = p := fun p v => by
    by_cases hp : ∃ a, h (v, a) = p
    · exact ⟨hp.choose, fun _ _ => hp.choose_spec⟩
    · exact ⟨a₀, fun a ha => (hp ⟨a, ha⟩).elim⟩
  choose σ hσ using hσ
  rw [← F.push']
  refine F.res (Res.sub (fun p x => if ∀ v a, h (v, a) = p → x (v, a) = x (v, σ p v) then 1 else 0)
    (fun p x v => x (v, σ p v)) fun z => ?_) y
  rw [Fintype.prod_boole]
  by_cases hz : ∀ p v a, h (v, a) = p → z p (v, a) = z p (v, σ p v)
  · rw [ite_eq_left hz, one_mul]
    exact congrArg (thicken T A) (funext fun p => hz _ p.1 p.2 rfl)
  · rw [ite_eq_right hz, zero_mul, push, thicken_apply T a₀]
    refine ite_eq_right fun hall => hz fun p v a ha => ?_
    have h1 := hall v a
    have h2 := hall v (σ p v)
    rw [ha] at h1
    rw [hσ p v a ha] at h2
    exact h1.trans h2.symm

open Pointwise in
theorem firstIntrinsicVolume_finset_sum {K : B → Set E2} (hK : ∀ b, (K b).Finite) (hne : ∀ b, (K b).Nonempty) (s : Finset B) :
    HalfPerimeter (∑ b ∈ s, K b) = ∑ b ∈ s, HalfPerimeter (K b) := by
  classical
  have hsum : ∀ s : Finset B, (∑ b ∈ s, K b).Finite ∧ (∑ b ∈ s, K b).Nonempty := fun s =>
    sum_induction K (fun S => S.Finite ∧ S.Nonempty) (fun _ _ h h' => ⟨h.1.add h'.1, h.2.add h'.2⟩)
      ⟨Set.finite_zero, Set.zero_nonempty⟩ fun b _ => ⟨hK b, hne b⟩
  induction s using Finset.induction_on with
  | empty => exact firstIntrinsicVolume_singleton 0
  | insert b s hb ih =>
    rw [sum_insert hb, sum_insert hb, firstIntrinsicVolume_add (hK b).isBounded (hsum s).1.isBounded (hne b) (hsum s).2, ih]

abbrev Tuple (node : A → B) : Type := ∀ b, {a // node a = b}

theorem nonempty_tuple {node : A → B} (hn : Function.Surjective node) : Nonempty (Tuple node) :=
  ⟨fun b => ⟨(hn b).choose, (hn b).choose_spec⟩⟩

open Pointwise in
theorem V1_tuple [Fintype A] [Fintype B] [DecidableEq B] {node : A → B} (hn : Function.Surjective node)
    (pos : A → E2) : V1 (fun a : Tuple node => ∑ b, pos (a b)) = ∑ b, HalfPerimeter (body node pos b) := by
  rw [V1_eq_halfPerimeter, ← firstIntrinsicVolume_finset_sum (K := body node pos) (fun b => (Set.toFinite _).image _)
    fun b => ⟨_, _, (hn b).choose_spec, rfl⟩]
  refine congrArg HalfPerimeter (Set.ext fun p => ?_)
  rw [Set.mem_fintype_sum]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨fun b => pos (a b), fun b => ⟨a b, (a b).2, rfl⟩, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    choose a ha hpos using hg
    exact ⟨fun b => ⟨a b, ha b⟩, sum_congr rfl fun b _ => hpos b⟩

theorem val_unit_fibre (G : Flat) [Fintype A] [Fintype P] [DecidableEq P] [DecidableEq A] [DecidableEq B]
    {M : Type} [Fintype M] [DecidableEq M] {node : A → B} (hn : Function.Surjective node) (y : P → E2)
    (pos : A → E2) (b : B) :
    G.val (at' (unitOn (A := M) (({a | node a = b} : Finset A).map .inr)) (Sum.elim y pos)) =
      HalfPerimeter (body node pos b) * Real.log (Fintype.card M) := by
  have : Nonempty (({a | node a = b} : Finset A).map (Function.Embedding.inr (α := P))) :=
    ⟨⟨_, mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, (hn b).choose_spec⟩)⟩⟩
  rw [G.unitOn_eq, G.g_eq_V1, V1_eq_halfPerimeter]
  congr 2
  ext p
  simp [body]

theorem mean_le_sum (G : Flat) {ι : Type} [Fintype ι] [Nonempty ι] (T : (∀ v, X v) → ℚ) (y : ι → V → E2)
    (o : ι → E2) (ym : V → E2) (hm : ∀ v, ∑ i, (y i v - o i) = (Fintype.card ι : ℝ) • ym v) :
    Fintype.card ι * G.val (at' T ym) ≤ ∑ i, G.val (at' T (y i)) := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := (G.convexOn T).map_sum_le (t := univ) (w := fun _ => (Fintype.card ι : ℝ)⁻¹)
    (p := fun i v => y i v + -o i) (fun _ _ => by positivity) (by simp [hN.ne']) fun _ _ => trivial
  have hmean : ∑ i, (Fintype.card ι : ℝ)⁻¹ • (fun v => y i v + -o i) = ym := funext fun v => by
    simp only [Finset.sum_apply, Pi.smul_apply, ← smul_sum, ← sub_eq_add_neg, hm, smul_smul,
      inv_mul_cancel₀ hN.ne', one_smul]
  have htr : ∀ i, G.val (at' T fun v => y i v + -o i) = G.val (at' T (y i)) := fun i =>
    G.translate (at' T (y i)) _
  simp only [hmean, htr, smul_eq_mul, ← mul_sum] at h
  rwa [le_inv_mul_iff₀ hN] at h

end AbcFoundations.Tiling.OneBody
