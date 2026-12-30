module

public import AbcConjecture.Foundations.Preliminaries.ValuedLattices.Extension

@[expose] public section

open Filter Topology
noncomputable section
namespace AbcFoundations

namespace ValLat
variable {L L' : Type*} [Lattice L] [ValLat L] [Lattice L'] [ValLat L']

theorem rel_le_d1' (a b : L) : rel a b ≤ d1 a b := by linarith [d1_eq a b, rel_nonneg b a]

theorem rel_le_rel_add (a b a' b' : L) : rel a b ≤ rel a' b' + d1 a a' + d1 b b' := by
  linarith [rel_triangle a a' b, rel_triangle a' b' b, rel_le_d1' a a', rel_le_d1' b' b, d1_comm b b']

section Extend
variable {P : L → L' → Prop} (short : ∀ {a a' b b'}, P a a' → P b b' → rel a' b' ≤ rel a b)
  (dense : ∀ a, a ∈ cl {b | ∃ b', P b b'})
include short

theorem d1_le_of_correspondence {a b : L} {a' b' : L'} (ha : P a a') (hb : P b b') : d1 a' b' ≤ d1 a b := by
  rw [d1_eq, d1_eq]
  exact add_le_add (short ha hb) (short hb ha)

include dense

theorem exists_short_lim (a : L) : ∃ c : L', ∀ x x', P x x' → d1 c x' ≤ d1 a x := by
  choose b hb near using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  choose b' hb' using hb
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := exists_lim b' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually_lt_const (half_pos hε))
    refine ⟨k, fun m hm n hn => ?_⟩
    linarith [d1_le_of_correspondence short (hb' m) (hb' n), d1_triangle (b m) a (b n), d1_comm (b m) a, near m, near n,
      hk m hm, hk n hn]
  refine ⟨c, fun x x' hx => ?_⟩
  have lim' := (hc.add lim).add_const (d1 a x)
  rw [add_zero, zero_add] at lim'
  refine ge_of_tendsto' lim' fun n => ?_
  linarith [d1_le_of_correspondence short (hb' n) hx, d1_triangle c (b' n) x', d1_comm c (b' n), d1_triangle (b n) a x,
    d1_comm (b n) a, near n]

theorem exists_extend_mono (val_eq : ∀ {a a'}, P a a' → val a' = val a) :
    ∃ f : L →o L', (∀ a a', P a a' → f a = a') ∧ ∀ a, val (f a) = val a := by
  choose f hf using exists_short_lim short dense
  refine ⟨⟨f, fun a b hab => le_of_rel (le_of_forall_pos_le_add fun ε hε => ?_)⟩, fun a a' h =>
    eq_of_d1 (le_antisymm ((hf a a a' h).trans_eq (d1_self a)) (d1_nonneg _ _)), fun a => ?_⟩
  · obtain ⟨x, ⟨x', hx⟩, near⟩ := dense a (ε / 4) (by positivity)
    obtain ⟨y, ⟨y', hy⟩, near'⟩ := dense b (ε / 4) (by positivity)
    linarith [rel_le_rel_add (f a) (f b) x' y', short hx hy, rel_le_rel_add x y a b, rel_of_le hab, hf a x x' hx,
      hf b y y' hy, d1_comm x a, d1_comm y b]
  · refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    obtain ⟨x, ⟨x', hx⟩, near⟩ := dense a (ε / 2) (half_pos hε)
    have h₁ := abs_le.1 (abs_val_sub_le (f a) x')
    have h₂ := abs_le.1 (abs_val_sub_le a x)
    change |val (f a) - val a| ≤ _
    rw [abs_le]
    constructor <;> linarith [hf a x x' hx, val_eq hx]
end Extend

theorem le_of_dense {s : Set L} (dense : ∀ a, a ∈ cl s) {f : L → ℝ} {c : ℝ}
    (hf : ∀ a, ∀ ε > 0, ∃ δ > 0, ∀ b, d1 a b < δ → f a ≤ f b + ε) (h : ∀ a ∈ s, f a ≤ c) (a : L) : f a ≤ c :=
  le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨δ, hδ, near⟩ := hf a ε hε
    obtain ⟨b, hb, hab⟩ := dense a δ hδ
    linarith [near b hab, h b hb]

end ValLat

namespace RkLat
variable {L L' : Type*} [RkLat L] [RkLat L']

theorem map_eq_sup {f : L → L'} (hf : Monotone f) (hv : ∀ a, val (f a) = val a) {x a b : L} (ha : a ≤ x) (hb : b ≤ x)
    (sum : val x ≤ val a + val b) (ind : Disjoint (f a) (f b)) : f x = f a ⊔ f b := by
  refine (ValLat.eq_of_le_of_val_le (sup_le (hf ha) (hf hb)) ?_).symm
  have := ValLat.modular (f a) (f b)
  rw [ind.eq_bot, val_bot, hv, hv] at this
  rw [hv]
  linarith

end RkLat

end AbcFoundations
