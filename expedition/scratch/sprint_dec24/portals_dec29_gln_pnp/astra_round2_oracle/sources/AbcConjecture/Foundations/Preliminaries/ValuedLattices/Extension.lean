module

public import AbcConjecture.Foundations.Preliminaries.ValuedLattices.Inequalities

@[expose] public section

open Filter Topology
noncomputable section
namespace AbcFoundations

namespace ValLat
variable {L L' L'' : Type*} [Lattice L] [ValLat L] [Lattice L'] [ValLat L'] [Lattice L''] [ValLat L'']

theorem d1_map_le_of_sub_le {f : L → L'} (hf : Monotone f)
    (hv : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) (a b : L) : d1 (f a) (f b) ≤ d1 a b :=
  (sub_le_sub (val_mono (hf.le_map_sup a b)) (val_mono (hf.map_inf_le a b))).trans (hv _ _ inf_le_sup)

theorem eq_of_dense {s : Set L} (dense : ∀ a, a ∈ cl s) {f g : L → L'} (hf : ∀ a b, d1 (f a) (f b) ≤ d1 a b)
    (hg : ∀ a b, d1 (g a) (g b) ≤ d1 a b) (h : ∀ a ∈ s, f a = g a) (a : L) : f a = g a := by
  refine eq_of_d1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (d1_nonneg _ _))
  obtain ⟨b, hb, hab⟩ := dense a (ε / 2) (half_pos hε)
  have h₁ := d1_triangle (f a) (f b) (g a)
  have h₂ := hg a b
  rw [← h b hb, d1_comm] at h₂
  linarith [hf a b]

section Extend
variable {P : L → L' → Prop} (val_eq : ∀ {a a'}, P a a' → val a' = val a)
  (inf : ∀ {a a' b b'}, P a a' → P b b' → P (a ⊓ b) (a' ⊓ b')) (dense : ∀ a, a ∈ cl {b | ∃ b', P b b'})
include val_eq inf

theorem d1_eq_of_correspondence {a b : L} {a' b' : L'} (ha : P a a') (hb : P b b') : d1 a' b' = d1 a b := by
  rw [d1_eq_add_sub, d1_eq_add_sub, val_eq ha, val_eq hb, val_eq (inf ha hb)]

include dense

theorem exists_correspondence_limit (a : L) : ∃ c : L', ∀ x x', P x x' → d1 c x' ≤ d1 a x := by
  choose b hb near using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  choose b' hb' using hb
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := exists_lim b' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually_lt_const (half_pos hε))
    refine ⟨k, fun m hm n hn => ?_⟩
    rw [d1_eq_of_correspondence val_eq inf (hb' m) (hb' n)]
    linarith [d1_triangle (b m) a (b n), d1_comm (b m) a, near m, near n, hk m hm, hk n hn]
  refine ⟨c, fun x x' hx => ?_⟩
  have lim' := (hc.add lim).add_const (d1 a x)
  rw [add_zero, zero_add] at lim'
  refine ge_of_tendsto' lim' fun n => ?_
  have e := d1_eq_of_correspondence val_eq inf (hb' n) hx
  linarith [d1_triangle c (b' n) x', d1_comm c (b' n), d1_triangle (b n) a x, d1_comm (b n) a, near n]

theorem exists_extend : ∃ f : L → L', (∀ a a', P a a' → f a = a') ∧ (∀ a, val (f a) = val a) ∧
    ∀ a b, f (a ⊓ b) = f a ⊓ f b := by
  choose f hf using exists_correspondence_limit val_eq inf dense
  have ext : ∀ a a', P a a' → f a = a' := fun a a' h =>
    eq_of_d1 (le_antisymm ((hf a a a' h).trans_eq (d1_self a)) (d1_nonneg _ _))
  have lip : ∀ a b, d1 (f a) (f b) ≤ d1 a b := fun a b => le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨x, ⟨x', hx⟩, near⟩ := dense b (ε / 2) (half_pos hε)
    linarith [d1_triangle (f a) x' (f b), d1_comm x' (f b), hf a x x' hx, hf b x x' hx, d1_triangle a b x]
  refine ⟨f, ext, fun a => ?_, fun a b => ?_⟩
  · refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    obtain ⟨x, ⟨x', hx⟩, near⟩ := dense a (ε / 2) (half_pos hε)
    have h₁ := abs_le.1 (abs_val_sub_le (f a) x')
    have h₂ := abs_le.1 (abs_val_sub_le a x)
    rw [abs_le]
    constructor <;> linarith [hf a x x' hx, val_eq hx]
  · refine eq_of_dense dense (f := fun a => f (a ⊓ b)) (g := fun a => f a ⊓ f b)
      (fun _ _ => (lip _ _).trans (d1_inf_le ..)) (fun _ _ => (d1_inf_le ..).trans (lip _ _)) ?_ a
    rintro a ⟨a', ha⟩
    simp only [inf_comm a, inf_comm (f a)]
    refine eq_of_dense dense (f := fun b => f (b ⊓ a)) (g := fun b => f b ⊓ f a)
      (fun _ _ => (lip _ _).trans (d1_inf_le ..)) (fun _ _ => (d1_inf_le ..).trans (lip _ _)) ?_ b
    rintro b ⟨b', hb⟩
    rw [ext _ _ (inf hb ha), ext _ _ ha, ext _ _ hb]
end Extend
end ValLat

end AbcFoundations
