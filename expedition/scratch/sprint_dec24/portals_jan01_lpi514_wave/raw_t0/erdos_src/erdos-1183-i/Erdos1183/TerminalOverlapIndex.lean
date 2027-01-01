import Erdos1183.TerminalOverlapTree
import Erdos1183.TerminalGiantRef
import Mathlib.Data.Nat.ModEq

/-! Colour by the corrected small-weight prefix, then apply the
omission estimate at each colour separately. -/

namespace Erdos1183.Terminal.Giant.Window
open Finset
open scoped Classical

theorem residue_gap {a b L D : ℕ} (hl : 0 < L) (ha : a + L ≤ b)
    (he : a/L % (D/L+2) = b/L % (D/L+2)) : a+D < b := by
  have hlt : a/L + 1 ≤ b/L := by
    apply (Nat.le_div_iff_mul_le hl).mpr
    rw [Nat.add_mul,one_mul]
    exact (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _).trans ha
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_exists_eq_add (by omega : a/L ≤ b/L)).mp he
  have hpos : 0 < k := Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at hk; omega
  have h := Nat.le_mul_of_pos_right (D/L+2) hpos
  have hb := Nat.mul_le_mul_left L (show (a/L+1)+(D/L+1) ≤ b/L by omega)
  rw [Nat.mul_add] at hb
  have h1 := Nat.lt_mul_div_succ a hl
  have h2 := Nat.lt_mul_div_succ D hl
  have h3 := Nat.mul_div_le b L
  omega

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
variable {V : Window α} {t u q h p g L D H M T E : ℕ}
variable {I Hm J : ℕ → Finset α} {G : Finset α} {F : Finset ℕ}
variable {wt : α → ℕ} {lo : ℕ → ℕ}

theorem colored_overlap (hb : V.Bound q) (hg : 0 < g)
    (hW : pool p q ≤ 2^g) (hK : pool p q*(2*q)*2 < 2^g)
    (hs : ∀ t ∈ F, V.Sample G h p t (I t) (Hm t)) (hl : 0 < L)
    (r : ℕ → ℕ) (hr : ∀ t ∈ F, ∀ u ∈ F, t < u → r t + L ≤ r u)
    (ho : ∀ t ∈ F, ∀ u ∈ F, r t + D < r u → ∃ x ∈ G, x ∈ I t ∧ x ∉ I u) :
    F.card ≤ (D/L+2)*treeCost g p q := by
  let B i := F.filter fun t => r t/L % (D/L+2) = i
  have hsub : F ⊆ (range (D/L+2)).biUnion B := by
    intro t ht
    exact mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos (D/L+1))),
      mem_filter.mpr ⟨ht,rfl⟩⟩
  have he : ∀ i ∈ range (D/L+2), (B i).card ≤ treeCost g p q := by
    intro i _
    apply overlap hb hg hW hK (fun _ ht => hs _ (mem_filter.mp ht).1)
    intro t ht u hu htu
    obtain ⟨ht,he⟩ := mem_filter.mp ht
    obtain ⟨hu,hf⟩ := mem_filter.mp hu
    exact ho t ht u hu (residue_gap hl (hr _ ht _ hu htu) (he.trans hf.symm))
  have h := (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ he)
  rwa [card_range] at h

def spreadCost (g p q T E M L : ℕ) :=
  ((M + 2*(q*T) + E)/L+2) * treeCost g p q

theorem bounded_overlap (hb : V.Bound q) (hg : 0 < g)
    (hW : pool p q ≤ 2^g) (hK : pool p q*(2*q)*2 < 2^g)
    (hs : ∀ t ∈ F, V.Sample G h p t (I t) (Hm t))
    (hw : ∀ x ∉ G, wt x ≤ T)
    (hi : ∀ t ∈ F, V.Between (lo t) t (I t))
    (hj : ∀ t ∈ F, V.Between (lo t) (lo t) (J (lo t)) ∧ V.Between t t (J t))
    (hl : 0 < L) (hr : ∀ t ∈ F, ∀ u ∈ F, t < u →
      weight wt (J (lo t) \ G) + L ≤ weight wt (J (lo u) \ G))
    (hm : ∀ t ∈ F, weight wt (J t \ G) ≤ weight wt (J (lo t) \ G) + M)
    (he : ∀ t ∈ F, ∀ u ∈ F, weight wt (I u) ≤ weight wt (I t) + E) :
    F.card ≤ spreadCost g p q T E M L := by
  apply colored_overlap hb hg hW hK hs hl (fun t => weight wt (J (lo t) \ G)) hr
  intro t ht u hu hgap
  refine (hi t ht).omits (hi u hu) (hj t ht).2 (hj u hu).1 hb hw (he _ ht _ hu) ?_
  have := hm _ ht
  omega

end Erdos1183.Terminal.Giant.Window
