import Erdos1183.WorldConnections
import Erdos1183.WorldExtract

/-! Every independent reading of a row is a seed address in a
physical footprint or an ordinary address generated at a known site. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {α : Type*} {R : α → Record} {g : Near.Schedule.Slot}
  {z q : P.Item S L}
variable [Fintype α] {ν : Law α} {K : P.KeysAt S g.1 g.2}
variable {ι Y : Type*} [Fintype ι] [DecidableEq ι]
namespace Station
variable (v : Station P J S L R ν g K)
variable {h l₀ m₀ : List (P.Item S L)} {c : Circuit P S L J ι}
variable {w : Fin n} {hz : v.live z}

theorem split_scope {δ : Type*} {κ : ℕ → ℕ → Type*} [Fintype δ] {s : ℕ}
    {a : Board s δ κ} {e : δ} (he : e ∈ a.scope) :
    e ∈ a.earlier ∨ (∃ j, a.sign j = e) ∨
    (∃ u, a.J ≤ u ∧ u ≤ a.t ∧ ∃ j, e ∈ a.zbits u j) ∨
    (∃ u l, a.listed u l ∧ ∃ j, a.tag u l j = e) := (mem_filter.mp he).2

theorem scope_cases {e : Wire ι P J S L R g n}
    (he : e ∈ (v.lane c w hz).scope) :
    (∃ b : ι, e = Sum.inl b ∧ ∃ j : Fin z.val.1.n, b ∈ c.footprint (z.val.1.point j)) ∨
    (∃ u l, (u,l) ∈ ports P J S L R ∧ ∃ j : Fin z.val.1.n,
      e = Full.entry c.trial _ g w (u,l) (z.good.path.key u l j)) := by
  rcases split_scope he with he|⟨j,rfl⟩|⟨u,h₁,h₂,j,he⟩|⟨u,l,hu,j,rfl⟩
  · obtain ⟨b,hb,rfl⟩ := Full.seed_extract he
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hb
    exact Or.inl ⟨_,rfl,j,c.kept _ z.member _ (z.good.covers j) hj⟩
  · exact Or.inl ⟨_,rfl,j,c.marked _ z.member _ (z.good.covers j)⟩
  · obtain ⟨b,hb,rfl⟩ := Full.seed_extract he
    exact Or.inl ⟨_,rfl,j,c.keptMask _ (v.reach hz h₁ h₂) (z.good.path.site j) hb⟩
  by_cases h₁ : (u,l) ∈ ports P J S L R
  · exact Or.inr ⟨u,l,h₁,j,rfl⟩
  exact Or.inl ⟨_,Full.outside h₁,j,c.keptTrial _ _ (v.imported hz hu h₁) (z.good.path.site j)⟩

theorem seed_used {b : ι} (he : Sum.inl b ∈ (v.lane c w hz).scope) :
    ∃ j : Fin z.val.1.n, b ∈ c.footprint (z.val.1.point j) := by
  rcases v.scope_cases he with ⟨d,hd,hd'⟩|⟨u,l,hu,j,hj⟩
  · exact (Sum.inl.inj hd).symm ▸ hd'
  exact False.elim (Full.newer hu _ hj.symm)

theorem unique_copy {w' : Fin n} (hw : w' ≠ w) (k : P.KeysAt S g.1 g.2) :
    Full.entry c.trial (ports P J S L R) g w' g k ∉ (v.lane c w hz).scope := by
  have hg : g ∈ ports P J S L R := List.mem_toFinset.mpr v.listed
  intro he
  rcases v.scope_cases he with ⟨b,hb,_⟩|⟨u,l,_,j,hj⟩
  · exact Full.newer hg _ hb
  exact Full.copy_distinct hg hw hj

theorem port_used {w' : Fin n} {k : P.KeysAt S u l}
    (hu : (u,l) ∈ ports P J S L R)
    (he : Full.entry c.trial (ports P J S L R) g w' (u,l) k ∈ (v.lane c w hz).scope) :
    ∃ j : Fin z.val.1.n, k.val = P.phase.name u l (z.val.1.point j) := by
  rcases v.scope_cases he with ⟨b,hb,_⟩|⟨t,m,_,j,hj⟩
  · exact False.elim (Full.newer hu _ hb)
  have hd := (Full.origin_of_eq hj).resolve_right fun h => h.1 hu
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hd.2.2
  have hw : k = z.good.path.key u l j := by
    by_cases hh : (u,l) = g
    · subst g
      simp [Full.entry,hu] at hj
      exact hj.2
    have hr : Full.entry c.trial (ports P J S L R) g w' (u,l) k =
        Full.entry c.trial (ports P J S L R) g w (u,l) k := by
      simp [Full.entry,hu,hh]
    exact Full.one hu (hr.symm.trans hj)
  exact ⟨j,congrArg Subtype.val hw⟩

end Station
end World
end
end Erdos1183
