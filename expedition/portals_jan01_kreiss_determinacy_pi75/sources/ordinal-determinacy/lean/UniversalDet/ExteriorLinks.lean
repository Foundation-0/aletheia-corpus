import UniversalDet.LimitRestoration

/-!
# The initial rank in the same collapse as the final restoration

In addition to the links at the restoration ground, name the analogous
rank embeddings for the initial universe. The latter need no order
or lifting. This avoids assuming that elementary uncollapse transports
a scheme of statements about all possible elementary maps.
-/
namespace UniversalDet.Exterior
noncomputable section
open ZFSet Limit Forcing
variable {Ω : Cardinal.{0}} {E D : Ord → Z} {g d : Ord → Ord} {M N T : Z}
    {θ Θ : Ord} {π : Z → Z} {B : Ord → Prop}

theorem initial (v : Vopenka Ω) (start : E 0 = vonNeumann Ω.ord) :
    ∃ B : Ord → Prop, RankLinks Ω.ord (E 0) B := by
  have s : Limit.Stage Ω (E 0) := start.symm ▸ base_stage v.1
  have ready : Ready Ω E 0 :=
    ⟨fun _ h => (le_bot_iff.mp h).symm ▸ s,fun _ h => False.elim (not_lt_of_ge bot_le h)⟩
  have build : Build E (.eq 0 0) 0 :=
    ⟨fun _ h => False.elim (not_lt_of_ge bot_le h),
      fun _ h lim => False.elim (not_lt_of_ge h lim.pos)⟩
  have pre : Prefix Ω (Seed.aux (E 0)) (Iteration.Direct (E 0)) := by
    have empty := s.small s.model.empty
    refine ⟨fun _ _ => empty,fun _ _ => empty,?_,?_,?_⟩
    · exact fun _ _ _ _ h => (notMem_empty _ h).elim
    · exact fun _ _ _ h => (notMem_empty _ h).elim
    · exact fun _ _ _ _ _ _ _ h => (notMem_empty _ h).elim
  exact ⟨_,rank_links v ready (Cardinal.isSuccLimit_ord v.1.aleph0_lt.le).pos build start
    pre (fun _ => False) (fun _ _ => rfl) (F := id) (fun _ h => h)⟩

theorem descend (c : Collapse M N π θ Θ D E d g T)
    (L : Ord → Ladder Θ (E 0) B) (high : ∀ a < Θ, a < (L a).δ)
    (names : ∀ x ∈ ladderNames L, Named M π x) :
    RankLinks θ (D 0) (B ∘ up π) := by
  have e : Map (D 0) (E 0) π := by
    rw [← c.origin]
    apply Seed.inner_map c.toMap (c.inside _ c.limit.pos)
    rw [c.origin]
    exact c.tower.zf c.tower.lim.pos
  have inside {i : Ord} (h : i < θ) : i.toZFSet ∈ D 0 := (c.ords c.limit.pos i).mp h
  have lt {a t : Ord} (ha : a < θ) (ht : t < θ) : up π a < up π t → a < t :=
    (c.lt (c.mem ha) (c.mem ht)).mpr
  intro a ha
  let l := L (up π a)
  have n := c.read_table (E := fun i => (L i).δ.toZFSet)
    (names _ (Or.inl rfl)) ha
  obtain ⟨δ,hδ,de⟩ := c.pull_ord n l.high
  refine ⟨δ,lt ha hδ ((high _ (c.below ha)).trans_eq de.symm),hδ,
    by rw [Function.comp_apply,de]; exact l.good,?_⟩
  intro η hη
  let w := l.jump (up π η)
  have bn := c.read_double (f := fun i k => ((L i).jump k).b.toZFSet)
    (names _ (Or.inr (Or.inl rfl))) ha hη
  have cn := c.read_double (f := fun i k => ((L i).jump k).c.toZFSet)
    (names _ (Or.inr (Or.inr (Or.inl rfl)))) ha hη
  have dn := c.read_double (f := fun i k => ((L i).jump k).d.toZFSet)
    (names _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) ha hη
  have gn := c.read_double
    (f := fun i k => graphOn (rankIn (E 0) ((L i).jump k).b) ((L i).jump k).j)
    (names _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) ha hη
  obtain ⟨j,jt,je⟩ := c.pull_ord dn w.high
  obtain ⟨i,it,ie⟩ := c.pull_ord cn (w.inside.trans w.high)
  obtain ⟨b,bt,be⟩ := c.pull_ord bn (w.jumped.trans (w.inside.trans w.high))
  refine ⟨b,lt hη bt ((l.cofinal _ (c.below hη)).trans_eq be.symm),i,j,
    lt hδ bt (by rw [de,be]; exact w.source),
    lt bt it (by rw [be,ie]; exact w.jumped),lt it jt (by rw [ie,je]; exact w.inside),
    jt,by rw [Function.comp_apply,be]; exact w.first,
    by rw [Function.comp_apply,ie]; exact w.second,
    by rw [Function.comp_apply,je]; exact w.last,?_⟩
  have code : graphOn (rankIn (E 0) w.b) w.j ∈ π (D 0) := c.origin.symm ▸ w.link.graph
  obtain ⟨G,hG,eq⟩ := Seed.named_value c.toMap (c.inside _ c.limit.pos) code gn
  have m := c.zf c.limit.pos
  apply Seed.pull (q := w.j) e (m.rank_mem (inside bt)) (m.rank_mem (inside jt))
    (inside hδ) (inside it) hG
  · rw [c.level bt,be]
    exact eq
  rw [c.level bt,c.level jt,be,je,de,ie]
  exact w.link

end
end UniversalDet.Exterior
