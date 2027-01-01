import UniversalDet.LimitJump
import UniversalDet.SeedSupply

/-!
# Descending a two-index family of embeddings through one hull

The critical point depends only on the first index. The cofinal
choice of source rank depends on both indices. The source and target
of each named graph pull back to exactly the required rank segments.
-/
namespace UniversalDet.Limit.PresentedFrame
noncomputable section
open ZFSet Forcing
variable {s : Presentation} {E : Ord → Z} {g : Ord → Ord}
    {Θ K δ b i d : Ord} {P R : Z} {B : Ord → Prop} {q : Z → Z}
    (c : PresentedFrame s E g Θ K P R)

theorem inner : Map (c.D c.κ) (E K) c.π := by
  rw [← c.stage]
  apply Seed.inner_map c.collapse.toMap c.presented.ground
  rw [c.collapse.stage _ c.frame.bound]
  exact c.collapse.tower.zf (c.collapse.below c.frame.bound)

theorem inner_rank (hb : b < c.θ) : c.π (rankIn (c.D c.κ) b) = rankIn (E K) (up c.π b) :=
  Iteration.map_rankIn c.inner.elem c.presented.union.model c.inner.right ((c.point_iff _).mp hb)

theorem pull_link (hδ : δ < c.θ) (hb : b < c.θ) (hi : i < c.θ) (hd : d < c.θ)
    (l : Seed.Link (E K) (rankIn (E K) (up c.π b)) (rankIn (E K) (up c.π d))
      (up c.π δ) (up c.π i) q)
    (hg : Named c.M c.π (graphOn (rankIn (E K) (up c.π b)) q)) :
    ∃ j, Seed.Link (c.D c.κ) (rankIn (c.D c.κ) b) (rankIn (c.D c.κ) d) δ i j := by
  have inside : graphOn (rankIn (E K) (up c.π b)) q ∈ c.π (c.D c.κ) :=
    c.stage.symm ▸ l.graph
  obtain ⟨G,hG,eq⟩ := Seed.named_value c.collapse.toMap c.presented.ground inside hg
  have m := c.presented.union.model
  apply Seed.pull (q := q) c.inner (m.rank_mem ((c.point_iff _).mp hb))
    (m.rank_mem ((c.point_iff _).mp hd)) ((c.point_iff _).mp hδ) ((c.point_iff _).mp hi) hG
  · rwa [c.inner_rank hb]
  · rw [c.inner_rank hb,c.inner_rank hd]
    exact l

theorem pull_jump (hδ : δ < c.θ) {η : Ord} (hη : η < c.θ)
    {a : Ord} (eq : up c.π δ = a) (w : Jump Θ (E K) B a)
    (above : up c.π η < w.b)
    (hb : Named c.M c.π w.b.toZFSet) (hi : Named c.M c.π w.c.toZFSet)
    (hd : Named c.M c.π w.d.toZFSet)
    (hg : Named c.M c.π (graphOn (rankIn (E K) w.b) w.j)) :
    ∃ b > η, ∃ i d, δ < b ∧ b < i ∧ i < d ∧ d < c.θ ∧
    B (up c.π b) ∧ B (up c.π i) ∧ B (up c.π d) ∧
    ∃ j, Seed.Link (c.D c.κ) (rankIn (c.D c.κ) b) (rankIn (c.D c.κ) d) δ i j := by
  subst a
  obtain ⟨d,dt,de⟩ := c.collapse.pull_ord hd w.high
  obtain ⟨i,it,ie⟩ := c.collapse.pull_ord hi (w.inside.trans w.high)
  obtain ⟨b,bt,be⟩ := c.collapse.pull_ord hb (w.jumped.trans (w.inside.trans w.high))
  have lt {a t : Ord} (ha : a < c.θ) (ht : t < c.θ) : up c.π a < up c.π t → a < t :=
    (c.collapse.lt (c.collapse.mem ha) (c.collapse.mem ht)).mpr
  refine ⟨b,lt hη bt (above.trans_eq be.symm),i,d,
    lt hδ bt (w.source.trans_eq be.symm),
    lt bt it (by rw [be,ie]; exact w.jumped),lt it dt (by rw [ie,de]; exact w.inside),
    dt,be.symm ▸ w.first,ie.symm ▸ w.second,de.symm ▸ w.last,?_⟩
  apply c.pull_link (q := w.j) hδ bt it dt
  · rw [be,de,ie]
    exact w.link
  · rwa [be]

theorem pull_ladders (L : Ord → Ladder Θ (E K) B)
    (high : ∀ a < Θ, a < (L a).δ)
    (names : ∀ x ∈ ladderNames L, Named c.M c.π x) :
    RankLinks c.θ (c.D c.κ) (B ∘ up c.π) := by
  intro a ha
  let u := up c.π a
  let l := L u
  have n := c.collapse.read_table (E := fun i => (L i).δ.toZFSet)
    (names _ (Or.inl rfl)) ha
  obtain ⟨δ,hδ,eq⟩ := c.collapse.pull_ord n l.high
  have lt := (c.collapse.lt (c.collapse.mem ha) (c.collapse.mem hδ)).mpr
    ((high _ (c.collapse.below ha)).trans_eq eq.symm)
  refine ⟨δ,lt,hδ,by rw [Function.comp_apply,eq]; exact l.good,?_⟩
  intro η hη
  have high' := l.cofinal _ (c.collapse.below hη)
  have bn := c.collapse.read_double (f := fun i k => ((L i).jump k).b.toZFSet)
    (names _ (Or.inr (Or.inl rfl))) ha hη
  have cn := c.collapse.read_double (f := fun i k => ((L i).jump k).c.toZFSet)
    (names _ (Or.inr (Or.inr (Or.inl rfl)))) ha hη
  have dn := c.collapse.read_double (f := fun i k => ((L i).jump k).d.toZFSet)
    (names _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) ha hη
  have gn := c.collapse.read_double
    (f := fun i k => graphOn (rankIn (E K) ((L i).jump k).b) ((L i).jump k).j)
    (names _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) ha hη
  exact c.pull_jump hδ hη eq (l.jump (up c.π η)) high' bn cn dn gn

end
end UniversalDet.Limit.PresentedFrame
