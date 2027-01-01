import UniversalDet.PlayGraphs

/-!
§7 moving and fixed tags. New inputs only use the graph of a function in W.
The proof never needs a graph of the rank embedding in the later extension.
-/
namespace UniversalDet
noncomputable section
open ZFSet Order
variable {K D W X Y A B : Z}

def letterZ (f : Letter X → Letter Y) : Z :=
  ZFSet.range fun x : Letter X => pair x.val (f x).val

def OldPlays (D W : Z) : Prop :=
  ∀ X ∈ D, ∀ x : Play (Letter X), playZ x ∈ W → playZ x ∈ D

def Reduces (W : Z) (f : Letter X → Letter Y) (A B : Z) : Prop :=
  letterZ f ∈ W ∧ ∀ x : Play (Letter X), playZ x ∈ W →
    (playZ x ∈ A ↔ playZ (f ∘ x) ∈ B)

theorem compose_play (m : ModelsZF W) (hw : omegaZ ∈ W) (hx : X ∈ W) (hy : Y ∈ W)
    (f : Letter X → Letter Y) (hf : letterZ f ∈ W)
    (x : Play (Letter X)) (h : playZ x ∈ W) : playZ (f ∘ x) ∈ W := by
  have eq : playZ (f ∘ x) =
      Iteration.compose omegaZ X Y (playZ x) (letterZ f) := by
    ext p
    constructor
    · intro hp
      obtain ⟨n,rfl⟩ := mem_range.mp hp
      exact Iteration.pair_mem_compose.mpr
        ⟨natZ_in_omega n,(f (x n)).property,(x n).val,(x n).property,
          ZFSet.mem_range.mpr ⟨n,rfl⟩,ZFSet.mem_range.mpr ⟨x n,rfl⟩⟩
    · intro hp
      obtain ⟨i,_,y,_,rfl,z,_,hi,hyz⟩ := mem_pairSep.mp hp
      obtain ⟨n,h₁⟩ := mem_range.mp hi
      obtain ⟨a,h₂⟩ := mem_range.mp hyz
      obtain ⟨rfl,rfl⟩ := pair_inj.mp h₁
      obtain ⟨e,rfl⟩ := pair_inj.mp h₂
      have ea : a = x n := Subtype.ext e
      subst a
      exact ZFSet.mem_range.mpr ⟨n,rfl⟩
  rw [eq]
  exact m.compose_mem hw hx hy h hf

namespace Segment

/-- Existence of the old letter map in the diagonal itself and of the
target game at the next (canonical) stage. This is (7.1) and (7.2).
The hypothesis about plays is needed only for the original W. -/
theorem reduces {D : Ord → Z} {d : Ord → Ord} {a κ η ζ : Ord}
    {E : Z → Prop} {j : Z → Z} (s : Segment K D d a)
    (e : Tagged K D E κ η ζ j)
    (lim : IsSuccLimit κ) (coded : graphOn (rankIn K η) j ∈ K)
    (closed : ∀ t < κ, d t < κ) (ha : (j κ.toZFSet).rank ≤ a)
    (old : OldPlays (D κ) W) (incl : D κ ⊆ W)
    (hx : X ∈ D κ) (ne : X.Nonempty) (hA : IsPayoff (D κ) X A)
    (padX : X.rank < η) (padA : A.rank < η) :
    j X ∈ D (κ+1) ∧ (j X).Nonempty ∧ IsPayoff (D (κ+1)) (j X) (j A) ∧
    ∃ f : Letter X → Letter (j X), letterZ f ∈ D κ ∧ Reduces W f A (j A) := by
  have le := (e.src.trans e.moves).le.trans ha
  have sub := s.subset le
  have wx : X ∈ rankIn K η := rankIn_iff.mpr ⟨sub hx,padX⟩
  have wa : A ∈ rankIn K η := rankIn_iff.mpr ⟨sub hA.1,padA⟩
  have hw : omegaZ ∈ rankIn K η := e.ordinal (e.big.trans e.src)
  have tx (x : Letter X) : j x.val ∈ j X :=
    (e.elem.mem (e.source _ wx x.property) wx).mp x.property
  let f : Letter X → Letter (j X) := fun x => ⟨j x.val,tx x⟩
  have graph : letterZ f ∈ D κ := s.diagonalGraph e lim coded closed le hx padX
  refine ⟨s.moving e ha hx padX,?_,?_,f,graph,incl graph,?_⟩
  · obtain ⟨x,h⟩ := ne
    exact ⟨_,tx ⟨x,h⟩⟩
  · exact e.elem.maps_payoff e.source e.target hw (e.jump.1 _ e.big) wx
      ⟨wa,hA.2⟩ (s.moving e ha hA.1 padA)
  · intro x hp
    have hpr := (rank_mono (play_isFunc x).1).trans_lt
      (Iteration.rank_prod_lt e.lim (rankIn_iff.mp hw).2 padX)
    have pe : playZ x ∈ rankIn K η := rankIn_iff.mpr ⟨sub (old X hx x hp),hpr⟩
    exact e.elem.payoff e.source e.target e.jump e.big hw wx wa x pe

end Segment

/-- The extension hypotheses do not require oldness of new plays in
those models. The *same* pair of trees is pulled back in all of them. -/
theorem Reduces.pullback {f : Letter X → Letter Y} (r : Reduces W f A B)
    (m : ModelsZF W) (hw : omegaZ ∈ W) (hx : X ∈ W) (hy : Y ∈ W)
    {ι : Type*} (E : ι → Z) (models : ∀ i, ModelsZF (E i)) (inc : ∀ i, W ⊆ E i)
    {U V : Type*} (t : PairTrees (Letter Y) U V)
    (H : Z → Play U → Prop) (L : Z → Play V → Prop)
    (base : t.Represents (worldGames W Y).play (H W) (L W) (fun x => playZ x ∈ B))
    (future : ∀ i, t.Covers (worldGames (E i) Y).play (H (E i)) (L (E i))) :
    (t.inverse f).Represents (worldGames W X).play (H W) (L W) (fun x => playZ x ∈ A) ∧
    ∀ i, (t.inverse f).Covers (worldGames (E i) X).play (H (E i)) (L (E i)) :=
  t.simultaneous_inverse (L := (worldGames W Y).play) (L' := (worldGames W X).play)
    (A := fun x => playZ x ∈ B) (B := fun x => playZ x ∈ A)
    (fun i => (worldGames (E i) Y).play)
    (fun i => (worldGames (E i) X).play) (fun i => H (E i)) (fun i => L (E i))
    f (compose_play m hw hx hy f r.1)
    (fun i => compose_play (models i) (inc i hw) (inc i hx) (inc i hy) f (inc i r.1))
    r.2 base future

end
end UniversalDet
