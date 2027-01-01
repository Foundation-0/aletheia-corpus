import SuslinSelect.Positive

namespace VerificationMaster.SuslinSelect
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Pullback Classical
variable {D I K U P A B C H X Y R S T G F x y z b c a p q r s t i j k n u v w : Z}
set_option maxHeartbeats 1600000
open Stronger.Cone Companion Boundary.ChoiceGame
open Game CodesAD

def firstRank (D P : Z) := graphOn (Cantor D) fun x => ev P (col D (natZ 1) x)

theorem firstRank_old (m : ModelsZF D) (hp : P ∈ D) : firstRank D P ∈ D := by
  have k := col_fn m (natZ_mem m 1)
  apply graph_mem m (cantor_mem m)
  generalize col D (natZ 1) = g at k ⊢
  model

theorem firstRank_func (m : ModelsZF D) (p : IsFunc (Cantor D) I P) :
    IsFunc (Cantor D) I (firstRank D P) := graph_fn fun _ a => value p (col_mem m 1 a)

theorem firstRank_rel (d : Bound D K) (r : Represented D K fun x y => ev P x ∈ ev P y) :
    Represented D K fun x y => ev (firstRank D P) x ∈ ev (firstRank D P) y := by
  apply (Represented.columns d r).congr
  intro _ a _ b
  rw [firstRank,ev_graph a,ev_graph b]

theorem firstRank_pair (m : ModelsZF D) (a : x ∈ Cantor D) (b : y ∈ Cantor D) :
    ev (firstRank D P) (link D (natZ 0) x y) = ev P x := by
  rw [firstRank,ev_graph (links m _ a b).1,(links m 0 a b).2.2.1]

def flatten (D R : Z) := im R fun z => CodesAD.triple D (natZ 0) (left z) (right z)

theorem flatten_mem (m : ModelsZF D) (c : A ⊆ Cantor D) (r : R ∈ D) (s : R ⊆ prod A (Cantor D)) :
    flatten D R ∈ powers D (Cantor D) := by
  refine mem_powers.mpr ⟨im_mem m r (triple_fn m (natZ_mem m 0)),?_⟩
  intro z e
  obtain ⟨w,h,rfl⟩ := im_iff.mp e
  obtain ⟨x,a,y,b,rfl⟩ := mem_prod.mp (s h)
  exact (links m 0 (c a) b).1

theorem flatten_iff (m : ModelsZF D) (c : A ⊆ Cantor D) (s : R ⊆ prod A (Cantor D))
    (a : x ∈ Cantor D) (b : y ∈ Cantor D) :
    link D (natZ 0) x y ∈ flatten D R ↔ pair x y ∈ R := by
  constructor
  · intro h
    obtain ⟨w,r,e⟩ := im_iff.mp h
    obtain ⟨u,q,v,k,rfl⟩ := mem_prod.mp (s r)
    change link D (natZ 0) u v = _ at e
    have j := (links m 0 (c q) k).2.2
    rw [e,(links m 0 a b).2.2.1,(links m 0 a b).2.2.2] at j
    rwa [j.1,j.2]
  exact fun h => im_iff.mpr ⟨_,h,rfl⟩

theorem covers_ranks (m : ModelsZF D) (hp : P ∈ D) (c : A ⊆ Cantor D)
    (s : R ⊆ prod A (Cantor D)) (g : ∀ x ∈ A, ∃ y ∈ Cantor D, pair x y ∈ R)
    (a : z ∈ Cantor D) (sub : Sparse.output D (firstRank D P) z ⊆ flatten D R)
    (rank : Sparse.Ranks (firstRank D P) (flatten D R) =
      Sparse.Ranks (firstRank D P) (Sparse.output D (firstRank D P) z))
    {f : Z → Z} (h : Paths D (firstRank D P) f) :
    ∀ i ∈ im A (ev P), ∃ n ∈ omegaZ, i ∈ im (domainAt D z f n) (ev P) := by
  intro i hi
  obtain ⟨x,l,rfl⟩ := im_iff.mp hi
  obtain ⟨y,b,k⟩ := g _ l
  have r := (Sparse.rank_iff (P := firstRank D P)).mpr ⟨_,(flatten_iff m c s (c l) b).mpr k,
    firstRank_pair m (c l) b⟩
  rw [rank] at r
  obtain ⟨u,v,t⟩ := Sparse.rank_iff.mp r
  obtain ⟨w,e,rfl⟩ := im_iff.mp (sub v)
  obtain ⟨x',j,y',q,rfl⟩ := mem_prod.mp (s e)
  change ev (firstRank D P) (link D (natZ 0) x' y') = ev P x at t
  rw [firstRank_pair m (c j) q] at t
  obtain ⟨n,p,H⟩ := (h.output m (firstRank_old m hp) a (links m 0 (c j) q).1).mp v
  exact ⟨_,p,im_iff.mpr ⟨_,mem_sep.mpr ⟨c j,_,q,H⟩,t⟩⟩

end
end VerificationMaster.SuslinSelect
