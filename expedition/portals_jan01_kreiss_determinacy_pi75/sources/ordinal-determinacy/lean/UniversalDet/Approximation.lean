import UniversalDet.GraphTools

/-!
Berkeley §3.4 uses smallness by an internal surjection from an internal rank.
This module proves the local test in §6 of the draft. The small test itself
may lie above the source of q. Only a low-rank partial projection is moved.
-/
namespace UniversalDet
noncomputable section
open ZFSet
namespace Approx

def Surjects (B A t : Z) : Prop :=
  IsFunc B A t ∧ ∀ p ∈ A, ∃ i ∈ B, pair i p ∈ t

def SmallIn (J : Z) (d : Ord) (A : Z) : Prop :=
  ∃ β < d, ∃ t ∈ J, Surjects (rankIn J β) A t

/-- This property will be supplied at a successor by Berkeley 3.7.
It ranges over subsets in the individual ambient restoration W. -/
def Property (W J : Z) (d : Ord) : Prop :=
  ∀ A ∈ W, A ⊆ J → (∀ σ ∈ J, SmallIn J d σ → A ∩ σ ∈ J) → A ∈ J

variable {J B X t σ M N : Z} {S : Z → Prop} {q : Z → Z}

def projection (J B X t : Z) : Z :=
  filterPairs (prod B X) fun i x =>
    ∃ p ∈ J, pair i p ∈ t ∧ ∃ y ∈ J, p = pair x y

theorem projection_internal (m : ModelsZF J) (hB : B ∈ J) (hX : X ∈ J) (ht : t ∈ J) :
    projection J B X t ∈ J := by
  let v : Fin 1 → Z := fun _ => t
  apply m.filter (m.product hB hX) _ v (fun _ => ht)
    (.ex (.conj (.link (some (some none)) none (some (some (some (some 0)))))
      (.ex (.ordered (some (some none)) none (some none)))))
  intro i _ x _ z _
  simp only [Holds, Form.sat]
  apply exists_congr
  intro p
  apply and_congr_right
  intro hp
  let a := bindVar p (bindVar x (bindVar i (bindVar z v)))
  apply and_congr (Form.sat_link m.trans _ a (some (some none)) none
    (some (some (some (some 0)))) ht)
  apply exists_congr
  intro y
  apply and_congr_right
  intro _
  exact Form.sat_ordered m.trans _ (bindVar y a) (some (some none)) none (some none) hp

theorem projection_unique (ht : Surjects B σ t) :
    UniqueValues (projection J B X t) := by
  intro i x y hx hy
  obtain ⟨hix,p,_,hip,z,_,rfl⟩ := pair_filterPairs.mp hx
  obtain ⟨_,p',_,hip',z',_,rfl⟩ := pair_filterPairs.mp hy
  exact (pair_inj.mp ((ht.1.2 i (pair_mem_prod.mp hix).1).unique hip hip')).1

theorem projection_hit (m : ModelsZF J) (hσ : σ ∈ J)
    (ht : Surjects B σ t) {x y : Z} (hx : x ∈ X) (hp : pair x y ∈ σ) :
    ∃ i ∈ B, pair i x ∈ projection J B X t := by
  obtain ⟨i,hi,hit⟩ := ht.2 _ hp
  have hpJ := m.trans _ hσ hp
  exact ⟨i,hi,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hi,hx⟩,
    _,hpJ,hit,y,snd_in m.trans hpJ,rfl⟩⟩

def read (σ B v w : Z) :=
  filterPairs σ fun x y => ∃ i ∈ B, pair i x ∈ v ∧ pair i y ∈ w

theorem read_internal (m : ModelsZF J) (hσ : σ ∈ J)
    (hB : B ∈ J) {v w : Z} (hv : v ∈ J) (hw : w ∈ J) : read σ B v w ∈ J := by
  let env : Fin 3 → Z := ![B,v,w]
  have he : InModel J env := by
    intro i; fin_cases i
    · exact hB
    · exact hv
    · exact hw
  let label := fun i : Fin 3 => some (some (some i))
  apply m.filter hσ _ env he (.under (label 0)
    (.conj (.link none (some (some none)) (some (label 1)))
      (.link none (some none) (some (label 2)))))
  intro x _ y _ z _
  let a := bindVar y (bindVar x (bindVar z env))
  unfold Holds
  rw [Form.sat_under m.trans _ a (label 0) _ hB]
  apply exists_congr
  intro i
  apply and_congr_right
  intro _
  rw [Form.sat]
  exact and_congr
    (Form.sat_link m.trans _ (bindVar i a) none (some (some none)) (some (label 1)) hv)
    (Form.sat_link m.trans _ (bindVar i a) none (some none) (some (label 2)) hw)

/-- The test is reconstructed without ever applying q to σ or t. -/
theorem read_eq (m : ModelsZF J) (hm : M.IsTransitive) (hn : N.IsTransitive)
    (e : Elementary S M N q) (fix : ∀ i ∈ B, q i = i)
    (hσ : σ ∈ J) (ht : Surjects B σ t) (pad : projection J B X t ∈ M) :
    graphOn X q ∩ σ = read σ B (projection J B X t) (q (projection J B X t)) := by
  let v := projection J B X t
  have entry (i x : Z) (hi : i ∈ B) (hix : pair i x ∈ v) : pair i (q x) ∈ q v := by
    have h := e.entry hm hn pad hix
    rw [fix i hi] at h
    exact h
  ext p
  rw [mem_inter]
  constructor
  · rintro ⟨h,hp⟩
    obtain ⟨x,hx,rfl⟩ := mem_graphOn.mp h
    obtain ⟨i,hi,hix⟩ := projection_hit m hσ ht hx hp
    exact pair_filterPairs.mpr ⟨hp,i,hi,hix,entry i _ hi hix⟩
  · intro hp
    unfold read filterPairs at hp
    obtain ⟨hp,x,y,rfl,i,hi,hix,hiy⟩ := mem_sep.mp hp
    have hx := (pair_mem_prod.mp (pair_filterPairs.mp hix).1).2
    have unique := e.unique hm hn pad (projection_unique ht)
    exact ⟨pair_graphOn.mpr ⟨hx,unique hiy (entry i x hi hix)⟩,hp⟩
end Approx
end
end UniversalDet
