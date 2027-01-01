import Continuum.History
namespace CanonicalContinuum.Coding
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Matrix
noncomputable section
variable {M I R K C D B E F G J H U V X A L x y z t u i j a b c : Z}

variable {κ : UniversalDet.Ord} {p q r s T : Z}
local notation "λ₀" => κ.toZFSet
local notation "P₀" => poset M I R λ₀ I
local notation "S₀" => inclusion P₀

local notation "A₀" => prod I λ₀
local notation "L₀" => order I R λ₀
local notation "F₀" => space M A₀

/-- Entry i is the condition AFTER operation i. A point of the initial
club at or below i which has survived all previous operations is retained. -/
def Retains (M I R : Z) (κ : UniversalDet.Ord) (C G : Z) :=
  ∀ i ∈ κ.toZFSet, ∀ B D, pair i B ∈ G → Stage M I R κ D B →
    ∀ a ∈ C, a ∈ i ∨ a = i →
      (∀ j ∈ i, ∀ E F, pair j E ∈ G → Stage M I R κ F E → a ∈ F) → a ∈ D

namespace Arena
variable (d : Arena M I R κ)
include d

theorem fusion_high (c : Omega.Club M κ C) (n : Nested M I R λ₀ λ₀ G)
    (w : Retains M I R κ C G) : Omega.Unbounded λ₀ (survivors M I R λ₀ λ₀ G) := by
  have k := c.inter ((d.levels_list n).diagonal d.zfc d.big) d.zfc d.big
  intro x hx
  obtain ⟨a,ha,l,v⟩ := ((Omega.closed_iff k.mem).mpr k).2.1 _ hx
  obtain ⟨ac,ad⟩ := mem_inter.mp v
  refine ⟨a,ha,l,(d.survive n).mpr ⟨ha,?_⟩⟩
  intro i
  induction i using ZFSet.inductionOn with
  | _ i ih =>
    intro D B h b
    have hi := (pair_mem_prod.mp (n.fn.1 h)).1
    rcases (d.ordinal.mem ha).mem_trichotomous (d.ordinal.mem hi) with u|u|u
    · exact w _ hi _ _ h b _ ac (.inl u) (fun j hj _ _ p f => ih j hj _ _ p f)
    · exact w _ hi _ _ h b _ ac (.inr u) (fun j hj _ _ p f => ih j hj _ _ p f)
    exact (mem_sep.mp ad).2 i u hi D b.club.mem ((d.level_iff n).mpr ⟨B,h,b⟩)

theorem fusion (c : Omega.Club M κ C) (n : Nested M I R λ₀ λ₀ G)
    (w : Retains M I R κ C G) :
    ∃ D E, Stage M I R κ D E ∧
      (∀ i B, pair i B ∈ G → relates S₀ E B) ∧
      (∀ a ∈ λ₀, a ∈ D ↔ ∀ i F B, pair i B ∈ G → Stage M I R κ F B → a ∈ F) ∧
      (∀ x ∈ F₀, x ∈ E ↔ ∀ i B, pair i B ∈ G → x ∈ B) := by
  have h := d.fusion_high c n w
  exact ⟨_,_,d.bound_stage n h,fun _ _ p => d.bound_le n h p,
    fun _ ha => (d.survive n).trans (and_iff_right ha),
    fun _ hx => (d.bound_iff n).trans (and_iff_right hx)⟩

theorem keep_limit (n : Nested M I R λ₀ J G) (l : J ∈ λ₀)
    (b : Stage M I R κ C B) (ne : J.Nonempty)
    (w : ∀ i D E, pair i E ∈ G → Stage M I R κ D E → Keeps C B H D E) :
    Stage M I R κ (survivors M I R λ₀ J G) (bound M I R λ₀ J G) ∧
      Keeps C B H (survivors M I R λ₀ J G) (bound M I R λ₀ J G) := by
  obtain ⟨i,hi⟩ := ne
  obtain ⟨E,v,_⟩ := n.fn.2 _ hi
  obtain ⟨D,c,f⟩ := club_iff.mp (pair_mem_prod.mp (n.fn.1 v)).2
  have e : Stage M I R κ D E := ⟨c,f⟩
  have y := w _ _ _ v e
  refine ⟨d.bound_stage n (d.short n l),fun _ p => y.1 (((d.bound_iff n).mp p).2 _ _ v),?_⟩
  ext a
  constructor
  · intro p
    obtain ⟨k,s⟩ := mem_inter.mp p
    rw [← y.2]
    exact mem_inter.mpr ⟨((d.survive n).mp k).2 _ _ _ v e,s⟩
  intro p
  refine mem_inter.mpr ⟨(d.survive n).mpr ⟨b.club.sub (mem_inter.mp p).1,?_⟩,(mem_inter.mp p).2⟩
  intro i D E g t
  have k := (w i D E g t).2
  rw [← k] at p
  exact (mem_inter.mp p).1

end Arena

end
end CanonicalContinuum.Coding
