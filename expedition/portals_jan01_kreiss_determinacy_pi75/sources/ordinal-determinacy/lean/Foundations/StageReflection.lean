import Foundations.StageBounds

/-! Lévy reflection inside a relativized constructible section.
Only the formula under consideration and its subformulas are reflected. -/
namespace UniversalDet.Foundations.Construct
noncomputable section
open ZFSet Order
variable {M X F A : Z} {α δ : Ord} {ι : Type}

theorem finite_stage [Fintype ι] (lim : IsSuccLimit δ)
    {v : ι → Z} (hv : InModel (stage X F δ) v) :
    ∃ β < δ, InModel (stage X F β) v := by
  classical
  suffices ∀ s : Finset ι, ∃ β < δ, ∀ i ∈ s, v i ∈ stage X F β by
    obtain ⟨β,lt,k⟩ := this Finset.univ
    exact ⟨β,lt,fun i => k i (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0,lim.bot_lt,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨β,l,u⟩ := ih
    obtain ⟨γ,k,h⟩ := (limit lim).mp (hv i)
    refine ⟨_,max_lt l k,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|t
    · exact mono (le_max_right _ _) h
    exact mono (le_max_left _ _) (u j t)

theorem Cover.union [fi : Fintype ι] (φ : Form ι) (lim : IsSuccLimit δ)
    (h : ∀ β < δ, ∃ γ < δ, Cover M X F (stage X F β) (stage X F γ) φ) :
    Cover M X F (stage X F δ) (stage X F δ) φ := by
  induction φ generalizing fi with
  | eq | mem | pred => exact True.intro
  | neg p ih => exact ih h
  | conj p q l r =>
    constructor
    · apply l
      intro β t
      obtain ⟨_,k,c⟩ := h _ t
      exact ⟨_,k,c.1⟩
    apply r
    intro β t
    obtain ⟨_,k,c⟩ := h _ t
    exact ⟨_,k,c.2⟩
  | ex p ih =>
    constructor
    · apply ih
      intro β t
      obtain ⟨_,k,c⟩ := h _ t
      exact ⟨_,k,c.1⟩
    intro v hv e
    obtain ⟨β,t,u⟩ := finite_stage lim hv
    obtain ⟨_,k,c⟩ := h _ t
    obtain ⟨y,hy,r⟩ := c.2 _ u e
    exact ⟨_,Construct.mono k.le hy,r⟩

theorem Cover.truth {φ : Form ι} (h : Cover M X F A A φ)
    (sub : A ⊆ sectionL M X F) (v : ι → Z) (hv : InModel A v) :
    φ.sat A (· ∈ F) v ↔ φ.sat (sectionL M X F) (· ∈ F) v := by
  induction φ with
  | eq | mem | pred => rfl
  | neg p ih => exact not_congr (ih h v hv)
  | conj p q i j => exact and_congr (i h.1 v hv) (j h.2 v hv)
  | ex p ih =>
    have k (a : Z) (ha : a ∈ A) : InModel A (bindVar a v) := by
      rintro (_|i); exact ha; exact hv i
    constructor
    · rintro ⟨y,hy,u⟩
      exact ⟨_,sub hy,(ih h.1 _ (k y hy)).mp u⟩
    rintro ⟨y,hy,u⟩
    obtain ⟨z,hz,_,r⟩ := h.2 v hv ⟨y,(mem_sep.mp hy).1,(mem_sep.mp hy).2,u⟩
    exact ⟨_,hz,(ih h.1 _ (k z hz)).mpr r⟩

theorem stage_sub (m : ModelsZF M) (hx : X ∈ M) (hf : F ∈ M) (hi : α.toZFSet ∈ M) :
    stage X F α ⊆ sectionL M X F :=
  fun _ k => (mem_section m hx hf).mpr ⟨_,hi,k⟩

theorem reflects [Fintype ι] (m : ModelsZF M) (hx : X ∈ M) (hf : F ∈ M)
    (hi : α.toZFSet ∈ M) (φ : Form ι) :
    ∃ δ > α, δ.toZFSet ∈ M ∧
      ∀ v, InModel (stage X F δ) v →
        (φ.sat (stage X F δ) (· ∈ F) v ↔ φ.sat (sectionL M X F) (· ∈ F) v) := by
  obtain ⟨δ,l,hd,lim,u⟩ := Closing.point m hx hf hi (growth_code φ) (growth m hx hf φ) (down φ)
  refine ⟨δ,l,hd,Cover.truth (Cover.union φ lim ?_) (stage_sub m hx hf hd)⟩
  intro β t
  obtain ⟨γ,r,B,hb,k,h⟩ := u _ (lim.succ_lt t)
  have gm := m.trans _ hd (Ordinal.toZFSet_mem_toZFSet_iff.mpr r)
  obtain rfl := (layer_iff m hx hf gm hb).mp k
  have bm := m.trans _ hd (Ordinal.toZFSet_mem_toZFSet_iff.mpr t)
  have ha := (stage_value m hx hf bm).1
  exact ⟨_,r,h _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_succ β)) _ ha
    ((layer_iff m hx hf bm ha).mpr rfl)⟩

end
end UniversalDet.Foundations.Construct
