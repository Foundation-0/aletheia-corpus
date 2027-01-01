import Foundations.Coverage

/-! Bound the section's part of any ambient set by a single level.
Then bound all witnesses needed for one formula on an initial segment. -/
namespace UniversalDet.Foundations.Construct
noncomputable section
open ZFSet Search.Code.Listing
variable {M X F A B : Z} {α : Ord} {ι : Type}

def Reached : Forcing.Binary (Fin 2) := fun M v x i =>
  OrdinalTest i ∧ ∃ Y ∈ M, Layer M (v 0) (v 1) i Y ∧ x ∈ Y

theorem reached_code : Forcing.Definable Reached := by
  intro β f x i
  unfold Reached
  apply Expressible.conj
  · unfold OrdinalTest
    firstOrder
  apply Expressible.bound
  apply Expressible.conj (layer_code _ _ _ _)
  firstOrder

theorem bound (m : ModelsZF M) (hx : X ∈ M) (hf : F ∈ M) (ha : A ∈ M) :
    ∃ α : Ord, α.toZFSet ∈ M ∧ ∀ a ∈ A, RelL M X F a → a ∈ stage X F α := by
  obtain ⟨T,ht,w⟩ := Forcing.collection m ha (T := Reached) reached_code
    (show InModel M ![X,F] by intro i; fin_cases i; exact hx; exact hf)
  refine ⟨_,m.rankOrdinal ht,?_⟩
  intro a h r
  obtain ⟨i,hi,o,Y,hy,k,l⟩ := w _ h r
  have q := m.trans _ ht hi
  rw [← (ordinal_iff.mp o).toZFSet_rank_eq] at q k
  obtain rfl := (layer_iff m hx hf q hy).mp k
  exact mono (rank_lt_of_mem hi).le l

theorem Cover.restrict {φ : Form ι} (h : Cover M X F A B φ)
    (k : ∀ a ∈ B, RelL M X F a → a ∈ stage X F α) :
    Cover M X F A (stage X F α) φ := by
  induction φ with
  | eq | mem | pred => exact True.intro
  | neg p ih => exact ih h
  | conj p q i j => exact ⟨i h.1,j h.2⟩
  | ex p ih =>
    refine ⟨ih h.1,fun u hu e => ?_⟩
    obtain ⟨y,b,r⟩ := h.2 _ hu e
    exact ⟨_,k _ b r.1,r⟩

def Growth (φ : Form ι) : Recurrence.Rule := fun M X F i j =>
  ∃ B ∈ M, Layer M X F j B ∧
    ∀ k ∈ i, ∀ A ∈ M, Layer M X F k A → Cover M X F A B φ

theorem growth_code [Fintype ι] (φ : Form ι) : Recurrence.Code (Growth φ) := by
  intro β x f i j
  unfold Growth
  apply Expressible.bound
  apply Expressible.conj (layer_code _ _ _ _)
  apply Expressible.boundedAll
  apply Expressible.univ
  apply Expressible.impl (layer_code _ _ _ _)
  apply cover_code

theorem down (φ : Form ι) : Closing.Down (Growth φ) M X F := by
  rintro a b c le ⟨B,hb,l,h⟩
  refine ⟨_,hb,l,fun k hk => h k ?_⟩
  obtain ⟨i,lt,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hk
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt.trans_le le)

theorem growth [Fintype ι] (m : ModelsZF M) (hx : X ∈ M) (hf : F ∈ M) (φ : Form ι) :
    Closing.Total (Growth φ) M X F := by
  intro i hi
  obtain ⟨B,hb,c⟩ := cover_exists m hx hf (stage_value m hx hf hi).1 φ
  obtain ⟨a,ha,u⟩ := bound m hx hf hb
  let j := max i a + 1
  have jm : j.toZFSet ∈ M := by
    have t : (max i a).toZFSet ∈ M := by
      rcases le_total i a with l|l
      · rwa [max_eq_right l]
      rwa [max_eq_left l]
    rw [show j = max i a + 1 from rfl,Ordinal.toZFSet_add_one]
    exact m.adjoin t t
  have l : i < j := (le_max_left i a).trans_lt (Order.lt_succ _)
  have r : a < j := (le_max_right i a).trans_lt (Order.lt_succ _)
  have hm := (stage_value m hx hf jm).1
  refine ⟨j,l,jm,_,hm,(layer_iff m hx hf jm hm).mpr rfl,?_⟩
  intro k hk A hA d
  obtain ⟨b,t,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hk
  obtain rfl := (layer_iff m hx hf (m.trans _ hi hk) hA).mp d
  exact (c.restrict u).mono (mono t.le) (mono r.le)

end
end UniversalDet.Foundations.Construct
