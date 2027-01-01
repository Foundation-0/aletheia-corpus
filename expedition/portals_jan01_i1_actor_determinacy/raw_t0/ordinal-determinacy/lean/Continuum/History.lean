import Continuum.Bound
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

variable {α : UniversalDet.Ord}

theorem history (m : ModelsZFC M) (i : α.toZFSet ∈ M) : HistoryDC M α := by
  intro X hx R hr total
  let I := α.toZFSet
  let H := (histories M I X).sep fun f => ∃ j ∈ I, IsFunc j X f
  have h := histories_mem m.1 i hx
  have t := (isOrdinal_toZFSet α).isTransitive
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ j ∈ v (some 0), IsFunc j (v (some 1)) (v none)) := by firstOrder
  have a : H ∈ M := e.sep m.1 h ![I,X] (by intro n; fin_cases n; exact i; exact hx)
  have w : ∀ f ∈ H, ∃ y ∈ X, pair f y ∈ R := by
    intro f hf
    obtain ⟨p,j,k,u⟩ := mem_sep.mp hf
    exact total _ k _ (m.1.trans _ h p) u
  obtain ⟨S,b,v,sub⟩ := Omega.select m a hx hr w
  have l : Seed.Total M I X S := by
    intro j hj f hf u
    have o : f ∈ H := mem_sep.mpr ⟨in_histories (t _ hj) hf u,j,hj,u⟩
    exact (isFunc_iff.mp v).2.2 _ o
  obtain ⟨F,c,g⟩ := Seed.deterministic m.1 (isOrdinal_toZFSet α) i hx b (isFunc_iff.mp v).2.1 l
  exact ⟨F,c,g.1,fun _ j _ p => sub (g.read t j p)⟩

theorem nested_of_descends (a : H ∈ M) (o : H.IsOrdinal) (m : G ∈ M)
    (f : IsFunc H (poset M I R K I) G)
    (l : Descends H (poset M I R K I) (inclusion (poset M I R K I)) G) :
    Nested M I R K H G := by
  refine ⟨a,m,f,?_⟩
  intro i j B E u v
  obtain ⟨hi,x⟩ := pair_mem_prod.mp (f.1 u)
  obtain ⟨hj,y⟩ := pair_mem_prod.mp (f.1 v)
  rcases (o.mem hi).mem_trichotomous (o.mem hj) with k|rfl|k
  · exact .inr (below_iff.mp (l _ hj _ k _ y _ x v u)).2.2
  · rw [isFunc_unique f u v]; exact .inl (fun _ i => i)
  exact .inl (below_iff.mp (l _ hi _ k _ x _ y u v)).2.2

namespace Arena
variable (d : Arena M I R κ)
include d

theorem small_level (a : α < κ) : α.toZFSet ∈ M :=
  d.base.model.trans _ d.levels (Ordinal.toZFSet_mem_toZFSet_iff.mpr a)

theorem ordinal_closed (a : α < κ) : OrdinalClosed M P₀ S₀ α := by
  intro β h G m f l
  have v := h.trans_lt a
  have n := nested_of_descends (d.small_level v) (isOrdinal_toZFSet β) m f l
  obtain ⟨B,hb,w⟩ := d.closed n (Ordinal.toZFSet_mem_toZFSet_iff.mpr v)
  exact ⟨_,hb,fun _ _ _ _ i => w _ _ i⟩

theorem old_lists (a : α < κ) (g : Generic M P₀ S₀ G)
    (w : F ∈ extension M G) (f : IsFunc α.toZFSet M F) : F ∈ M :=
  no_lists (d.forcing d.toBoard.all.1) (d.small_level a) (history d.zfc (d.small_level a))
    (d.ordinal_closed a) g w f

theorem old_subsets (a : α < κ) (x : X ∈ M) (g : Generic M P₀ S₀ G)
    (f : F ∈ M) (surj : Approx.Surjects α.toZFSet X F)
    (w : B ∈ extension M G) (s : B ⊆ X) : B ∈ M :=
  no_subsets (d.forcing d.toBoard.all.1) (d.small_level a) x (history d.zfc (d.small_level a))
    (d.ordinal_closed a) g f surj w s

theorem countably_closed : LiteralClosed M P₀ S₀ := by
  intro f m l
  have s : omegaZ ∈ λ₀ := Ordinal.toZFSet_mem_toZFSet_iff.mpr d.big.uncountable
  have q : ∀ i j : ℕ, i ≤ j → (f j).val ⊆ (f i).val := by
    intro i j o
    induction o with
    | refl => exact fun _ v => v
    | step u ih => exact fun _ v => ih ((below_iff.mp (l _)).2.2 v)
  have n : Nested M I R λ₀ omegaZ (playZ f) := by
    refine ⟨d.small_level d.big.uncountable,m,play_isFunc f,?_⟩
    intro i j B E x y
    obtain ⟨a,u⟩ := mem_range.mp x
    obtain ⟨b,v⟩ := mem_range.mp y
    rw [← (pair_inj.mp u).2,← (pair_inj.mp v).2]
    exact (le_total b a).imp (q _ _) (q _ _)
  obtain ⟨B,hb,w⟩ := d.closed n s
  exact ⟨B,hb,fun i => w _ _ (mem_range.mpr ⟨i,rfl⟩)⟩

end Arena

end
end CanonicalContinuum.Coding
