import UniversalDet.Neeman
import UniversalDet.TransitiveBound

/-!
# Actual generic filters over countable sets
Separate the bound on the conditions from the set of dense subsets.
-/
namespace UniversalDet.Forcing
noncomputable section
open ZFSet Search.Code

variable {M W : Z} {C : Z → Prop} {le : Z → Z → Prop}

theorem through (count : (M : Set Z).Countable) (ne : M.Nonempty)
    (inW : ∀ p, C p → p ∈ W)
    (refl : ∀ p, C p → le p p)
    (trans : ∀ p q r, C p → C q → C r → le p q → le q r → le p r)
    {p : Z} (hp : C p) :
    ∃ g, MeetsGround M C le g ∧ p ∈ g := by
  obtain ⟨e,enum⟩ := count.exists_eq_range ne
  let A := { p : Z // C p }
  have step (n : ℕ) (q : A) :
      ∃ r : A, le r.val q.val ∧ (Dense C le (e n) → r.val ∈ e n) := by
    by_cases hd : Dense C le (e n)
    · obtain ⟨r,hr,h⟩ := hd.2.1 _ q.property
      exact ⟨⟨r,hd.1 r hr⟩,h,fun _ => hr⟩
    · exact ⟨q,refl _ q.property,fun h => (hd h).elim⟩
  choose f hf using step
  let s : ℕ → A := Nat.rec ⟨p,hp⟩ f
  have desc (i j : ℕ) (h : i ≤ j) : le (s j).val (s i).val := by
    induction j, h using Nat.le_induction with
    | base => exact refl _ (s i).property
    | succ j _ ih =>
      exact trans _ _ _ (s (j+1)).property (s j).property (s i).property
        (hf j (s j)).1 ih
  let g := W.sep (fun q => C q ∧ ∃ n, le (s n).val q)
  have mem (n) : (s n).val ∈ g :=
    mem_sep.mpr ⟨inW _ (s n).property,(s n).property,n,refl _ (s n).property⟩
  refine ⟨g,⟨⟨_,mem 0⟩,fun _ h => (mem_sep.mp h).2.1,?_,?_,?_⟩,mem 0⟩
  · intro q hq r hr h
    obtain ⟨_,hc,n,hn⟩ := mem_sep.mp hq
    exact mem_sep.mpr ⟨inW _ hr,hr,n,trans _ _ _ (s n).property hc hr hn h⟩
  · intro q hq r hr
    obtain ⟨_,cq,i,hi⟩ := mem_sep.mp hq
    obtain ⟨_,cr,j,hj⟩ := mem_sep.mp hr
    exact ⟨_,mem (max i j),
      trans _ _ _ (s _).property (s i).property cq (desc _ _ (le_max_left _ _)) hi,
      trans _ _ _ (s _).property (s j).property cr (desc _ _ (le_max_right _ _)) hj⟩
  · intro D hD hd
    have h : D ∈ Set.range e := enum ▸ (show D ∈ (M : Set Z) from hD)
    obtain ⟨i,rfl⟩ := h
    exact ⟨_,mem (i+1),(hf i (s i)).2 hd⟩

theorem finite_mem (m : ModelsZF M) {p : Z} (h : ∃ l : List Z, ∀ x : Z, x ∈ p ↔ x ∈ l)
    (inc : p ⊆ M) : p ∈ M := by
  obtain ⟨l,h⟩ := h
  induction l generalizing p with
  | nil =>
    have e : p = ∅ := ZFSet.ext fun x => by simp [h]
    rw [e]
    exact m.empty
  | cons a l ih =>
    let q := p.sep fun x => x ∈ l
    have eq (x) : x ∈ q ↔ x ∈ l :=
      (mem_sep.trans (and_iff_right_of_imp fun hx => (h x).mpr (List.mem_cons_of_mem _ hx)))
    have hp : p = insert a q := by
      ext z
      rw [h,List.mem_cons,mem_insert_iff,eq]
    exact hp.symm ▸ m.adjoin (inc ((h a).mpr List.mem_cons_self))
      (ih (fun _ hz => inc (mem_sep.mp hz).1) eq)

theorem collapse_generic (m : ModelsZF W) (count : (W : Set Z).Countable)
    {δ : Ord} (hd : δ.toZFSet ∈ W) :
    ∃ g, MeetsGround W (FiniteCollapse δ) (fun p q => q ⊆ p) g := by
  have inc (p) (hp : FiniteCollapse δ p) : p ∈ W :=
    finite_mem m hp.1 fun _ h => m.trans _ (m.product m.omega_mem hd) (hp.2.2 h)
  have bot : FiniteCollapse δ ∅ :=
    ⟨⟨[],by simp⟩,fun _ _ _ h => False.elim (notMem_empty _ h),fun _ h =>
      False.elim (notMem_empty _ h)⟩
  obtain ⟨g,h,_⟩ := through count ⟨_,m.empty⟩ inc
    (le := fun p q => q ⊆ p) (fun _ _ _ h => h)
    (fun _ _ _ _ _ _ h k _ z => h (k z)) bot
  exact ⟨g,h⟩
end
end UniversalDet.Forcing
