import Comparison.Growing

/-! Unions of strictly increasing chains of old finite graphs.
The only set of stages needed to form the play is its range in D. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion
namespace Tuples
variable {x y : ℕ → Z} {n k : ℕ}

theorem components (m : ModelsZF D) (ha : A ∈ D) (hb : B ∈ D)
    (hx : ∀ n, x n ∈ A) (hy : ∀ n, y n ∈ B)
    (h : ZFSet.range (fun n => pair (x n) (y n)) ∈ D) :
    ZFSet.range x ∈ D ∧ ZFSet.range y ∈ D := by
  let R := ZFSet.range (fun n => pair (x n) (y n))
  have a : ZFSet.range x = A.sep (fun z => ∃ b ∈ B, pair z b ∈ R) := by
    ext z
    rw [mem_range,mem_sep]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨hx i,_,hy i,mem_range.mpr ⟨i,rfl⟩⟩
    · rintro ⟨_,b,_,t⟩
      obtain ⟨i,e⟩ := mem_range.mp t
      exact ⟨_,(pair_inj.mp e).1⟩
  have b : ZFSet.range y = B.sep (fun z => ∃ a ∈ A, pair a z ∈ R) := by
    ext z
    rw [mem_range,mem_sep]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨hy i,_,hx i,mem_range.mpr ⟨i,rfl⟩⟩
    · rintro ⟨_,a,_,t⟩
      obtain ⟨i,e⟩ := mem_range.mp t
      exact ⟨_,(pair_inj.mp e).2⟩
  have u : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    ∃ b ∈ v (some 0), pair (v none) b ∈ v (some 1)) := by firstOrder
  have t : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    ∃ a ∈ v (some 0), pair a (v none) ∈ v (some 1)) := by firstOrder
  rw [a,b]
  exact ⟨u.sep m ha ![B,R] (by intro i; fin_cases i; exact hb; exact h),
    t.sep m hb ![A,R] (by intro i; fin_cases i; exact ha; exact h)⟩

theorem length_lt (f : IsFunc (natZ n) X s) (g : IsFunc (natZ k) X t)
    (l : Prolong s t) : n < k := by
  by_contra bad
  have sub : natZ k ⊆ natZ n := by
    intro i hi
    obtain ⟨j,lt,rfl⟩ := natZ_cases hi
    exact natZ_lt.mpr (by omega)
  apply l.2
  ext z
  refine ⟨l.1 _,?_⟩
  intro hz
  obtain ⟨i,hi,a,_,rfl⟩ := mem_prod.mp (g.1 hz)
  obtain ⟨b,hb,_⟩ := f.2 _ (sub hi)
  rw [(isFunc_iff.mp g).2.1 hz (l.1 _ hb)]
  exact hb

theorem tower (m : ModelsZF D) (old : ZFSet.range x ∈ D)
    (h : ∀ n, x n ∈ Positions D X) (inc : ∀ n, Prolong (x n) (x (n+1))) :
    ∃ y : Play (Letter X), playZ y ∈ D ∧
      (∀ n, x n ⊆ playZ y) ∧ ∀ n, posZ (prefixAt y n) ⊆ x n := by
  let F := ⋃₀ ZFSet.range x
  have part (i : ℕ) : x i ⊆ F :=
    fun _ k => mem_sUnion.mpr ⟨_,mem_range.mpr ⟨i,rfl⟩,k⟩
  have fromStage {z : Z} (k : z ∈ F) : ∃ n, z ∈ x n := by
    obtain ⟨a,ha,u⟩ := mem_sUnion.mp k
    obtain ⟨i,rfl⟩ := mem_range.mp ha
    exact ⟨_,u⟩
  have mono {i j : ℕ} (le : i ≤ j) : x i ⊆ x j := by
    induction le with
    | refl => exact fun _ e => e
    | step _ ih => exact fun _ e => (inc _).1 _ (ih e)
  have size (i : ℕ) : ∃ k : ℕ, i ≤ k ∧ IsFunc (natZ k) X (x i) := by
    induction i with
    | zero =>
      obtain ⟨l,e⟩ := as_list (h 0)
      exact ⟨_,Nat.zero_le _,e ▸ posZ_isFunc l⟩
    | succ i ih =>
      obtain ⟨k,le,f⟩ := ih
      obtain ⟨l,e⟩ := as_list (h (i+1))
      have g : IsFunc (natZ l.length) X (x (i+1)) := e ▸ posZ_isFunc l
      exact ⟨_,Nat.lt_of_le_of_lt le (length_lt f g (inc i)),g⟩
  have atStage (n : ℕ) {i : ℕ} (lt : i < n) : ∃ a, pair (natZ i) a ∈ x n := by
    obtain ⟨_,le,fn⟩ := size n
    obtain ⟨a,k,_⟩ := fn.2 _ (natZ_lt.mpr (lt.trans_le le))
    exact ⟨_,k⟩
  have uniq : UniqueValues F := by
    intro i a b k l
    obtain ⟨u,p⟩ := fromStage k
    obtain ⟨v,q⟩ := fromStage l
    obtain ⟨_,_,f⟩ := size (max u v)
    exact (isFunc_iff.mp f).2.1 (mono (le_max_left u v) p) (mono (le_max_right u v) q)
  have fn : IsFunc omegaZ X F := by
    constructor
    · intro z hz
      obtain ⟨i,k⟩ := fromStage hz
      exact (mem_powerset.mp (mem_inter.mp (mem_sep.mp (h i)).1).1) k
    · intro i hi
      obtain ⟨n,rfl⟩ := omegaZ_cases hi
      obtain ⟨_,e⟩ := atStage _ (Nat.lt_succ_self n)
      exact ⟨_,part _ e,fun _ k => uniq k (part _ e)⟩
  obtain ⟨y,e⟩ := isFunc_iff_play.mp fn
  refine ⟨y,e.symm ▸ m.union _ old,fun n => e.symm ▸ part n,?_⟩
  intro n z hz
  obtain ⟨i,lt,rfl⟩ := (Match.history_mem _ _ _).mp hz
  obtain ⟨a,ha⟩ := atStage n lt
  have k : pair (natZ i) (y i).val ∈ F := e ▸ (seqZ_apply _ _ _).mpr rfl
  rw [uniq k (part n ha)]
  exact ha

end Tuples

end
end UniversalDet.TA
