import Comparison.Reverse

/-! A bounded diagonal argument rules out self-comparison in ZF.
At a stage i, the recursion only queries subsets below i. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

theorem at_congr (eq : ∀ j ∈ i, j ∈ A ↔ j ∈ B) : At L F A i ↔ At L F B i := by
  have cut : A ∩ i = B ∩ i := by
    ext j
    rw [mem_inter,mem_inter]
    exact and_congr_left (eq j)
  simp only [At,slice_iff,cut]

def Solves (L F A i : Z) := ∀ j ∈ i, j ∈ A ↔ ¬ At L F A j

theorem agrees (ord : i.IsOrdinal) (p : Solves L F A i) (q : Solves L F B i) :
    ∀ j ∈ i, j ∈ A ↔ j ∈ B := by
  intro j
  induction j using ZFSet.mem_wf.induction with
  | h j ih =>
    intro hj
    rw [p j hj,q j hj]
    exact not_congr (at_congr (fun k hk => ih k hk (ord.mem_trans hk hj)))

def diagonalSet (D I L F : Z) :=
  I.sep fun i => ∃ A ∈ powers D I, Solves L F A i ∧ ¬ At L F A i

theorem diagonalSet_mem (m : ModelsZF D) (hi : I ∈ D) (hl : L ∈ D) (hf : F ∈ D) :
    diagonalSet D I L F ∈ powers D I := by
  have p : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      ∃ A ∈ v (some 0), Solves (v (some 1)) (v (some 2)) A (v none) ∧
        ¬ At (v (some 1)) (v (some 2)) A (v none)) := by
    unfold Solves At Slice
    firstOrder
  exact mem_powers.mpr ⟨p.sep m hi ![powers D I,L,F]
    (by intro j; fin_cases j; exact m.power _ hi; exact hl; exact hf),sep_subset⟩

theorem solves_diagonal (ord : I.IsOrdinal) (h : diagonalSet D I L F ∈ powers D I) :
    Solves L F (diagonalSet D I L F) I := by
  intro i
  induction i using ZFSet.mem_wf.induction with
  | h i ih =>
    intro hi
    have sol : Solves L F (diagonalSet D I L F) i :=
      fun j hj => ih j hj (ord.mem_trans hj hi)
    constructor
    · intro k
      obtain ⟨_,A,_,p,q⟩ := mem_sep.mp k
      exact fun r => q ((at_congr (agrees (ord.mem hi) sol p)).mp r)
    · exact fun q => mem_sep.mpr ⟨hi,_,h,sol,q⟩

theorem no_loop (m : ModelsZF D) (ord : I.IsOrdinal) (u : IsMeasure D I U)
    (hl : measures D I ∈ D) : ¬ Ketonen D I U U := by
  rintro ⟨F,hf,_,all⟩
  let A := diagonalSet D I (measures D I) F
  have h := diagonalSet_mem m (u.parts u.unit).1 hl hf
  have p := solves_diagonal ord h
  have eq : A = I \ test I (measures D I) F A := by
    ext i
    rw [mem_sdiff,test,mem_sep]
    by_cases hi : i ∈ I
    · simpa only [hi,true_and] using p i hi
    · exact iff_of_false (fun k => hi ((mem_powers.mp h).2 k)) (fun k => hi k.1)
  have e := all _ h
  have hA : A ∈ U := (u.decides A h).resolve_right (by
    intro k
    have eq' : I \ A = test I (measures D I) F A := by
      ext i
      rw [mem_sdiff,test,mem_sep]
      exact and_congr_right (fun hi => (not_congr (p i hi)).trans not_not)
    have yes := e.mpr (eq' ▸ k)
    exact u.excludes yes k)
  exact u.excludes (e.mp hA) (eq ▸ hA)

end
end UniversalDet.TA
