import Comparison.Comparison

/-! Internal tables for strict prefix tests. No filter property
is imposed on the sections of a reduction. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion
variable {G K W R j k x y : Z}


variable {n : ℕ} {v : Fin n → Z} {P : Binary (Fin n)}

theorem section_graph (m : ModelsZF D) (hi : I ∈ D) (hb : B ∈ D) (p : Definable P)
    (hv : InModel D v) :
    ∃ F ∈ D, IsFunc I (powers D B) F ∧
      ∀ i ∈ I, pair i (B.sep (P D v i)) ∈ F := by
  have h : InModel D (Fin.cases B v) := Fin.cases hb hv
  have r := internal_pairs m (m.product hi (m.power _ hb)) (test_code (@p)) h
  let R := filterPairs (prod I (powers D B)) (GraphTest P D (Fin.cases B v))
  have ready (i : Z) (e : i ∈ I) : pair i (B.sep (P D v i)) ∈ R :=
    pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨e,mem_powers.mpr
      ⟨section_mem m hb (@p) hv (m.trans _ hi e),sep_subset⟩⟩,fun _ t => mem_sep.trans (and_iff_right t)⟩
  refine ⟨_,r,⟨sep_subset,?_⟩,ready⟩
  intro i e
  refine ⟨_,ready _ e,?_⟩
  intro Y y
  obtain ⟨t,q⟩ := pair_filterPairs.mp y
  exact (test_eq (D := D) (v := v) (P := P) (a := i) (mem_powers.mp (pair_mem_prod.mp t).2).2).mp q

def Reduces (D I U V : Z) :=
  ∃ L ∈ D, ∃ F ∈ D, ∀ A ∈ powers D I, A ∈ U ↔ test I L F A ∈ V

theorem Ketonen.reduces (m : ModelsZF D) (hi : I ∈ D) (k : Ketonen D I U V) :
    Reduces D I U V := by
  obtain ⟨_,h,_,t⟩ := k
  exact ⟨_,measures_internal m hi,_,h,t⟩

theorem no_reduction (m : ModelsZF D) (ord : I.IsOrdinal) (u : IsMeasure D I U) :
    ¬ Reduces D I U U := by
  rintro ⟨L,hl,F,hf,all⟩
  let A := diagonalSet D I L F
  have h := diagonalSet_mem m (u.parts u.unit).1 hl hf
  have p := solves_diagonal ord h
  have eq : A = I \ test I L F A := by
    ext i
    rw [mem_sdiff,test,mem_sep]
    by_cases hi : i ∈ I
    · simpa only [hi,true_and] using p i hi
    · exact iff_of_false (fun k => hi ((mem_powers.mp h).2 k)) (fun k => hi k.1)
  have e := all _ h
  have hA : A ∈ U := (u.decides A h).resolve_right (by
    intro k
    have eq' : I \ A = test I L F A := by
      ext i
      rw [mem_sdiff,test,mem_sep]
      exact and_congr_right (fun hi => (not_congr (p i hi)).trans not_not)
    have yes := e.mpr (eq' ▸ k)
    exact u.excludes yes k)
  exact u.excludes (e.mp hA) (eq ▸ hA)

def NextTest (X I L F K G i B : Z) :=
  ∃ A ∈ X, (∀ j ∈ I, j ∈ A ↔ At L F B j) ∧ At K G A i

theorem Reduces.trans (m : ModelsZF D) (hi : I ∈ D) (ord : I.IsOrdinal)
    (p : Reduces D I U V) (q : Reduces D I V T) : Reduces D I U T := by
  obtain ⟨L,hl,F,hf,f⟩ := p
  obtain ⟨K,hk,G,hg,g⟩ := q
  have hx : powers D I ∈ D := m.power _ hi
  have c : Definable (α := Fin 6) (fun _ v => NextTest (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) := by
    intro β k i B
    unfold NextTest At Slice
    firstOrder
  have a : InModel D ![powers D I,I,L,F,K,G] := by
    intro j; fin_cases j
    exact hx
    exact hi
    exact hl
    exact hf
    exact hk
    exact hg
  obtain ⟨R,hr,fn,h⟩ := section_graph m hi hx (@c) a
  have ok {B} (hb : B ∈ D) : test I L F B ∈ powers D I :=
    mem_powers.mpr ⟨test_internal m hi hl hf hb,sep_subset⟩
  refine ⟨powers D (powers D I),m.power _ hx,_,hr,?_⟩
  intro A ha
  obtain ⟨ad,sub⟩ := mem_powers.mp ha
  have eq : test I (powers D (powers D I)) R A = test I K G (test I L F A) := by
    ext i
    by_cases e : i ∈ I
    · have t : A ∩ i ∈ powers D I := mem_powers.mpr
        ⟨m.intersection ad (m.trans _ hi e),fun _ b => sub (mem_inter.mp b).1⟩
      rw [test_iff fn (h i e),mem_sep,and_iff_right t]
      change NextTest (powers D I) I L F K G i (A ∩ i) ↔ _
      have same : At K G (test I L F (A ∩ i)) i ↔ At K G (test I L F A) i := by
        apply at_congr
        intro j hj
        rw [test,mem_sep,test,mem_sep]
        exact and_congr_right (fun _ => at_congr (fun k k' =>
          mem_inter.trans (and_iff_left ((ord.mem e).mem_trans k' hj))))
      rw [test,mem_sep,and_iff_right e,← same]
      constructor
      · rintro ⟨Y,hy,z,v⟩
        have eq : Y = test I L F (A ∩ i) := by
          ext j
          rw [test,mem_sep]
          exact ⟨fun l => ⟨(mem_powers.mp hy).2 l,(z j ((mem_powers.mp hy).2 l)).mp l⟩,
            fun l => (z j l.1).mpr l.2⟩
        exact eq ▸ v
      · exact fun v => ⟨_,ok (mem_powers.mp t).1,fun j l => mem_sep.trans (and_iff_right l),v⟩
    · exact iff_of_false (fun l => e (mem_sep.mp l).1) (fun l => e (mem_sep.mp l).1)
  rw [eq,f A ha,g _ (ok ad)]

end
end UniversalDet.TA
