import Goldberg.Blocks

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}
variable {h k : Z → Z}
variable {M N O : Z}

theorem key_old (m : ModelsZF D) (b : B ∈ D) : Fn D (blockKey D B) := by
  have l := (arg_cont (A₀ := fun _ => True) m).1
  have r := (param_cont (A₀ := fun _ => True) m).1
  have n := number_fn m
  unfold blockKey rowNo normAt left
  generalize numberOf = c₀ at n ⊢
  generalize arg D = a₀ at l ⊢
  generalize param D = p₀ at r ⊢
  model

theorem key_typed (book : File D A F K B) (l : ∀ i ∈ omegaZ, ev F i ⊆ A)
    (h : omegaZ ⊆ A) (a : x ∈ Cantor D) : blockKey D B x ∈ prod A A := by
  have m := book.bound.zf
  have j : rowNo D x ∈ omegaZ := number_in m (col_mem m 1 a)
  exact pair_mem_prod.mpr ⟨h j,l _ j (value (book.entries j).2.1 (col_mem m 2 a))⟩

theorem hit_key (book : File D A F K B) (j : i ∈ omegaZ) (b : y ∈ ev F i) :
    ∃ x ∈ Cantor D, blockKey D B x = pair i y := by
  have m := book.bound.zf
  obtain ⟨a,v,n,e⟩ := point_marker m j
  obtain ⟨z,t,rfl⟩ := im_iff.mp ((book.entries j).2.2 b)
  obtain ⟨d,_,p,q⟩ := CodesAD.links m 0 v t
  exact ⟨_,d,by rw [blockKey,rowNo,arg,param,p,q,numberOf,ite_eq_left n,e]⟩

theorem blocks_length (book : File D A F K B) (o : A.IsOrdinal)
    (l : ∀ i ∈ omegaZ, ev F i ⊆ A) (h : omegaZ ⊆ A) (q : ∀ x ∈ A, ∃ i ∈ omegaZ, x ∈ ev F i)
    (v : ∀ i ∈ omegaZ, (ev F i).IsOrdinal) :
    ∃ L ∈ D, L.IsOrdinal ∧ A ⊆ L ∧ ∃ P, RankedCover D L P := by
  have m := book.bound.zf
  have z := key_old m book.old
  have c := cantor_mem m
  have p : Pred₂ D (fun x y => BlockLess D B y x) := by
    unfold BlockLess Later left right
    generalize blockKey D B = key at z ⊢
    model
  obtain ⟨R,r,_,e⟩ := Pullback.coded m c c p
  have t (x) (a : x ∈ Cantor D) (y) (b : y ∈ Cantor D) :
      pair x y ∈ R ↔ BlockLess D B y x := by rw [e,and_iff_right a,and_iff_right b]
  have u := lex_ordered m book.base o
  have k := fun x (a : x ∈ Cantor D) => key_typed book l h a
  have d : Order D (Cantor D) R := by
    apply order_of_proper m c r
    apply proper_of_values (f := fun x => score D (prod A A) (lexEdges A) (blockKey D B x))
      u.ordinal (fun _ a => u.value (k _ a))
    intro x a y b
    rw [t _ a _ b,u.exact_lt (k _ a) (k _ b),lex_step (k _ a) (k _ b)]
    rfl
  refine ⟨_,d.old,d.ordinal,?_,_,⟨graph_mem m c (score_fn m c r),graph_fn (fun _ j => d.value j),
    ?_⟩,?_⟩
  · have b (i) (j : i ∈ omegaZ) (y) :
        y ∈ ev F i → ∀ x ∈ Cantor D, blockKey D B x = pair i y → y ⊆ score D (Cantor D) R x := by
      induction y using ZFSet.inductionOn with
      | _ y ih =>
        intro a x b c z l
        have a' := (v _ j).mem_trans l a
        obtain ⟨w,g,f⟩ := hit_key book j a'
        have u := ih _ l a' _ g f
        have s := d.lower b g ((t _ b _ g).mpr (by
          unfold BlockLess Later
          rw [c,f,left_pair,left_pair,right_pair,right_pair]
          exact .inr ⟨rfl,l⟩))
        rcases (((v _ j).mem a').subset_iff_eq_or_mem (d.ordinal.mem (d.value g))).mp u with e|e
        · rwa [e]
        exact (d.ordinal.mem (d.value b)).mem_trans e s
    intro y a
    obtain ⟨i,j,w⟩ := q _ a
    obtain ⟨x,g,u⟩ := hit_key book j w
    rcases ((o.mem a).subset_iff_eq_or_mem (d.ordinal.mem (d.value g))).mp (b _ j _ w _ g u) with z|z
    · rw [z]; exact d.value g
    exact d.ordinal.mem_trans z (d.value g)
  · intro y a
    obtain ⟨x,b,rfl⟩ := im_iff.mp a
    exact im_iff.mpr ⟨_,b,ev_graph b⟩
  have a := compare_blocks book
  have w (x) (b : x ∈ Cantor D) (y) (g : y ∈ Cantor D) : BlockLess D B x y ↔
      ev (graphOn (Cantor D) (score D (Cantor D) R)) x ∈
      ev (graphOn (Cantor D) (score D (Cantor D) R)) y := by
    rw [ev_graph b,ev_graph g,d.exact_lt g b,t _ g _ b]
  exact ⟨a.1.iff w,a.2.iff fun _ i _ j => (w _ i _ j).not⟩

end
end VerificationMaster.Goldberg
