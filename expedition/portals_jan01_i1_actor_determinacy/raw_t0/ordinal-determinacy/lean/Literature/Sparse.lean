import Literature.Reduction
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 2100000
open Boundary.ChoiceGame Stronger.Cone Companion Classical
variable {M N T W : Z} {p : ℕ → Z}
open Game
open CodesAD
namespace Sparse


def stop (D e : Z) :=
  if col D (natZ 0) e = natZ 0 then ({col D (natZ 2) e} : Z) else ∅

theorem stop_fn (m : ModelsZF D) : Fn D (stop D) := by
  have e := m.empty
  have a := natZ_mem m 0
  have c0 := col_fn m a
  have c2 := col_fn m (natZ_mem m 2)
  unfold stop
  generalize col D (natZ 0) = g at c0 ⊢
  generalize col D (natZ 2) = h at c2 ⊢
  uniform

def output (D P : Z) := CodesAD.decode D (Cantor D) (graphOn (Cantor D) (stop D))
  (graphOn (Cantor D) (edges D P))

theorem output_fn (m : ModelsZF D) (hp : P ∈ D) : Fn D (output D P) :=
  decode_fn m (cantor_mem m) (graph_mem m (cantor_mem m) (stop_fn m))
    (graph_mem m (cantor_mem m) (next_fn m hp))

theorem output_iff (m : ModelsZF D) (hp : P ∈ D) (hi : i ∈ Cantor D) (h : x ∈ Cantor D) :
    i ∈ output D P x ↔ i ∈ stop D x ∨ ∃ y ∈ edges D P x, i ∈ output D P y := by
  unfold output
  rw [decode_iff m (cantor_mem m) (graph_mem m (cantor_mem m) (stop_fn m))
    (graph_mem m (cantor_mem m) (next_fn m hp)) hi h,ev_graph h,ev_graph h]

theorem real (e : i ∈ output D P x) : i ∈ Cantor D := by
  unfold output CodesAD.decode at e
  exact (mem_sep.mp e).1

variable {n : ℕ} {σ : Strat}

theorem link_iff (m : ModelsZF D) (hp : P ∈ D) (hi : i ∈ Cantor D)
    (u : x ∈ Cantor D) (v : y ∈ Cantor D) :
    i ∈ output D P (link D (natZ n) x y) ↔
      (n = 0 ∧ i = y) ∨ (n = 0 ∧ i ∈ output D P x) ∨
      (n = 1 ∧ ∃ q ∈ responses D .first x, i ∈ output D P (side .first q)) ∨
      (∃ a ∈ Cantor D, ((n = 2 ∧ ev P a ∈ ev P y) ∨ n = 3) ∧
        ∃ q ∈ responses D .second x, side .first q = link D (natZ 2) x a ∧
          i ∈ output D P (side .second q)) := by
  obtain ⟨h,t,r,l⟩ := links m n u v
  rw [output_iff m hp hi h]
  simp only [stop,edges,t,r,l,natZ_inj,mem_sep]
  apply or_congr
  · split <;> simp_all only [mem_singleton,notMem_empty,false_and,true_and]
  constructor
  · rintro ⟨b,⟨_,⟨e,rfl⟩|⟨e,q,j,rfl⟩|⟨a,c,g,q,j,w,rfl⟩⟩,b'⟩
    · exact .inl ⟨e,b'⟩
    · exact .inr (.inl ⟨e,q,j,b'⟩)
    exact .inr (.inr ⟨_,c,g,_,j,w,b'⟩)
  rintro (⟨e,b⟩|⟨e,q,j,b⟩|⟨a,c,g,q,j,w,b⟩)
  · exact ⟨_,⟨u,.inl ⟨e,rfl⟩⟩,b⟩
  · exact ⟨_,⟨side_real m _ (play_old (mem_sep.mp j).1),.inr (.inl ⟨e,q,j,rfl⟩)⟩,b⟩
  exact ⟨_,⟨side_real m _ (play_old (mem_sep.mp j).1),.inr (.inr ⟨_,c,g,_,j,w,rfl⟩)⟩,b⟩

theorem add_iff (m : ModelsZF D) (hp : P ∈ D) (hi : i ∈ Cantor D)
    (u : x ∈ Cantor D) (v : y ∈ Cantor D) :
    i ∈ output D P (singletonAdd D x y) ↔ i = y ∨ i ∈ output D P x := by
  simp [singletonAdd,link_iff m hp hi u v]

theorem start_iff (m : ModelsZF D) (hp : P ∈ D) (hi : i ∈ Cantor D)
    (hs : strategyZ σ ∈ D) :
    i ∈ output D P (start D (negative D (strategyZ σ))) ↔
      ∃ q ∈ replies D .first σ, i ∈ output D P (side .first q) := by
  have a := negative_real m hs
  simp [start,link_iff m hp hi a a,responses_eq m _ hs]

theorem stage_iff (m : ModelsZF D) (hp : P ∈ D) (hi : i ∈ Cantor D)
    (hs : strategyZ σ ∈ D) (hy : y ∈ Cantor D) :
    i ∈ output D P (stage D (negative D (strategyZ σ)) y) ↔
      ∃ a ∈ Cantor D, ev P a ∈ ev P y ∧ ∃ q ∈ replies D .second σ,
        side .first q = stage D (negative D (strategyZ σ)) a ∧ i ∈ output D P (side .second q) := by
  have a := negative_real m hs
  simp [stage,link_iff m hp hi a hy,responses_eq m _ hs]

theorem finish_iff (m : ModelsZF D) (hp : P ∈ D) (hi : i ∈ Cantor D)
    (hs : strategyZ σ ∈ D) :
    i ∈ output D P (finish D (negative D (strategyZ σ))) ↔
      ∃ a ∈ Cantor D, ∃ q ∈ replies D .second σ,
        side .first q = stage D (negative D (strategyZ σ)) a ∧ i ∈ output D P (side .second q) := by
  have a := negative_real m hs
  simp [finish,stage,link_iff m hp hi a a,responses_eq m _ hs]


end Sparse

end
end UniversalDet.Literature
