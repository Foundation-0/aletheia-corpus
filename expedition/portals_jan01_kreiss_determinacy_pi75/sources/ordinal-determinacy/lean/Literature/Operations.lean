import Literature.Language
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 2100000
open Boundary.ChoiceGame Stronger.Cone Companion Classical
variable {M N T W : Z} {p : ℕ → Z}
open Game
namespace CodesAD


variable {n : ℕ} {σ : Strat}

theorem link_iff (m : ModelsZF D) (o : I ∈ D) (hp : P ∈ D) (hi : i ∈ I)
    (u : x ∈ Cantor D) (v : y ∈ Cantor D) :
    i ∈ read D I P (link D (natZ n) x y) ↔
      (n = 0 ∧ i = ev P y) ∨ (n = 0 ∧ i ∈ read D I P x) ∨
      (n = 1 ∧ ∃ q ∈ responses D .first x, i ∈ read D I P (side .first q)) ∨
      (∃ a ∈ Cantor D, ((n = 2 ∧ ev P a ∈ ev P y) ∨ n = 3) ∧
        ∃ q ∈ responses D .second x, side .first q = link D (natZ 2) x a ∧
          i ∈ read D I P (side .second q)) := by
  obtain ⟨h,t,r,l⟩ := links m n u v
  rw [read_iff m o hp hi h]
  simp only [terminals,edges,t,r,l,natZ_inj,mem_sep]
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

def singletonAdd (D x y : Z) := link D (natZ 0) x y
def start (D s : Z) := link D (natZ 1) s s
def stage (D s y : Z) := link D (natZ 2) s y
def finish (D s : Z) := link D (natZ 3) s s

theorem add_iff (m : ModelsZF D) (o : I ∈ D) (hp : P ∈ D) (hi : i ∈ I)
    (u : x ∈ Cantor D) (v : y ∈ Cantor D) :
    i ∈ read D I P (singletonAdd D x y) ↔ i = ev P y ∨ i ∈ read D I P x := by
  simp [singletonAdd,link_iff m o hp hi u v]

theorem start_iff (m : ModelsZF D) (o : I ∈ D) (hp : P ∈ D) (hi : i ∈ I)
    (hs : strategyZ σ ∈ D) :
    i ∈ read D I P (start D (negative D (strategyZ σ))) ↔
      ∃ q ∈ replies D .first σ, i ∈ read D I P (side .first q) := by
  have a := negative_real m hs
  simp [start,link_iff m o hp hi a a,responses_eq m _ hs]

theorem stage_iff (m : ModelsZF D) (o : I ∈ D) (hp : P ∈ D) (hi : i ∈ I)
    (hs : strategyZ σ ∈ D) (hy : y ∈ Cantor D) :
    i ∈ read D I P (stage D (negative D (strategyZ σ)) y) ↔
      ∃ a ∈ Cantor D, ev P a ∈ ev P y ∧ ∃ q ∈ replies D .second σ,
        side .first q = stage D (negative D (strategyZ σ)) a ∧ i ∈ read D I P (side .second q) := by
  have a := negative_real m hs
  simp [stage,link_iff m o hp hi a hy,responses_eq m _ hs]

theorem finish_iff (m : ModelsZF D) (o : I ∈ D) (hp : P ∈ D) (hi : i ∈ I)
    (hs : strategyZ σ ∈ D) :
    i ∈ read D I P (finish D (negative D (strategyZ σ))) ↔
      ∃ a ∈ Cantor D, ∃ q ∈ replies D .second σ,
        side .first q = stage D (negative D (strategyZ σ)) a ∧ i ∈ read D I P (side .second q) := by
  have a := negative_real m hs
  simp [finish,stage,link_iff m o hp hi a a,responses_eq m _ hs]

end CodesAD

end
end UniversalDet.Literature
