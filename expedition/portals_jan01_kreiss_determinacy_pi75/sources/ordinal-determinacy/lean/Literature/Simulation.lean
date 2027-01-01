import Literature.HeightCodes
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Heights
variable {h l n p q r u v c d e T : Z}


/-- In position (i,j) the next move must take a child of j.
Then any child of i may be played. -/
def Step (D x y R i j v : Z) :=
  Child D y j v ∧ ∀ u ∈ omegaZ, Child D x i u → pair u v ∈ R

def Replies (D x y R i j : Z) :=
  omegaZ.sep fun v => Step D x y R i j v

def Simulation (D x y R : Z) :=
  ∀ i ∈ omegaZ, ∀ j ∈ omegaZ, pair i j ∈ R → ∃ v ∈ omegaZ, Step D x y R i j v

def pool (D x y : Z) := (prod omegaZ omegaZ).sep fun p =>
  ∃ R ∈ D, Simulation D x y R ∧ p ∈ R

def Starts (D x y R j : Z) := j ∈ omegaZ ∧ Node D y j ∧
  ∀ i ∈ omegaZ, Node D x i → pair i j ∈ R

theorem pool_old (m : ModelsZF D) (a : x ∈ D) (b : y ∈ D) : pool D x y ∈ D := by
  have w := m.omega_mem
  have n := table_mem m
  apply Rel.sep m (m.product w w)
  unfold Simulation Step Child Node num
  model

theorem response (s : i ∈ omegaZ) (t : j ∈ omegaZ) (a : Simulation D x y R)
    (b : pair i j ∈ R) : Step D x y R i j (firstIn (Replies D x y R i j)) ∧
      firstIn (Replies D x y R i j) ∈ omegaZ := by
  obtain ⟨v,w,h⟩ := a _ s _ t b
  have e : (Replies D x y R i j).Nonempty := ⟨v,mem_sep.mpr ⟨w,h⟩⟩
  exact (mem_sep.mp (minimum (isOrdinal_toZFSet _) sep_subset e).1).symm

theorem pool_sim : Simulation D x y (pool D x y) := by
  intro i s j t h
  obtain ⟨_,R,d,e,g⟩ := mem_sep.mp h
  obtain ⟨v,b,c,q⟩ := e _ s _ t g
  exact ⟨v,b,c,fun u l z => mem_sep.mpr ⟨pair_mem_prod.mpr ⟨l,b⟩,R,d,e,q _ l z⟩⟩

theorem force (m : ModelsZF D) (a : x ∈ D) (b : y ∈ D) (s : i ∈ omegaZ) (t : j ∈ omegaZ)
    (h : v ∈ omegaZ) (e : Step D x y (pool D x y) i j v) : pair i j ∈ pool D x y := by
  let R := ({pair i j} : Z) ∪ pool D x y
  have r : R ∈ D := by
    have u := m.trans _ m.omega_mem s
    have l := m.trans _ m.omega_mem t
    have k := pool_old m a b
    have z := m.empty
    exact (show Fn D (fun _ => R) by unfold R; model).val z
  refine mem_sep.mpr ⟨pair_mem_prod.mpr ⟨s,t⟩,R,r,?_,mem_union.mpr (.inl (mem_singleton.mpr rfl))⟩
  intro u d q p z
  have w : ∃ v ∈ omegaZ, Step D x y (pool D x y) u q v := by
    rcases mem_union.mp z with l|l
    · obtain ⟨rfl,rfl⟩ := pair_injective (mem_singleton.mp l)
      exact ⟨_,h,e⟩
    · exact pool_sim _ d _ p l
  obtain ⟨v,l,c,g⟩ := w
  exact ⟨v,l,c,fun _ f k => mem_union.mpr (.inr (g _ f k))⟩

end Heights
end
end UniversalDet.Literature
