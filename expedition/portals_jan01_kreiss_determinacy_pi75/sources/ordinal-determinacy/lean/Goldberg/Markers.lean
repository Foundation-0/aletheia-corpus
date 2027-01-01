import Goldberg.ClosedTests

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}

def NaturalAt (D : Z) (A : Z → Prop) (f : Z → Z) :=
  Fn D f ∧ (∀ x ∈ Cantor D, A x → f x ∈ omegaZ) ∧
  ∀ {x : Z} {s : ℕ → Z}, x ∈ Cantor D → A x → RealLim s x →
    Soon (fun i => s i ∈ Cantor D ∧ A (s i)) → Soon fun i => f (s i) = f x

def indexed (D : Z) (A : Z → Prop) (x : Z) := extend D A x ∧ (param D x).Nonempty
def idx (D x : Z) := firstIn (param D x)

theorem nonzero_index (m : ModelsZF D) (a : Positive D A₀) : Positive D (indexed D A₀) :=
  Project.restrict m (extend_pos m a) (witness_bit m) (param_cont m) (param_cont m)

theorem constant_real (b : y ∈ Cantor D) : ContinuousAt D A₀ (fun _ => y) :=
  ⟨Tm.const (mem_powers.mp b).1,fun _ _ _ => b,fun _ _ _ _ => RealLim.fixed y⟩

theorem zero_index (m : ModelsZF D) (a : Positive D A₀) :
    On D (extend D A₀) fun x => ¬ (param D x).Nonempty := by
  apply On.iff (equality m (extend_pos m a) (param_cont m) (constant_real (empty_real m)))
  intro x _ _
  exact ⟨by rintro e ⟨_,j⟩; rw [e] at j; exact notMem_empty _ j,
    fun h => ZFSet.ext fun z => iff_of_false (fun v => h ⟨z,v⟩) (notMem_empty _)⟩

theorem first_steady {s : ℕ → Z} (h : x ∈ Cantor D) (n : x.Nonempty) (l : RealLim s x)
    (p : Soon (fun i => s i ∈ Cantor D ∧ (s i).Nonempty)) :
    Soon fun i => firstIn (s i) = firstIn x := by
  have o : omegaZ.IsOrdinal := isOrdinal_toZFSet _
  have b := (mem_powers.mp h).2
  obtain ⟨e,a⟩ := Heights.minimum o b n
  have k := b e
  have u := Soon.finite (p := fun j i => j ∈ s i ↔ j ∈ x) k (fun _ t => l _ (o.mem_trans t k))
  refine (p.both ((l _ k).both u)).map ?_
  rintro i ⟨⟨d,g⟩,t,v⟩
  have c := (mem_powers.mp d).2
  obtain ⟨j,q⟩ := Heights.minimum o c g
  apply ZFSet.ext
  intro z
  have y := q _ (t.mpr e)
  exact ⟨@y z,fun f => by
    have r : firstIn (s i) ∈ x := by
      by_cases w : firstIn (s i) ∈ firstIn x
      · exact (v _ w).mp j
      have b' := ((o.mem (c j)).notMem_iff_subset (o.mem k)).mp w
      have r := ZFSet.ext fun z => Iff.intro (@y z) (@b' z)
      rwa [r]
    exact a _ r f⟩

theorem index_nat (m : ModelsZF D) : NaturalAt D (indexed D A₀) (idx D) := by
  have g := param_cont (A₀ := indexed D A₀) m
  have r := g.1
  refine ⟨by unfold idx firstIn; model,?_,?_⟩
  · intro x j t
    have b := (mem_powers.mp (g.2.1 _ j t)).2
    exact b (Heights.minimum (natural_bound m).ord b t.2).1
  intro x s j t l q
  exact first_steady (g.2.1 _ j t) t.2 (g.2.2 j t l q)
    (q.map fun _ e => ⟨g.2.1 _ e.1 e.2,e.2.2⟩)

end
end VerificationMaster.Goldberg
