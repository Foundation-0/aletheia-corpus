import Literature.Inner

/-! A real may stand for an entire strategy. Inverting its code as a
relation keeps all internal plays of that strategy. -/
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 750000
open Boundary.ChoiceGame Stronger.Cone Companion Classical
variable {M N T W : Z} {p : ℕ → Z}
open Game
namespace CodesAD


def responses (D : Z) (r : Seat) (z : Z) :=
  (sequences D omegaZ).sep fun x =>
    ∃ F ∈ D, IsFunc (Positions D omegaZ) omegaZ F ∧ negative D F = z ∧
    ∀ i ∈ Weak.Device.rounds r D, pair (graphOn i (ev x)) (ev x i) ∈ F

theorem responses_fn (m : ModelsZF D) (r : Seat) : Fn D (responses D r) := by
  have a := m.omega_mem
  have v := positions_in m a
  have l := Weak.Device.rounds_mem m r
  have u := sequences_in m a
  have zero := m.empty
  have b := natZ_mem m 0
  have tab := table_mem m
  have t : Fn D (negative D) := by unfold negative certificate num; uniform
  unfold responses
  generalize negative D = g at t ⊢
  uniform

theorem graph_strategy (m : ModelsZF D) (f : IsFunc (Positions D omegaZ) omegaZ F) :
    ∃ σ : Strat, strategyZ σ = F := by
  let σ : Strat := fun l => ⟨ev F (posZ l),value f (Companion.position m m.omega_mem _)⟩
  refine ⟨σ,?_⟩
  rw [graph_of m σ (ev F) (fun _ => rfl)]
  ext z
  constructor
  · intro e
    obtain ⟨i,rfl⟩ := mem_range.mp e
    exact entry f i.property
  intro e
  obtain ⟨i,h,x,_,rfl⟩ := mem_prod.mp (f.1 e)
  exact pair_graphOn.mpr ⟨h,(ev_eq (isFunc_iff.mp f).2.1 e).symm⟩

theorem strategy_graph (m : ModelsZF D) (σ : Strat) :
    IsFunc (Positions D omegaZ) omegaZ (strategyZ σ) := by
  apply isFunc_iff.mpr
  refine ⟨?_,?_,?_⟩
  · intro x a
    obtain ⟨l,rfl⟩ := mem_range.mp a
    exact pair_mem_prod.mpr ⟨Companion.position m m.omega_mem l,(σ l).property⟩
  · intro x y z a b
    obtain ⟨l,e⟩ := mem_range.mp a
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact (strategyZ_at _ _ _).mp b
  intro x h
  obtain ⟨l,rfl⟩ := Companion.as_list h
  exact ⟨_,(σ l).property,(strategyZ_at _ _ _).mpr rfl⟩

theorem neg_inj (m : ModelsZF D) {σ τ : Strat}
    (h : negative D (strategyZ σ) = negative D (strategyZ τ)) : σ = τ := by
  funext l
  have p := (negative_zero m σ l _).mpr rfl
  rw [h] at p
  exact val_inj ((negative_zero m τ l _).mp p)

theorem responses_eq (m : ModelsZF D) (r : Seat) {σ : Strat} (h : strategyZ σ ∈ D) :
    responses D r (negative D (strategyZ σ)) = replies D r σ := by
  ext x
  rw [responses,replies,mem_sep,mem_sep]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨F,_,f,t,l⟩
    obtain ⟨τ,rfl⟩ := graph_strategy m f
    rwa [neg_inj m t] at l
  intro v
  exact ⟨_,h,strategy_graph m σ,rfl,v⟩

end CodesAD

end
end UniversalDet.Literature
