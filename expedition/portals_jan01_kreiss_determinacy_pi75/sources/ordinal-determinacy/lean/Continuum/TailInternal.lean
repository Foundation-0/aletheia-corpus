import Continuum.TailMove
namespace CanonicalContinuum.TailGame
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.OrdinalDefinition UniversalDet.Search.Code.Small
open CanonicalContinuum.Definition CanonicalContinuum.Matrix CanonicalContinuum.Parameters
open CanonicalContinuum.Obstruction
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q a b i j k u p q r s t : Z}
variable {ι : Type} {d : Bool} {n l h : ℕ} {seat : Seat}
local notation "X₀" => Letter omegaZ
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
variable {x y : Play (Letter omegaZ)} {σ : Strategy (Letter omegaZ)}
variable {a₀ : Letter omegaZ} {k₀ : ℕ} {b₀ : List (Letter omegaZ)}

def Dropped (w k F H : Z) :=
  ∀ i ∈ w, ∀ z ∈ w, pair i z ∈ H ↔ Moved w k F i z

def Reflect (w k a U S F z : Z) :=
  ((∃ y ∈ w, pair k y ∈ F) ∧ ∃ H ∈ U, Dropped w k F H ∧ pair H z ∈ S) ∨
    (¬(∃ y ∈ w, pair k y ∈ F)) ∧ z = a

theorem dropped_iff (k : ℕ) (b v : List X₀) :
    Dropped w₀ (natZ k) (posZ b) (posZ v) ↔ v = b.eraseIdx k := by
  constructor
  · intro h
    apply posZ_injective
    ext z
    constructor
    · intro a
      obtain ⟨i,t,rfl⟩ := (posZ_mem_iff _ _).mp a
      exact (moved_pos _ _ _ _).mpr ((h _ (natZ_in_omega _) _ v[i].property).mp a)
    intro a
    obtain ⟨i,t,rfl⟩ := (posZ_mem_iff _ _).mp a
    exact (h _ (natZ_in_omega _) _ (b.eraseIdx k)[i].property).mpr ((moved_pos _ _ _ _).mp a)
  rintro rfl i t y _
  obtain ⟨n,rfl⟩ := omegaZ_cases t
  exact moved_pos _ _ _ _

theorem reflect_iff (m : ModelsZF M) (k : ℕ) (a : X₀) (b : List X₀) (z : Z) :
    Reflect w₀ (natZ k) a.val (Positions M w₀) (strategyZ σ) (posZ b) z ↔
      (mirror k a σ b).val = z := by
  have f : (∃ y ∈ w₀, pair (natZ k) y ∈ posZ b) ↔ k < b.length := by
    constructor
    · rintro ⟨_,_,i⟩
      obtain ⟨j,_⟩ := (posZ_iff _ _ _).mp i
      exact j
    exact fun h => ⟨_,b[k].property,posZ_at _ _ h⟩
  rw [Reflect,f,mirror]
  split
  · rename_i p
    simp only [p,not_true_eq_false,false_and,or_false,true_and]
    constructor
    · rintro ⟨H,i,l,r⟩
      obtain ⟨v,rfl⟩ := as_list i
      obtain rfl := (dropped_iff _ _ _).mp l
      exact (strategyZ_at _ _ _).mp r
    exact fun h => ⟨_,position m m.omega_mem _,(dropped_iff _ _ _).mpr rfl,
      (strategyZ_at _ _ _).mpr h⟩
  rename_i p
  simp [p,eq_comm]

theorem mirror_mem (m : ModelsZF M) (k : ℕ) (a : X₀) (h : strategyZ σ ∈ M) :
    strategyZ (mirror k a σ) ∈ M := by
  let D := filterPairs (prod (Positions M w₀) w₀)
    (Reflect w₀ (natZ k) a.val (Positions M w₀) (strategyZ σ))
  have e : Expressible (fun _ (v : Three (Fin 5) → Z) =>
      Reflect (v (some (some (some 0)))) (v (some (some (some 1))))
        (v (some (some (some 2)))) (v (some (some (some 3)))) (v (some (some (some 4))))
        (v (some none)) (v none)) := by
    unfold Reflect Dropped Moved Succ
    firstOrder
  have p := positions_in m m.omega_mem
  have d : D ∈ M := Long.filter_in m (m.product p m.omega_mem) e
    (i := ![w₀,natZ k,a.val,Positions M w₀,strategyZ σ]) (by
      intro i; fin_cases i; exact m.omega_mem; exact natZ_mem m k
      exact m.trans _ m.omega_mem a.property
      exact p
      exact h) (fun _ _ _ => Iff.rfl)
  have f : strategyZ (mirror k a σ) = D := by
    ext y
    constructor
    · intro r
      obtain ⟨b,rfl⟩ := mem_range.mp r
      exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨position m m.omega_mem b,
        (mirror k a σ b).property⟩,(reflect_iff m k a b _).mpr rfl⟩
    intro b
    have s : D ⊆ prod (Positions M w₀) w₀ := by unfold D filterPairs; exact sep_subset
    obtain ⟨i,g,y,_,rfl⟩ := mem_prod.mp (s b)
    obtain ⟨l,rfl⟩ := as_list g
    exact (strategyZ_at _ _ _).mpr ((reflect_iff m k a l _).mp (pair_filterPairs.mp b).2)
  rwa [f]

end
end CanonicalContinuum.TailGame
