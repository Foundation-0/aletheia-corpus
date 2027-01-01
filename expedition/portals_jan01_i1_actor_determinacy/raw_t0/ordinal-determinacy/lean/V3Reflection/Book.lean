import V3Reflection.Ideals
namespace V3Reflection
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open UniversalDet.OrdinalDefinition CanonicalContinuum.Definition
open CanonicalContinuum CanonicalContinuum.Labels
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "W₀" => omegaZ
local notation "Ω₀" => Ordinal.omega0
local notation "T₀" => Fixed M x

open UniversalDet.Stronger.Cone UniversalDet.Boundary UniversalDet.Boundary.Machine
open UniversalDet.Measure


def Book (M : Z) := (prod (Positions M W₀) W₀).sep fun z =>
  ∃ p ∈ Positions M W₀, ∃ n ∈ W₀, ∃ H ∈ M, ∃ k ∈ W₀,
    z = pair p k ∧ IsFunc n W₀ p ∧ certificate M p n H ∧ num M n (ev H n) = k

set_option maxHeartbeats 1200000 in
theorem book_mem (m : ModelsZF M) : Book M ∈ M := by
  have e := m.empty
  have o := m.omega_mem
  have p := positions_in m o
  have z := natZ_mem m 0
  have d := Boundary.table_mem m
  unfold Book
  apply Rel.sep m (m.product p o)
  unfold certificate num
  uniform

theorem book_at (m : ModelsZF M) :
    z ∈ Book M ↔ ∃ l : Pos, z = pair (posZ l) (natZ (number l)) := by
  constructor
  · intro h
    obtain ⟨p,_,n,b,H,_,k,_,rfl,g,c,rfl⟩ := (mem_sep.mp h).2
    obtain ⟨n,rfl⟩ := omegaZ_cases b
    obtain ⟨l,rfl,rfl⟩ := posZ_onto g
    rw [cert_codes m l c _ le_rfl,List.take_length,num_eq m]
    exact ⟨l,rfl⟩
  rintro ⟨l,rfl⟩
  obtain ⟨H,a,b⟩ := certificate_exists m l
  have p := position m m.omega_mem l
  exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨p,natZ_in_omega _⟩,_,p,_,natZ_in_omega _,_,a,
    _,natZ_in_omega _,rfl,posZ_isFunc _,b,by rw [cert_codes m l b _ le_rfl,List.take_length,num_eq m,number]⟩

theorem book_eq (m : ModelsZF M) (d : ModelsZF D) : Book M = Book D := by
  ext z
  rw [book_at m,book_at d]

theorem book_od (m : ModelsZF M) : OD M (Book M) := by
  rw [book_eq m (Parameters.hod_zf m)]
  exact HOD.od (book_mem (Parameters.hod_zf m))

theorem book_pair (m : ModelsZF M) (l : Pos) :
    pair (posZ l) k ∈ Book M ↔ natZ (number l) = k := by
  rw [book_at m]
  constructor
  · rintro ⟨j,h⟩
    obtain ⟨a,b⟩ := pair_inj.mp h
    obtain rfl := posZ_injective a
    exact b.symm
  exact fun h => ⟨_,congrArg _ h.symm⟩

theorem code_unique (m : ModelsZF M) (a : pair p k ∈ Book M) (b : pair q k ∈ Book M) :
    p = q := by
  obtain ⟨l,h⟩ := (book_at m).mp a
  obtain ⟨j,u⟩ := (book_at m).mp b
  obtain ⟨rfl,rfl⟩ := pair_inj.mp h
  obtain ⟨rfl,d⟩ := pair_inj.mp u
  obtain rfl := code_inj (Nat.pair_eq_pair.mp (natZ_inj.mp d)).2
  rfl

open Classical in
def responseAt (M S i : Z) := if h : ∃ p ∈ Positions M W₀, pair p i ∈ Book M then
    ev S h.choose else natZ 0

theorem response_at (m : ModelsZF M) (σ : Strategy (Letter W₀)) (l : Pos) :
    responseAt M (strategyZ σ) (natZ (number l)) = (σ l).val := by
  have h : ∃ p ∈ Positions M W₀, pair p (natZ (number l)) ∈ Book M :=
    ⟨_,position m m.omega_mem l,(book_pair m l).mpr rfl⟩
  rw [responseAt,dite_eq_left h,code_unique m h.choose_spec.2 ((book_pair m l).mpr rfl)]
  exact ev_eq (strategy_unique σ) ((strategyZ_at σ l _).mpr rfl)

theorem policy_exists (m : ModelsZF M) {σ : Strategy (Letter W₀)} (a : strategyZ σ ∈ M) :
    ∃ p : Stream, playZ p ∈ M ∧ policy p = σ := by
  let f := responseAt M (strategyZ σ)
  have w (i) (_ : i ∈ W₀) : f i ∈ W₀ := by
    by_cases d : ∃ p ∈ Positions M W₀, pair p i ∈ Book M
    · obtain ⟨p,_,h⟩ := d
      obtain ⟨l,t⟩ := (book_at m).mp h
      obtain ⟨rfl,rfl⟩ := pair_inj.mp t
      unfold f
      exact (response_at m σ l).symm ▸ (σ l).property
    unfold f responseAt
    rw [dite_eq_right d]
    exact natZ_in_omega 0
  let p : Stream := fun n => ⟨_,w _ (natZ_in_omega n)⟩
  refine ⟨p,?_,funext fun l => Subtype.ext (response_at m σ l)⟩
  let P := fun (_ : Z) (v : Option (Fin 5) → Z) =>
    ∃ i ∈ v (some 0), ∃ j ∈ v (some 0), v none = pair i j ∧
      ((∃ u ∈ v (some 1), pair u i ∈ v (some 2) ∧ pair u j ∈ v (some 3)) ∨
       (j = v (some 4) ∧ ¬ ∃ u ∈ v (some 1), pair u i ∈ v (some 2)))
  have d : Expressible P := by unfold P; firstOrder
  let V := ![W₀,Positions M W₀,Book M,strategyZ σ,natZ 0]
  have e : playZ p = (prod W₀ W₀).sep fun z => P M (bindVar z V) := by
    ext z
    rw [mem_sep]
    constructor
    · intro h
      obtain ⟨n,rfl⟩ := mem_range.mp h
      refine ⟨pair_mem_prod.mpr ⟨natZ_in_omega _,(p n).property⟩,_,natZ_in_omega n,
        _,(p n).property,rfl,?_⟩
      by_cases l : ∃ u ∈ Positions M W₀, pair u (natZ n) ∈ Book M
      · obtain ⟨u,i,j⟩ := l
        obtain ⟨s,rfl⟩ := as_list i
        exact .inl ⟨_,i,j,(strategyZ_at σ s _).mpr (by
          change _ = responseAt M (strategyZ σ) (natZ n)
          rw [← (book_pair m s).mp j,response_at m])⟩
      exact .inr ⟨dite_eq_right l,l⟩
    rintro ⟨_,i,h,j,_,k,t⟩
    change z = pair i j at k
    rw [k]
    obtain ⟨n,rfl⟩ := omegaZ_cases (show i ∈ W₀ from h)
    apply (at_nat _ _).mpr
    change responseAt M (strategyZ σ) (natZ n) = _
    rcases t with ⟨u,b,l,j⟩|⟨j,l⟩
    · obtain ⟨s,rfl⟩ := as_list (show u ∈ Positions M W₀ from b)
      rw [← (book_pair m s).mp l,response_at m]
      exact (strategyZ_at _ _ _).mp j
    exact (dite_eq_right l).trans j.symm
  rw [e]
  exact d.sep m (m.product m.omega_mem m.omega_mem) V (by
    intro j; fin_cases j; exact m.omega_mem; exact positions_in m m.omega_mem
    exact book_mem m; exact a; exact natZ_mem m 0)

end
end V3Reflection
