import V3Transfer.Bounds
namespace V3Transfer
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Small UniversalDet.Limit.Packing
open UniversalDet.Measure UniversalDet.TA UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Coding CanonicalContinuum.Matrix
open CanonicalContinuum.Collapse
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {Ω : Cardinal.{0}}
local notation "Λ" => κ.toZFSet
local notation "Ω₀" => Ordinal.omega0

/-- Stationarity and the cofinality condition both refer to W, not to HOD. -/
def StationaryOmega (W : Z) (κ : UniversalDet.Ord) (S : Z) : Prop :=
  S ⊆ κ.toZFSet ∧ (∀ α < κ, α.toZFSet ∈ S → Omega.CofOmega W α) ∧
    ∀ C, Omega.Club W κ C → ∃ α < κ, α.toZFSet ∈ C ∧ α.toZFSet ∈ S

def Splits (W : Z) (κ μ : UniversalDet.Ord) (F : Z) : Prop :=
  F ∈ HOD W ∧ IsFunc μ.toZFSet (powers (HOD W) κ.toZFSet) F ∧
  (∀ i ∈ μ.toZFSet, ∀ S, pair i S ∈ F → StationaryOmega W κ S) ∧
  (∀ i ∈ μ.toZFSet, ∀ j ∈ μ.toZFSet, i ≠ j → ∀ S T,
     pair i S ∈ F → pair j T ∈ F → ∀ x ∈ S, x ∉ T) ∧
  ∀ α < κ, Omega.CofOmega W α → ∃ i ∈ μ.toZFSet, ∃ S, pair i S ∈ F ∧ α.toZFSet ∈ S

def OmegaStrong (W : Z) (κ : UniversalDet.Ord) : Prop :=
  Omega.Big W κ ∧ ∃ μ < κ, Short (HOD W) κ (powers (HOD W) μ.toZFSet) ∧
    ¬ ∃ F, Splits W κ μ F

def HODHypothesis (W : Z) : Prop :=
  ∀ α : UniversalDet.Ord, α.toZFSet ∈ W → ∃ κ > α, Omega.Big W κ ∧ ¬ OmegaStrong W κ

theorem hod_measurable (u : HOD.NormalUltra W κ U) : Cutoffs.Measurable (HOD W) κ := by
  refine ⟨u.regular.uncountable,u.regular.card,U,⟨u.internal,?_,u.top,u.proper,?_,u.inter,?_⟩,?_,?_⟩
  · intro S h
    obtain ⟨k,b,_⟩ := (u.restriction S).mp h
    exact mem_powers.mpr ⟨b,k⟩
  · intro A a B b s
    exact u.mono A a B (mem_powers.mp b).1 s (mem_powers.mp b).2
  · intro A a
    exact or_iff_not_imp_right.mpr
      (u.decides A (mem_powers.mp a).1 (mem_powers.mp a).2).mpr
  · intro x h
    obtain ⟨α,a,rfl⟩ := Ordinal.mem_toZFSet_iff.mp h
    exact u.nonprincipal α a
  intro J j F h f
  obtain ⟨μ,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp j
  refine ⟨_,u.complete μ l F h f,?_⟩
  intro i hi A a x s
  exact (mem_sep.mp s).2 _ hi _ ((u.restriction _).mp (pair_mem_prod.mp (f.1 a)).2).2.1 a

theorem stationary_in (u : HOD.NormalUltra W κ U) (h : S ∈ HOD W)
    (p : StationaryOmega W κ S) : S ∈ U := by
  apply (u.decides _ h p.1).mpr
  intro d
  obtain ⟨C,c,g⟩ := ((u.restriction _).mp d).2.2
  obtain ⟨α,a,y,z⟩ := p.2.2 C c
  exact (mem_sdiff.mp (g α a y (p.2.1 α a z))).2 z

theorem hod_intersects (m : ModelsZFC W) (b : Omega.Big W κ)
    (u : HOD.NormalUltra W κ U) (h : S ∈ HOD W) (k : T ∈ HOD W)
    (p : StationaryOmega W κ S) (q : StationaryOmega W κ T) :
    Omega.Trace W κ (S ∩ T) ∧ ∃ α < κ, Omega.CofOmega W α ∧ α.toZFSet ∈ S ∩ T := by
  have a := ((u.restriction _).mp (u.inter _ (stationary_in u h p) _ (stationary_in u k q))).2.2
  obtain ⟨α,l,_,e,i⟩ := a.unbounded m b b.uncountable
  exact ⟨a,α,l,e,i⟩

theorem hod_at (m : ModelsZFC W) (b : Omega.Big W κ) (u : HOD.NormalUltra W κ U) :
    Cutoffs.Measurable (HOD W) κ ∧ PowerBound (HOD W) κ ∧
    (∀ S ∈ HOD W, ∀ T ∈ HOD W, StationaryOmega W κ S → StationaryOmega W κ T →
      Omega.Trace W κ (S ∩ T) ∧ ∃ α < κ, Omega.CofOmega W α ∧ α.toZFSet ∈ S ∩ T) ∧
    (¬ ∃ F, Splits W κ Ω₀ F) ∧ OmegaStrong W κ := by
  have a := hod_measurable u
  have t := (measurable_large (Parameters.hod_zfc m.1) a).2
  have none : ¬ ∃ F, Splits W κ Ω₀ F := by
    rintro ⟨F,_,f,g,d,_⟩
    have i : natZ 0 ∈ omegaZ := natZ_in_omega 0
    have j : natZ 1 ∈ omegaZ := natZ_in_omega 1
    obtain ⟨A,h,r⟩ := (isFunc_iff.mp f).2.2 _ i
    obtain ⟨B,k,s⟩ := (isFunc_iff.mp f).2.2 _ j
    obtain ⟨_,_,_,_,q⟩ := hod_intersects m b u (mem_powers.mp h).1 (mem_powers.mp k).1
      (g _ i _ r) (g _ j _ s)
    exact d _ i _ j (fun e => Nat.zero_ne_one (natZ_inj.mp e)) _ _ r s _
      (mem_inter.mp q).1 (mem_inter.mp q).2
  exact ⟨a,t,fun _ h _ k => hod_intersects m b u h k,none,
    b,Ω₀,b.uncountable,t _ b.uncountable,none⟩

theorem hod_failure (w : Integration.Joint Ω D K W) :
    (∀ κ, Omega.Big W κ → OmegaStrong W κ) ∧ ¬ HODHypothesis W := by
  have a : ∀ κ, Omega.Big W κ → OmegaStrong W κ := by
    intro κ b
    obtain ⟨_,u⟩ := w.construction.normal κ b
    exact (hod_at w.zfc b u).2.2.2.2
  refine ⟨a,?_⟩
  intro h
  obtain ⟨κ,_,b,t⟩ := h _ w.zfc.1.omega_mem
  exact t (a κ b)

end
end V3Transfer
