import V3Becker.Graph
namespace V3Becker
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open UniversalDet.OrdinalDefinition CanonicalContinuum.Definition
open CanonicalContinuum CanonicalContinuum.Labels
open UniversalDet.Measure UniversalDet.TA UniversalDet.Boundary V3Reflection
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "W₀" => omegaZ
local notation "Ω₀" => Ordinal.omega0
local notation "Λ" => κ.toZFSet
local notation "T₀" => Fixed M x

local notation "C₀" => CountableIn
variable {Ω : Cardinal.{0}}

theorem diagram (j₀ : Integration.Joint Ω D K W) (a₀ : V3Main.Split D W B C) :
    D = V3Invariant.J W ∧ V3Invariant.J B = V3Invariant.J C ∧ V3Invariant.J B ≠ D ∧
    Weak.Universal D ∧ Weak.Universal (V3Invariant.J B) ∧ Weak.Universal (V3Invariant.J C) ∧
    UniversalOD W ∧ ¬ UniversalOD B ∧ ¬ UniversalOD C ∧
    ∃ α : UniversalDet.Ord, α.toZFSet ∈ B ∧ α.toZFSet ∈ C ∧ 0 < α ∧
      ∃ A, IsPayoff B α.toZFSet A ∧ OD B A ∧ ¬ WinnerIn B α.toZFSet A ∧
           IsPayoff C α.toZFSet A ∧ OD C A ∧ ¬ WinnerIn C α.toZFSet A ∧ A ∉ V3Invariant.J B := by
  have t := a₀.internal.2.2.2.1
  have e : V3Invariant.J B = V3Invariant.J C := by unfold V3Invariant.J; rw [a₀.internal.1]
  exact ⟨j₀.identity,e,a₀.difference,j₀.ta,t,e ▸ t,j₀.determinate,
    a₀.negative.1,a₀.negative.2.1,a₀.escape⟩

theorem trace_normal (j₀ : Integration.Joint Ω D K W)
    (h : Cutoffs.Measurable W κ) (u : OrdNormal W Λ U) :
    OrdNormal D Λ (U ∩ powers D Λ) ∧ Cutoffs.Measurable D κ := by
  have k := h.2.1
  have c : CardinalIn D κ := by
    refine ⟨j₀.inner.ordinals _ k.1,?_⟩
    rintro β a ⟨F,e,f,g⟩
    exact k.2 β a ⟨F,j₀.inner.sub e,f,g⟩
  have w : OrdNormal D Λ (U ∩ powers D Λ) := by
    rw [j₀.identity]
    exact V3Main.Trace.inner j₀.zfc j₀.countable j₀.exteriorLarge k.1 u
  exact ⟨w,Cutoffs.normal_measurable j₀.zf c h.1 w⟩

theorem illustration (j₀ : Integration.Joint Ω D K W)
    (h : Cutoffs.Measurable W κ) (u : OrdNormal W Λ U)
    (t : CardinalIn D τ) (l : κ < τ) :
    let I := C₀ D Λ
    let J := C₀ D τ.toZFSet
    let A := quasi D Λ
    let B := quasi D τ.toZFSet
    let g := fun z => z ∩ Λ
    let H := Boundary.push D (prod I J) B (fun z => pair (g z) z)
    OrdNormal D Λ (U ∩ powers D Λ) ∧ Cutoffs.Measurable D κ ∧ ¬ Wellorderable D I ∧
    Projects D I J A B g ∧ IsMeasure D (prod I J) H ∧
    Intrinsic.First D I J H A ∧ Intrinsic.Second D I J H B ∧
    (∀ L Q P, IsMeasure D (prod I J) L → Intrinsic.Rows D I J A L Q →
      Intrinsic.Columns D I J B L P → AE L (fun z => ∃ y ∈ J, z = pair (g y) y) ∧ L = H) ∧
    ¬ Disintegrates D I J A B g ∧ ¬ Boundary.Internal D I J A B := by
  have m := j₀.zf
  have d := j₀.dc
  have w := j₀.ta
  obtain ⟨a,b⟩ := trace_normal j₀ h u
  have i := b.2.1.1
  have r := sub l.le
  have q := quasi_ultra m d w i
  have v := quasi_ultra m d w t.1
  have p := Cutoffs.projection m d w i t.1 l
  obtain ⟨z,f,g⟩ := both_marginals m q.measure v.measure p (by model)
  have n := (Cutoffs.measurable m d w b t l).2
  exact ⟨a,b,no_relabel m h.1.le j₀.ad,p,z,f,g,fun _ _ _ => joint_unique m i t.1 r q v,
    n,fun y => n ((disintegration_iff m i t.1 r q v).mp y)⟩

end
end V3Becker
