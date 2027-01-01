import V3Becker.RealSpace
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

open Intrinsic

theorem smaller_product (a : A ⊆ I) (b : B ⊆ J) : prod A B ⊆ prod I J := by
  intro z h
  obtain ⟨i,e,j,f,rfl⟩ := mem_prod.mp h
  exact pair_mem_prod.mpr ⟨a e,b f⟩

theorem both_marginals {f : Z → Z} (m : ModelsZF D) (u : IsMeasure D I U)
    (v : IsMeasure D J V) (p : Projects D I J U V f) (hf : Fn D f) :
    let H := Boundary.push D (prod I J) V (fun t => pair (f t) t)
    IsMeasure D (prod I J) H ∧ Intrinsic.First D I J H U ∧ Second D I J H V := by
  have i := dom u
  have j := dom v
  have e := p.2.1
  refine ⟨push_measure m v (m.product i j) (by model)
    (.of_all v fun t h => pair_mem_prod.mpr ⟨e _ h,h⟩),?_,?_⟩
  · intro A h
    obtain ⟨a,s⟩ := mem_powers.mp h
    have b := mem_powers.mpr ⟨m.product a j,smaller_product s (show J ⊆ J from fun _ x => x)⟩
    rw [push_iff b,← p.2.2,push_iff h]
    exact AE.congr v fun _ t => pair_mem_prod.trans (and_iff_left t)
  · intro A h
    obtain ⟨a,s⟩ := mem_powers.mp h
    have b := mem_powers.mpr ⟨m.product i a,smaller_product (show I ⊆ I from fun _ x => x) s⟩
    rw [push_iff b]
    exact (AE.congr v fun _ t => pair_mem_prod.trans (and_iff_right (e _ t))).trans
      ⟨fun k => k.to_mem v h,AE.of_mem⟩

local notation "C" => CountableIn

theorem joint_unique (m : ModelsZF D) (x₀ : X ∈ D) (y₀ : Y ∈ D) (l : X ⊆ Y)
    (u : FineMeasure D X U) (v : FineMeasure D Y V)
    (h : IsMeasure D (prod (C D X) (C D Y)) H) (r : Rows D (C D X) (C D Y) U H Q)
    (c : Columns D (C D X) (C D Y) V H P) :
    AE H (fun z => ∃ t ∈ C D Y, z = pair (t ∩ X) t) ∧
    H = Boundary.push D (prod (C D X) (C D Y)) V (fun t => pair (t ∩ X) t) := by
  have p : Coupling D (C D X) (C D Y) U V Q P :=
    ⟨r.1,c.1,fun A a => (r.2 A a).symm.trans (c.2 A a)⟩
  obtain ⟨j,b⟩ := common_measure m u.measure v.measure p
  have eq := Boundary.agree m h j fun A a => (b _ (h.onAlgebra a)).1.mpr ((r.2 _ (h.onAlgebra a)).mp a)
  have g := eq.trans (only_graph m x₀ y₀ l u v p)
  refine ⟨?_,g⟩
  rw [g]
  have i := dom u.measure
  have y := dom v.measure
  have fn : Fn D (fun t => pair (t ∩ X) t) := by model
  have s : AE V (fun t => pair (t ∩ X) t ∈ prod (C D X) (C D Y)) :=
    .of_all v.measure fun t a => pair_mem_prod.mpr ⟨trace_small m x₀ a,a⟩
  rw [push_event m v.measure (m.product i y) fn s (by model)]
  exact .of_all v.measure fun t a => ⟨t,a,rfl⟩

end
end V3Becker
