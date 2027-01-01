import Continuum.RankExterior

namespace CanonicalContinuum.Flat.Shift
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Iteration.Frame ZFSet Order
local notation "Ord" => UniversalDet.Ord
open UniversalDet.Limit UniversalDet.Forcing CanonicalContinuum.Reuse
variable {Ω : Cardinal.{0}} {M N T V U : Z}
  {E D : Ord → Z} {d g : Ord → Ord} {θ : Ord} {π : Z → Z} {B : Ord → Prop}
local notation "V₀" => vonNeumann Ω.ord
open UniversalDet.Search.Code UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Companion CanonicalContinuum.Invariance
variable {α β γ : Ord} {G P R H Q T₁ K A C : Z}
local notation "Ω₀" => Ordinal.omega0

/-- The countable presentation handles each width over the same copy. The two
filters for a fixed width meet the dense product classes of that exterior. -/
theorem rank_pair (v : Vopenka Ω) {a : Set Z} (cnt : a.Countable) :
    ∃ χ : Form (Fin 2), ∃ V U π α β γ, ModelsZFC V ∧ (V : Set Z).Countable ∧
      Reuse.Supply V ∧ Limit.Map V V₀ π ∧ V ∈ U ∧ (∀ x ∈ a, Named U π x) ∧
      Next V Ω₀ α ∧ Next V α β ∧ Next V β γ ∧
      (Weak.Universal (Berkeley.N V).carrier ↔ Weak.Universal (Berkeley.N V₀).carrier) ∧
      (Reflection.MMPlusPlus V α ↔ Reflection.RankMM V₀) ∧
      (CanonicalContinuum.Canonical.ContinuumTwo V ↔ CanonicalContinuum.Canonical.ContinuumTwo V₀) ∧
      ∀ high, ∃ U₁ f g K G P R H Q T,
        Reuse.ClassProduct V P R Q T G H ∧ Pair91 high V U₁ α β γ f g K G P R H Q T ∧
        Long.Comparison91 V K (extension K G) (extension K H) ∧
        HOD (extension K G) = HOD K ∧ HOD (extension K H) = HOD K ∧
        (high = true → CanonicalContinuum.Canonical.ContinuumTwo V₀ →
          CanonicalContinuum.Canonical.ContinuumTwo (extension K H) ∧ ¬ Collapse.CH (extension K H)) ∧
        (Reflection.RankMM V₀ →
          Algebras.Recognizes V K χ ∧ Algebras.Recognizes V (extension K H) χ ∧
          (high = true → CanonicalContinuum.Canonical.ContinuumTwo V₀ →
            Reflection.AtContinuum (extension K H) α β) ∧
          (Weak.Universal (Berkeley.N V₀).carrier →
            ∃ C, Result96 χ high V K (extension K G) (extension K H) C α β γ)) := by
  obtain ⟨χ,t⟩ := Shift.note92
  obtain ⟨V,U,π,α,β,γ,m,c,s,e,w,n,i,j,k,l,o,y⟩ := rank_exterior v cnt
  refine ⟨χ,V,U,π,α,β,γ,m,c,s,e,w,n,i,j,k,l,o,y,?_⟩
  intro high
  obtain ⟨U₁,f,g,G,P,R,H,Q,T,u,p⟩ := Shift.second_pair m c s i j k high
  refine ⟨U₁,f,g,_,G,P,R,H,Q,T,u,p,p.comparison,p.same_hod.1,p.same_hod.2,
    fun h a => p.split h (y.mpr a),?_⟩
  intro b
  have mm := o.mpr b
  obtain ⟨d,r⟩ := t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p mm
  exact ⟨d,r,fun h a => (size_long mm p h (y.mpr a)).2.2,
    fun x => assemble96 mm (l.mpr x) p u d r⟩

end
end CanonicalContinuum.Flat.Shift
