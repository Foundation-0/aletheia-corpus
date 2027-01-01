import Continuum.RankCopy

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

theorem rank_ta (v : Vopenka Ω) (m : ModelsZFC V) (c : (V : Set Z).Countable)
    (l : UnboundedExtendibles V) (u : Limit.Map V V₀ π) :
    Weak.Universal (Berkeley.N V).carrier ↔ Weak.Universal (Berkeley.N V₀).carrier := by
  obtain ⟨φ,e⟩ := all_games_code
  have k (X : Z) (r : ModelsZF (Berkeley.N X).carrier) :
      Says X φ ↔ Weak.Universal (Berkeley.N X).carrier :=
    (e _ r.trans _ Fin.elim0 (fun i => Fin.elim0 i)).trans (all_games r)
  have h := (Berkeley.search m c l Concrete.tower_theorem).canonical.zf
  have w := u.elem.2 _ (Berkeley.language.restrict φ) Fin.elim0 (fun i => Fin.elim0 i)
  rw [show π ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → Z) by funext i; exact i.elim0] at w
  exact (k V h).symm.trans ((says_iff m.1 φ).trans (w.trans
    ((says_iff (base_zf v.1) φ).symm.trans (k V₀ (Long.original_approximation v).1))))

/-- One exterior copy for both choices of width, fixed before the filters are chosen. -/
theorem rank_exterior (v : Vopenka Ω) {a : Set Z} (cnt : a.Countable) :
    ∃ V U π α β γ, ModelsZFC V ∧ (V : Set Z).Countable ∧ Reuse.Supply V ∧
      Limit.Map V V₀ π ∧ V ∈ U ∧ (∀ x ∈ a, Named U π x) ∧
      Next V Ω₀ α ∧ Next V α β ∧ Next V β γ ∧
      (Weak.Universal (Berkeley.N V).carrier ↔ Weak.Universal (Berkeley.N V₀).carrier) ∧
      (Reflection.MMPlusPlus V α ↔ Reflection.RankMM V₀) ∧
      (CanonicalContinuum.Canonical.ContinuumTwo V ↔ CanonicalContinuum.Canonical.ContinuumTwo V₀) := by
  obtain ⟨V,U,π,m,c,s,e,w,n⟩ := rank_copy v cnt
  obtain ⟨α,h⟩ := next_exists m.1 m.1.omega_mem
  obtain ⟨β,j⟩ := next_exists m.1 h.mem
  obtain ⟨γ,k⟩ := next_exists m.1 j.mem
  exact ⟨V,U,π,α,β,γ,m,c,s,e,w,n,h,j,k,rank_ta v m c s.large e,
    Reflection.down e m.1 c h,Long.two_iff e m.1 (base_zf v.1)⟩

end
end CanonicalContinuum.Flat.Shift
