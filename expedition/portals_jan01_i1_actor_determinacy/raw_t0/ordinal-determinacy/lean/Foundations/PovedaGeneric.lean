import Foundations.PovedaSite

/-! The image forcing on a transitive ambient set can be chosen
inside each higher rank. This version uses closure requirements
in place of a named elementary-submodel language. -/
namespace UniversalDet.Foundations.Poveda
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}

theorem generic_above (w : Founded M κ g) (unb : UnboundedSupercompacts M)
    (l : κ < δ) (sc : SupercompactIn M δ) (hx : X ∈ rankIn M δ) :
    ∃ U ∈ rankIn M δ, U.IsTransitive ∧ X ∈ U ∧ rankIn M κ ⊆ U ∧
      ∃ P ∈ rankIn M δ, ClosedUnbounded M U P ∧
        Base w.target (w.map P) (endSteps (w.map (rankIn M κ)) (w.map P)) ∧
        LiteralClosed w.target (w.map P) (endSteps (w.map (rankIn M κ)) (w.map P)) ∧
        ∃ H ∈ extension M g,
          Generic w.target (w.map P) (endSteps (w.map (rankIn M κ)) (w.map P)) H ∧
          ⋃₀ H = imageSupport w.map U := by
  obtain ⟨U,hu,t,k,s,h⟩ := site_above w.model w.card l sc hx
  exact ⟨_,hu,t,k,s.sub,_,h,s.club,s.base w,s.closed w,_,s.inside w,s.generic w unb,s.union w unb⟩

theorem generic (w : Founded M κ g) (unb : UnboundedSupercompacts M) (hx : X ∈ M) :
    ∃ U ∈ M, U.IsTransitive ∧ X ∈ U ∧ rankIn M κ ⊆ U ∧
      ∃ P ∈ M, ClosedUnbounded M U P ∧
        Base w.target (w.map P) (endSteps (w.map (rankIn M κ)) (w.map P)) ∧
        LiteralClosed w.target (w.map P) (endSteps (w.map (rankIn M κ)) (w.map P)) ∧
        ∃ H ∈ extension M g,
          Generic w.target (w.map P) (endSteps (w.map (rankIn M κ)) (w.map P)) H ∧
          ⋃₀ H = imageSupport w.map U := by
  have m := w.model.1
  obtain ⟨δ,l,sc⟩ := unb _ (m.rankOrdinal (m.pair _ w.card.2.1.1 _ hx))
  have h := (rank_lt_of_mem (mem_pair.mpr (.inl rfl))).trans l
  rw [Ordinal.rank_toZFSet] at h
  have k := rankIn_iff.mpr ⟨hx,(rank_lt_of_mem (mem_pair.mpr (.inr rfl))).trans l⟩
  obtain ⟨U,hu,t,r,b,P,hp,e⟩ := generic_above w unb h sc k
  exact ⟨_,low hu,t,r,b,_,low hp,e⟩

theorem supplied (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (sk : SupercompactIn M κ)
    (gen : Generic M (space M κ) (Tower.order M κ) g) (hx : X ∈ M) :
    ∃ w : Founded M κ g, ∃ U ∈ M, U.IsTransitive ∧ X ∈ U ∧ rankIn M κ ⊆ U ∧
      ∃ P ∈ M, ClosedUnbounded M U P ∧
        Base w.target (w.map P) (endSteps (w.map (rankIn M κ)) (w.map P)) ∧
        LiteralClosed w.target (w.map P) (endSteps (w.map (rankIn M κ)) (w.map P)) ∧
        ∃ H ∈ extension M g,
          Generic w.target (w.map P) (endSteps (w.map (rankIn M κ)) (w.map P)) H ∧
          ⋃₀ H = imageSupport w.map U := by
  let w : Founded M κ g := ⟨⟨m,sk,gen⟩,precipitous m cnt unb sk _ gen⟩
  exact ⟨w,generic w unb hx⟩

end
end UniversalDet.Foundations.Poveda
