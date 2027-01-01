import Continuum.RankSupply

namespace CanonicalContinuum.Flat.Shift
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Iteration.Frame ZFSet Order
local notation "Ord" => UniversalDet.Ord
open UniversalDet.Limit UniversalDet.Forcing CanonicalContinuum.Reuse
variable {Ω : Cardinal.{0}} {M N T V U : Z}
  {E D : Ord → Z} {d g : Ord → Ord} {θ : Ord} {π : Z → Z} {B : Ord → Prop}
local notation "V₀" => vonNeumann Ω.ord

theorem rank_copy (v : Vopenka Ω) {a : Set Z} (cnt : a.Countable) :
    ∃ V U π, ModelsZFC V ∧ (V : Set Z).Countable ∧ Reuse.Supply V ∧
      Limit.Map V V₀ π ∧ V ∈ U ∧ (∀ x ∈ a, Named U π x) := by
  have t := Long.flat_tower (base_stage v.1) (Cardinal.isSuccLimit_ord v.1.aleph0_lt.le)
  obtain ⟨B,h,r⟩ := initial_reflected v
  obtain ⟨L,l⟩ := h.ladders t.lim.pos
  let x := Limit.table Ω.ord (fun _ => V₀)
  let y := Limit.table Ω.ord (fun _ => (0 : Ord).toZFSet)
  have i := ((((ladderNames_countable L).insert y).insert x).insert Ω.ord.toZFSet).union cnt
  obtain ⟨U,N,π,e,_,n,_⟩ := high_separating i (fun _ _ => False)
  obtain ⟨θ,f⟩ := height_of_named (Θ := Ω.ord) e (n _ (.inl (.inl rfl)))
  obtain ⟨D,T,k⟩ := tables_exist (E := fun _ => V₀) f (n x (.inl (.inr (.inl rfl))))
  obtain ⟨d,c⟩ := collapse_bounds k t (n y (.inl (.inr (.inr (.inl rfl)))))
  have j := Seed.inner_map c.toMap (c.inside _ c.limit.pos) (by
    rw [c.origin]
    exact base_zf v.1)
  rw [c.origin] at j
  have m := Exterior.zfc c v rfl
  have w := Exterior.descend c L l (fun _ b => n _ (.inl (.inr (.inr (.inr b)))))
  refine ⟨D 0,U,π,m,c.stage_count c.limit.pos,initial_supply c.collapsed w ?_,
    j,c.inside _ c.limit.pos,fun _ b => n _ (.inr b)⟩
  intro b hb p
  have q := r (Limit.up π b) p
  have g := (c.ords c.limit.pos b).mp hb
  exact ⟨(Iteration.direct_map j.elem m.1 (base_zf v.1) g).mpr q.toDirect,
    cut_elementary j.elem m.1 j.right g q.elem⟩

end
end CanonicalContinuum.Flat.Shift
