import Continuum.ArbitraryTop
namespace CanonicalContinuum.Referee
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing
open CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ : UniversalDet.Ord} {ι : Type} {seat : Seat}
variable {x₁ x₂ : Play (Letter X)}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "V₁" => extension M G
open UniversalDet.OrdinalDefinition UniversalDet.Foundations.Levy
variable {C Q Z₁ Z₂ H₁ H₂ c d f g h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
variable {s₀ : Forcing.Presentation} {π τ : Z → Prop}
local notation "V₂" => extension K G

theorem le_def (m : ModelsZF K) (h : CutOrder s₀ K P R β A S t) (i j : ι) :
    Pred K ZFSet.IsOrdinal (fun v => s₀.le (rankIn K β) (v i) (v j)) := by
  have k := (Obstruction.rank_def m h.high).members
  have r := Definition.relativize (fun _ x => (rankIn_iff.mp x).1) k s₀.order
  apply (r.relabel (put i (put j Empty.elim))).change
  intro v _
  rw [compose_put,compose_put]
  have e : v ∘ (Empty.elim : Empty → ι) = Empty.elim := funext fun x => x.elim
  rw [e]
  rfl

theorem prefix_def (m : ModelsZF K) (h : CutOrder s₀ K P R β A S t) :
    Def K ZFSet.IsOrdinal A ∧ Def K ZFSet.IsOrdinal S := by
  have k := (Obstruction.rank_def m h.high).members
  have a : Class K ZFSet.IsOrdinal A := by
    apply (Pred.conj k (le_def m h () ())).change
    intro v _
    constructor
    · rintro ⟨b,c⟩
      exact (pair_mem_prod.mp (h.base.domain ((h.union.order _ b _ b).mp c))).1
    intro b
    have c := h.union.small b
    exact ⟨c,(h.union.order _ c _ c).mpr (h.base.refl _ b)⟩
  refine ⟨a.define m h.base.conditions,Class.define m ?_ h.base.order⟩
  have l : Pred K ZFSet.IsOrdinal (fun v : Env (Two Unit) =>
      v (some (some ())) = pair (v (some none)) (v none)) := by
    apply Pred.of_code (S := fun _ v => v (some (some ())) = pair (v (some none)) (v none)) m
    firstOrder
  apply ((l.conj ((a.relabel (fun _ => some none)).conj
    ((a.relabel (fun _ => none)).conj (le_def m h (some none) none)))).bind.bind).change
  intro v _
  change (∃ p ∈ K, ∃ q ∈ K, v () = pair p q ∧ p ∈ A ∧ q ∈ A ∧
    s₀.le (rankIn K β) p q) ↔ v () ∈ S
  constructor
  · rintro ⟨p,_,q,_,e,u,w,b⟩
    rw [e]
    exact (h.union.order _ (h.union.small u) _ (h.union.small w)).mp b
  intro b
  obtain ⟨p,u,q,w,e⟩ := mem_prod.mp (h.base.domain b)
  exact ⟨_,m.trans _ h.base.conditions u,_,m.trans _ h.base.conditions w,e,u,w,
    (h.union.order _ (h.union.small u) _ (h.union.small w)).mpr (by rw [e] at b; exact b)⟩

end
end CanonicalContinuum.Referee
