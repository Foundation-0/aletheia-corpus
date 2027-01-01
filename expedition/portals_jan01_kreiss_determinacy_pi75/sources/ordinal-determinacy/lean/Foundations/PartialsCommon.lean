import Foundations.PartialsSequences

/-! The common extension adds no countable sequences over either
side. The argument over the collapse side works for new alphabets
there by choosing names in one ground set. -/
namespace UniversalDet.Foundations.Partials
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Search.Code.Collapse Limit.Packing
variable {γ μ : Ord}
open Fusion

theorem total (w : Founded M κ g) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) :
    Persist.Total (extension M g) (body M κ g) (reverse (body M κ g)) := by
  have v := w.forcing.zfc w.gen w.model.2
  have vs := unbounded_preserved w.forcing w.gen unb
  obtain ⟨δ,l,k⟩ := vs _ (v.1.rankOrdinal (base w).order.conditions)
  have cv := extension_countable cnt g
  exact (proper w cnt unb).total v (base w) cv (k.2.1.limit v.1 k.1.le) l (build v cv vs k)

theorem collapse_sub (w : Founded M κ g)
    (f : RevGen (extension M g) (body M κ g) F) :
    extension M (⋃₀ F) ⊆ extension (extension M g) F := by
  have b := base w
  have v := b.zf f
  exact extension_inside v (fun _ y => b.ground f (w.forcing.ground w.gen y))
    (v.union _ (b.generic_mem f))

theorem old_collapse (w : Founded M κ g) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (f : RevGen (extension M g) (body M κ g) F) :
    OldPlays (extension M (⋃₀ F)) (extension (extension M g) F) := by
  intro X hx u hu
  have m := w.model
  have a := full w cnt f
  have b := levy_order m.1 w.card.2.1.1
  have z := b.zf a
  have i := b.ground a
  have h := collapse_sub w f
  have v := (base w).zf f
  obtain ⟨A,ha,l⟩ := Seed.name_space m.1 (eval_extension _ _) hx
  obtain ⟨D,hd,o,e,t⟩ := Listing.wellorder m.1 m.2 ha
  obtain ⟨⟨r,q⟩,_⟩ := Bounds.bijection e
  have c : Seed.Covered (extension (extension M g) F) A :=
    ⟨_,h (i hd),o,_,h (i t),isFunc_unique r,q⟩
  obtain ⟨L,hL,k,j⟩ := Seed.select_names v v.omega_mem (h hx) (h (i ha)) hu
    (h (b.generic_mem a)) (play_isFunc u) c l
  obtain ⟨x,rfl⟩ := isFunc_iff_play.mp k
  have d := (total w cnt unb).old (base w) f _ (w.forcing.ground w.gen ha) x hL
  have p := captured w cnt unb f ha x d
  rw [j]
  exact z.compose_mem z.omega_mem (i ha) hx p (Seed.val_graph z (i ha) (b.generic_mem a))

theorem common (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (sk : SupercompactIn M κ)
    (t : Generic M (space M κ) (Tower.order M κ) g) :
    ∃ H, LevyGeneric M κ H ∧ ∃ W, Sealing.ProperExtension (extension M g) W ∧
      extension M H ⊆ W ∧ OldPlays (extension M g) W ∧ OldPlays (extension M H) W ∧
      ∀ V, ModelsZF V → extension M g ⊆ V → H ∈ V → W ⊆ V := by
  let w : Founded M κ g := ⟨⟨m,sk,t⟩,precipitous m cnt unb sk _ t⟩
  obtain ⟨F,f,h,p⟩ := tower_side m cnt unb sk t
  exact ⟨_,h,_,p,collapse_sub w f,(total w cnt unb).old (base w) f,
    old_collapse w cnt unb f,fun _ => both w cnt f⟩

end
end UniversalDet.Foundations.Partials
