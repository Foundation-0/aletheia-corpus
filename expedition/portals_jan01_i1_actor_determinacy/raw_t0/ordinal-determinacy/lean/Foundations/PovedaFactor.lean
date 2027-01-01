import Foundations.PovedaUnion

/-! The second forcing adds the large generic over the small
extension and is countably closed there (Berkeley Lemma 2.31). -/
namespace UniversalDet.Foundations.Poveda
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}

theorem factor_closed (m : ModelsZFC M) (d : Base M Q (endSteps K Q))
    (hu : U ∈ M) (c : ClosedUnbounded M V P) (l : Lifts K U P Q)
    (cl : LiteralClosed M Q (endSteps K Q)) (pre : Generic M Q (endSteps K Q) H) :
    LiteralClosed (extension M H) (preimage P U H) (induced (endSteps K P) (preimage P U H)) := by
  intro f hf k
  let v := fun i => (f i).val
  have w i : v i ∈ P := (preimage_iff.mp (f i).property).1
  let F : Play (Letter P) := fun i => ⟨_,w i⟩
  have h : seqZ v ∈ M := d.old (dc_zfc m) cl pre (eval_extension _ _) P c.member F hf
  have e i : EndExtends K (v i) (v (i+1)) :=
    (end_step.mp (Successor.imposed.mp (k i)).1).2.2
  have t := c.closed _ h w (fun i _ => (e i).1 _)
  have u := trace_union m d cl pre c.member hu v h (fun i => (f i).property) (l.maps t)
  have p := preimage_iff.mpr ⟨t,u⟩
  exact ⟨_,p,fun i => Successor.imposed.mpr
    ⟨end_step.mpr ⟨t,w i,EndExtends.limit e i⟩,p,(f i).property⟩⟩

theorem factor (m : ModelsZFC M) (hk : K ∈ M) (hu : U ∈ M)
    (c : ClosedUnbounded M V P) (e : ClosedUnbounded M U Q)
    (l : Lifts K U P Q) (gen : Generic M P (endSteps K P) G) :
    Generic M Q (endSteps K Q) (projected K U Q G) ∧
    ⋃₀ (projected K U Q G) = (⋃₀ G) ∩ U ∧
    Sealing.ClosedExtension (extension M (projected K U Q G)) (extension M G) := by
  have b := step_base m.1 hk c.member
  have d := step_base m.1 hk e.member
  have pre := generic_projected b d hu l gen
  have g := factor_generic b d hu hk l gen pre rfl
  have z := factor_closed m d hu c l (end_closed e K) pre
  refine ⟨pre,projected_union d l gen,?_⟩
  rw [factor_world b d hu hk gen pre rfl]
  exact closed_extension (factor_base b d hu hk pre) z g

end
end UniversalDet.Foundations.Poveda
