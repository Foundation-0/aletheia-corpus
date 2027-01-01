import Continuum.ParameterModel
namespace CanonicalContinuum.Parameters
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.OrdinalDefinition UniversalDet.Search.Code.Small
open CanonicalContinuum.Definition CanonicalContinuum.Matrix CanonicalContinuum.Long
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Ω₀" => Ordinal.omega0

/-- A functional definable relation on a definable set has a definable range
with the same allowed parameters. -/
theorem image (m : ModelsZF M) (a : Def M π A) {S : Z → Z → Prop}
    (s : Pred M π (fun v : Env (Option Unit) => S (v none) (v (some ()))))
    (u : ∀ x ∈ A, ∃! y, y ∈ M ∧ S x y) :
    ∃ B, Def M π B ∧ ∀ y, y ∈ B ↔ y ∈ M ∧ ∃ x ∈ A, S x y := by
  have b : Pred M π (fun v : Env Unit => ∃ x ∈ A, S x (v ())) :=
    s.groundExists a.members (m.trans _ a.1)
  obtain ⟨σ,c,v,φ,h,_,k⟩ := s
  let e := Fintype.equivFin σ
  let f : Option Unit ⊕ σ → Option (Option (Fin (Fintype.card σ))) :=
    Sum.elim (fun i => i.elim (some none) (fun _ => none)) (some ∘ some ∘ e)
  have r (x : Z) (hx : x ∈ A) (y : Z) (hy : y ∈ M) :
      Holds M (rename f φ) (bindVar y (bindVar x (v ∘ e.symm))) ↔ S x y := by
    have t : bindVar y (bindVar x (v ∘ e.symm)) ∘ f =
        Sum.elim (bindVar x (fun _ : Unit => y)) v := by
      funext i
      rcases i with (_|_)|i
      · rfl
      · rfl
      exact congrArg v (e.symm_apply_apply i)
    unfold Holds
    rw [sat_rename,t]
    exact k _ (by rintro (_|_); exact m.trans _ a.1 hx; exact hy)
  obtain ⟨B,l,q⟩ := m.repl _ (rename f φ) (v ∘ e.symm) (fun _ => h _) A a.1
    (fun x i => by
      obtain ⟨y,⟨j,t⟩,p⟩ := u x i
      exact ⟨y,⟨j,(r x i y j).mpr t⟩,fun z w => p z ⟨w.1,(r x i z w.1).mp w.2⟩⟩)
  have g (y : Z) : y ∈ B ↔ y ∈ M ∧ ∃ x ∈ A, S x y := by
    rw [q]
    exact and_congr_right fun j => exists_congr fun x => and_congr_right fun i => r x i y j
  exact ⟨_,Class.define m (b.change fun _ h => (g _ |>.trans (and_iff_right (h ()))).symm) l,g⟩

theorem substitute {S : Env (Option (Option (Fin n))) → Prop} (h : Pred M π S)
    {v : Env (Fin n)} (a : ∀ i, Def M π (v i)) :
    Pred M π (fun f : Env (Option Unit) => S (bindVar (f (some ())) (bindVar (f none) v))) := by
  let r : Option (Option (Fin n)) → Option Unit ⊕ Fin n
    | none => .inl (some ())
    | some none => .inl none
    | some (some i) => .inr i
  apply ((h.relabel r).fixMany a).change
  intro f _
  have e : Sum.elim f v ∘ r = bindVar (f (some ())) (bindVar (f none) v) := by
    funext i
    rcases i with _|(_|_) <;> rfl
  exact iff_of_eq (congrArg S e)

end
end CanonicalContinuum.Parameters
