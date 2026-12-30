import AbcConjecture.NumberFields.AllDegrees.Words.Frame.Statement

noncomputable section
namespace AbcNumberFields.DegreeFree.Words
open AbcFoundations AbcFoundations.Heights AbcFoundations.WittJets AbcFoundations.WittJets.AutomorphicFormDictionary AbcFoundations.WittJets.WittPolynomials AbcNumberFields.E.EffectiveCorrespondence AbcNumberFields.DegreeFree

private theorem eval_of_sup_inf {L L' α : Type} [Lattice L] [Lattice L'] (T : L → L')
    (hsup : ∀ a b, T (a ⊔ b) = T a ⊔ T b) (hinf : ∀ a b, T (a ⊓ b) = T a ⊓ T b) (f : α → L) (x : LatticeWord α) :
    (x.eval fun a => T (f a)) = T (x.eval f) := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => simp only [LatticeWord.eval, ih, ih', hsup]
  | inf x y ih ih' => simp only [LatticeWord.eval, ih, ih', hinf]

theorem uniformFree (h : FrameRows) : UniformFree := by
  intro p _ _ W n ζ ξ κ l ι _ _ dep E E' σ x hc hE hE'
  obtain ⟨g, hg⟩ := JetTheory.CutLift.exists_conj hE hE'
  have hE'eq : (fun α => variableMap₂ g (E α)) = E' :=
    funext fun α => funext fun ω => congrFun (congrFun hg ω) α
  have atom : ∀ a : G.Atom dep (ι → Witt p), atomValue ξ E' (unitRows dep) σ a =
      (W.act.hom g).app Unit (atomValue ξ E (unitRows dep) σ a) := by
    intro a
    have frame : IsFrame (Matrix.of (G.fr dep a.y (unitRows dep))) := (h p dep a.y (unitRows dep)).1
    simp only [atomValue]
    rw [← hE'eq, ← hc.jets.frameRuleEquivariant E _ _ g hE frame]
    rfl
  have word : x.eval (atomValue ξ E' (unitRows dep) σ) =
      (W.act.hom g).app Unit (x.eval (atomValue ξ E (unitRows dep) σ)) := by
    rw [← eval_of_sup_inf _ (map_sup _) (map_inf _)]
    exact congrArg (fun f => x.eval f) (funext atom)
  rw [word]
  exact (W.act_length g Unit _).symm

end AbcNumberFields.DegreeFree.Words
