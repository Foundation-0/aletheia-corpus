import Continuum.DefinableSets
namespace CanonicalContinuum.Definition
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Comparison.Hull
open CanonicalContinuum.Matrix CanonicalContinuum.Cone
noncomputable section
variable {M V B C A X Y K G P R I t x y z : Z}
variable {α β γ : Type} {T U : Z → Prop} {Q : Env α → Prop}

/-- Trace of each definable class on the smaller universe. No membership
in the smaller universe is required for the external set A itself. -/
def Descent (M V : Z) (T U : Z → Prop) :=
  ∀ A, Class V T A → Class M U A

theorem Descent.trans {D : Z} {S : Z → Prop}
    (a : Descent M V U S) (b : Descent V D T U) : Descent M D T S :=
  fun _ h => a _ (b _ h)

theorem Descent.subsets (d : Descent M V T U) (m : ModelsZF M)
    (h : Def V T A) (k : Y ∈ M) (s : A ⊆ Y) : Def M U A :=
  (d _ h.members).capture m k s

theorem descent (b : Base M P R) (g : Generic M P R G) (d : Decides M P R t G) (p : Def M U P)
    (r : Def M U R) (a : Def M U t)
    (w : ∀ x ∈ extension M G, T x → Def M U x) : Descent M (extension M G) T U := by
  intro A h
  obtain ⟨n,φ,v,q,j,k⟩ := Pred.unpack (S := fun x => x ∈ A) h
  have u (i) := w _ (q i) (j i)
  let z := bindVar P (bindVar R (bindVar t (check t ∘ v)))
  have e : ∀ i, Def M U (z i) := by
    rintro (_|_|_|i)
    · exact p
    · exact r
    · exact a
    exact a.check_name b.model (u i)
  apply ((Pred.of_code b.model (queryParam_code φ)).constants e).change
  intro y hy
  let x := y ()
  have hx : x ∈ M := hy ()
  have f : InModel M v := fun i => (u i).1
  have m := b.model
  have xg : x ∈ extension M G := b.ground g hx
  apply Iff.trans _ (k x xg)
  apply Iff.trans _ (d φ _ (f.cons hx))
  have eq : check t ∘ bindVar x v = bindVar (check t x) (check t ∘ v) := by
    funext i; cases i <;> rfl
  unfold Forcing.top
  rw [eq]
  constructor
  · rintro ⟨y,hy,k',l⟩
    rwa [← (check_iff m a.1 hx hy).mp k']
  intro v'
  have f' := check_mem m a.1 hx
  exact ⟨_,f',(check_iff m a.1 hx f').mpr rfl,v'⟩

end
end CanonicalContinuum.Definition
