import V3Invariant.FirstStage
namespace V3Invariant.Degrees
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum CanonicalContinuum.Coding CanonicalContinuum.Matrix
open CanonicalContinuum.Definition CanonicalContinuum.Rebuild
open UniversalDet.Boundary
noncomputable section
variable {M V W I R F J L B X Y Q A K C D U p q z x y i j k b r t G H T : Z}
variable {κ β α : UniversalDet.Ord}
local notation "Λ" => κ.toZFSet
local notation "P₀" => poset M I R κ.toZFSet I
local notation "S₀" => inclusion P₀
local notation "V₀" => extension M G
namespace Check

def lower (V I R J : Z) :=
  J ∈ V ∧ J ⊆ I ∧ ∀ ⦃i j⦄, i ∈ J → pair j i ∈ R → j ∈ J

def filt (V I R W : Z) :=
  W ∈ V ∧ (∀ J ∈ W, lower V I R J) ∧ I ∈ W ∧
  (∀ J ∈ W, ∀ H, lower V I R H → J ⊆ H → H ∈ W) ∧
  ∀ J ∈ W, ∀ H ∈ W, J ∩ H ∈ W

def le (M V x y : Z) :=
  ∀ U, (ModelsZFC U ∧ ∃ P S H, Base U P S ∧ Generic U P S H ∧ V = extension U H) →
    M ⊆ U → y ∈ U → x ∈ U

def degree (M V K x : Z) :=
  (K.powerset ∩ V).sep fun y=>le M V x y ∧ le M V y x

def defined (V : Z) (π : Z → Prop) (x : Z) :=
  x ∈ V ∧ ∃ (n : ℕ) (φ : Form (Option (Fin n))) (v : Fin n → Z),
    InModel V v ∧ (∀ i, π (v i)) ∧ ∀ y ∈ V, Holds V φ (bindVar y v) ↔ y = x

theorem filt_iff (d : OrderData V I R) : filt V I R W ↔ AllFilters V I R W := by
  constructor
  · rintro ⟨i,s,a,u,l⟩
    exact ⟨i,fun _ j=>d.lattice_iff.mpr (s _ j),a,fun _ k t h=>u _ h _ k t,
      fun _ _ k t=>l _ k _ t⟩
  rintro ⟨i,s,a,u,l⟩
  have r : ∀ J ∈ W, lower V I R J := fun _ h=>d.lattice_iff.mp (s h)
  exact ⟨i,r,a,fun _ h _ k t=>u (r _ h) k t h,
    fun _ h _ k=>l (r _ h) (r _ k) h k⟩

/-- Independent §23.2 type with the ground comparison, actual equality
classes, forward relation, and both internal bijections written out. -/
theorem signature (m : ModelsZFC M) (i : I ∈ M) (r : R ∈ M)
    (dom : R ⊆ prod I I) (refl : ∀ p ∈ I, pair p p ∈ R)
    (trans : ∀ p q t, pair p q ∈ R → pair q t ∈ R → pair p t ∈ R)
    (anti : ∀ {p q}, pair p q ∈ R → pair q p ∈ R → p = q) (n : I.Nonempty)
    (k : CardinalIn M κ) (u : Ordinal.omega0 < κ) (reg : RegularBound M κ)
    (pow : ∀ α < κ, ∃ β < κ, ∃ f ∈ M, IsFunc β.toZFSet (α.toZFSet.powerset ∩ M) f ∧
      ∀ y ∈ α.toZFSet.powerset ∩ M, ∃ j ∈ β.toZFSet, pair j y ∈ f)
    (s : ∃ α < κ, ∃ f ∈ M, IsFunc α.toZFSet I f ∧ ∀ y ∈ I, ∃ j ∈ α.toZFSet, pair j y ∈ f) :
    ∃ P S, Base M P S ∧ defined M (fun x=>x = I ∨ x = R ∨ x = Λ) P ∧
      defined M (fun x=>x = I ∨ x = R ∨ x = Λ) S ∧
      (∀ α < κ, ∀ h ∈ M, IsFunc α.toZFSet P h → Descends α.toZFSet P S h →
        ∃ b ∈ P, ∀ j ∈ α.toZFSet, ∀ p ∈ P, pair j p ∈ h → pair b p ∈ S) ∧
      (∀ B ∈ P, ∃ f, graphOn P f ∈ M ∧ (∀ x ∈ P, pair (f x) B ∈ S) ∧
        (∀ y, pair y B ∈ S → ∃ x ∈ P, f x = y) ∧
        (∀ x ∈ P, ∀ y ∈ P, f x = f y → x = y) ∧
        (∀ x ∈ P, ∀ y ∈ P, pair (f x) (f y) ∈ S ↔ pair x y ∈ S)) ∧
      ∀ G, Generic M P S G →
        let V := extension M G
        ∃ L ∈ V, (∀ W, W ∈ L ↔ filt V I R W) ∧
        ∃ Q ∈ V, (∀ D, D ∈ Q ↔ ∃ x ∈ (Λ).powerset ∩ V, D = degree M V Λ x) ∧
        ∃ E ∈ V, E ⊆ prod Q Q ∧
        (∀ D ∈ Q, ∀ B ∈ Q, pair D B ∈ E ↔ ∀ x ∈ D, ∀ y ∈ B, le M V x y) ∧
        (∃ f, graphOn L f ∈ V ∧ (∀ W ∈ L, f W ∈ Q) ∧ (∀ D ∈ Q, ∃! W, W ∈ L ∧ f W = D) ∧
          ∀ W ∈ L, ∀ U ∈ L, pair (f W) (f U) ∈ E ↔ U ⊆ W) ∧
        ∃ X Y, defined V (fun t=>t = Q ∨ t = E) X ∧ defined V (fun t=>t = Q ∨ t = E) Y ∧
          ∃ e, graphOn I e ∈ V ∧ (∀ j ∈ I, e j ∈ X) ∧ (∀ p ∈ X, ∃! j, j ∈ I ∧ p = e j) ∧
          ∀ j ∈ I, ∀ l ∈ I, pair j l ∈ R ↔ pair (e j) (e l) ∈ Y := by
  have o : GroundOrder M I R := ⟨i,r,dom,refl,trans⟩
  have d : Setting M I R κ := ⟨arena_of_order m o n anti ⟨k,u,reg⟩,pow,s⟩
  obtain ⟨b,p,t,c,z,h⟩ := degrees m o n anti d.big pow s
  refine ⟨_,_,b,def_iff.mp p,def_iff.mp t,fun α j=>c _ j α le_rfl,?_,?_⟩
  · intro B y
    obtain ⟨f,a⟩ := z _ y
    exact ⟨_,a.graph,a.below,a.onto,a.inj,a.le⟩
  intro G g
  obtain ⟨_,_,⟨L,l,w,Q,q,e,f,a,j,y,o⟩,D,v,E,b,u,c,X,Y,x,s,h⟩ := h G g
  obtain rfl : D = Q := ZFSet.ext fun t=>(c.points t).trans (e t).symm
  exact ⟨_,l,fun _=>(w _).trans (filt_iff (Data.order_data d g)).symm,_,q,e,_,b,u,c.order,
    ⟨_,a,j,y,fun _ i _ k=>(c.order _ (j _ i) _ (j _ k)).trans (o _ i _ k)⟩,
    _,_,def_iff.mp x,def_iff.mp s,h⟩

end Check

end
end V3Invariant.Degrees
