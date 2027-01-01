import Foundations.CopyGraph

/-! Transport an elementary graph in either direction through an
outer elementary embedding. For each formula its own relativization
suffices. There is no assumption of a uniform truth predicate. -/
namespace UniversalDet.Foundations.Copy
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}

def Respects (X Y F : Z) (p : Form (Fin n)) := ∀ v, InModel X v →
  ∀ w, InModel Y w → (∀ i, pair (v i) (w i) ∈ F) → (Holds X p v ↔ Holds Y p w)

def Encodes (X Y F : Z) :=
  IsFunc X Y F ∧ ∀ n (p : Form (Fin n)), Respects X Y F p

theorem relative (i : ι) (f : Fin n → ι) (p : Form (Fin n)) :
    Expressible (fun _ r => Holds (r i) p (r ∘ f)) :=
  ⟨Limit.relativize i f p,fun _ t S r h =>
    Limit.sat_relativize_pred S (fun _ a => t _ (h i) a) p i f r rfl⟩

theorem respects_code (x y g : ι) (p : Form (Fin n)) :
    Expressible (fun _ r => Respects (r x) (r y) (r g) p) := by
  unfold Respects
  apply Block.all_tuple (R := fun _ r v => ∀ w, InModel (r y) w →
    (∀ i, pair (v i) (w i) ∈ r g) → (Holds (r x) p v ↔ Holds (r y) p w))
  intro β f v
  apply Block.all_tuple (R := fun _ r w =>
    (∀ i, pair (r (v i)) (w i) ∈ r (f g)) → (Holds (r (f x)) p (r ∘ v) ↔ Holds (r (f y)) p w))
  intro γ h w
  apply Expressible.impl
  · apply finite_all
    intro i
    firstOrder
  exact (relative (h (f x)) (h ∘ v) p).iff (relative (h (f y)) w p)

theorem encodes_iff (e : Elementary (fun _ => False) Q D j)
    (q : Q.IsTransitive) (d : D.IsTransitive) (x : X ∈ Q) (y : Y ∈ Q) (f : F ∈ Q) :
    Encodes X Y F ↔ Encodes (j X) (j Y) (j F) := by
  have r : InModel Q ![X,Y,F] := by intro i; fin_cases i; exact x; exact y; exact f
  apply and_congr ((Expressible.mapping 0 1 2).transfer e q d _ r)
  exact forall_congr' fun _ => forall_congr' fun p =>
    (respects_code 0 1 2 p).transfer e q d _ r

theorem encode (e : Elementary (fun _ => False) X Y k) : Encodes X Y (graphOn X k) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro z a
    obtain ⟨_,i,rfl⟩ := mem_graphOn.mp a
    exact pair_mem_prod.mpr ⟨i,e.maps i⟩
  · intro z i
    exact ⟨_,pair_graphOn.mpr ⟨i,rfl⟩,fun _ a => (pair_graphOn.mp a).2⟩
  intro n p v h w _ t
  rw [show w = k ∘ v from funext fun i => (pair_graphOn.mp (t i)).2]
  exact e.2 _ _ _ h

theorem decode (h : Encodes X Y F) :
    ∃ k, F = graphOn X k ∧ Elementary (fun _ => False) X Y k := by
  have t (x) : ∃ y, x ∈ X → pair x y ∈ F := by
    by_cases i : x ∈ X
    · obtain ⟨_,r,_⟩ := h.1.2 _ i
      exact ⟨_,fun _ => r⟩
    exact ⟨∅,fun r => (i r).elim⟩
  choose k w using t
  have u {z} (i : z ∈ X) := (pair_mem_prod.mp (h.1.1 (w _ i))).2
  refine ⟨k,?_,fun _ i => u i,fun n p v g =>
    h.2 n p _ g (k ∘ v) (fun i => u (g i)) (fun i => w _ (g i))⟩
  ext z
  constructor
  · intro i
    obtain ⟨_,a,_,_,rfl⟩ := mem_prod.mp (h.1.1 i)
    exact pair_graphOn.mpr ⟨a,isFunc_unique h.1 i (w _ a)⟩
  intro i
  obtain ⟨_,a,rfl⟩ := mem_graphOn.mp i
  exact w _ a

end
end UniversalDet.Foundations.Copy
