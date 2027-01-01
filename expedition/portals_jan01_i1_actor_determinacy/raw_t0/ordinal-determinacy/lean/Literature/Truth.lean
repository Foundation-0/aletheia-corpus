import Literature.Witness
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Pullback

variable {α β : Type}

def extend (x : Unary D) (v : α → Unary D) : Option α → Unary D
  | none => x
  | some i => v i

/-- Satisfaction in the raw generic ultrapower. Equality means agreement on
a filter member. No valuation in a transitive collapse is required. -/
def Truth (D G : Z) : {α : Type} → Form α → (α → Unary D) → Prop
  | _, .eq i j, v => Same G (v i) (v j)
  | _, .mem i j, v => Boundary.Belongs G (v i) (v j)
  | _, .pred _, _ => False
  | _, .neg p, v => ¬ Truth D G p v
  | _, .conj p q, v => Truth D G p v ∧ Truth D G q v
  | _, .ex p, v => ∃ w : Unary D, Truth D G p (extend w v)

theorem formula (φ : Form α) (r : α → (β → Z) → Z) (t : ∀ i, Tm D (r i)) :
    Rel D (fun v => Holds D φ (fun i => r i v)) := by
  induction φ generalizing β with
  | eq i j => exact (t i).eq (t j)
  | mem i j => exact (t i).mem (t j)
  | pred i => exact ((t i).eq (t i)).neg.iff_of (by simp [Holds,Form.sat])
  | neg _ ih => exact (ih r t).neg
  | conj _ _ ih jh => exact (ih r t).conj (jh r t)
  | ex p ih =>
    change Rel D (fun v => ∃ x ∈ D, Holds D p (bindVar x (fun i => r i v)))
    apply Rel.ex
    apply ih (fun i v => bindVar (v none) (fun j => r j (v ∘ some)) i)
    rintro (_|i)
    · exact Tm.var none
    exact (t i).lift some

theorem neg (h : Source D I U P G) {p : Z → Prop} (t : Pred D p) :
    (¬ AE G p) ↔ AE G fun x => ¬ p x := by
  constructor
  · intro w
    have z := (h.ultra.decides _ (mem_powers.mpr
      ⟨Rel.sep h.zf (cantor_mem h.zf) t,sep_subset⟩)).resolve_left fun a => w (.of_sep a)
    exact ⟨_,z,fun _ k a => (mem_sdiff.mp k).2 (mem_sep.mpr ⟨(mem_sdiff.mp k).1,a⟩)⟩
  rintro ⟨_,a,b⟩ ⟨_,r,s⟩
  obtain ⟨_,i,j⟩ := h.both a r
  exact b _ i (s _ j)

theorem conj (h : Source D I U P G) {p q : Z → Prop} :
    AE G p ∧ AE G q ↔ AE G fun x => p x ∧ q x := by
  constructor
  · rintro ⟨⟨_,a,b⟩,_,r,s⟩
    obtain ⟨_,t,l,k⟩ := h.gen.directed _ a _ r
    exact ⟨_,t,fun _ i => ⟨b _ (l i),s _ (k i)⟩⟩
  rintro ⟨_,a,b⟩
  exact ⟨⟨_,a,fun _ i => (b _ i).1⟩,_,a,fun _ i => (b _ i).2⟩

end Pullback

end
end UniversalDet.Literature
