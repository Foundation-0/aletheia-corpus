import Literature.Truth
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Pullback

variable {α : Type}

theorem evaluate (v : α → Unary D) (w : Unary D) (x : Z) :
    (fun i => extend w v i x) = bindVar (w x) (fun i => v i x) := by
  funext i
  cases i <;> rfl

/-- Goldberg 4.5 for pullback ideals. The only choice of representatives
in the existential clause is justified on a dense set of conditions. -/
theorem los (h : Source D I U P G) (u : Uniform D U P) (c : Collect D U P)
    (φ : Form α) (v : α → Unary D) :
    Truth D G φ v ↔ AE G fun x => Holds D φ (fun i => v i x) := by
  induction φ with
  | eq | mem => rfl
  | pred i =>
    refine ⟨False.elim,?_⟩
    rintro ⟨_,a,b⟩
    obtain ⟨_,t⟩ := h.hits a
    exact b _ t
  | neg p ih =>
    rw [Truth,ih]
    exact neg h (formula p _ (fun i => (v i).code))
  | conj _ _ ih jh =>
    rw [Truth,ih,jh]
    exact conj h
  | ex p ih =>
    rw [Truth]
    let q := fun x y => Holds D p (bindVar y (fun i => v i x))
    have hp : Pred₂ D q := by
      apply formula p (fun i a => bindVar (a none) (fun j => v j (a (some ()))) i)
      rintro (_|i)
      · exact Tm.var none
      exact (v i).code.use (Tm.var (some ()))
    refine Iff.trans (exists_congr fun w => ?_) (witness h u c hp)
    have eq := ih (extend w v)
    simp only [evaluate] at eq
    exact eq

theorem elementary (h : Source D I U P G) (u : Uniform D U P) (c : Collect D U P)
    (φ : Form α) (v : α → Z) (t : InModel D v) :
    Truth D G φ (fun i => Unary.ground (t i)) ↔ Holds D φ v := by
  rw [los h u c]
  constructor
  · rintro ⟨_,a,b⟩
    obtain ⟨_,z⟩ := h.hits a
    exact b _ z
  exact fun w => ⟨_,h.ultra.unit,fun _ _ => w⟩

end Pullback

end
end UniversalDet.Literature
