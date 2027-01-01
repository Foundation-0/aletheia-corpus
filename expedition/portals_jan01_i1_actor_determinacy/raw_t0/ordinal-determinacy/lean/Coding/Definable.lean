import Coding.Packed

namespace VerificationMaster.Coding
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Classical
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 2100000


open OrdinalDefinition
variable {W E : Z}

/-- Four inputs suffice. The sign game, the least center assignment,
the canonical pair graph and all listing witnesses are quantified internally. -/
def encodeOp : Operation := fun D K X G W E =>
  ∃ P ∈ D, pairOp D K K K K P ∧ ∃ R ∈ D, Assigned D W K X G R ∧ Packed D K X G R P E

theorem encode_code : OrdinalDefinition.Code encodeOp := by
  intro ι k x g w e
  unfold encodeOp
  apply Expressible.bound
  apply Expressible.conj
  · apply pair_code
  apply Expressible.bound
  apply Expressible.conj
  · apply assigned_code
  apply packed_code

theorem encode_unique (m : ModelsZF D) (t : Theta D K) (w : Selection D X)
    (a : encodeOp D K X w.graph W E) (b : encodeOp D K X w.graph W F) : E = F := by
  obtain ⟨P,_,p,R,_,r,e⟩ := a
  obtain ⟨Q,_,q,S,_,s,f⟩ := b
  obtain rfl := pair_unique m t (fun _ a => a) q p
  obtain rfl := Assigned.unique t.2.1 r s
  exact Packed.unique w r.1 (pair_spec p).1 e f

/-- The injection is uniquely defined in D from Θ, X, its selector
graph and omega. In particular no chosen real enters its definition. -/
theorem definable (m : ModelsZF D) (ad : Boundary.AD D) (t : Boundary.Theta D K)
    (hx : X ∈ D) (s : X ⊆ powers D (Cantor D)) (w : Selection D X) :
    ∃ E ∈ D, OrdinalDefinition.only encodeOp D K X w.graph omegaZ E ∧
      IsFunc X K E ∧ Boundary.Injects X K E := by
  obtain ⟨P,a,p,f,_⟩ := pairing m t
  obtain ⟨R,b,r⟩ := assigned m ad t hx s w
  obtain ⟨E,h,e⟩ := packed m t hx s w b r a f
  have op : encodeOp D K X w.graph omegaZ E := ⟨_,a,p.1,_,b,r,e⟩
  exact ⟨_,h,⟨op,fun _ _ u => encode_unique m t w u op⟩,e.1,e.injects m t w r.1 p.1⟩

end
end VerificationMaster.Coding
