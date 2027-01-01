import SmallRange.TicketCode
import SmallRange.OrderCode
import SmallRange.Conclusion

namespace VerificationMaster.SmallRange.Prefix
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Foundations
open Classical Forcing Iteration
variable {D H A B P R T I U X Y W N E F p q r s t k n u g z y x : Z} {ι : Type}
set_option maxHeartbeats 1500000

/- Descend the order and all six rules to a countable collapse, then lift the separated subset. -/

variable {π : Z → Z}

theorem descend_tickets (w : ModelsZF W) (e : Limit.Map W D π) (a : A ∈ W)
    (pw : P ∈ W) (rw' : R ∈ W) (tw : T ∈ W) (bw : B ∈ W)
    (c : Tickets D (L D (π A)) (π P) (π R) (π T) (π B)) :
    Tickets W (L W A) P R T B := by
  have r : TicketRules W omegaZ (Cantor W) ∅ A P R T B ↔
      TicketRules D (π omegaZ) (π (Cantor W)) (π ∅) (π A) (π P) (π R) (π T) (π B) :=
    (ticket_code (0 : Fin 8) 1 2 3 4 5 6 7).transfer e.elem e.left e.right
      ![omegaZ,Cantor W,∅,A,P,R,T,B] (by
        intro i; fin_cases i
        · exact e.omega
        · exact cantor_mem w
        · exact w.empty
        · exact a
        · exact pw
        · exact rw'
        · exact tw
        exact bw)
  rw [e.fix,cantor_map w e,empty_map w e] at r
  exact ticket_iff.mp (r.mpr (ticket_iff.mpr c))

theorem recover_named [Fintype ι] (d : ModelsZF D) (e : Limit.Map W D π)
    (a : A ∈ W) (pw : P ∈ W) (rw' : R ∈ W) (tw : t ∈ W) (hw : T ∈ W)
    (bw : B ∈ W) (xw : X ∈ W)
    (closed : D = Construct.sectionL D (Cantor D) ∅)
    (o : GroundOrder (L D (π A)) (π P) (π R)) (top : Forcing.IsTop (π P) (π R) (π t))
    (h : π T ∈ L D (π A)) (c : Tickets D (L D (π A)) (π P) (π R) (π T) (π B))
    (q : π X ∈ L D (π A)) (φ : Form (Option ι)) (v : ι → Z) (vw : InModel W v)
    (u : InModel (L D (π A)) (π ∘ v)) :
    (π X).sep (fun y => Holds D φ (bindVar y (π ∘ v))) ∈ L D (π A) := by
  have w := Limit.Down.model e.elem e.left d e.omega
  obtain ⟨g,i⟩ := descend_order w e a pw rw' tw o top
  apply ascend w e a xw φ vw
  exact recover_countable w e.count a (descend_closed w e closed) g i ((old_map w e a hw).mpr h)
    (descend_tickets w e a pw rw' hw bw c) ((old_map w e a xw).mpr q) φ v
      (fun j => (old_map w e a (vw j)).mpr (u j))

end
end VerificationMaster.SmallRange.Prefix
