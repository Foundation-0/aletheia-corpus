import Foundations.AuxiliaryPlay

/-! The tag of an admissible challenge cannot refer to a future
letter. Its parent must be in the actual finite history. -/
namespace UniversalDet.Foundations.Auxiliary
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion
variable {M I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}

theorem depth (d : ModelsZF K) (l : List (Letter K))
    (e : pair (posZ l) v ∈ legal M K X U) {i : ℕ} (a : Challenge K i v) :
    i ≤ l.length := by
  obtain ⟨_,_,_,_,_,_,b,_,_,_,_,t⟩ := shape d e
  obtain ⟨_,_,_,_,_,f⟩ := a
  obtain ⟨rfl,_,_,_⟩ := proposal_eq (f.symm.trans b)
  rcases t with ⟨rfl,_,_⟩ | t
  · exact Nat.zero_le _
  obtain ⟨j,hj,k,hk,s,_,u,_,_,_,_,_,_,⟨_,_,r,_⟩,_⟩ := t
  obtain ⟨m,rfl⟩ := omegaZ_cases hj
  obtain ⟨n,rfl⟩ := omegaZ_cases hk
  obtain rfl := natZ_inj.mp ((succ_iff _ _).mp s)
  have h : m ≤ n := u.elim (fun z => (natZ_lt.mp z).le) (fun z => (natZ_inj.mp z).le)
  exact Nat.succ_le_of_lt (h.trans_lt ((posZ_iff _ _ _).mp r).choose)

def History (d : Game M K X U F) (x : Play (Letter X)) (v w : Play (Letter K))
    (n : ℕ) := prefixAt (fun j => note d (v j) (w j) (x j)) n

structure Valid (d : Game M K X U F) (x : Play (Letter X))
    (r : Play (Letter (Positions M K))) (v w : Play (Letter K)) : Prop where
  history : ∀ n, (r n).val = posZ (History d x v w n)
  admitted : ∀ n, pair (r n).val (v n).val ∈ legal M K X U
  response : ∀ n, Response K (v n).val (w n).val

variable {d : Game M K X U F} {x : Play (Letter X)}
  {r : Play (Letter (Positions M K))} {v w : Play (Letter K)}

theorem Valid.entry (h : Valid d x r v w) {i n : ℕ} (l : i < n) :
    Entry K (r n).val (natZ i) (v i).val (w i).val (x i).val := by
  rw [entry_iff d.cut (v i).property (w i).property (d.sub (x i).property),h.history,posZ_iff]
  exact ⟨by simpa [History,Search.prefix_length] using l,by simp [History,prefixAt,note]⟩

theorem Valid.depth_le (h : Valid d x r v w) {i k : ℕ} (a : Challenge K i (v k).val) : i ≤ k := by
  have e := h.admitted k
  rw [h.history] at e
  simpa [History,Search.prefix_length] using depth d.cut _ e a

theorem Valid.answer (h : Valid d x r v w) (n i k : ℕ) (J B : Z)
    (e : (v n).val = proposal i k J B) : (w n).val ∈ B := by
  obtain ⟨_,_,_,_,a,b,f,_⟩ := shape d.cut (h.admitted n)
  obtain ⟨rfl,rfl,rfl,rfl⟩ := proposal_eq (e.symm.trans f)
  exact (response_iff d.cut _ _ a b).mp (e ▸ h.response n)

theorem Valid.progress (h : Valid d x r v w) (n : ℕ) :
    ∃ i k I A, (v (n+1)).val = proposal i k I A ∧ (v n).val ∈ I := by
  obtain ⟨_,_,_,_,_,_,e,t,_,_,a,_⟩ := shape d.cut (h.admitted (n+1))
  exact ⟨_,_,_,_,e,(member_of_entry t a (h.entry (Nat.lt_succ_self n))).1⟩

end
end UniversalDet.Foundations.Auxiliary
