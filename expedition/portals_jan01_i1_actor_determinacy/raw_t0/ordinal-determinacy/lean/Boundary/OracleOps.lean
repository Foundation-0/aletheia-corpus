import Boundary.Ordinary
namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}


namespace Machine
open Classical
variable {f g : ℕ →. ℕ} {a b : Z}

def Encodes (F : Z) (f : ℕ →. ℕ) :=
  ∀ i j : ℕ, pair (natZ i) (natZ j) ∈ F ↔ j ∈ f i

def Trail (D F G a n b : Z) :=
  ∃ H ∈ D, pair a (ev H (natZ 0)) ∈ F ∧ ev H n = b ∧
    ∀ i ∈ n, ev H i ∈ omegaZ ∧
      pair (num D a (num D i (ev H i))) (ev H (insert i i)) ∈ G

theorem trail_zero (m : ModelsZF D) (b : ℕ) :
    Trail D F G a (natZ 0) (natZ b) ↔ pair a (natZ b) ∈ F := by
  constructor
  · rintro ⟨_,_,h,e,_⟩
    rwa [e] at h
  · intro h
    have t : Fn D (fun _ => natZ b) := Tm.const (natZ_mem m b)
    have k := ev_graph (q := fun _ => natZ b) (natZ_in_omega 0)
    exact ⟨_,graph_mem (q := fun _ => natZ b) m m.omega_mem t,by rw [k]; exact h,k,by simp [natZ]⟩

theorem trail_step (m : ModelsZF D) (n b : ℕ) :
    Trail D F G a (natZ (n+1)) (natZ b) ↔ ∃ v : ℕ,
      Trail D F G a (natZ n) (natZ v) ∧
      pair (num D a (num D (natZ n) (natZ v))) (natZ b) ∈ G := by
  constructor
  · rintro ⟨H,hH,k,e,h⟩
    obtain ⟨t,u⟩ := h _ (natZ_lt.mpr (Nat.lt_succ_self n))
    obtain ⟨v,q⟩ := omegaZ_cases t
    rw [← natZ_step,e,← q] at u
    refine ⟨v,⟨H,hH,k,q.symm,?_⟩,u⟩
    intro i r
    rw [natZ_step] at h
    exact h _ (mem_insert_iff.mpr (.inr r))
  · rintro ⟨v,⟨H,hH,k,e,h⟩,u⟩
    have l := natZ_mem m (n+1)
    have t := natZ_mem m b
    let q := fun i => if i ∈ natZ (n+1) then ev H i else natZ b
    let r := graphOn omegaZ q
    have old : r ∈ D := graph_mem m m.omega_mem (by unfold q; model)
    have eq (i : ℕ) (c : i ≤ n) : ev r (natZ i) = ev H (natZ i) :=
      (ev_graph (natZ_in_omega i)).trans (ite_eq_left (natZ_lt.mpr (Nat.lt_succ_of_le c)))
    have last : ev r (natZ (n+1)) = natZ b :=
      (ev_graph (natZ_in_omega _)).trans (ite_eq_right (mem_irrefl _))
    refine ⟨_,old,by rw [eq _ (Nat.zero_le _)]; exact k,last,?_⟩
    intro i hi
    obtain ⟨j,rj,rfl⟩ := natZ_cases hi
    rw [← natZ_step,eq _ (Nat.le_of_lt_succ rj)]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ rj) with rfl|r
    · rw [last,e]
      exact ⟨natZ_in_omega _,u⟩
    · rw [eq _ r,natZ_step]
      exact h _ (natZ_lt.mpr r)

def recurse (f g : ℕ →. ℕ) (a : ℕ) : ℕ → Part ℕ :=
  Nat.rec (f a) fun n t => t >>= fun v => g (Nat.pair a (Nat.pair n v))

theorem trail_iff (m : ModelsZF D) (p : Encodes F f) (q : Encodes G g) (a n b : ℕ) :
    Trail D F G (natZ a) (natZ n) (natZ b) ↔ b ∈ recurse f g a n := by
  induction n generalizing b with
  | zero => exact (trail_zero m b).trans (p a b)
  | succ n ih =>
    rw [trail_step m]
    simp only [ih,num_eq m,q _ _]
    exact Part.mem_bind_iff.symm

end Machine


end
end UniversalDet.Boundary

