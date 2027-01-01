import SmallRange.Tickets

namespace VerificationMaster.SmallRange.Prefix
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Foundations
open Classical Forcing Iteration
variable {D H A B P R T I U X Y W N E F p q r s t k n u g z y x : Z} {ι : Type}
set_option maxHeartbeats 1500000

/- The enumeration and recursion below are external. No schedule is asserted to be in D. -/

def Has (D s k : Z) := ∃ y ∈ Cantor D, pair k y ∈ s

theorem Has.down (s' : Tuple D s) (h : Has D s k) (e : n ∈ k) : Has D s n := by
  obtain ⟨_,N,l,f⟩ := s'
  obtain ⟨_,_,t⟩ := h
  have q := pair_mem_prod.mp (f.1 t)
  have o := (isOrdinal_toZFSet Ordinal.omega0).mem l
  exact (isFunc_iff.mp f).2.2 _ (o.isTransitive _ q.1 e)

structure Schedule (D H P R B p : Z) (S : ℕ → Z) : Prop where
  root : pair p (S 0) ∈ B
  valid : ∀ j, Tuple D (S j)
  grows : ∀ j l, j ≤ l → S j ⊆ S l
  cover : ∀ y ∈ Cantor D, ∃ j, ∃ k ∈ omegaZ, pair k y ∈ S j
  total : ∀ k ∈ omegaZ, ∃ j, Has D (S j) k
  dense : ∀ E ∈ H, Dense (fun p => p ∈ P) (relates R) E →
    ∃ j, ∃ p ∈ E, pair p (S j) ∈ B

def Solves (D H P R B s e t : Z) :=
  Tuple D t ∧ s ⊆ t ∧ (∃ k ∈ omegaZ, Has D t k ∧ ¬ Has D s k) ∧
    (e ∈ Cantor D → ∃ k ∈ omegaZ, pair k e ∈ t) ∧
    (e ∈ H → Dense (fun p => p ∈ P) (relates R) e → ∃ p ∈ e, pair p t ∈ B)

theorem Tickets.step (d : ModelsZF D) (w : Tickets D H P R T B)
    (s' : Tuple D s) (z : Z) : ∃ t, Solves D H P R B s z t := by
  have h : ∃ r, Tuple D r ∧ s ⊆ r ∧
      (z ∈ H → Dense (fun p => p ∈ P) (relates R) z → ∃ p ∈ z, pair p r ∈ B) := by
    by_cases a : z ∈ H ∧ Dense (fun p => p ∈ P) (relates R) z
    · obtain ⟨r,q,l,m⟩ := w.dense z a.1 a.2 _ s'
      exact ⟨_,q,l,fun _ _ => m⟩
    exact ⟨s,s',fun _ h => h,fun k l => (a ⟨k,l⟩).elim⟩
  obtain ⟨r,v,l,m⟩ := h
  let y := if z ∈ Cantor D then z else ∅
  have b : y ∈ Cantor D := by
    unfold y
    split
    · assumption
    exact mem_powers.mpr ⟨d.empty,empty_subset _⟩
  obtain ⟨t,u,i,k,h,e,a⟩ := v.next d b
  refine ⟨_,u,fun _ t => i (l t),⟨k,h,⟨y,b,e⟩,?_⟩,?_,?_⟩
  · rintro ⟨x,_,q⟩
    exact a x (l q)
  · intro p
    have f : y = z := ite_eq_left p
    exact ⟨k,h,f ▸ e⟩
  intro q f
  obtain ⟨x,b,c⟩ := m q f
  exact ⟨x,b,w.extend r t v u i _ (f.1 _ b) c⟩

theorem Tickets.schedule (d : ModelsZF D) (ct : (D : Set Z).Countable) (sub : H ⊆ D)
    (w : Tickets D H P R T B) (p' : p ∈ P) : ∃ S, Schedule D H P R B p S := by
  obtain ⟨s,a,b⟩ := w.starts p p'
  obtain ⟨e,h⟩ := ct.exists_eq_range (show (D : Set Z).Nonempty from ⟨_,d.empty⟩)
  let V := { x : Z // Tuple D x }
  have pick (i : ℕ) (x : V) : ∃ y : V, Solves D H P R B x.val (e i) y.val := by
    obtain ⟨t,u⟩ := w.step d x.property (e i)
    exact ⟨⟨t,u.1⟩,u⟩
  choose F f using pick
  let G : ℕ → V := Nat.rec ⟨s,a⟩ F
  let S := fun i => (G i).val
  have c (i) : Solves D H P R B (S i) (e i) (S (i+1)) := f i (G i)
  have v (i) : Tuple D (S i) := (G i).property
  have pos {x : Z} (u : x ∈ D) : ∃ i, e i = x :=
    show x ∈ Set.range e by rw [←h]; exact u
  refine ⟨S,b,v,?_,?_,?_,?_⟩
  · intro i j k
    induction j,k using Nat.le_induction with
    | base => exact fun _ h => h
    | succ j _ ih => exact fun _ h => (c j).2.1 (ih h)
  · intro y l
    obtain ⟨j,rfl⟩ := pos (mem_powers.mp l).1
    exact ⟨j+1,(c j).2.2.2.1 l⟩
  · intro k l
    obtain ⟨j,rfl⟩ := omegaZ_cases l
    have fills (i : ℕ) : ∀ n < i, Has D (S i) (natZ n) := by
      induction i with
      | zero => simp
      | succ i ih =>
        intro n t
        obtain ⟨u,r,q,no⟩ := (c i).2.2.1
        obtain ⟨m,rfl⟩ := omegaZ_cases r
        have ge : i ≤ m := le_of_not_gt (fun d => no (ih m d))
        rcases ((Nat.lt_succ_iff.mp t).trans ge).eq_or_lt with rfl|lt
        · exact q
        exact q.down (v (i+1)) (natZ_lt.mpr lt)
    exact ⟨j+1,fills _ _ (Nat.lt_succ_self _)⟩
  intro E y z
  obtain ⟨j,rfl⟩ := pos (sub y)
  exact ⟨j+1,(c j).2.2.2.2 y z⟩

end
end VerificationMaster.SmallRange.Prefix
