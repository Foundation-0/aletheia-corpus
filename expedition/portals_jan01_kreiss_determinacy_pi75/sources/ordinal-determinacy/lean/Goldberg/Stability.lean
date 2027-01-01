import Goldberg.Lexical

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l : Z}

theorem stabilizes (f : ℕ → Z) (o : ∀ i, (f i).IsOrdinal)
    (h : Soon (fun i => f i ∉ f (i+1))) : ∃ a, Soon (fun i => f i = a) := by
  obtain ⟨p,e⟩ := h
  obtain ⟨_,⟨n,b,rfl⟩,t⟩ :=
    ZFSet.mem_wf.has_min {x | ∃ n ≥ p, f n = x} ⟨_,p,le_rfl,rfl⟩
  refine ⟨f n,n,?_⟩
  intro j l
  induction j, l using Nat.le_induction with
  | base => rfl
  | succ i d ih =>
    rcases (o i).mem_trichotomous (o (i+1)) with u|u|u
    · exact (e _ (b.trans d) u).elim
    · exact u.symm.trans ih
    · rw [ih] at u
      exact (t _ ⟨_,b.trans (d.trans (Nat.le_succ _)),rfl⟩ u).elim

def Shrinks (f : ℕ → Z) (j : Z) :=
  Soon fun i => SameTo j (f i) (f (i+1)) → ev (f i) j ∉ ev (f (i+1)) j

theorem steady {f : ℕ → Z} (k : K.IsOrdinal) (v : ∀ i, f i ∈ sequences D K)
    (q : j ∈ omegaZ) (b : Shrinks f j)
    (h : ∀ u ∈ j, ∃ a, Soon (fun i => ev (f i) u = a)) :
    ∃ a, Soon (fun i => ev (f i) j = a) := by
  apply stabilizes (fun i => ev (f i) j) (fun i => k.mem (value (stream.mp (v i)).2 q))
  have w : Soon fun i => SameTo j (f i) (f (i+1)) := by
    apply Soon.finite (p := fun u i => ev (f i) u = ev (f (i+1)) u) q
    intro u e
    obtain ⟨a,n,t⟩ := h u e
    exact ⟨n,fun i l => (t i l).trans (t _ (l.trans (Nat.le_succ _))).symm⟩
  exact (w.both b).map (fun _ e => e.2 e.1)

theorem prior_equal {f : ℕ → Z} (k : K.IsOrdinal) (v : ∀ i, f i ∈ sequences D K)
    (q : n ∈ omegaZ) (h : ∀ u ∈ n, Shrinks f u) :
    Soon fun i => SameTo n (f i) (f (i+1)) := by
  have o : omegaZ.IsOrdinal := isOrdinal_toZFSet _
  have t (u) (e : u ∈ n) : ∃ a, Soon fun i => ev (f i) u = a := by
    induction u using ZFSet.mem_wf.induction with
    | h u ih =>
      exact steady k v (o.mem_trans e q) (h _ e) (fun _ s => ih _ s ((o.mem q).mem_trans s e))
  apply Soon.finite (p := fun u i => ev (f i) u = ev (f (i+1)) u) q
  intro u e
  obtain ⟨_,j,d⟩ := t _ e
  exact ⟨j,fun i l => (d i l).trans (d _ (l.trans (Nat.le_succ _))).symm⟩

theorem no_lex_path (k : K.IsOrdinal) (p : n ∈ omegaZ) :
    NoPath D (sequences D K) (line D K n) := by
  intro f _ t
  have a (i) := (f i).property
  have b (i) := (line_edge (a i) (a (i+1))).mp (t i)
  have h (u) (e : u ∈ n) : Shrinks (fun i => (f i).val) u := by
    apply Soon.all
    intro i d g
    have r := earlier_trans k p (a (i+1)) (a i) (x := (f i).val) ⟨_,e,d,g⟩ (b i)
    obtain ⟨_,_,_,v⟩ := r
    exact mem_irrefl _ v
  obtain ⟨i,w⟩ := (prior_equal k a p h).some
  obtain ⟨j,c,_,r⟩ := b i
  exact mem_irrefl _ (by rw [w j c] at r; exact r)

end
end VerificationMaster.Goldberg
