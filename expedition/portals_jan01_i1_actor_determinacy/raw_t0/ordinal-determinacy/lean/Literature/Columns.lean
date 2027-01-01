import Literature.RankLimit
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 2100000
open Boundary.ChoiceGame Stronger.Cone Companion Classical
variable {M N T W : Z} {p : ℕ → Z}
namespace Game


def Valid (D A : Z) (r : Seat) (i x : Z) := ∃ b ∈ A, Codes D (out D r i x) b
def Before (D A : Z) (r : Seat) (i x : Z) := ∀ j ∈ i, Valid D A r j x
def Good (D K : Z) (r t : Seat) (x : Z) :=
  ∀ i ∈ omegaZ, Before D K t (insert i i) x → Valid D K r i x
def All (D K : Z) (r : Seat) (x : Z) := ∀ i ∈ omegaZ, Valid D K r i x
def total (D K : Z) (r : Seat) (x : Z) := ⋃₀ (im omegaZ fun i => readOrd D K (out D r i x))
def score (D K : Z) (x : Z) := total D K .first x ∪ total D K .second x

variable {r t : Seat}

theorem good_other (h : ¬ (Good D K r t x ∧ (All D K t x → score D K x ∈ A))) :
    Good D K t r x := by
  intro i hi e
  by_contra no
  apply h
  refine ⟨fun j hj q => e j ?_,fun z => (no (z _ hi)).elim⟩
  obtain ⟨a,rfl⟩ := omegaZ_cases hi
  obtain ⟨b,rfl⟩ := omegaZ_cases hj
  rw [← natZ_step,natZ_lt]
  by_contra u
  exact no (q _ (by rw [← natZ_step,natZ_lt]; omega))

theorem good_all (h : Good D K r t x) (a : All D A t x) (s : A ⊆ K) :
    All D K r x := by
  intro i hi
  apply h _ hi
  intro j e
  obtain ⟨n,rfl⟩ := omegaZ_cases hi
  rw [← natZ_step] at e
  obtain ⟨l,_,rfl⟩ := natZ_cases e
  obtain ⟨b,l,u⟩ := a _ (natZ_in_omega l)
  exact ⟨_,s l,u⟩

theorem before_complete (m : ModelsZF D) (k : OmegaOne D K) (ha : A ∈ K)
    (c : Complete D X) (seq : X ⊆ sequences D omegaZ) (r : Seat) (n : ℕ) :
    Complete D (X.sep (Before D A r (natZ n))) := by
  induction n with
  | zero =>
    have eq : X.sep (Before D A r (natZ 0)) = X := by
      ext x
      simp [Before,natZ]
    rwa [eq]
  | succ n ih =>
    have step := input_closed m k ha (out_fn m r (natZ_mem m n)) (out_cont m r (natZ_in_omega n))
    rw [natZ_step]
    apply restrict m ih step
    · intro x a
      obtain ⟨u,t⟩ := mem_sep.mp a
      exact mem_sep.mpr ⟨u,fun j b => t j (mem_insert_iff.mpr (.inr b))⟩
    · intro x a
      obtain ⟨u,t⟩ := mem_sep.mp a
      exact mem_sep.mpr ⟨seq u,t _ (mem_insert _ _)⟩
    · intro x a b
      obtain ⟨u,t⟩ := mem_sep.mp a
      refine mem_sep.mpr ⟨u,fun j e => ?_⟩
      rcases mem_insert_iff.mp e with rfl|v
      · exact (mem_sep.mp b).2
      exact t _ v
    exact fun _ a => seq (mem_sep.mp a).1

def Bounds (D K X : Z) (r t : Seat) (A i b : Z) :=
  ∀ x ∈ X, Before D A t (insert i i) x → ∀ a ∈ K, Codes D (out D r i x) a → a ∈ b

def cuts (D K X : Z) (r t : Seat) (A i : Z) := K.sep (Bounds D K X r t A i)
def cutoff (D K X : Z) (r t : Seat) (A : Z) := ⋃₀ (im omegaZ fun i => firstIn (cuts D K X r t A i))

theorem cuts_nonempty (m : ModelsZF D) (ad : AD D) (k : OmegaOne D K) (ha : A ∈ K)
    (hx : X ∈ D) (c : Complete D X) (seq : X ⊆ sequences D omegaZ)
    (g : ∀ x ∈ X, Good D K r t x) (hi : i ∈ omegaZ) :
    (cuts D K X r t A i).Nonempty := by
  obtain ⟨n,rfl⟩ := omegaZ_cases hi
  have u := before_complete m k ha c seq t (n+1)
  rw [natZ_step] at u
  let Y := X.sep (Before D A t (insert (natZ n) (natZ n)))
  have v : Y ∈ D := by
    have a := m.trans _ k.old ha
    have w := m.omega_mem
    have h := natZ_mem m n
    have s := side_fn m t
    have tab := table_mem m
    have zero := m.empty
    apply Rel.sep m hx
    unfold Before Valid Codes out col Presents Boundary.Injects num
    repeat' first | apply s.use | modelStep | uniform
  have ok (x : Z) (l : x ∈ Y) : ∃ a ∈ K, Codes D (out D r (natZ n) x) a := by
    obtain ⟨e,q⟩ := mem_sep.mp l
    apply g _ e _ hi
    intro j a
    obtain ⟨_,s,p⟩ := q j a
    exact ⟨_,k.ord.mem_trans s ha,p⟩
  obtain ⟨b,e,d⟩ := bound m ad k v u (out_fn m r (natZ_mem m n)) (out_cont m r hi) ok
  exact ⟨_,mem_sep.mpr ⟨e,fun x h q => d x (mem_sep.mpr ⟨h,q⟩)⟩⟩

end Game

end
end UniversalDet.Literature
