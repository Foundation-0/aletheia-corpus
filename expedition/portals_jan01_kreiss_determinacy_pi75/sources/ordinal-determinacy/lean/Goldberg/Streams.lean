import Goldberg.Decodable

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}

def Valid (D x : Z) := ∀ i ∈ omegaZ, (col D i x).Nonempty
def unpack (D x : Z) := graphOn omegaZ fun i => firstIn (col D i x)

def StreamAt (D : Z) (A : Z → Prop) (f : Z → Z) :=
  Fn D f ∧ (∀ x ∈ Cantor D, A x → f x ∈ sequences D omegaZ) ∧
  ∀ {x : Z} {s : ℕ → Z}, x ∈ Cantor D → A x → RealLim s x →
    Soon (fun i => s i ∈ Cantor D ∧ A (s i)) → DataLim (fun i => f (s i)) (f x)

theorem is_valid (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (a : Positive D A₀) (h : ContinuousAt D A₀ f) : DecideOn D A₀ fun x => Valid D (f x) := by
  have q := nonzero_index m a
  have u := (h.up m).column m (index_nat m)
  constructor
  · apply all_numbers m dc ad a (p₂ := fun x i => (col D i (f x)).Nonempty)
    exact Project.restrict m q (witness_bit m) u u
  apply On.iff (some_number m (p₂ := fun x i => col D i (f x) = ∅)
    (equality m q u (constant_real (empty_real m))))
  intro x j t
  unfold Valid
  constructor
  · rintro ⟨_,l,e⟩ v
    obtain ⟨_,b⟩ := v _ l
    rw [e] at b
    exact notMem_empty _ b
  intro v
  obtain ⟨i,l,s⟩ := not_forall₂.mp v
  exact ⟨i,l,ZFSet.ext fun z => iff_of_false (fun b => s ⟨z,b⟩) (notMem_empty _)⟩

theorem unpack_fn (m : ModelsZF D) : Fn D (unpack D) := by
  have o := m.omega_mem
  have u := table_mem m
  unfold unpack firstIn col num
  model

theorem unpack_old (m : ModelsZF D) (b : x ∈ Cantor D) (v : Valid D x) :
    unpack D x ∈ sequences D omegaZ := by
  refine stream.mpr ⟨(unpack_fn m).val (mem_powers.mp b).1,graph_fn ?_⟩
  intro i j
  obtain ⟨n,rfl⟩ := omegaZ_cases j
  have a := (mem_powers.mp (col_mem m n b)).2
  exact a (Heights.minimum (natural_bound m).ord a (v _ j)).1

theorem unpack_surj (m : ModelsZF D) (t : T ∈ sequences D omegaZ) :
    ∃ x ∈ Cantor D, Valid D x ∧ unpack D x = T := by
  obtain ⟨d,u⟩ := stream.mp t
  let Q := graphOn omegaZ fun i => ({ev T i} : Z)
  have q : Q ∈ D := graph_mem m m.omega_mem (by model)
  have c (i) (j : i ∈ omegaZ) : col D i (joinReal D Q) = ({ev T i} : Z) := by
    have l : ev Q i = ({ev T i} : Z) := ev_graph j
    have v : ev Q i ∈ Cantor D := by
      rw [l]
      have k := value u j
      have e := m.trans _ m.omega_mem k
      exact mem_powers.mpr ⟨(show Fn D (fun z => ({z} : Z)) by model).val e,
        fun _ v => (mem_singleton.mp v).symm ▸ k⟩
    exact (unjoin m j v).trans l
  have a : Valid D (joinReal D Q) := fun i j => ⟨_,by rw [c _ j]; exact mem_singleton.mpr rfl⟩
  refine ⟨_,join_real m q,a,Coding.graph_ext (stream.mp (unpack_old m (join_real m q) a)).2 u ?_⟩
  intro i j
  have s := (Heights.minimum (natural_bound m).ord
    (show col D i (joinReal D Q) ⊆ omegaZ from sep_subset) (a _ j)).1
  rw [c _ j] at s
  rw [unpack,ev_graph j,c _ j]
  exact mem_singleton.mp s

theorem unpack_cont (m : ModelsZF D) (h : ContinuousAt D A₀ f)
    (v : ∀ x ∈ Cantor D, A₀ x → Valid D (f x)) :
    StreamAt D A₀ fun x => unpack D (f x) := by
  refine ⟨(unpack_fn m).use h.1,fun _ k r => unpack_old m (h.2.1 _ k r) (v _ k r),?_⟩
  intro x s i t l q j a
  obtain ⟨n,rfl⟩ := omegaZ_cases a
  have w := h.col_k m n
  have p := first_steady (w.2.1 _ i t) (v _ i t _ a) (w.2.2 i t l q)
    (q.map fun _ e => ⟨w.2.1 _ e.1 e.2,v _ e.1 e.2 _ a⟩)
  exact p.map fun _ e => by simp only [unpack,ev_graph a]; exact e

theorem StreamAt.up (m : ModelsZF D) (h : StreamAt D A₀ f) :
    StreamAt D (indexed D A₀) (fun x => f (arg D x)) := by
  have a := arg_cont (A₀ := indexed D A₀) m
  refine ⟨h.1.use (a.1.use (by model)),fun _ j e => h.2.1 _ (a.2.1 _ j e) e.1,?_⟩
  intro x s j e l t
  exact h.2.2 (a.2.1 _ j e) e.1 (a.2.2 j e l t)
    (t.map fun _ u => ⟨a.2.1 _ u.1 u.2,u.2.1⟩)

end
end VerificationMaster.Goldberg
