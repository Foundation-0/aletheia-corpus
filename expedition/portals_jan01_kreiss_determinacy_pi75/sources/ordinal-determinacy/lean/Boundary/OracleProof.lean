import Boundary.Semantics
namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}

namespace Machine
variable {f : ℕ →. ℕ}

def HasIndex (D x : Z) (f : ℕ →. ℕ) := ∃ i : ℕ, Encodes (decode D x (natZ i)) f

theorem complete (m : ModelsZF D) (hx : x ∈ D) (a : Nat.RecursiveIn {oracle x} f) :
    HasIndex D x f := by
  induction a with
  | zero => exact ⟨index 0 0 0,by rw [decode_eq m hx]; exact zero⟩
  | succ => exact ⟨index 1 0 0,by rw [decode_eq m hx]; exact succ⟩
  | left => exact ⟨index 2 0 0,by rw [decode_eq m hx]; exact left m⟩
  | right => exact ⟨index 3 0 0,by rw [decode_eq m hx]; exact right m⟩
  | oracle g hg =>
    obtain rfl : g = oracle x := hg
    exact ⟨index 4 0 0,by rw [decode_eq m hx]; exact read⟩
  | pair _ _ u v =>
    obtain ⟨i,a⟩ := u
    obtain ⟨j,b⟩ := v
    exact ⟨index 5 i j,by rw [decode_eq m hx]; exact paired m a b⟩
  | comp _ _ u v =>
    obtain ⟨i,a⟩ := u
    obtain ⟨j,b⟩ := v
    exact ⟨index 6 i j,by rw [decode_eq m hx]; exact composed a b⟩
  | prec _ _ u v =>
    obtain ⟨i,a⟩ := u
    obtain ⟨j,b⟩ := v
    exact ⟨index 7 i j,by rw [decode_eq m hx]; exact primitive m a b⟩
  | rfind _ u =>
    obtain ⟨i,a⟩ := u
    exact ⟨index 8 i 0,by rw [decode_eq m hx]; exact find m a⟩

def Correct (x F : Z) := ∃ f, Nat.RecursiveIn {oracle x} f ∧ Encodes F f

theorem unused (no : ∀ a b : ℕ, pair (natZ a) (natZ b) ∉ F) : Correct x F := by
  refine ⟨_,.rfind .succ,?_⟩
  intro i j
  refine iff_of_false (no _ _) ?_
  intro h
  have v := Nat.rfind_spec h
  simp at v

theorem sound (m : ModelsZF D) (hx : x ∈ D) (n : ℕ) :
    Correct x (decode D x (natZ n)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [decode_zero m]
      exact unused fun _ _ => notMem_empty _
    | succ n =>
      obtain ⟨t,i,j,h⟩ := index_cases n
      rw [h,decode_eq m hx]
      rw [h] at ih
      obtain ⟨f,u,a⟩ := ih i (below t i j).1
      obtain ⟨g,v,b⟩ := ih j (below t i j).2
      match t with
      | 0 => exact ⟨_,.zero,zero⟩
      | 1 => exact ⟨_,.succ,succ⟩
      | 2 => exact ⟨_,.left,left m⟩
      | 3 => exact ⟨_,.right,right m⟩
      | 4 => exact ⟨_,.oracle (oracle x) rfl,read⟩
      | 5 => exact ⟨_,.pair u v,paired m a b⟩
      | 6 => exact ⟨_,.comp u v,composed a b⟩
      | 7 => exact ⟨_,.prec u v,primitive m a b⟩
      | 8 => exact ⟨_,.rfind u,find m a⟩
      | t+9 =>
        apply unused
        intro i j
        simp [check_rule,Rule,natZ_inj]

def Reads (F y : Z) := ∀ i ∈ omegaZ,
  (i ∈ y → pair i (natZ 1) ∈ F) ∧ (i ∉ y → pair i (natZ 0) ∈ F)

theorem reads_iff (a : Encodes F f) : Reads F y ↔ oracle y = f := by
  constructor
  · intro h
    funext i
    symm
    apply Part.eq_some_iff.mpr
    rw [← a]
    unfold bit
    split
    · exact (h _ (natZ_in_omega i)).1 (by assumption)
    · exact (h _ (natZ_in_omega i)).2 (by assumption)
  · rintro rfl i h
    obtain ⟨i,rfl⟩ := omegaZ_cases h
    rw [a,a]
    by_cases t : natZ i ∈ y <;> simp [oracle,bit,t]

theorem reduction (m : ModelsZF D) (hx : x ∈ D) :
    Computes x y ↔ ∃ n ∈ omegaZ, Reads (decode D x n) y := by
  rw [exists_nat]
  constructor
  · intro h
    obtain ⟨i,p⟩ := complete m hx (RecursiveIn.iff_nat.mp h)
    exact ⟨_,(reads_iff p).mpr rfl⟩
  · rintro ⟨n,t⟩
    obtain ⟨f,q,p⟩ := sound m hx n
    obtain rfl := (reads_iff p).mp t
    exact RecursiveIn.iff_nat.mpr q

theorem degree_fn (m : ModelsZF D) : Fn D (degree D) := by
  have w := m.omega_mem
  have r := natZ_mem m 1
  have z := natZ_mem m 0
  have c := cantor_mem m
  unfold Fn degree
  apply Tm.sep m (Tm.const c)
  have h : Pred₂ D (fun x y => ∃ n ∈ omegaZ, Reads (decode D x n) y) := by
    unfold Pred₂ Reads
    repeat' first | apply decode_tm m | modelStep
  exact h.iff_of fun v hv => (reduction m (hv (some ()))).symm

def output (D x n : Z) := omegaZ.sep fun i => pair i (natZ 1) ∈ decode D x n

theorem small_degree (m : ModelsZF D) (hx : x ∈ Cantor D) :
    degree D x ∈ CountableIn D (Cantor D) := by
  have w := m.omega_mem
  have r := natZ_mem m 1
  have a := (mem_powers.mp hx).1
  have o := decode_fn m a
  have k : Fn D (output D x) := by unfold output; model
  apply count_of_lists m ((degree_fn m).val a) sep_subset
  refine ⟨_,graph_mem m w k,fun _ _ _ p q =>
    (pair_graphOn.mp p).2.trans (pair_graphOn.mp q).2.symm,?_⟩
  intro y hy
  obtain ⟨b,t⟩ := mem_sep.mp hy
  obtain ⟨i,p⟩ := complete m a (RecursiveIn.iff_nat.mp t)
  refine ⟨_,natZ_in_omega i,pair_graphOn.mpr ⟨natZ_in_omega _,?_⟩⟩
  exact real_ext b (mem_powers.mpr ⟨k.val (natZ_mem m _),sep_subset⟩) fun n => by
    rw [output,mem_sep,and_iff_right (natZ_in_omega _),p]
    by_cases l : natZ n ∈ y <;> simp [oracle,bit,l]

end Machine

theorem oracle_coding : OracleCoding :=
  fun _ m => ⟨graph_mem m (cantor_mem m) (Machine.degree_fn m),fun _ => Machine.small_degree m⟩


end
end UniversalDet.Boundary

