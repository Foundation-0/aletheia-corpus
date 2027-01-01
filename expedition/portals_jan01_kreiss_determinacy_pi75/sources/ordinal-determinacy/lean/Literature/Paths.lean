import Literature.Common

/-! Countable observations and decreasing families. Their codes are internal,
including the path obtained by iterating the next-condition function. -/
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}

open Stronger.Category Classical

def small (D A : Z) := A ∈ CountableIn D A

theorem small.old (h : small D A) : A ∈ D := (countable_parts h).1
theorem small.map (m : ModelsZF D) (h : small D A) {f : Z → Z} (k : Fn D f) :
    small D (im A f) := im_count m h k

theorem small.list (m : ModelsZF D) (h : small D A) :
    ∃ F ∈ D, (∀ x ∈ A, ∃ i ∈ omegaZ, ev F i = x) ∧
    ∀ i ∈ omegaZ, ev F i ∈ A ∨ ev F i = ∅ := by
  obtain ⟨f,b,u,c⟩ := lists_of_count h m
  have q := h.old
  let g := fun i => if ev f i ∈ A then ev f i else ∅
  have e := m.empty
  have o : Fn D g := by unfold g; model
  refine ⟨_,graph_mem m m.omega_mem o,?_,?_⟩
  · intro x a
    obtain ⟨i,t,j⟩ := c x a
    refine ⟨_,t,?_⟩
    rw [ev_graph t]
    unfold g
    rw [ev_eq u j,ite_eq_left a]
  · intro i a
    rw [ev_graph a]
    unfold g
    split <;> simp [*]

theorem small.union (m : ModelsZF D) (h : small D A) (r : small D B) : small D (A ∪ B) := by
  obtain ⟨F,b,q,_⟩ := h.list m
  obtain ⟨G,c,p,_⟩ := r.list m
  have e := hd_fn m
  have v := tl_fn m
  have z := natZ_mem m 0
  let f := fun i => if hd D i = natZ 0 then ev F (tl D i) else ev G (tl D i)
  have d : Fn D f := by unfold f; model
  apply count_of_lists m (m.un h.old r.old) (fun _ a => a)
  refine ⟨_,graph_mem m m.omega_mem d,(isFunc_iff.mp (graph_fn (X := omegaZ) (Y := im omegaZ f)
    fun _ a => im_iff.mpr ⟨_,a,rfl⟩)).2.1,?_⟩
  intro x a
  rcases mem_union.mp a with t|t
  · obtain ⟨i,k,rfl⟩ := q x t
    have j := natZ_in_omega 0
    refine ⟨_,num_mem m j k,pair_graphOn.mpr ⟨num_mem m j k,?_⟩⟩
    simp only [f,hd_num m j k,tl_num m j k,ite_true]
  · obtain ⟨i,k,rfl⟩ := p x t
    have j := natZ_in_omega 1
    refine ⟨_,num_mem m j k,pair_graphOn.mpr ⟨num_mem m j k,?_⟩⟩
    simp [f,hd_num m j k,tl_num m j k,natZ_inj]

def left (x : Z) := ⋃₀ ((⋃₀ x).sep fun i => ∃ j ∈ ⋃₀ x, x = pair i j)
def right (x : Z) := ⋃₀ ((⋃₀ x).sep fun j => ∃ i ∈ ⋃₀ x, x = pair i j)

theorem left_pair : left (pair i j) = i := by
  have k : i ∈ ⋃₀ (pair i j) := by simp [pair]
  apply singleton_union k
  intro y _
  exact ⟨fun ⟨_,_,q⟩ => (pair_inj.mp q).1.symm,by rintro rfl; exact ⟨j,by simp [pair],rfl⟩⟩

theorem right_pair : right (pair i j) = j := by
  have k : j ∈ ⋃₀ (pair i j) := by simp [pair]
  apply singleton_union k
  intro y _
  exact ⟨fun ⟨_,_,q⟩ => (pair_inj.mp q).2.symm,by rintro rfl; exact ⟨i,by simp [pair],rfl⟩⟩

def Coded (D : Z) (p : ℕ → Z) := ∃ f : Z → Z, Fn D f ∧ ∀ n, f (natZ n) = p n

theorem recurse (m : ModelsZF D) (hx : x ∈ D) {g : Z → Z → Z}
    (step : Fn D (fun r => g (left r) (right r))) :
    ∃ p : ℕ → Z, Coded D p ∧ p 0 = x ∧ ∀ n, p (n+1) = g (natZ n) (p n) := by
  let f := fun r => pair (insert (left r) (left r)) (g (left r) (right r))
  have e := m.empty
  have a : Fn D f := by
    apply Tm.ordered m _ step
    unfold left
    uniform
  let s := pair (natZ 0) x
  have z := m.ordered (natZ_mem m 0) hx
  let p := fun n : ℕ => right (f^[n] s)
  have h (n : ℕ) : f^[n] s = pair (natZ n) (p n) := by
    induction n with
    | zero => simp [s,p,right_pair]
    | succ n ih =>
      change _ = pair _ (right (f^[n+1] s))
      rw [Function.iterate_succ_apply',ih]
      simp only [f,left_pair,right_pair,natZ_step]
  have k : Fn D (walk D f s) := walk_fn m a z
  refine ⟨p,⟨fun i => right (walk D f s i),by unfold right; model,
    fun n => congrArg right (walk_eq m a z n)⟩,by simp [p,s,right_pair],?_⟩
  intro n
  change right (f^[n+1] s) = _
  rw [Function.iterate_succ_apply',h n]
  simp only [f,left_pair,right_pair]

variable {p : ℕ → Z}
structure Shrink (D X : Z) (p : ℕ → Z) : Prop where
  code : Coded D p
  live : ∀ n, (p n).Nonempty
  sub : ∀ n, p n ⊆ X
  step : ∀ n, p (n+1) ⊆ p n

def Later (p : ℕ → Z) (P : Z → Prop) := ∃ n, ∀ x ∈ p n, P x

theorem Shrink.down (h : Shrink D X p) {n k : ℕ} (le : n ≤ k) : p k ⊆ p n := by
  induction le with
  | refl => exact fun _ a => a
  | step _ ih => exact fun _ a => ih (h.step _ a)

variable {r s' : Z → Prop}

theorem Later.mono (a : Later p r) (f : ∀ x, r x → s' x) : Later p s' := by
  obtain ⟨n,l⟩ := a
  exact ⟨n,fun _ h => f _ (l _ h)⟩

theorem Later.and (a : Later p r) (h : Shrink D X p) (b : Later p s') :
    Later p (fun x => r x ∧ s' x) := by
  obtain ⟨i,c⟩ := a
  obtain ⟨j,d⟩ := b
  exact ⟨max i j,fun _ t => ⟨c _ (h.down (le_max_left _ _) t),d _ (h.down (le_max_right _ _) t)⟩⟩

theorem Later.get (a : Later p r) (h : Shrink D X p) : ∃ x ∈ X, r x := by
  obtain ⟨n,b⟩ := a
  obtain ⟨x,k⟩ := h.live n
  exact ⟨x,h.sub n k,b _ k⟩

def Steady (p : ℕ → Z) (f : Z → Z) := ∃ x, Later p fun y => f y = x

def Watches (D X M T : Z) :=
  small D M ∧ small D T ∧ ∀ f ∈ M, ∀ x ∈ X, ev f x ∈ T

def Stabilized (p : ℕ → Z) (M : Z) := ∀ f ∈ M, Steady p (ev f)

end
end UniversalDet.Literature
