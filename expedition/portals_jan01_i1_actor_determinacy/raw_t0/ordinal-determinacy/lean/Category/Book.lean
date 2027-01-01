import Boundary.Final
namespace UniversalDet.Stronger.Category
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Classical
variable {D F G p q i j k n c x y z A B : Z}
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def least (A : Z) := if ∃ i, i ∈ A then firstIn A else natZ 0

theorem least_fn (m : ModelsZF D) : Fn D least := by
  have z := natZ_mem m 0
  have e : ∀ t : Z, (∃ i, i ∈ t) ↔ ∃ i ∈ t, i = i := by simp
  unfold least firstIn
  unfold Fn
  apply Tm.branch
  · apply (show Boundary.Rel D (fun v : Unit → Z => ∃ i ∈ v (), i = i) by model).iff_of
    exact fun v _ => (e (v ())).symm
  · model
  · model

theorem least_mem (s : A ⊆ omegaZ) (h : A.Nonempty) : least A ∈ A := by
  obtain ⟨x,a,b⟩ := ZFSet.mem_wf.has_min {z | z ∈ A} h
  have o := ZFSet.isOrdinal_toZFSet Ordinal.omega0
  have e : firstIn A = x := by
    apply singleton_union a
    intro y hy
    rcases (o.mem (s hy)).mem_trichotomous (o.mem (s a)) with k|k|k
    · exact (b y hy k).elim
    · subst y
      exact iff_of_true (fun z t w => b z w t) rfl
    · exact ⟨fun u => (u x k a).elim,fun t => (mem_irrefl _ (t ▸ k)).elim⟩
  rw [least,ite_eq_left (show ∃ i, i ∈ A from h),e]
  exact a

theorem least_nat (s : A ⊆ omegaZ) : least A ∈ omegaZ := by
  by_cases h : ∃ i, i ∈ A
  · exact s (least_mem s h)
  rw [least,ite_eq_right h]
  exact natZ_in_omega _

def hd (D c : Z) := least (omegaZ.sep fun i => ∃ j ∈ omegaZ, num D i j = c)
def tl (D c : Z) := least (omegaZ.sep fun j => ∃ i ∈ omegaZ, num D i j = c)

theorem hd_num (m : ModelsZF D) (hi : i ∈ omegaZ) (hj : j ∈ omegaZ) :
    hd D (num D i j) = i := by
  have a : hd D (num D i j) ∈ omegaZ.sep (fun k => ∃ t ∈ omegaZ, num D k t = num D i j) :=
    least_mem sep_subset ⟨_,mem_sep.mpr ⟨hi,_,hj,rfl⟩⟩
  obtain ⟨b,_,d,e⟩ := mem_sep.mp a
  exact ((num_inj m b d hi hj).mp e).1

theorem hd_mem (_m : ModelsZF D) (_hc : c ∈ omegaZ) : hd D c ∈ omegaZ := least_nat sep_subset

theorem hd_fn (m : ModelsZF D) : Fn D (hd D) := by
  have w := m.omega_mem
  have t := table_mem m
  unfold hd num
  apply (least_fn m).use
  model

theorem tl_num (m : ModelsZF D) (hi : i ∈ omegaZ) (hj : j ∈ omegaZ) :
    tl D (num D i j) = j := by
  have a : tl D (num D i j) ∈ omegaZ.sep (fun k => ∃ t ∈ omegaZ, num D t k = num D i j) :=
    least_mem sep_subset ⟨_,mem_sep.mpr ⟨hj,_,hi,rfl⟩⟩
  obtain ⟨b,_,d,e⟩ := mem_sep.mp a
  exact ((num_inj m d b hi hj).mp e).2

theorem tl_mem (_m : ModelsZF D) (_hc : c ∈ omegaZ) : tl D c ∈ omegaZ := least_nat sep_subset

theorem tl_fn (m : ModelsZF D) : Fn D (tl D) := by
  have w := m.omega_mem
  have t := table_mem m
  unfold tl num
  apply (least_fn m).use
  model

def Orbit (D : Z) (f : Z → Z) (x n y : Z) := n ∈ omegaZ ∧
  ∃ g ∈ D, ev g (natZ 0) = x ∧ ev g n = y ∧ ∀ i ∈ n, ev g (insert i i) = f (ev g i)

def walk (D : Z) (f : Z → Z) (x n : Z) := pickValue D (Orbit D f x n)

variable {f : Z → Z}

theorem orbit_val {l : ℕ} (a : Orbit D f x (natZ l) y) : y = f^[l] x := by
  obtain ⟨_,g,_,e,rfl,r⟩ := a
  have eq (k : ℕ) (h : k ≤ l) : ev g (natZ k) = f^[k] x := by
    induction k with
    | zero => exact e
    | succ n ih => rw [natZ_step,r _ (natZ_lt.mpr h),ih (Nat.le_of_succ_le h),Function.iterate_succ_apply']
  exact eq _ le_rfl

theorem orbit_unique (a : Orbit D f x n y) (b : Orbit D f x n z) : y = z := by
  obtain ⟨_,rfl⟩ := omegaZ_cases a.1
  exact (orbit_val a).trans (orbit_val b).symm

theorem walk_tm {α : Type} [Fintype α] {r s : (α → Z) → Z} (m : ModelsZF D) (h : Fn D f)
    (a : Tm D r) (b : Tm D s) : Tm D (fun v => walk D f (r v) (s v)) := by
  apply Tm.pickValueOf (p := fun v y => Orbit D f (r v) (s v) y) m
  · have w := m.omega_mem
    have u := natZ_mem m 0
    unfold Orbit
    have ar := a.lift some
    have bs := b.lift some
    apply Boundary.Rel.conj
    · exact bs.mem (Tm.const w)
    apply Boundary.Rel.ex
    apply Boundary.Rel.conj
    · exact (Tm.app m (Tm.var none) (Tm.const u)).eq (ar.lift some)
    apply Boundary.Rel.conj
    · exact (Tm.app m (Tm.var none) (bs.lift some)).eq (Tm.var (some none))
    apply Boundary.Rel.ball m (bs.lift some)
    exact (Tm.app m (Tm.var (some none)) (Tm.adjoin m (Tm.var none) (Tm.var none))).eq
      (h.use (Tm.app m (Tm.var (some none)) (Tm.var none)))
  · exact fun _ _ _ _ _ _ a b => orbit_unique a b

theorem walk_fn (m : ModelsZF D) (h : Fn D f) (hx : x ∈ D) : Fn D (walk D f x) :=
  walk_tm m h (Tm.const hx) (Tm.var ())

theorem walk_eq (m : ModelsZF D) (h : Fn D f) (hx : x ∈ D) (k : ℕ) :
    walk D f x (natZ k) = f^[k] x := by
  have old (j : ℕ) : f^[j] x ∈ D := by
    induction j with
    | zero => exact hx
    | succ j ih => rw [Function.iterate_succ_apply']; exact h.val ih
  let u (i : Z) := f^[Function.invFun natZ i] x
  have atn (i : ℕ) (a : i ≤ k) : ev (graphOn (natZ (k+1)) u) (natZ i) = f^[i] x := by
    rw [ev_graph (natZ_lt.mpr (Nat.lt_succ_of_le a))]
    unfold u
    rw [Function.leftInverse_invFun (show Function.Injective natZ from fun _ _ t => natZ_inj.mp t) i]
  apply pickValue_eq (p := Orbit D f x (natZ k)) (fun _ _ _ _ => orbit_unique) (old k)
  refine ⟨natZ_in_omega _,_,finite_graph m u (fun _ _ => old _) (k+1),atn 0 (Nat.zero_le _),atn k le_rfl,?_⟩
  intro i a
  obtain ⟨j,l,rfl⟩ := natZ_cases a
  rw [← natZ_step,atn _ l,atn _ l.le,Function.iterate_succ_apply']

def digit (D c i : Z) := hd D (walk D (tl D) c i)
def real (D c : Z) := omegaZ.sep fun i => digit D c i = natZ 1
def width (D c : Z) := hd D c
def sample (D c : Z) := real D (hd D (tl D c))
def other (D c : Z) := real D (tl D (tl D c))

theorem real_fn (m : ModelsZF D) : Fn D (real D) := by
  have w := m.omega_mem
  have o := natZ_mem m 1
  apply Tm.sep m (Tm.const w)
  exact ((hd_fn m).use (walk_tm m (tl_fn m) (Tm.var (some ())) (Tm.var none))).eq (Tm.const o)

theorem sample_fn (m : ModelsZF D) : Fn D (sample D) :=
  (real_fn m).use ((hd_fn m).use (tl_fn m))

theorem other_fn (m : ModelsZF D) : Fn D (other D) :=
  (real_fn m).use ((tl_fn m).use (tl_fn m))

theorem sample_mem (m : ModelsZF D) (hc : c ∈ omegaZ) : sample D c ∈ Cantor D :=
  mem_powers.mpr ⟨(sample_fn m).val (m.trans _ m.omega_mem hc),by unfold sample real; exact sep_subset⟩

theorem other_mem (m : ModelsZF D) (hc : c ∈ omegaZ) : other D c ∈ Cantor D :=
  mem_powers.mpr ⟨(other_fn m).val (m.trans _ m.omega_mem hc),by unfold other real; exact sep_subset⟩

theorem encode (m : ModelsZF D) (l : ℕ) (g : ℕ → Z) (hg : ∀ i, g i ∈ omegaZ) :
    ∃ c ∈ omegaZ, ∀ i < l, digit D c (natZ i) = g i := by
  induction l generalizing g with
  | zero => exact ⟨_,natZ_in_omega 0,by simp⟩
  | succ l ih =>
    obtain ⟨c,hc,e⟩ := ih (fun i => g (i+1)) (fun _ => hg _)
    have k := num_mem m (hg 0) hc
    refine ⟨_,k,fun i hi => ?_⟩
    rw [digit,walk_eq m (tl_fn m) (m.trans _ m.omega_mem k)]
    cases i with
    | zero => exact hd_num m (hg 0) hc
    | succ i =>
      rw [Function.iterate_succ_apply,tl_num m (hg 0) hc,← walk_eq m (tl_fn m) (m.trans _ m.omega_mem hc)]
      exact e _ (Nat.lt_of_succ_lt_succ hi)

theorem represent (m : ModelsZF D) (hn : n ∈ omegaZ) (x : Z) :
    ∃ c ∈ omegaZ, prefixEq n x (real D c) := by
  obtain ⟨l,rfl⟩ := omegaZ_cases hn
  obtain ⟨c,hc,e⟩ := encode m l (fun i => if natZ i ∈ x then natZ 1 else natZ 0)
    (by intro i; split <;> exact natZ_in_omega _)
  refine ⟨c,hc,?_⟩
  intro i hi
  obtain ⟨i,a,rfl⟩ := natZ_cases hi
  rw [real,mem_sep,and_iff_right (natZ_in_omega _),e _ a]
  by_cases h : natZ i ∈ x <;> simp [h,natZ_inj]

theorem code (m : ModelsZF D) (hn : n ∈ omegaZ) (_hx : x ∈ Cantor D) (_hy : y ∈ Cantor D) :
    ∃ c ∈ omegaZ, width D c = n ∧ prefixEq n x (sample D c) ∧ prefixEq n y (other D c) := by
  obtain ⟨a,b,t⟩ := represent m hn x
  obtain ⟨c,d,r⟩ := represent m hn y
  have j := num_mem m b d
  refine ⟨_,num_mem m hn j,hd_num m hn j,?_⟩
  rw [sample,other,tl_num m hn j,hd_num m b d,tl_num m b d]
  exact ⟨t,r⟩

end
end UniversalDet.Stronger.Category
