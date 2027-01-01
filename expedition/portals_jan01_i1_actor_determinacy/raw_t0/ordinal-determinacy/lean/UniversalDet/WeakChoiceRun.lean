import UniversalDet.WeakChoiceDevice

/-!
# The deterministic state at a finite position

The first-order certificate records all states up to and including
the requested position. Its correctness is proved by induction, with
an explicit test for whose turn it is at each earlier position.
-/
namespace UniversalDet.Weak.Device
noncomputable section
open ZFSet Search.Code Iteration
variable {D K X B H R : Z} {w : Program D X} {b : Seat}

def rounds (b : Seat) (K : Z) := omegaZ.sep (Own b K omegaZ (natZ 0))

theorem rounds_mem (m : ModelsZF K) (b : Seat) : rounds b K ∈ K := by
  have p : Expressible (fun M (v : Option (Fin 2) → Z) =>
      Own b M (v (some 0)) (v (some 1)) (v none)) := by
    cases b <;> unfold Own Match.alt <;> simp only [Outcome] <;> firstOrder
  exact p.sep m m.omega_mem ![omegaZ,natZ 0]
    (by intro i; fin_cases i; exact m.omega_mem; exact natZ_mem m 0)

theorem round_iff (m : ModelsZF K) (i : ℕ) : natZ i ∈ rounds b K ↔ turn i = b := by
  rw [rounds,mem_sep,and_iff_right (natZ_in_omega i),own_iff m]

def Run (K ω z X B H U r₀ n p f : Z) :=
  IsFunc n X p ∧ (∃ j ∈ ω, Succ n j ∧ IsFunc j B f) ∧ pair z r₀ ∈ f ∧
    ∀ i ∈ n, ∃ l ∈ K, IsFunc i X l ∧ (∀ y ∈ l, y ∈ p) ∧
      ∃ j ∈ ω, Succ i j ∧ ∃ r ∈ B, ∃ s ∈ B, pair i r ∈ f ∧ pair j s ∈ f ∧
        (i ∈ U → ∃ x ∈ X, Answers K H l r s x) ∧ (¬i ∈ U → s = r)

theorem take (l : List (Letter X)) {i : ℕ} (h : i ≤ l.length) :
    IsFunc (natZ i) X (posZ (l.take i)) ∧ posZ (l.take i) ⊆ posZ l := by
  have a := posZ_isFunc (l.take i)
  rw [List.length_take,min_eq_left h] at a
  refine ⟨a,?_⟩
  intro z hz
  obtain ⟨j,hj,rfl⟩ := (posZ_mem_iff _ _).mp hz
  rw [List.getElem_take]
  exact posZ_at _ _ _

variable (d : Device K w)

def run (b : Seat) (l : List (Letter X)) : ℕ → Letter w.state
  | 0 => w.start
  | i+1 => if turn i = b then (d.pick (l.take i) (run b l i)).1 else run b l i

def current (b : Seat) (l : List (Letter X)) := d.run b l l.length

def cert (b : Seat) (l : List (Letter X)) :=
  posZ (prefixAt (d.run b l) (l.length+1))

theorem cert_mem (m : ModelsZF K) (hb : w.state ∈ K) (l : List (Letter X)) :
    d.cert b l ∈ K := posZ_internal m hb _

theorem run_exists (m : ModelsZF K) (hx : X ∈ K) (l : List (Letter X)) :
    Run K omegaZ (natZ 0) X w.state d.table (rounds b K) w.start.val
      (natZ l.length) (posZ l) (d.cert b l) := by
  refine ⟨posZ_isFunc l,⟨_,natZ_in_omega (l.length+1),(succ_iff _ _).mpr rfl,Match.history _ _⟩,
    (Match.history_mem _ _ _).mpr ⟨0,Nat.zero_lt_succ _,rfl⟩,?_⟩
  intro i hi
  obtain ⟨j,hj,rfl⟩ := natZ_cases hi
  obtain ⟨fn,sub⟩ := take l hj.le
  refine ⟨_,posZ_internal m hx (l.take j),fn,fun _ z => sub z,
    _,natZ_in_omega (j+1),(succ_iff _ _).mpr rfl,_,(d.run b l j).property,
    _,(d.run b l (j+1)).property,(Match.history_mem _ _ _).mpr ⟨j,hj.trans (Nat.lt_succ_self _),rfl⟩,
    (Match.history_mem _ _ _).mpr ⟨j+1,Nat.succ_lt_succ hj,rfl⟩,?_,?_⟩
  · intro t
    rw [run,ite_eq_left ((round_iff m j).mp t)]
    exact ⟨_,(d.pick (l.take j) (d.run b l j)).2.property,
      (d.exact_answer _ _ _ _).mpr ⟨rfl,rfl⟩⟩
  · intro t
    rw [run,ite_eq_right (fun h => t ((round_iff m j).mpr h))]

theorem run_unique (m : ModelsZF K) (l : List (Letter X))
    (a : Run K omegaZ (natZ 0) X w.state d.table (rounds b K) w.start.val
      (natZ l.length) (posZ l) R) :
    ∀ i ≤ l.length, pair (natZ i) (d.run b l i).val ∈ R := by
  obtain ⟨fn,⟨_,_,_,g⟩,start,h⟩ := a
  have u := isFunc_unique g
  intro i hi
  induction i with
  | zero => exact start
  | succ i ih =>
    obtain ⟨p,_,f,t,j,_,k,r,_,s,_,a',b',own,other⟩ := h _ (natZ_lt.mpr hi)
    obtain rfl := (succ_iff i _).mp k
    obtain rfl := u (ih (Nat.le_of_succ_le hi)) a'
    obtain ⟨cut,sub⟩ := take l (Nat.le_of_succ_le hi)
    obtain rfl := Match.agree cut f (isFunc_unique fn) sub (fun _ z => t _ z)
    rw [run]
    split
    next tt =>
      obtain ⟨x,_,hx⟩ := own ((round_iff m i).mpr tt)
      have eq := (d.exact_answer (l.take i) (d.run b l i) s x).mp hx
      rwa [eq.1]
    next tt =>
      rwa [other (fun a => tt ((round_iff m i).mp a))] at b'

end
end UniversalDet.Weak.Device
