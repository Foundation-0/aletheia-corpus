import V3Reflection.Simulation
import Cone.Compute
namespace V3Reflection
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open UniversalDet.OrdinalDefinition CanonicalContinuum.Definition
open CanonicalContinuum CanonicalContinuum.Labels
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "W₀" => omegaZ
local notation "Ω₀" => Ordinal.omega0
local notation "T₀" => Fixed M x

open UniversalDet.Stronger.Cone UniversalDet.Boundary UniversalDet.Boundary.Machine
open UniversalDet.Measure

abbrev Stream := Play (Letter W₀)

def digit (n : ℕ) : Letter W₀ := ⟨natZ n,natZ_in_omega n⟩
@[simp] theorem val_digit (n : ℕ) : val (digit n) = n := natZ_inj.mp (val_spec _)

def oracle (p : Stream) : ℕ →. ℕ := fun n => Part.some (val (p n))
def Computes (x y : Z) :=
  ∃ p q : Stream, playZ p = x ∧ playZ q = y ∧ TuringReducible (oracle q) (oracle p)
def Cone (M : Z) (P : Z → Prop) := ∃ t ∈ reals M, ∀ x ∈ reals M, Computes x t → P x

theorem computes (p q : Stream) :
    Computes (playZ p) (playZ q) ↔ Nat.RecursiveIn {oracle p} (oracle q) := by
  constructor
  · rintro ⟨p',q',u,v,h⟩
    obtain rfl := playZ_injective u
    obtain rfl := playZ_injective v
    exact RecursiveIn.iff_nat.mp h
  exact fun h => ⟨_,_,rfl,rfl,RecursiveIn.iff_nat.mpr h⟩

theorem Computes.refl (i : x ∈ reals M) : Computes x x := by
  obtain ⟨p,_,rfl⟩ := as_play i
  exact ⟨p,p,rfl,rfl,TuringReducible.refl _⟩

theorem Computes.trans (h : Computes x y) (k : Computes y z) : Computes x z := by
  obtain ⟨p,q,rfl,rfl,a⟩ := h
  obtain ⟨r,s,h,rfl,b⟩ := k
  obtain rfl := playZ_injective h
  exact ⟨_,_,rfl,rfl,b.trans a⟩

def zipped (p q : Stream) : Stream := fun n => digit (Nat.pair (val (p n)) (val (q n)))

theorem zip_mem (m : ModelsZF M) {p q : Stream} (a : playZ p ∈ M) (b : playZ q ∈ M) :
    playZ (zipped p q) ∈ M := by
  let f := fun i => num M (ev (playZ p) i) (ev (playZ q) i)
  have d : Fn M f := by
    have tab := Boundary.table_mem m
    have e := m.empty
    unfold f num; uniform
  have e : graphOn W₀ f = playZ (zipped p q) := by
    ext z
    rw [mem_graphOn]
    constructor
    · rintro ⟨i,h,rfl⟩
      obtain ⟨i,rfl⟩ := omegaZ_cases h
      apply (at_nat _ _).mpr
      have c (p : Stream) : ev (playZ p) (natZ i) = (p i).val :=
        ev_eq (isFunc_iff.mp (isFunc_iff_play.mpr ⟨p,rfl⟩)).2.1 ((at_nat _ _).mpr rfl)
      unfold f
      rw [c,c,← val_spec (p i),← val_spec (q i),num_eq m]
      rfl
    intro h
    obtain ⟨n,rfl⟩ := mem_range.mp h
    refine ⟨_,natZ_in_omega n,?_⟩
    have c (p : Stream) : ev (playZ p) (natZ n) = (p n).val :=
      ev_eq (isFunc_iff.mp (isFunc_iff_play.mpr ⟨p,rfl⟩)).2.1 ((at_nat _ _).mpr rfl)
    unfold f
    rw [c,c,← val_spec (p n),← val_spec (q n),num_eq m]
    rfl
  rw [← e]
  exact graph_mem m m.omega_mem d

theorem zip_both (p q : Stream) :
    Computes (playZ (zipped p q)) (playZ p) ∧ Computes (playZ (zipped p q)) (playZ q) := by
  have a : Nat.RecursiveIn {oracle (zipped p q)} (oracle (zipped p q)) := .oracle _ rfl
  rw [computes,computes]
  constructor
  · apply (Nat.RecursiveIn.left.comp a).of_eq
    intro n; simp [oracle,zipped]
  apply (Nat.RecursiveIn.right.comp a).of_eq
  intro n; simp [oracle,zipped]

theorem computes_zip {p q : Stream} (a : Computes x (playZ p)) (b : Computes x (playZ q)) :
    Computes x (playZ (zipped p q)) := by
  obtain ⟨r,q',rfl,h,t⟩ := a
  obtain rfl := playZ_injective h
  rw [computes] at b ⊢
  apply ((RecursiveIn.iff_nat.mp t).pair b).of_eq
  intro n; simp [oracle,zipped,Seq.seq]

theorem join (m : ModelsZF M) (i : x ∈ reals M) (j : y ∈ reals M) :
    ∃ z ∈ reals M, Computes z x ∧ Computes z y := by
  obtain ⟨p,a,rfl⟩ := as_play i
  obtain ⟨q,b,rfl⟩ := as_play j
  exact ⟨_,(play_mem _).mpr (zip_mem m a b),zip_both p q⟩

theorem Cone.and {P Q : Z → Prop} (m : ModelsZF M) (a : Cone M P) (b : Cone M Q) :
    Cone M (fun x => P x ∧ Q x) := by
  obtain ⟨r,i,u⟩ := a
  obtain ⟨s,j,v⟩ := b
  obtain ⟨t,k,c,d⟩ := join m i j
  exact ⟨_,k,fun x h e => ⟨u x h (e.trans c),v x h (e.trans d)⟩⟩

/-- Complement of the paired graph.  A zero bit marks an answer. -/
def tape (M x : Z) := omegaZ.sep fun k =>
  ¬ ∃ i ∈ W₀, ∃ j ∈ W₀, pair i j ∈ x ∧ num M i j = k

theorem tape_mem (m : ModelsZF M) (i : x ∈ M) : tape M x ∈ M := by
  have o := m.omega_mem
  have tab := Boundary.table_mem m
  have e := m.empty
  apply Rel.sep m o
  unfold num
  uniform

theorem tape_zero (m : ModelsZF M) (p : Stream) (i j : ℕ) :
    bit (tape M (playZ p)) (Nat.pair i j) = 0 ↔ val (p i) = j := by
  have e : natZ (Nat.pair i j) ∉ tape M (playZ p) ↔ val (p i) = j := by
    rw [tape,mem_sep,and_iff_right (natZ_in_omega _),not_not]
    constructor
    · rintro ⟨u,a,v,b,t,q⟩
      obtain ⟨u,rfl⟩ := omegaZ_cases a
      obtain ⟨v,rfl⟩ := omegaZ_cases b
      rw [num_eq m,natZ_inj,Nat.pair_eq_pair] at q
      obtain ⟨rfl,rfl⟩ := q
      exact natZ_inj.mp ((val_spec _).trans ((at_nat _ _).mp t))
    rintro rfl
    exact ⟨_,natZ_in_omega i,_,natZ_in_omega _,
      (at_nat _ _).mpr (val_spec _).symm,num_eq m _ _⟩
  rw [← e]
  unfold Boundary.bit
  split <;> simp_all

theorem tape_read (m : ModelsZF M) (p : Stream) :
    mu (Boundary.oracle (tape M (playZ p))) = oracle p := by
  funext n
  apply Part.eq_some_iff.mpr
  unfold mu
  apply (Nat.mem_rfind (n := val (p n)) (p := fun j => Part.map (fun k => decide (k = 0))
    (Boundary.oracle (tape M (playZ p)) (Nat.pair n j)))).mpr
  simp only [Boundary.oracle,Part.map_some,Part.mem_some_iff,eq_comm (a := true),eq_comm (a := false),
    decide_eq_true_eq,decide_eq_false_iff_not,tape_zero m]
  exact ⟨trivial,fun h => (Nat.ne_of_lt h).symm⟩

theorem index_of (m : ModelsZF M) (i : x ∈ M) {q : Stream} (h : Computes x (playZ q)) :
    ∃ n : ℕ, Encodes (Machine.decode M (tape M x) (natZ n)) (oracle q) := by
  obtain ⟨p,q',rfl,t,c⟩ := h
  obtain rfl := playZ_injective t
  apply complete m (tape_mem m i)
  apply RecursiveIn.iff_nat.mp
  apply c.trans
  rw [← tape_read m]
  exact RecursiveIn.iff_nat.mpr (.rfind (.oracle _ rfl))

theorem computed_mem (m : ModelsZF M) (i : x ∈ M) (c : Computes x y) : y ∈ M := by
  obtain ⟨p,q,rfl,rfl,h⟩ := c
  obtain ⟨n,u⟩ := index_of m i (q := q) ⟨p,q,rfl,rfl,h⟩
  let D := Machine.decode M (tape M (playZ p)) (natZ n)
  have d : D ∈ M := (decode_fn m (tape_mem m i)).val (natZ_mem m _)
  have e : playZ q = prod W₀ W₀ ∩ D := by
    ext z
    rw [mem_inter]
    constructor
    · intro k
      obtain ⟨j,rfl⟩ := mem_range.mp k
      refine ⟨pair_mem_prod.mpr ⟨natZ_in_omega j,(q j).property⟩,?_⟩
      change pair (natZ j) (q j).val ∈ D
      rw [← val_spec (q j)]
      exact (u _ _).mpr (Part.mem_some _)
    rintro ⟨k,b⟩
    obtain ⟨a,j,f,l,rfl⟩ := mem_prod.mp k
    obtain ⟨a,rfl⟩ := omegaZ_cases j
    obtain ⟨f,rfl⟩ := omegaZ_cases l
    obtain rfl := Part.mem_some_iff.mp ((u _ _).mp b)
    exact (at_nat _ _).mpr (val_spec _).symm
  rw [e]
  have o := m.omega_mem
  exact m.intersection (m.product o o) d

end
end V3Reflection
