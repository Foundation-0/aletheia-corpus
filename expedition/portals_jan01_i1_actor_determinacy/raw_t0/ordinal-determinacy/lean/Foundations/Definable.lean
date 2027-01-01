import Foundations.TableRead

/-! Definable subsets with parameters in a set structure and one predicate.
The semantic definition ranges over actual finite formulas. -/
namespace UniversalDet.Foundations.Construct
noncomputable section
open ZFSet OrdinalDefinition Search.Code
variable {M X F A B p : Z} {n : ℕ} {ι : Type}

def Definable (X F B : Z) :=
  B ⊆ X ∧ ∃ n : ℕ, ∃ φ : Form (Option (Fin n)), ∃ v : Fin n → Z, InModel X v ∧
    ∀ x ∈ X, x ∈ B ↔ φ.sat X (· ∈ F) (bindVar x v)

def Extract (A p n x : Z) := ∃ q ∈ A, (∀ z ∈ p, z ∈ q) ∧ pair n x ∈ q

def Test (M w X F B : Z) :=
  (∀ x ∈ B, x ∈ X) ∧ ∃ n ∈ w, ∃ k ∈ w, Succ n k ∧ ∃ A ∈ M, Derived M X F k A ∧
    ∃ p ∈ M, IsFunc n X p ∧ ∀ x ∈ X, x ∈ B ↔ Extract A p n x

theorem test_code (w x f b : ι) :
    Expressible (fun M v => Test M (v w) (v x) (v f) (v b)) := by
  unfold Test
  apply Expressible.conj
  · firstOrder
  iterate 2 apply Expressible.bounded
  apply Expressible.conj
  · unfold Succ
    firstOrder
  apply Expressible.bound
  apply Expressible.conj (derived_code _ _ _ _)
  unfold Extract
  firstOrder

theorem extract_iff (m : ModelsZF M) (hx : X ∈ M) (ha : A ∈ M) (hp : p ∈ M)
    (u : IsFunc (natZ n) X p) {v : Fin n → Z} (k : Fits Fin.val v p)
    {φ : Form (Option (Fin n))}
    (t : Truth M X F φ (fun i => Option.elim i n Fin.val) (n+1) A) (x : Z) (h : x ∈ X) :
    Extract A p (natZ n) x ↔ φ.sat X (· ∈ F) (bindVar x v) := by
  constructor
  · rintro ⟨q,hq,s,e⟩
    exact (t.2 q (m.trans _ ha hq) (t.1 _ hq) _
      (by rintro (_|i); exact e; exact s _ (k i))).mp hq
  intro r
  have j := m.adjoin (m.ordered (natZ_mem m n) (m.trans _ hx h)) hp
  have fit : Fits (fun i => Option.elim i n Fin.val) (bindVar x v)
      (insert (pair (natZ n) x) p) := by
    rintro (_|i)
    · exact mem_insert _ _
    exact mem_insert_of_mem _ (k i)
  exact ⟨_,(t.2 _ j (extend u h) _ fit).mpr r,fun _ e => mem_insert_of_mem _ e,mem_insert _ _⟩

theorem test_iff (m : ModelsZF M) (hx : X ∈ M) (hf : F ∈ M) :
    Test M omegaZ X F B ↔ Definable X F B := by
  constructor
  · rintro ⟨s,i,hi,_,_,l,A,ha,d,p,hp,u,r⟩
    obtain ⟨n,rfl⟩ := omegaZ_cases hi
    obtain rfl := (succ_iff n _).mp l
    obtain ⟨φ,t⟩ := read m hx ha d
    have a : ∀ i : Fin n, ∃ x ∈ X, pair (natZ i.val) x ∈ p :=
      fun i => (isFunc_iff.mp u).2.2 _ (natZ_lt.mpr i.isLt)
    choose v hv k using a
    exact ⟨fun {_} => s _,n,_,v,hv,fun x h =>
      (r x h).trans (extract_iff m hx ha hp u k (last_truth t) x h)⟩
  rintro ⟨s,n,φ,v,hv,r⟩
  obtain ⟨A,ha,d,t⟩ := build m hx hf φ (fun i => Option.elim i n Fin.val) (n+1)
    (by rintro (_|i); exact Nat.lt_succ_self _; exact Nat.lt_succ_of_lt i.isLt)
  have c : Simulation.Complete M X := Simulation.complete m m.trans (fun _ h => h) hx
    (m.power _ (m.product m.omega_mem hx)) (fun _ h => h)
  obtain ⟨p,hp,u,k⟩ := Simulation.realize c v hv
  exact ⟨fun _ h => s h,_,natZ_in_omega n,_,natZ_in_omega (n+1),(succ_iff n _).mpr rfl,
    _,ha,d,_,hp,u,fun x h => (r x h).trans (extract_iff m hx ha hp u k t x h).symm⟩

theorem definable_in (m : ModelsZF M) (hx : X ∈ M) (hf : F ∈ M)
    (d : Definable X F B) : B ∈ M := by
  obtain ⟨s,n,hn,_,_,_,A,ha,_,p,hp,_,r⟩ := (test_iff m hx hf).mpr d
  have eq : B = X.sep (Extract A p n) := by
    ext x
    exact ⟨fun k => mem_sep.mpr ⟨s _ k,(r _ (s _ k)).mp k⟩,fun k =>
      (r _ (mem_sep.mp k).1).mpr (mem_sep.mp k).2⟩
  have c : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      Extract (v (some 0)) (v (some 1)) (v (some 2)) (v none)) := by
    unfold Extract
    firstOrder
  rw [eq]
  exact c.sep m hx ![A,p,n] (by intro i; fin_cases i; exact ha; exact hp; exact m.trans _ m.omega_mem hn)

def next (X F : Z) := X.powerset.sep (Definable X F)

theorem mem_next : B ∈ next X F ↔ Definable X F B :=
  ⟨fun h => (mem_sep.mp h).2,fun h => mem_sep.mpr ⟨mem_powerset.mpr h.1,h⟩⟩

theorem next_in (m : ModelsZF M) (hx : X ∈ M) (hf : F ∈ M) : next X F ∈ M := by
  have eq : next X F = (X.powerset ∩ M).sep (Test M omegaZ X F) := by
    ext B
    rw [mem_next,mem_sep,test_iff m hx hf]
    exact ⟨fun h => ⟨mem_inter.mpr ⟨mem_powerset.mpr h.1,definable_in m hx hf h⟩,h⟩,And.right⟩
  rw [eq]
  exact (test_code (ι := Option (Fin 3)) (some 0) (some 1) (some 2) none).sep m
    (m.power _ hx) ![omegaZ,X,F] (by intro i; fin_cases i; exact m.omega_mem; exact hx; exact hf)

end
end UniversalDet.Foundations.Construct
