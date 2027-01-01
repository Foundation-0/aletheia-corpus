import V3Reflection.Exact
namespace V3Reflection
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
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

namespace Direct
open UniversalDet.Stronger.Cone UniversalDet.Boundary
variable {f g h : ℕ → ℕ}

/- The free coordinates need integer letters in the alphabet. -/
variable (s : W₀ ⊆ K)
def letter (n : ℕ) : Letter K := ⟨natZ n,s (natZ_in_omega n)⟩
def alternate {α : Type*} (x y : ℕ → α) (n : ℕ) :=
  if n % 2 = 0 then x (n/2) else y (n/2)
def enum (x : Play (Letter K)) : Play (Letter K) := alternate x (letter s)

@[simp] theorem even {α : Type*} (x y : ℕ → α) (n : ℕ) :
    alternate x y (2*n) = x n := by simp [alternate]
@[simp] theorem odd {α : Type*} (x y : ℕ → α) (n : ℕ) :
    alternate x y (2*n+1) = y n := by
  rw [alternate,ite_eq_right (by omega),show (2*n+1)/2 = n by omega]

theorem alt_comp {α β : Type*} (x y : ℕ → α) (u : α → β) :
    u ∘ alternate x y = alternate (u ∘ x) (u ∘ y) := by
  funext i
  simp only [Function.comp_apply,alternate]
  split <;> rfl

theorem alternate_prim : Primrec (fun z : ℕ × ℕ × ℕ =>
    if z.1 % 2 = 0 then z.2.1 else z.2.2) :=
  Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst (.const 2)) (.const 0))
    (.comp .fst .snd) (.comp .snd .snd)

theorem alternate_comp (a : Computable f) (b : Computable g) : Computable (alternate f g) :=
  have t := (Primrec.nat_div.comp Primrec.id (Primrec.const 2)).to_comp
  alternate_prim.to_comp.comp (Computable.id.pair ((a.comp t).pair (b.comp t)))

theorem index_prim (i : Seat) : Primrec (playerIndex i) := by
  cases i
  · exact Primrec.nat_mul.comp (.const 2) .id
  exact Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) .id)

def positions (n : ℕ) := 2*n+1
theorem positions_prim : Primrec positions := index_prim .second

/-- Words defined from a total recursive sequence of indices. -/
def words (x : Play (Letter K)) : Z :=
  ZFSet.range fun a : {f : ℕ → ℕ // Computable f} => playZ (enum s x ∘ a.val)

variable {x y : Play (Letter K)}
theorem word_eq :
    A ∈ words s x ↔ ∃ a : ℕ → ℕ, Computable a ∧ playZ (enum s x ∘ a) = A := by
  rw [words,mem_range]
  exact ⟨fun ⟨a,h⟩ => ⟨_,a.property,h⟩,fun ⟨a,c,h⟩ => ⟨⟨_,c⟩,h⟩⟩

theorem word_iff :
    playZ y ∈ words s x ↔ ∃ a : ℕ → ℕ, Computable a ∧ enum s x ∘ a = y := by
  rw [word_eq]
  exact exists_congr fun _ => and_congr Iff.rfl ⟨fun h => playZ_injective h,congrArg _⟩

theorem includes (x : Play (Letter K)) : playZ x ∈ words s x :=
  (word_iff s).mpr ⟨_,(index_prim .first).to_comp,funext fun n => even _ _ n⟩

theorem every_number (x : Play (Letter K)) (n : ℕ) :
    playZ (fun _ => letter s n) ∈ words s x :=
  (word_iff s).mpr ⟨_,Computable.const (2*n+1),funext fun _ => odd _ _ n⟩

theorem translation (a : Computable f) (x : Play (Letter K)) :
    Computable (alternate f positions) ∧
    enum s (enum s x ∘ f) = enum s x ∘ alternate f positions := by
  refine ⟨alternate_comp a positions_prim.to_comp,?_⟩
  rw [alt_comp]
  exact congrArg (alternate _) (funext fun n => (odd x (letter s) n).symm)

theorem nested (a : playZ y ∈ words s x) : words s y ⊆ words s x := by
  obtain ⟨f,c,rfl⟩ := (word_iff s).mp a
  obtain ⟨t,e⟩ := translation s c x
  intro u b
  obtain ⟨g,d,rfl⟩ := (word_eq s).mp b
  rw [e]
  exact (word_eq s).mpr ⟨_,t.comp d,rfl⟩

theorem equivalent : words s x = words s y ↔ playZ y ∈ words s x ∧ playZ x ∈ words s y :=
  ⟨fun h => ⟨h.symm ▸ includes s y,h ▸ includes s x⟩,
    fun h => ZFSet.ext fun _ => ⟨fun j => nested s h.2 j,fun j => nested s h.1 j⟩⟩

theorem closed (i : Seat) (a : playZ y ∈ words s x) :
    playZ (track i y) ∈ words s x := by
  obtain ⟨f,c,rfl⟩ := (word_iff s).mp a
  exact (word_iff s).mpr ⟨_,c.comp (index_prim i).to_comp,rfl⟩

theorem combined {z : Play (Letter K)} (a : playZ y ∈ words s x) (b : playZ z ∈ words s x) :
    playZ (alternate y z) ∈ words s x := by
  obtain ⟨f,c,rfl⟩ := (word_iff s).mp a
  obtain ⟨g,d,rfl⟩ := (word_iff s).mp b
  exact (word_iff s).mpr ⟨_,alternate_comp c d,alt_comp _ _ _⟩

theorem interleaves : Interleaves (words s x) := by
  intro u a v b
  obtain ⟨_,_,rfl⟩ := (word_eq s).mp a
  obtain ⟨_,_,rfl⟩ := (word_eq s).mp b
  refine ⟨_,combined s a b,?_⟩
  intro n t
  rw [at_nat,at_nat,at_nat,at_nat,even,odd]
  exact ⟨Iff.rfl,Iff.rfl⟩

/-- A primitive recursive injection, strictly above each entry. -/
def d (l : List ℕ) := number (l.map digit)
theorem d_prim : Primrec d := by
  have h : Primrec (fun l : List ℕ => l.foldl (fun a b => Nat.pair a b + 1) 0) :=
    Primrec.list_foldl (h := fun _ t => Nat.pair t.1 t.2 + 1) .id (.const 0)
      (Primrec₂.uncurry.mp (Primrec.succ.comp
        (Primrec₂.natPair.comp (.comp .fst .snd) (.comp .snd .snd))))
  apply (Primrec₂.natPair.comp Primrec.list_length h).of_eq
  intro l
  simp [d,number,Stronger.Cone.code,List.foldl_map]

theorem d_injective : Function.Injective d := by
  intro l k e
  exact ((List.map_injective_iff (f := digit)).mpr
    (fun _ _ h => by simpa using congrArg Stronger.Cone.val h))
    (code_inj (Nat.pair_eq_pair.mp e).2)

theorem d_lt {l : List ℕ} (h : n ∈ l) : n < d l := by
  suffices t : n < Stronger.Cone.code (l.map digit) from t.trans_le (Nat.right_le_pair _ _)
  induction l using List.reverseRecOn with
  | nil => contradiction
  | append_singleton l a ih =>
    let b := Stronger.Cone.code (l.map digit)
    have e : Stronger.Cone.code ((l ++ [a]).map digit) = Nat.pair b a + 1 := by
      simp [Stronger.Cone.code,b]
    rw [e]
    rcases List.mem_append.mp h with i|i
    · exact Nat.lt_succ_of_le ((ih i).le.trans (Nat.left_le_pair _ _))
    obtain rfl := List.mem_singleton.mp i
    exact Nat.lt_succ_of_le (Nat.right_le_pair _ _)
end Direct

end
end V3Reflection
