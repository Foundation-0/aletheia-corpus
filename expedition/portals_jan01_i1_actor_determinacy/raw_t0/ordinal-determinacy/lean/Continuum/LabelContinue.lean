import Continuum.LabelNext
namespace CanonicalContinuum.Labels
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open CanonicalContinuum.Obstruction CanonicalContinuum.OwnMoves UniversalDet.ClubGame
open UniversalDet.OrdinalDefinition CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type}
variable {n l h : ℕ} {x₁ x₂ : Play (Letter K)} {f g : ℕ → Z}
variable {w : Weak.Program M K}
local notation "Λ" => κ.toZFSet
local notation "Δ" => δ.toZFSet
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
local notation "H₀" => Positions M K
local notation "V₀" => Positions M B
local notation "b₀" => w.state
local notation "r₀" => w.rule
local notation "I₀" => Parameters.hereditary M T
local notation "π" => Params T
open CanonicalContinuum.RefereePlay
variable {xs : Play (Letter K)} {rs : Play (Letter w.state)}
local notation "S₀" => Positions M w.state

def lineAt (x : Play (Letter K)) (r : Play (Letter B)) (n : ℕ) :=
  pair (posZ (prefixAt x n)) (posZ (prefixAt r (n+1)))

def Obeys (w : Weak.Program M K) (x : Play (Letter K)) (r : Play (Letter w.state)) (n : ℕ) :=
  (turn n = .second → pair (r (n+1)).val (x n).val ∈ w.ask (prefixAt x n) (r n)) ∧
    (turn n ≠ .second → r (n+1) = r n)

theorem LineStep.read (m : ModelsZF M)
    (h : LineStep w n (lineAt xs rs n) (lineAt xs rs (n+1))) : Obeys w xs rs n := by
  obtain ⟨_,_,_,_,e,_,_,_,_,_,_,d,_,_,_,_,_,_,a,b,z,t⟩ := h
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  obtain ⟨rfl,rfl⟩ := pair_inj.mp d
  obtain rfl := read_prefix a
  obtain rfl := read_prefix b.1
  obtain rfl := read_prefix z.1
  rw [right_iff m] at t
  constructor
  · intro j
    unfold Weak.Program.ask Weak.request
    exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨(rs _).property,(xs _).property⟩,
      (t.resolve_right (fun r => r.1 j)).2⟩
  intro j
  exact Subtype.ext (t.resolve_left (fun r => j r.1)).2

theorem from_line (m : ModelsZF M) (dc : Forcing.DC M) (k : K ∈ M)
    (i : 0 < n) (s : Line M K b₀ n p) :
    ∃ (x : Play (Letter K)) (r : Play (Letter b₀)), playZ x ∈ M ∧ playZ r ∈ M ∧
      p = lineAt x r n ∧ ∀ l ≥ n, Obeys w x r l := by
  obtain ⟨f,h,e,a⟩ := dc _ (records_in m k w.states) _ (walks_in (w := w) m k)
    (walk_total m k) ⟨_,records_iff.mpr ⟨n,s⟩⟩
  have p₀ : (f 0).val = p := congrArg Subtype.val e
  have g (l) : Line M K b₀ (n+l) (f l).val := by
    induction l with
    | zero => rw [p₀]; exact s
    | succ l ih => exact (next m k ih (a l)).2
  choose X j Y d q b u using fun l => g l
  have t (l) : LineStep w (n+l) (pair (X l) (Y l)) (pair (X (l+1)) (Y (l+1))) := by
    rw [← q,← q]; exact (next m k (g l) (a l)).1
  have z : seqZ (fun l => pair (X l) (Y l)) ∈ M := by
    rw [show (fun l => pair (X l) (Y l)) = fun l => (f l).val from funext fun l => (q l).symm]
    exact h
  obtain ⟨c,v⟩ := split_seq m (positions_in m k) (positions_in m w.states) j d z
  obtain ⟨x,xm,eq⟩ := merge m k c (fun l => n+l) (by intro; omega) b (fun l => (t l).subs.1)
  obtain ⟨r,rm,er⟩ := merge m w.states v (fun l => n+l+1) (by intro; omega) u (fun l => (t l).subs.2)
  refine ⟨x,r,xm,rm,?_,?_⟩
  · rw [← p₀,q,eq,er]; rfl
  intro l hl
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hl
  have y := t l
  rw [eq,er,eq,er] at y
  exact LineStep.read m y

end
end CanonicalContinuum.Labels
