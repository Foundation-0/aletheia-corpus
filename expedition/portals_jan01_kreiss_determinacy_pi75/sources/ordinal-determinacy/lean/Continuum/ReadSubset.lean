import Continuum.ExtendRow
namespace CanonicalContinuum.Recovery
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

variable {κ η θ : UniversalDet.Ord}
local notation "V₁" => extension M G
open UniversalDet.Limit.Packing
local notation "Λ" => κ.toZFSet
open UniversalDet.Foundations
variable {f₁ f₂ : Z → Z}
open CanonicalContinuum.Intermediate CanonicalContinuum.Gap
variable {φ : Form (Fin 2)} {ι : Type} {γ ζ ξ : UniversalDet.Ord}
open UniversalDet.Foundations.Preserve
open CanonicalContinuum.Width
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet

local notation "M₀" => rankIn M θ
local notation "D₀" => rankIn M ζ
variable {μ ρ ν : UniversalDet.Ord}

open CanonicalContinuum.Stationary
variable {ξ₁ σ τ : UniversalDet.Ord}
local notation "Σ₀" => σ.toZFSet
local notation "Π₀" => ρ.toZFSet
local notation "Ω₀" => ξ₁.toZFSet

def Positive (J K T R P H i y x : Z) :=
  ∃ a ∈ J, ∃ b ∈ T, Viable J K T R P H a b ∧ pair a x ∈ R ∧ pair (pair a x) b ∈ P ∧
    ∀ z ∈ K, pair i z ∈ R →
      pair a z ∈ R ∧ (pair (pair a z) b ∈ P ↔ pair (pair i z) y ∈ P)

theorem positive_mem (n : ModelsZF N) (j : J ∈ N) (k : K ∈ N) (t : T ∈ N)
    (r : R ∈ N) (p : P ∈ N) (h : H ∈ N) (a : i ∈ N) (b : y ∈ N) :
    K.sep (Positive J K T R P H i y) ∈ N := by
  let w := fun l : Fin 8 => some l
  have e : Expressible (fun _ (v : Option (Fin 8) → Z) =>
    Positive (v (w 0)) (v (w 1)) (v (w 2)) (v (w 3)) (v (w 4)) (v (w 5))
      (v (w 6)) (v (w 7)) (v none)) := by
    unfold Positive
    apply Expressible.bounded
    apply Expressible.bounded
    apply Expressible.conj (viable_code _ _ _ _ _ _ _ _)
    firstOrder <;> apply Limit.pair_link
  exact e.sep n k ![J,K,T,R,P,H,i,y] (by
    intro i; fin_cases i; exact j; exact k; exact t; exact r; exact p; exact h; exact a; exact b)

theorem decode (m : ModelsZFC M) (n : ModelsZF N) (l : I ∈ M)
    (v : Π₀ ∈ M) (u : Ordinal.omega0 ≤ ρ) (size : ¬ Lists M I Π₀)
    (j : J ∈ M) (k : K ∈ M) (t : T ∈ M) (r : R ∈ M) (p : P ∈ M) (h : H ∈ M)
    (j' : J ∈ N) (k' : K ∈ N) (t' : T ∈ N) (r' : R ∈ N) (p' : P ∈ N) (h' : H ∈ N)
    (b : X ∈ M) (w : X ⊆ K) (s : Survey M Π₀ J K R) (c : Choices M I J K T R P X H) :
    X ∈ N := by
  obtain ⟨A,a,q,z,d⟩ := isolate m l v size j k t r p h b s c
  obtain ⟨i,i',e⟩ := s.spans _ a q z
  obtain ⟨y,y',_,g⟩ := c.correct _ i'
  have eq : X = K.sep (Positive J K T R P H i y) := by
    ext x
    constructor
    · intro x'
      obtain ⟨a,a',o,f⟩ := s.extend m v u j k r i' (w x')
      obtain ⟨b,b',t₀,h₀⟩ := c.correct _ a'
      refine mem_sep.mpr ⟨w x',a,a',b,b',c.viable t₀ h₀,o,(h₀ _ (w x') o).mpr x',?_⟩
      exact fun _ v₀ q₀ => ⟨f _ v₀ q₀,(h₀ _ v₀ (f _ v₀ q₀)).trans (g _ v₀ q₀).symm⟩
    intro x'
    obtain ⟨k₀,a,a',b,b',z₀,o,p₀,f⟩ := mem_sep.mp x'
    apply (d x k₀ a a' b b' z₀ o ?_).mp p₀
    intro x t₀
    have r₀ := (mem_sep.mp (e t₀)).2
    obtain ⟨w₀,l₀⟩ := f _ (q t₀) r₀
    exact ⟨w₀,l₀.trans (g _ (q t₀) r₀)⟩
  rw [eq]
  exact positive_mem n j' k' t' r' p' h' (n.trans _ j' i') (n.trans _ t' y')

theorem Aligned.recover (c : Aligned M N Δ) (l : Δ ∈ M) (u : Ordinal.omega0 ≤ η)
    (v : Next M η ρ) (d : Next M ρ δ)
    (t : A₀ ∈ M) (e : U ∈ M) (e' : U ∈ N) (a : Dictionary M A₀ δ.toZFSet U)
    (k : Λ ∈ M) (g : δ ≤ κ) (b : X ∈ M) (w : X ⊆ Λ) : X ∈ N := by
  have m := c.left
  have n := c.right
  have r := v.above m.1 l
  have v' := u.trans r.le
  have z := sub ((d.above m.1 v.mem).le.trans g)
  have ne : (Λ).Nonempty := ⟨_,z (sub v' (natZ_in_omega 0))⟩
  obtain ⟨σ,s,R,h,h',y⟩ := c.survey v.mem v' r.le k ne
  have p := predictions_mem m.1 s k t d.mem h e
  have p' := predictions_mem n.1 (c.ord _ s) (c.ord _ k) (c.ord _ t) (c.ord _ d.mem) h' e'
  rw [← predictions_same m n s (c.ord _ s) k (c.ord _ k) h h'] at p'
  obtain ⟨H,q,q',x⟩ := c.choices s k t h p b (fun _ i =>
    code_row m v.mem d g (slot_mem m.1 k h (m.1.trans _ s i)) (y.small _ i) a b i)
  exact decode m n.1 l v.mem v' v.large s k t h p q
    (c.ord _ s) (c.ord _ k) (c.ord _ t) h' p' q' b w y x

end
end CanonicalContinuum.Recovery
