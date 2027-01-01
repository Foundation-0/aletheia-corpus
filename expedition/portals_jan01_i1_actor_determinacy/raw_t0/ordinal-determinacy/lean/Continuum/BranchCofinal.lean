import Continuum.BranchLadder
namespace CanonicalContinuum.Branches
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Matrix CanonicalContinuum.Long CanonicalContinuum.Definition
open CanonicalContinuum.Obstruction CanonicalContinuum.OwnMoves UniversalDet.ClubGame
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type}
variable {n l h : ℕ} {x₁ x₂ c : Play (Letter K)} {σ : Strategy (Letter K)}
variable {f g : ℕ → ℕ} {d : Bool}
local notation "Λ" => κ.toZFSet
local notation "Δ" => δ.toZFSet
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
local notation "o₁" => natZ 1
local notation "re" => space M omegaZ

def Approaches (D : Z) (c : Play (Letter K)) :=
  Increasing c ∧ (∀ i, (c i).val ∈ D) ∧ ∀ x ∈ D, ∃ i, x ∈ (c i).val

theorem read_run (m : ModelsZF M) (k : K ∈ M) (d : D ∈ M) (a : C ∈ M)
    (l : D.IsOrdinal) (s : D ⊆ K) (l₀ : Limit.NoLast D) (u : Omega.Unbounded D C)
    (f : F ∈ M) (w : IsFunc omegaZ D F)
    (v : ∀ x ∈ D, ∃ i ∈ omegaZ, ∃ z ∈ D, pair i z ∈ F ∧ x ∈ z) (dc : DC M) :
    ∃ c : Play (Letter K), playZ c ∈ M ∧ Approaches D c ∧ ∀ i, (c i).val ∈ C := by
  obtain ⟨_,b,_⟩ := l₀.1
  obtain ⟨_,p,_,q⟩ := u _ b
  have j := pair_mem_prod.mpr ⟨natZ_in_omega 0,mem_inter.mpr ⟨p,q⟩⟩
  obtain ⟨x,g,h,t⟩ := dc _ (m.product m.omega_mem (m.intersection d a)) _
    (ladder_in m d a f) (fun _ => total l l₀ u w) ⟨_,j⟩
  choose i _ y z r using fun n => mem_prod.mp (x n).property
  have e (n) : i n = natZ n := by
    induction n with
    | zero => exact (pair_inj.mp ((r 0).symm.trans (congrArg Subtype.val h))).1
    | succ n ih =>
      have b := (pair_filterPairs.mp (t n)).2
      rw [r n,ih,r (n+1)] at b
      exact (read_link b).1
  have j₀ (n) : (x n).val = pair (natZ n) (y n) := by rw [r,e]
  have step (n) : y n ∈ y (n+1) ∧ ∃ z ∈ D, pair (natZ n) z ∈ F ∧ z ∈ y (n+1) := by
    have b := (pair_filterPairs.mp (t n)).2
    rw [j₀,j₀] at b
    exact (read_link b).2
  let c : Play (Letter K) := fun n => ⟨y n,s (mem_inter.mp (z n)).1⟩
  let A := filterPairs (prod omegaZ K) fun i t => pair i (pair i t) ∈ playZ x
  have b₀ : Expressible (fun _ (v : Three (Fin 1) → Z) =>
      pair (v (some none)) (pair (v (some none)) (v none)) ∈ v (some (some (some 0)))) := by
    have e₀ : Expressible (fun _ (v : Option (Three (Fin 1)) → Z) =>
        v none = pair (v (some (some none))) (v (some none)) ∧
        pair (v (some (some none))) (v none) ∈ v (some (some (some (some 0))))) := by firstOrder
    obtain ⟨φ,b⟩ := e₀
    refine ⟨.ex φ,?_⟩
    intro V tr π v w
    change (∃ t ∈ V, φ.sat V π (bindVar t v)) ↔ _
    constructor
    · rintro ⟨t,i,j⟩
      obtain ⟨e,h⟩ := (b _ tr π _ (w.cons i)).mp j
      change t = pair (v (some none)) (v none) at e
      subst t; exact h
    intro h
    have a := snd_in tr (tr _ (w _) h)
    exact ⟨_,a,(b _ tr π _ (w.cons a)).mpr ⟨rfl,h⟩⟩
  have b₁ : A ∈ M := Long.filter_in m (m.product m.omega_mem k) b₀ (i := fun _ => playZ x)
    (fun _ => g) (fun _ _ _ => Iff.rfl)
  have b₂ : playZ c = A := by
    ext t
    constructor
    · intro p
      obtain ⟨n,rfl⟩ := mem_range.mp p
      exact pair_filterPairs.mpr ⟨(play_isFunc c).1 p,(at_nat _ _).mpr (j₀ n)⟩
    intro p
    have sub : A ⊆ prod omegaZ K := by unfold A filterPairs; exact sep_subset
    obtain ⟨_,i,_,_,rfl⟩ := mem_prod.mp (sub p)
    obtain ⟨n,rfl⟩ := omegaZ_cases i
    exact (at_nat c n).mpr (pair_inj.mp ((j₀ n).symm.trans
      ((at_nat x n).mp (pair_filterPairs.mp p).2))).2
  have j₁ : Increasing c := by
    intro i j h
    induction j with
    | zero => omega
    | succ j ih =>
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with p|p
      · exact (l.mem (mem_inter.mp (z (j+1))).1).mem_trans (ih p) (step j).1
      subst i; exact (step j).1
  refine ⟨c,b₂.symm ▸ b₁,⟨j₁,fun n => (mem_inter.mp (z n)).1,?_⟩,fun n => (mem_inter.mp (z n)).2⟩
  intro u₀ b
  obtain ⟨_,p,_,_,q,r⟩ := v _ b
  obtain ⟨n,rfl⟩ := omegaZ_cases p
  obtain ⟨_,_,v,t⟩ := (step n).2
  obtain rfl := isFunc_unique w q v
  exact ⟨n+1,(l.mem (mem_inter.mp (z (n+1))).1).mem_trans r t⟩

end
end CanonicalContinuum.Branches
