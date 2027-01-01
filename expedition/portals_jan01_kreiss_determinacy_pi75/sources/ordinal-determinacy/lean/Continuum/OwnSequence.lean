import Continuum.OwnSerial
namespace CanonicalContinuum.OwnMoves
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.OrdinalDefinition UniversalDet.Search.Code.Small
open CanonicalContinuum.Definition CanonicalContinuum.Matrix CanonicalContinuum.Long
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Ω₀" => Ordinal.omega0
open CanonicalContinuum.Obstruction UniversalDet.ClubGame
variable {seat : Seat} {n l h : ℕ} {x₁ x₂ : Play (Letter K)} {σ₁ σ₂ : Strategy (Letter K)}
variable {s₁ : Strategy (Letter κ.toZFSet)} {p₁ p₂ : Play (Letter κ.toZFSet)}
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
local notation "H₀" => Positions M K
local notation "U₀" => sequences M K
variable {b₀ : List (Letter K)} {d₀ : List (Letter κ.toZFSet)}
variable {i₀ : Seat} {w : Z}

def Bounds (M K Y : Z) (seat : Seat) (x : Play (Letter K)) :=
  ∀ n, Safe M K Y seat (prefixAt x n) (x n).val

theorem Family.run (d : Family M K Y) (v : ModelsZFC V) (k : K ∈ V) (a : H₀ ∈ V)
    (e : edges M K Y seat ∈ V) : ∃ x, playZ x ∈ V ∧ Bounds M K Y seat x := by
  let o : Letter H₀ := ⟨_,position d.model.1 d.alphabet []⟩
  obtain ⟨f,h,z,l⟩ := dc_zfc v _ a _ e (d.serial seat) o
  have u (i) : ∃ b : List (Letter K), (f i).val = posZ b := by
    obtain ⟨_,r⟩ := as_list (f i).property
    exact ⟨_,r.symm⟩
  choose b r using u
  have w (i) : ∃ x : Letter K, Safe M K Y seat (b i) x.val ∧
      (f (i+1)).val = posZ (b i ++ [x]) := d.edge.mp (by rw [← r]; exact l i)
  choose x j t using w
  have p (n) : (f n).val = posZ (prefixAt x n) := by
    induction n with
    | zero => rw [z]; rfl
    | succ n ih =>
      have g := posZ_injective ((r n).symm.trans ih)
      rw [t,g,join_prefix]
  refine ⟨x,assemble v.1 k a h p,?_⟩
  intro n
  rw [← posZ_injective ((r n).symm.trans (p n))]
  exact j n

theorem Family.run_inside (d : Family M Λ Y) (seat : Seat) :
    ∃ x, playZ x ∈ M ∧ Bounds M Λ Y seat x :=
  d.run d.model d.alphabet (positions_in d.model.1 d.alphabet)
    (edges_mem d.model.1 d.alphabet d.set seat)

theorem Family.run_hod (d : Family M Λ Y) (o : OD M Y) (seat : Seat) :
    ∃ x, playZ x ∈ HOD M ∧ Bounds M Λ Y seat x := by
  have m := d.model.1
  exact d.run (Parameters.hod_zfc m) (Parameters.ordinal_hod m d.alphabet d.ordinal)
    (positions_hod m d.alphabet d.ordinal) (edges_hod m d.alphabet o seat)

theorem Bounds.increasing (p : Bounds M K Y seat x₁) : Increasing x₁ := by
  intro i n h
  exact (p n).1 _ (List.mem_ofFn.mpr ⟨⟨i,h⟩,rfl⟩)

theorem Bounds.reply (p : Bounds M K Y seat x₁) (i : strategyZ σ₁ ∈ Y)
    (h : playZ x₂ ∈ M) (g : Follows seat σ₁ x₂) (t : turn n = seat)
    (a : n ≤ 2*l) (b : ∀ j < n, turn j ≠ seat → ∃ q < l, x₂ j = x₁ q) :
    (x₂ n).val ∈ (x₁ l).val := by
  apply (p l).2 n (by rwa [Search.prefix_length]) σ₁ i x₂ h g t
  intro j e f
  obtain ⟨q,u,r⟩ := b _ e f
  exact List.mem_ofFn.mpr ⟨⟨q,u⟩,r.symm⟩

end
end CanonicalContinuum.OwnMoves
