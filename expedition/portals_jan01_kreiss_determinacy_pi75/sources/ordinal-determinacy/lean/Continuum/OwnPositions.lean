import Continuum.OwnArity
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

theorem SmallAt.arity (s : SmallAt M K I) (m : ModelsZF M) (k : K ∈ M)
    (o : K.IsOrdinal) (l : Limit.NoLast K) (a : I ∈ M) (n : ℕ) :
    SmallAt M K (OwnMoves.arity M I n) := by
  induction n with
  | zero =>
    apply (small_singleton l (posZ ([] : List (Letter I)))).sub
    intro p h
    obtain ⟨b,v,rfl⟩ := posZ_onto (mem_sep.mp h).2
    rw [List.length_eq_zero_iff.mp v]
    exact mem_singleton.mpr rfl
  | succ n ih =>
    let A := OwnMoves.arity M I n
    let B := OwnMoves.arity M I (n+1)
    let R := filterPairs (prod A B) fun X Y => ∃ z ∈ I, AddAt (natZ n) z X Y
    let c := fun i : Fin 2 => some (some (some i))
    have e : Expressible (fun _ (v : Three (Fin 2) → Z) =>
        ∃ z ∈ v (c 0), AddAt (v (c 1)) z (v (some none)) (v none)) := by
      unfold AddAt; firstOrder
    have i := arity_in m a n
    have j := arity_in m a (n+1)
    have r : R ∈ M := Long.filter_in m (m.product i j) e (i := ![I,natZ n])
      (by intro u; fin_cases u; exact a; exact natZ_mem m _) (fun _ _ _ => Iff.rfl)
    apply ih.union m k o i j r
    · intro y p
      obtain ⟨b,v,rfl⟩ := posZ_onto (mem_sep.mp p).2
      rcases List.eq_nil_or_concat b with g|⟨d,z,rfl⟩
      · simp [g] at v
      rw [List.concat_eq_append] at *
      have w : d.length = n := by simpa using v
      have h : posZ d ∈ A := mem_sep.mpr ⟨position m a _,w ▸ posZ_isFunc d⟩
      exact ⟨_,h,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨h,p⟩,_,z.property,
        add_iff.mpr (by rw [extend_pos,w])⟩⟩
    intro x p
    have xp := m.trans _ i p
    exact s.insertions m k a xp (Gap.slot_mem m j r xp) (natZ_mem m n)
      (fun _ u => (pair_filterPairs.mp (mem_sep.mp u).2).2)

theorem SmallAt.positions (s : SmallAt M K I) (m : ModelsZF M) (k : K ∈ M)
    (o : K.IsOrdinal) (l : Limit.NoLast K) (a : I ∈ M) (w : SmallAt M K omegaZ) :
    SmallAt M K (Positions M I) := by
  let R := filterPairs (prod omegaZ (Positions M I)) fun n y => IsFunc n I y
  have e : Expressible (fun _ (v : Three (Fin 1) → Z) =>
      IsFunc (v (some none)) (v (some (some (some 0)))) (v none)) := by firstOrder
  have i := positions_in m a
  have r : R ∈ M := Long.filter_in m (m.product m.omega_mem i) e
    (i := fun _ => I) (fun _ => a) (fun _ _ _ => Iff.rfl)
  apply w.union m k o m.omega_mem i r
  · intro x p
    obtain ⟨_,b,h⟩ := (mem_sep.mp p).2
    exact ⟨_,b,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨b,p⟩,h⟩⟩
  intro n b
  obtain ⟨u,rfl⟩ := omegaZ_cases b
  exact (s.arity m k o l a u).sub fun _ p =>
    mem_sep.mpr ⟨(mem_sep.mp p).1,(pair_filterPairs.mp (mem_sep.mp p).2).2⟩

end
end CanonicalContinuum.OwnMoves
