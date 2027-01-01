import Continuum.OrdinalChart
namespace CanonicalContinuum.Referee
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing
open CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ : UniversalDet.Ord} {ι : Type} {seat : Seat}
variable {x₁ x₂ : Play (Letter X)}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "V₁" => extension M G
open UniversalDet.OrdinalDefinition UniversalDet.Foundations.Levy
variable {C Q Z₁ Z₂ H₁ H₂ c d f g h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}

def Numeral : ℕ → Z → Prop
  | 0, z => ∀ x ∈ z, ¬ x = x
  | n+1, z => ∃ y ∈ z, Numeral n y ∧ Succ y z

theorem numeral_iff (n : ℕ) : Numeral n x ↔ x = natZ n := by
  induction n generalizing x with
  | zero => exact Obstruction.zero_test
  | succ n ih =>
    rw [Numeral]
    constructor
    · rintro ⟨y,_,e,s⟩
      obtain rfl := (ih).mp e
      exact ((succ_iff n _).mp s).symm
    rintro rfl
    exact ⟨_,natZ_lt.mpr (Nat.lt_succ_self n),ih.mpr rfl,(succ_iff _ _).mpr rfl⟩

theorem number_code (n : ℕ) (i : ι) : Expressible (fun _ v => v i = natZ n) := by
  have e (j : ℕ) {σ : Type} (z : σ) : Expressible (fun _ v => Numeral j (v z)) := by
    induction j generalizing σ with
    | zero =>
      change Expressible (fun _ (v : σ → Z) => ∀ x ∈ v z, ¬ x = x)
      firstOrder
    | succ j ih =>
      simp only [Numeral]
      apply Expressible.bounded
      apply Expressible.conj (ih _)
      unfold Succ
      firstOrder
  simpa only [numeral_iff] using (e n i)

def Named (M t a b c d x : Z) :=
  (t = natZ 1 ∧ only rankOp M a b c d x) ∨
  (t = natZ 2 ∧ only addOp M a b c d x) ∨
  (t = natZ 3 ∧ only eqOp M a b c d x) ∨
  (t = natZ 4 ∧ only memOp M a b c d x) ∨
  (t = natZ 5 ∧ only negOp M a b c d x) ∨
  (t = natZ 6 ∧ only bothOp M a b c d x) ∨
  (t = natZ 7 ∧ only someOp M a b c d x) ∨
  (t = natZ 8 ∧ only readOp M a b c d x)

theorem named_code (t a b c d x : ι) : Expressible (fun M v =>
    Named M (v t) (v a) (v b) (v c) (v d) (v x)) := by
  unfold Named
  exact ((number_code 1 _).conj (only_code code_rank _ _ _ _ _)).disj
    (((number_code 2 _).conj (only_code code_add _ _ _ _ _)).disj
    (((number_code 3 _).conj (only_code code_eq _ _ _ _ _)).disj
    (((number_code 4 _).conj (only_code code_mem _ _ _ _ _)).disj
    (((number_code 5 _).conj (only_code code_neg _ _ _ _ _)).disj
    (((number_code 6 _).conj (only_code code_both _ _ _ _ _)).disj
    (((number_code 7 _).conj (only_code code_some _ _ _ _ _)).disj
    (((number_code 8 _).conj (only_code code_read _ _ _ _ _)))))))))

theorem named_unique (u : Named M t a b c d x) (v : Named M t a b c d y) (l : y ∈ M) :
    y = x := by
  rcases u with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩ <;>
    simp [Named,natZ_inj] at v <;>
    exact h.2 _ l v.1

theorem named_nonzero (u : Named M t a b c d x) : t ≠ natZ 0 := by
  rintro rfl
  rcases u with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩|⟨h,_⟩ <;> simp only [natZ_inj] at h <;> omega

theorem named_total (u : rules M a b c d x) : ∃ n : ℕ, Named M (natZ n) a b c d x := by
  rcases u with ((h|h)|(h|h))|((h|h)|(h|h))
  · exact ⟨1,.inl ⟨rfl,h⟩⟩
  · exact ⟨2,.inr (.inl ⟨rfl,h⟩)⟩
  · exact ⟨3,.inr (.inr (.inl ⟨rfl,h⟩))⟩
  · exact ⟨4,.inr (.inr (.inr (.inl ⟨rfl,h⟩)))⟩
  · exact ⟨5,.inr (.inr (.inr (.inr (.inl ⟨rfl,h⟩))))⟩
  · exact ⟨6,.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl,h⟩)))))⟩
  · exact ⟨7,.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl,h⟩))))))⟩
  · exact ⟨8,.inr (.inr (.inr (.inr (.inr (.inr (.inr (⟨rfl,h⟩)))))))⟩

end
end CanonicalContinuum.Referee
