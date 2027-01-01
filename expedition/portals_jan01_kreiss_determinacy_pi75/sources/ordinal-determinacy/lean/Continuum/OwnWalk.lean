import Continuum.OwnThin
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
open Order
/-- The ω-walk used in UniversalDet.Omega.walk only needs internal boundedness
of one countable sequence. This version does not require regularity. -/
theorem walk (m : ModelsZFC W) (k : Λ ∈ W) (b : SmallAt W Λ omegaZ) (hR : R ∈ W)
    (total : ∀ x ∈ κ.toZFSet, ∃ y ∈ κ.toZFSet, pair x y ∈ R)
    (inc : ∀ x ∈ κ.toZFSet, ∀ y ∈ κ.toZFSet, pair x y ∈ R → x ∈ y) (hl : β < κ) :
    ∃ α < κ, β < α ∧ Omega.CofOmega W α ∧ ∀ x ∈ α.toZFSet,
      ∃ y ∈ α.toZFSet, ∃ z ∈ α.toZFSet, x ∈ y ∧ pair y z ∈ R := by
  obtain ⟨f,hf,first,step⟩ := Forcing.dc_zfc m _ k _ hR total
    ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr hl⟩
  choose a _ eq using fun n => Ordinal.mem_toZFSet_iff.mp (f n).property
  have lt (n : ℕ) : a n < a (n+1) := by
    have e := inc _ (f n).property _ (f (n+1)).property (step n)
    rw [← eq,← eq] at e
    exact Ordinal.toZFSet_mem_toZFSet_iff.mp e
  let α := ⨆ n, a n + 1
  have low (n : ℕ) : a n < α := Ordinal.lt_iSup_add_one a n
  have high (x : UniversalDet.Ord) (h : x < α) : ∃ n, x < a n := by
    obtain ⟨n,hn⟩ := Ordinal.lt_iSup_add_one_iff.mp h
    exact ⟨n+1, hn.trans_lt (lt n)⟩
  obtain ⟨_,l,bound⟩ := b _ hf (isFunc_unique (play_isFunc f))
  obtain ⟨d,hd,rfl⟩ := Ordinal.mem_toZFSet_iff.mp l
  have below : α ≤ d := by
    by_contra! bad
    obtain ⟨n,hn⟩ := high d bad
    have h := bound _ (natZ_in_omega n) (f n).val (f n).property ((seqZ_apply _ _ _).mpr rfl)
    rw [← eq] at h
    exact (Ordinal.toZFSet_mem_toZFSet_iff.mp h).not_ge hn.le
  have start : a 0 = β := Ordinal.toZFSet_injective ((eq 0).trans (congrArg Subtype.val first))
  have hβ : β < α := start ▸ low 0
  have inside (n : ℕ) : (f n).val ∈ α.toZFSet := by
    rw [← eq]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (low n)
  have cofinal (x : Z) (hx : x ∈ α.toZFSet) : ∃ n, x ∈ (f n).val := by
    obtain ⟨i,hi,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
    obtain ⟨n,hn⟩ := high i hi
    refine ⟨n,?_⟩
    rw [← eq]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hn
  refine ⟨α,below.trans_lt hd,hβ,⟨?_,playZ f,hf,?_,?_⟩,?_⟩
  · rw [isSuccLimit_iff_of_orderBot,isSuccPrelimit_iff_forall_lt_nonempty_Ioo]
    refine ⟨(bot_le.trans_lt hβ).ne',?_⟩
    intro i hi
    obtain ⟨n,hn⟩ := high _ hi
    exact ⟨_,hn,low n⟩
  · exact play_isFunc (X := α.toZFSet) fun n => ⟨_,inside n⟩
  · intro x hx
    obtain ⟨n,hn⟩ := cofinal x hx
    exact ⟨_,natZ_in_omega n,_,inside n,(seqZ_apply _ _ _).mpr rfl,hn⟩
  · intro x hx
    obtain ⟨n,hn⟩ := cofinal x hx
    exact ⟨_,inside n,_,inside (n+1),hn,step n⟩

end
end CanonicalContinuum.OwnMoves
