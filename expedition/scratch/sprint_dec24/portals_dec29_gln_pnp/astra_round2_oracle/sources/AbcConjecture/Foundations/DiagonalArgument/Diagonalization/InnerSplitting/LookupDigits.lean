module

public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.CellRewriting

@[expose] public section

namespace AbcFoundations.Diagonal.Look
open Finset SortingNetworks Classical
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
noncomputable section

def bin (d : ℕ) (v : Fin (d + 1) → F) : SignType × ℤ := (1, (nv v : ℤ) - 2 ^ d)

abbrev Fld (i d : ℕ) := Fin (i + 1) × Fin (d + 1)

def fw {i d : ℕ} (φ : Fld i d → F) : WeightRing := ∏ j : Fin (i + 1), mono j (bin d fun t => φ (j, t))

variable {i d c m D : ℕ}

lemma nrm_fw_le (hD : 2 ^ d ≤ D) (φ : Fld i d → F) : nrm D (fw φ) ≤ 2 ^ (i + 1) := by
  refine (nrm_prod_le _ _).trans ?_
  have h : ∀ j : Fin (i + 1), nrm D (mono j (bin d fun t => φ (j, t))) ≤ 2 := fun j => by
    refine nrm_mono ?_
    have h1 : ((nv fun t => φ (j, t) : ℕ) : ℤ) < 2 ^ (d + 1) := by exact_mod_cast nv_lt_two_pow _
    have h2 : (2 : ℤ) ^ d ≤ D := by exact_mod_cast hD
    have h3 : (0 : ℤ) ≤ (nv fun t => φ (j, t) : ℕ) := Int.natCast_nonneg _
    rw [pow_succ] at h1
    simp only [bin]
    rw [abs_le]
    constructor <;> linarith
  calc _ ≤ ∏ _j : Fin (i + 1), (2 : ℝ) := prod_le_prod₀ (fun j _ => nrm_nonneg _ _) fun j _ => h j
    _ = 2 ^ (i + 1) := by simp

lemma epochs_fw (φ : Fld i d → F) : VariablesInRange 0 (i + 1) (fw φ) :=
  VariablesInRange.prod fun j _ => epochs_mono _ (Nat.zero_le _) j.2

lemma prod_mono {R : Type} [Fintype R] (v : R → ℕ) (a : R → ℤ) :
    ∏ r, mono (v r) (1, a r) = xp (∑ r, Finsupp.single (v r) (a r)) := by
  have key : ∀ s : Finset R, ∏ r ∈ s, mono (v r) (1, a r) = xp (∑ r ∈ s, Finsupp.single (v r) (a r)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [xp, AddMonoidAlgebra.one_def]
    | insert r s hr ih =>
      rw [prod_insert hr, sum_insert hr, ih]
      simp [mono, xp, AddMonoidAlgebra.single_mul_single]
  exact key univ

lemma mono_sign (i : ℕ) (s : SignType) (a : ℤ) : mono i (s, a) = mono i (1, a) * (s : WeightRing) := by
  cases s <;> simp [mono]

def num (d c : ℕ) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) : Fin (i + 1) → ℕ :=
  Fin.snoc (α := fun _ => ℕ) (fun j => p.1 j + (2 ^ d - c)) (2 ^ d - p.2)

def enc (d c : ℕ) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) (a : Fld i d) : F := vn (d + 1) (num d c p a.1) a.2

lemma nv_enc_eq_num (h : c + m < 2 ^ d) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) (j : Fin (i + 1)) :
    nv (fun t => enc d c p (j, t)) = num d c p j := by
  refine nv_vn_of_lt_two_pow (n := d + 1) (k := num d c p j) ?_
  rw [pow_succ]
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [num, Fin.snoc_last]; omega
  · have := (p.1 j).2
    simp only [num, Fin.snoc_castSucc]; omega

lemma enc_injective (h : c + m < 2 ^ d) : (enc (i := i) (m := m) d c).Injective := by
  intro p q e
  have k : ∀ j, num d c p j = num d c q j := fun j => by rw [← nv_enc_eq_num h, ← nv_enc_eq_num h, e]
  refine Prod.ext (funext fun j => Fin.ext ?_) (Fin.ext ?_)
  · simpa [num] using k j.castSucc
  · have h1 := k (Fin.last i)
    have := p.2.2
    have := q.2.2
    simp only [num, Fin.snoc_last] at h1
    omega

lemma fw_enc_eq_xp_mul_mono (h : c + m < 2 ^ d) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) :
    fw (enc d c p) = xp (exOf Fin.val c fun r => p.1 r) * mono i (1, -(p.2.1 : ℤ)) := by
  have h2 := p.2.2
  simp only [fw, bin, nv_enc_eq_num h, Fin.prod_univ_castSucc, num, Fin.snoc_last, Fin.snoc_castSucc, exOf, ← prod_mono]
  congr 1
  · refine prod_congr rfl fun j _ => ?_
    rw [Nat.cast_add, Nat.cast_sub (by omega), Fin.val_castSucc]
    congr 2
    push_cast; ring
  · rw [Nat.cast_sub (by omega)]
    congr 2
    push_cast; ring

theorem exists_signs {w : WeightRing} (hD : 0 < D) (hn : nrm D w ≤ 2 ^ m) (he : VariablesInRange 0 i w) (h : D * m + m < 2 ^ d) :
    ∃ β : (Fld i d → F) → SignType, EvaluatesAtHalf i (∑ φ, fw φ * (β φ : WeightRing)) w := by
  obtain ⟨b, hb⟩ := digits (v := (Fin.val : Fin i → ℕ)) Fin.val_injective hD hn
    fun e h1 j h2 => ⟨⟨j, (he e h1 j h2).2⟩, rfl⟩
  refine ⟨Function.extend (enc d (D * m)) (fun p => b p.1 p.2) fun _ => 0, ?_⟩
  convert hb using 1
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_of_injective (enc d (D * m)) (enc_injective h) _ _ (fun φ hφ => ?_) fun p => ?_).symm
  · rw [Function.extend_apply' _ _ _ hφ]; simp
  · rw [(enc_injective h).extend_apply, fw_enc_eq_xp_mul_mono h, mono_sign i (b p.1 p.2), mul_assoc]

end
end AbcFoundations.Diagonal.Look
