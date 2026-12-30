module

public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.Systems.Statements

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Normal.Systems
open MvPolynomial
open Fintype (card)

namespace Encoding

section Exponent
variable {ν : Type} [Fintype ν] {n : ℕ}

def exponent (m : ν → Fin (n + 1)) : ν →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)

theorem exponent_apply (m : ν → Fin (n + 1)) (i : ν) : exponent m i = m i := rfl

theorem exponent_injective : Function.Injective (exponent (ν := ν) (n := n)) := by
  intro m m' h
  funext i
  exact Fin.ext (by simpa [exponent_apply] using DFunLike.congr_fun h i)

theorem sum_exponent (m : ν → Fin (n + 1)) : ((exponent m).sum fun _ e => e) = ∑ i, (m i : ℕ) := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rfl

theorem exists_exponent_eq (α : ν →₀ ℕ) (h : (α.sum fun _ e => e) ≤ n) :
    ∃ m : ν → Fin (n + 1), ∑ i, (m i : ℕ) ≤ n ∧ exponent m = α := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  refine ⟨fun i => ⟨α i, Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i)).trans h)⟩, h, ?_⟩
  ext i
  rfl

end Exponent

section Decode
variable {γ σ S : Type} [Fintype σ] [DecidableEq σ] [CommRing S] {s r n : ℕ}
  (u : WitnessIdx γ σ s r n → S) (b : Fin (card σ)) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) (k : Fin n)

theorem eqnOf_eq : eqnOf u b I l k = ∑ m ∈ Finset.univ.filter
    (fun m : (Fin s → σ ⊕ Fin r) → Fin (n + 1) => ∑ i, (m i : ℕ) ≤ n),
    monomial (exponent m) (u (.inr (.inl (b, I, l, k, m)))) := rfl

theorem coeff_eqnOf_exponent (m : (Fin s → σ ⊕ Fin r) → Fin (n + 1)) (hm : ∑ i, (m i : ℕ) ≤ n) :
    (eqnOf u b I l k).coeff (exponent m) = u (.inr (.inl (b, I, l, k, m))) := by
  rw [eqnOf_eq, coeff_sum, Finset.sum_eq_single m]
  · rw [coeff_monomial]
    exact ite_eq_left_iff.2 fun h => (h rfl).elim
  · intro m' _ hne
    rw [coeff_monomial]
    exact ite_eq_right_iff.2 fun h => (hne (exponent_injective h)).elim
  · intro hm'
    simp [hm] at hm'

theorem coeff_eqnOf_of_forall_ne (α : (Fin s → σ ⊕ Fin r) →₀ ℕ)
    (h : ∀ m : (Fin s → σ ⊕ Fin r) → Fin (n + 1), ∑ i, (m i : ℕ) ≤ n → exponent m ≠ α) :
    (eqnOf u b I l k).coeff α = 0 := by
  rw [eqnOf_eq, coeff_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  rw [coeff_monomial]
  exact ite_eq_right_iff.2 fun h' => (h m (Finset.mem_filter.1 hm).2 h').elim

theorem totalDegree_eqnOf_le : (eqnOf u b I l k).totalDegree ≤ n := by
  rw [eqnOf_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  exact (totalDegree_monomial_le _ _).trans ((sum_exponent m).le.trans (Finset.mem_filter.1 hm).2)

theorem coeff_eqnOf_mem (α : (Fin s → σ ⊕ Fin r) →₀ ℕ) :
    (eqnOf u b I l k).coeff α ∈ insert 0 (Set.range u) := by
  by_cases h : ∃ m : (Fin s → σ ⊕ Fin r) → Fin (n + 1), ∑ i, (m i : ℕ) ≤ n ∧ exponent m = α
  · obtain ⟨m, hm, rfl⟩ := h
    rw [coeff_eqnOf_exponent u b I l k m hm]
    exact Set.mem_insert_of_mem _ ⟨_, rfl⟩
  · push Not at h
    rw [coeff_eqnOf_of_forall_ne u b I l k α h]
    exact Set.mem_insert _ _

end Decode

section Encode
variable {γ σ S : Type} [Fintype σ] [DecidableEq σ] [CommRing S] {s r n : ℕ}

def encode (z : Fin (card σ) → γ → S)
    (q : Fin (card σ) → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) S)
    (t₀ : Fin s → S) (ϑ₀ : S) : WitnessIdx γ σ s r n → S
  | .inl (b, k) => z b k
  | .inr (.inl (b, I, l, k, m)) => (q b I l k).coeff (exponent m)
  | .inr (.inr (.inl j)) => t₀ j
  | .inr (.inr (.inr _)) => ϑ₀

theorem eqnOf_encode (z : Fin (card σ) → γ → S)
    (q : Fin (card σ) → (Fin s → σ ⊕ Fin r) → σ ⊕ Fin r → Fin n → MvPolynomial (Fin s → σ ⊕ Fin r) S)
    (t₀ : Fin s → S) (ϑ₀ : S) (hq : ∀ b I l k, (q b I l k).totalDegree ≤ n) :
    eqnOf (encode (γ := γ) z q t₀ ϑ₀) = q := by
  funext b I l k
  ext α
  by_cases h : ∃ m : (Fin s → σ ⊕ Fin r) → Fin (n + 1), ∑ i, (m i : ℕ) ≤ n ∧ exponent m = α
  · obtain ⟨m, hm, rfl⟩ := h
    rw [coeff_eqnOf_exponent _ b I l k m hm]
    rfl
  · push Not at h
    rw [coeff_eqnOf_of_forall_ne _ b I l k α h]
    by_contra hne
    obtain ⟨m, hm, he⟩ := exists_exponent_eq α
      ((le_totalDegree (mem_support_iff.2 (Ne.symm hne))).trans (hq b I l k))
    exact h m hm he

end Encode

end Encoding

theorem eqnEncoding : EqnEncoding := by
  intro γ σ S _ _ _ s r n
  exact ⟨fun u b I l k => ⟨Encoding.totalDegree_eqnOf_le u b I l k, Encoding.coeff_eqnOf_mem u b I l k⟩,
    fun z q t₀ ϑ₀ hq => ⟨Encoding.encode z q t₀ ϑ₀, rfl, Encoding.eqnOf_encode z q t₀ ϑ₀ hq, rfl, rfl⟩⟩

end AbcNumberFields.Extra.Towers.Normal.Systems
