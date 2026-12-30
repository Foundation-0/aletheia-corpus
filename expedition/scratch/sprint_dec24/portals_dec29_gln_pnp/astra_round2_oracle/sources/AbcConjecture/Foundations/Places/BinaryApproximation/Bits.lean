module

public import AbcConjecture.Foundations.Places.BinaryApproximation.Counting
public import AbcConjecture.Foundations.Places.VariableFiltrationCalculus
public import AbcConjecture.Foundations.Preliminaries.ProbabilityLemmas.Support

@[expose] public section

open Filter Topology Finset
noncomputable section
namespace AbcFoundations
set_option warn.classDefReducibility false

def Name.bit (n : Name) (j : ℕ) : Bit := Nat.pair (Nat.pair n.1 n.2) j
def Name.digits (k : ℕ) (ω : Omega Bit) (n : Name) : ℕ :=
  ∑ j ∈ Finset.range k, (ω (n.bit j) : ℕ) * 2 ^ (k - 1 - j)

namespace BinaryApprox
def spell (k : ℕ) : (Fin k → Fin 2) ≃ Fin (2 ^ k) :=
  (Equiv.arrowCongr Fin.revPerm (Equiv.refl _)).trans finFunctionFinEquiv

theorem digits_eq_spell (k : ℕ) (ω : Omega Bit) (n : Name) :
    Name.digits k ω n = spell k fun j => ω (n.bit j) := by
  rw [Name.digits, spell, Equiv.trans_apply, finFunctionFinEquiv_apply, ← Finset.sum_range_reflect,
    Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e₁ : k - 1 - (k - 1 - j) = j := by omega
  have e₂ : k - 1 - j = j.rev := by rw [Fin.val_rev]; omega
  rw [e₁, e₂]
  rfl

theorem digits_lt (k : ℕ) (ω : Omega Bit) (n : Name) : Name.digits k ω n < 2 ^ k := by
  rw [digits_eq_spell]; exact Fin.is_lt _
end BinaryApprox

theorem Name.approx_lt (k : ℕ) (ω : Omega Bit) (n : Name) :
    Alphabet.size n * Name.digits k ω n / 2 ^ k < Alphabet.size n :=
  Nat.div_lt_of_lt_mul (by
    rw [mul_comm (2 ^ k)]
    exact Nat.mul_lt_mul_of_pos_left (BinaryApprox.digits_lt k ω n) (Nat.pos_of_ne_zero (NeZero.ne _)))
def Name.approx (k : ℕ) (ω : Omega Bit) : Omega Name := fun n => ⟨_, Name.approx_lt k ω n⟩
def Name.bits (k : ℕ) (I : Finset Name) : Finset Bit := I.biUnion fun n => (Finset.range k).image n.bit
def LeveledPartitionParty.pull (k : ℕ) (x : LeveledPartitionParty Name) : LeveledPartitionParty Bit :=
  fun t => if t ≤ 0 then ⊥ else Setoid.comap (Name.approx k) (x t)

namespace BinaryApprox
open FiniteEntropy₂
variable {I I' : Finset Name} {J : Finset Bit} {k k' : ℕ}

theorem bit_inj {n n' : Name} {j j' : ℕ} (h : n.bit j = n'.bit j') : n = n' ∧ j = j' := by
  obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.1 h
  obtain ⟨h₃, h₄⟩ := Nat.pair_eq_pair.1 h₁
  exact ⟨Prod.ext h₃ h₄, h₂⟩

theorem mem_bits {b : Bit} : b ∈ Name.bits k I ↔ ∃ n ∈ I, ∃ j < k, n.bit j = b := by
  simp [Name.bits]

theorem bits_mono (hk : k ≤ k') (hI : I ⊆ I') : Name.bits k I ⊆ Name.bits k' I' := fun _ hb =>
  let ⟨n, hn, j, hj, e⟩ := mem_bits.1 hb
  mem_bits.2 ⟨n, hI hn, j, hj.trans_le hk, e⟩

theorem fine_le_comap_approx (hJ : Name.bits k I ⊆ J) : fine J ≤ Setoid.comap (Name.approx k) (fine I) := by
  intro ω ω' e
  refine Supp.fine_iff.2 fun n hn => Fin.ext ?_
  have : Name.digits k ω n = Name.digits k ω' n := Finset.sum_congr rfl fun j hj => by
    rw [Supp.fine_iff.1 e _ (hJ (mem_bits.2 ⟨n, hn, j, Finset.mem_range.1 hj, rfl⟩))]
  simp only [Name.approx, this]

def alphabetProbOn {N : Type} [Alphabet N] [DecidableEq N] (J : Finset N) (p : Omega N → Prop) : ℝ :=
  pr fun a : (n : J) → Fin (Alphabet.size (n : N)) => p (extend J a)

theorem probOn_digits_eq_prod (hJ : Name.bits k I ⊆ J) (p : Name → ℕ → Prop) :
    alphabetProbOn J (fun ω => ∀ n ∈ I, p n (Name.digits k ω n)) = ∏ n ∈ I, pr fun d : Fin (2 ^ k) => p n d := by
  have mem : ∀ (n : I) (j : Fin k), (n : Name).bit j ∈ J := fun n j => hJ (mem_bits.2 ⟨n, n.2, j, j.2, rfl⟩)
  let e : I × Fin k → J := fun q => ⟨_, mem q.1 q.2⟩
  have inj : Function.Injective e := fun q q' h =>
    have := bit_inj (congrArg Subtype.val h)
    Prod.ext (Subtype.ext this.1) (Fin.ext this.2)
  let f : (J → Fin 2) →+ (I → Fin k → Fin 2) := ⟨⟨fun a n j => a (e (n, j)), rfl⟩, fun _ _ => rfl⟩
  have surj : Function.Surjective f := fun u =>
    ⟨Function.extend e (fun q => u q.1 q.2) 0, funext₂ fun n j => inj.extend_apply (fun q => u q.1 q.2) 0 (n, j)⟩
  rw [← Finset.prod_coe_sort I]
  simp only [fun n : I => (prob_comp_equiv (spell k) fun d => p n d).symm]
  rw [← prob_pi, ← prob_comp_surjective_hom f surj]
  refine prob_congr₇ fun a => ?_
  refine Subtype.forall'.trans (forall_congr' fun n => ?_)
  rw [digits_eq_spell]
  have : (fun j : Fin k => extend J a ((n : Name).bit j)) = f a n := funext fun j => dite_eq_left (mem n j)
  rw [this]

theorem prob_letter {q m c : ℕ} (hm : 0 < m) (hc : c < q) : pr (fun d : Fin m => q * d / m = c) =
    ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ / m - ⌈(c / q : ℝ) * m⌉₊ / m := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (Nat.zero_le c).trans_lt hc
  have key : ∀ a d : ℕ, ⌈(a / q : ℝ) * m⌉₊ ≤ d ↔ a ≤ q * d / m := fun a d => by
    rw [Nat.ceil_le, Nat.le_div_iff_mul_le hm, div_mul_eq_mul_div, div_le_iff₀ hq, mul_comm q]
    norm_cast
  have le : ⌈(c / q : ℝ) * m⌉₊ ≤ ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ := Nat.ceil_mono (by gcongr; omega)
  have top : ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ ≤ m := (key _ _).2 (by rw [Nat.mul_div_cancel _ hm]; omega)
  rw [prob_eq_card_div, Fintype.card_fin, ← sub_div, ← Nat.cast_sub le, ← Nat.card_Ico]
  congr 2
  refine Finset.card_bij (fun d _ => (d : ℕ)) (fun d hd => ?_) (fun _ _ _ _ e => Fin.ext e) fun d hd => ?_
  · rw [Finset.mem_Ico, ← not_le, key, key, (Finset.mem_filter.1 hd).2]
    omega
  · have hd' := Finset.mem_Ico.1 hd
    refine ⟨⟨d, hd'.2.trans_le top⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [← not_le, key, key] at hd'
    change q * d / m = c
    omega

theorem tendsto_prob_letter {q c : ℕ} (hc : c < q) :
    Tendsto (fun k : ℕ => pr fun d : Fin (2 ^ k) => q * d / 2 ^ k = c) atTop (𝓝 (1 / q)) := by
  have pow : Tendsto (fun k : ℕ => ((2 ^ k : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have lim : ∀ a : ℕ, Tendsto (fun k : ℕ => (⌈(a / q : ℝ) * (2 ^ k : ℕ)⌉₊ : ℝ) / (2 ^ k : ℕ)) atTop
      (𝓝 (a / q)) := fun a => (tendsto_nat_ceil_mul_div_atTop (by positivity)).comp pow
  simp only [fun k => prob_letter (Nat.two_pow_pos k) hc]
  convert (lim (c + 1)).sub (lim c) using 2
  push_cast
  ring

theorem tendsto_probOn_approx (I : Finset Name) (ω₀ : Omega Name) :
    Tendsto (fun k => alphabetProbOn (Name.bits k I) fun ω => fine I (Name.approx k ω) ω₀) atTop
      (𝓝 (1 / Fintype.card ((n : I) → Fin (Alphabet.size (n : Name))))) := by
  have : ∀ k, (alphabetProbOn (Name.bits k I) fun ω => fine I (Name.approx k ω) ω₀) =
      ∏ n ∈ I, pr fun d : Fin (2 ^ k) => Alphabet.size n * d / 2 ^ k = ω₀ n := fun k => by
    rw [← probOn_digits_eq_prod subset_rfl fun n d => Alphabet.size n * d / 2 ^ k = ω₀ n]
    exact prob_congr₇ fun a => Supp.fine_iff.trans (forall₂_congr fun n _ => Fin.ext_iff)
  simp only [this]
  convert tendsto_finsetProd I fun n _ => tendsto_prob_letter (ω₀ n).2 using 2
  rw [← Finset.prod_coe_sort I]
  simp

theorem digits_succ (k : ℕ) (ω : Omega Bit) (n : Name) :
    Name.digits (k + 1) ω n = 2 * Name.digits k ω n + ω (n.bit k) := by
  rw [Name.digits, Finset.sum_range_succ, Name.digits, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have : k + 1 - 1 - j = k - 1 - j + 1 := by have := Finset.mem_range.1 hj; omega
    rw [this]
    ring
  · simp

theorem digits_add (k i : ℕ) (ω : Omega Bit) (n : Name) : Name.digits k ω n * 2 ^ i ≤ Name.digits (k + i) ω n ∧
    Name.digits (k + i) ω n < (Name.digits k ω n + 1) * 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have : (ω (n.bit (k + i)) : ℕ) < 2 := Fin.is_lt _
    rw [← add_assoc, digits_succ, pow_succ, ← mul_assoc, ← mul_assoc]
    omega

theorem card_jumps_le {f : ℕ → ℕ} (hf : Monotone f) (m : ℕ) :
    #((Finset.range m).filter fun d => f d ≠ f (d + 1)) ≤ f m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have := hf (Nat.le_succ m)
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · exact (Finset.card_insert_le _ _).trans (by simp only [Nat.succ_eq_add_one] at this; omega)
    · exact ih.trans this

theorem probOn_approx_ne_le (hk : k ≤ k') {n : Name} (hJ : Name.bits k {n} ⊆ J) :
    alphabetProbOn J (fun ω => Name.approx k ω n ≠ Name.approx k' ω n) ≤ Alphabet.size n / 2 ^ k := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  set f : ℕ → ℕ := fun d => Alphabet.size n * d / 2 ^ k with hf
  have mono : Monotone f := fun a b h => Nat.div_le_div_right (Nat.mul_le_mul_left _ h)
  have scale : ∀ d, f d = Alphabet.size n * (d * 2 ^ i) / 2 ^ (k + i) := fun d => by
    rw [pow_add, ← mul_assoc, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos i)]
  calc alphabetProbOn J (fun ω => Name.approx k ω n ≠ Name.approx (k + i) ω n)
      ≤ alphabetProbOn J fun ω => ∀ n' ∈ ({n} : Finset Name), f (Name.digits k ω n') ≠ f (Name.digits k ω n' + 1) := by
        refine prob_mono₅ fun a ne n' hn' e => ne (Fin.ext ?_)
        obtain rfl := Finset.mem_singleton.1 hn'
        obtain ⟨h₁, h₂⟩ := digits_add k i (extend J a) n'
        refine le_antisymm ((scale _).trans_le ?_) (le_trans ?_ ((scale _).symm.trans e.symm).le)
        · exact Nat.div_le_div_right (Nat.mul_le_mul_left _ h₁)
        · exact Nat.div_le_div_right (Nat.mul_le_mul_left _ h₂.le)
    _ = pr fun d : Fin (2 ^ k) => f d ≠ f (d + 1) := by
        rw [probOn_digits_eq_prod hJ fun _ d => f d ≠ f (d + 1), Finset.prod_singleton]
    _ ≤ Alphabet.size n / 2 ^ k := by
        have := card_jumps_le mono (2 ^ k)
        rw [show f (2 ^ k) = Alphabet.size n from Nat.mul_div_cancel _ (Nat.two_pow_pos k),
          Finset.card_filter, Finset.sum_range, ← Finset.card_filter] at this
        rw [prob_eq_card_div, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
        gcongr

theorem probOn_not_fine_le (hk : k ≤ k') (hJ : Name.bits k I ⊆ J) :
    alphabetProbOn J (fun ω => ¬ fine I (Name.approx k ω) (Name.approx k' ω)) ≤ (∑ n ∈ I, Alphabet.size n : ℝ) / 2 ^ k := by
  rw [Finset.sum_div]
  refine le_trans (prob_mono₅ fun a h => ?_) ((prob_exists_le₂ I fun n a =>
    Name.approx k (extend J a) n ≠ Name.approx k' (extend J a) n).trans (Finset.sum_le_sum fun n hn =>
      probOn_approx_ne_le hk ((bits_mono le_rfl (Finset.singleton_subset_iff.2 hn)).trans hJ)))
  simpa [Supp.fine_iff] using h

end BinaryApprox
end AbcFoundations
