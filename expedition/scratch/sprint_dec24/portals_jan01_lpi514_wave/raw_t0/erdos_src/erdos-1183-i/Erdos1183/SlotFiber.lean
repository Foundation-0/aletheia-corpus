import Erdos1183.Packing

/-! Unreduced packing, the integer carry, and the modular Fourier bound
give a pointwise estimate for every fixed vector of bin labels. -/
namespace Erdos1183.Slot
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ} {p : Fin m → ℕ}


def coarse (b : Choice p) (L n : ℕ) := fun i => digit b n i / L
def withinBin {L : ℕ} (hL : 0 < L) (b : Choice p) (n : ℕ) : Fin m → Fin L :=
  fun i => ⟨digit b n i % L, Nat.mod_lt _ hL⟩

theorem reconstruct {L : ℕ} (hL : 0 < L) (b : Choice p) (n : ℕ) (i : Fin m) :
    digit b n i = L * coarse b L n i + (withinBin hL b n i).val :=
  (Nat.div_add_mod _ _).symm

theorem offsets_inj (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    {L : ℕ} (hL : 0 < L) (b : Choice p) {n n' : ℕ}
    (h1 : n < radix p) (h2 : n' < radix p)
    (hc : coarse b L n = coarse b L n') (he : withinBin hL b n = withinBin hL b n') :
    n = n' := by
  have hu : packed b n = packed b n' := by
    apply sum_congr rfl
    intro i _
    rw [reconstruct hL b n i,reconstruct hL b n' i,hc,he]
  exact (packed_mod hp hi b h1).symm.trans
    ((congrArg (· % radix p) hu).trans (packed_mod hp hi b h2))

variable {R L : ℕ}

def center (R L : ℕ) (b : Choice p) (A : Fin m → ℕ) : ZMod R :=
  ∑ i, ((L * A i : ℕ) : ZMod R) * coefficient R p b i

theorem offset_phase (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    (hu : ∀ i, (p i).Coprime R) (hL : 0 < L) (b : Choice p) {n : ℕ}
    (hn : n < radix p) :
    (∑ i, ((withinBin hL b n i).val : ZMod R) * coefficient R p b i) =
      ((packed b n / radix p : ℕ) : ZMod R) + (radix p : ZMod R)⁻¹ * (n : ZMod R) -
      center R L b (coarse b L n) := by
  have he : radix p * (packed b n / radix p) + n = packed b n := by
    have h := Nat.div_add_mod (packed b n) (radix p)
    rwa [packed_mod hp hi b hn] at h
  have hz := congrArg (fun t : ℕ => (t : ZMod R)) he
  simp only [Nat.cast_add,Nat.cast_mul,packed_fast hu] at hz
  have hcop : (radix p).Coprime R := Nat.coprime_prod_left_iff.mpr (fun i _ => hu i)
  have hunit := ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr hcop)
  have ht := congrArg ((radix p : ZMod R)⁻¹ * ·) hz
  rw [mul_add,← mul_assoc,hunit,one_mul,← mul_assoc,hunit,one_mul] at ht
  rw [eq_sub_iff_add_eq,ht,center,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [reconstruct hL b n i,Nat.cast_add,add_mul,add_comm]

def slice (b : Choice p) (L : ℕ) (A : Fin m → ℕ) (v : ZMod R) (k : ℕ) :=
  (range (radix p)).filter (fun n =>
    coarse b L n = A ∧ (n : ZMod R) = v ∧ packed b n / radix p = k)

theorem slice_bound [NeZero R] (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    (hu : ∀ i, (p i).Coprime R) (hL : 0 < L) {b : Choice p}
    (hm : Mixed L R (coefficient R p b)) (A : Fin m → ℕ) (v : ZMod R) (k : ℕ) :
    (slice b L A v k).card * R ≤ (L^2+1)*L^m := by
  let c := (k : ZMod R) + (radix p : ZMod R)⁻¹ * v - center R L b A
  let T := univ.filter (fun x : Fin m → Fin L =>
    (∑ i, (x i).val*coefficient R p b i) = c)
  have ht : T.card * R ≤ (L^2+1)*L^m := by
    exact_mod_cast mixed_grid hm c
  refine le_trans (Nat.mul_le_mul_right _ ?_) ht
  apply card_le_card_of_injOn (withinBin hL b)
  · intro n hn
    obtain ⟨hs,hc,hv,hk⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_univ _, by
      rw [offset_phase hp hi hu hL b (mem_range.mp hs),hk,hv,hc]⟩
  · intro n hn n' hn' he
    obtain ⟨hs,hc,_⟩ := mem_filter.mp hn
    obtain ⟨hs',hc',_⟩ := mem_filter.mp hn'
    exact offsets_inj hp hi hL b (mem_range.mp hs) (mem_range.mp hs')
      (hc.trans hc'.symm) he

theorem cover_scale {α β : Type*} [DecidableEq α] (S : Finset α) (T : Finset β)
    (s : β → Finset α) (h : ∀ x ∈ S, ∃ j ∈ T, x ∈ s j)
    {r B : ℕ} (hs : ∀ j ∈ T, (s j).card * r ≤ B) :
    S.card * r ≤ T.card * B := by
  calc
    _ ≤ (T.biUnion s).card * r := Nat.mul_le_mul_right _
        (card_le_card fun x hx => mem_biUnion.mpr (h x hx))
    _ ≤ (∑ j ∈ T, (s j).card) * r := Nat.mul_le_mul_right _ card_biUnion_le
    _ ≤ ∑ _j ∈ T, B := by rw [sum_mul]; exact sum_le_sum hs
    _ = _ := by simp

def hitList (b : Choice p) (L : ℕ) (A : Fin m → ℕ)
    (F : ZMod R → ZMod R) (s : Finset (ZMod R)) : Finset ℕ :=
  (range (radix p)).filter fun n => coarse b L n = A ∧ F (n : ZMod R) ∈ s

theorem hitList_bound [NeZero R] (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    (hu : ∀ i, (p i).Coprime R) (hL : 0 < L) {b : Choice p}
    (hm : Mixed L R (coefficient R p b)) (A : Fin m → ℕ)
    {F : ZMod R → ZMod R} (hf : Function.Injective F) (s : Finset (ZMod R)) :
    (hitList b L A F s).card * R ≤ s.card * ((∑ i, p i) + 1) * ((L^2+1)*L^m) := by
  let U := univ.filter (fun v => F v ∈ s)
  have hc : U.card ≤ s.card :=
    card_le_card_of_injOn F (fun v hv => (mem_filter.mp hv).2) hf.injOn
  let T := U ×ˢ range ((∑ i, p i)+1)
  calc
    _ ≤ T.card * ((L^2+1)*L^m) := by
      apply cover_scale _ T (fun j => slice b L A j.1 j.2)
      · intro n hn
        obtain ⟨hr,ha,hf'⟩ := mem_filter.mp hn
        refine ⟨((n:ZMod R),packed b n / radix p),
          mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hf'⟩,mem_range.mpr (packed_quotient hp b n)⟩,
          mem_filter.mpr ⟨hr,ha,rfl,rfl⟩⟩
      · exact fun j _ => slice_bound hp hi hu hL hm A j.1 j.2
    _ ≤ _ := by
      dsimp only [T]
      rw [card_product,card_range]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)

theorem Data.overhead [NeZero R] {a w : ℕ} {U : Finset ℕ} (S : Data a m L w R U)
    (ha : 512 ≤ a) (hm : 2^m ≤ a) (hl : L ≤ a) :
    ((∑ i, S.prime i)+1)*(L^2+1) ≤ S.q^2 := by
  have hq : a ≤ S.q := (Nat.le_self_pow (by decide) _).trans S.qlow
  have htop : ∀ i, S.prime i ≤ 2*S.q := by
    intro i
    have ht : a^98 ≤ S.q := (Nat.pow_le_pow_right (by omega)
      (by decide : 98 ≤ 100)).trans S.qlow
    have hi := (S.narrow i).2
    omega
  have hm' : m ≤ a := (Nat.lt_two_pow_self (n := m)).le.trans hm
  have hs : (∑ i, S.prime i) ≤ a*(2*S.q) := by
    calc
      _ ≤ ∑ _i : Fin m, 2*S.q := sum_le_sum (fun i _ => htop i)
      _ = m*(2*S.q) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hm'
  have h1 : (∑ i, S.prime i)+1 ≤ 3*a*S.q := by nlinarith
  have h2 : L^2+1 ≤ 2*a^2 := by nlinarith
  have h3 : 6*a^3 ≤ S.q := by
    calc
      _ ≤ a*a^3 := Nat.mul_le_mul_right _ (by omega)
      _ = a^4 := by ring
      _ ≤ a^100 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ _ := S.qlow
  exact (Nat.mul_le_mul h1 h2).trans (by nlinarith only [Nat.mul_le_mul_right S.q h3])

theorem Data.count [NeZero R] {a w : ℕ} {U : Finset ℕ} (S : Data a m L w R U)
    (ha : 512 ≤ a) (hm : 2^m ≤ a) (hL : 0 < L) (hl : L ≤ a)
    (A : Fin m → ℕ) {F : ZMod R → ZMod R} (hf : Function.Injective F)
    (s : Finset (ZMod R)) :
    (hitList S.choice L A F s).card * R ≤ s.card * (S.q^2 * L^m) := by
  refine (hitList_bound S.isPrime S.inj S.away hL S.certified.mixed A hf s).trans ?_
  rw [mul_assoc, ← mul_assoc ((∑ i, S.prime i)+1)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (S.overhead ha hm hl))

end
end Erdos1183.Slot
