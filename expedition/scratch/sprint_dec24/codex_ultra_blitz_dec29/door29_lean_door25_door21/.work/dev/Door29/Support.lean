import Door29.Alternant
import Door29.Heights
import Door29.Small
import Door29.E6
import Door29.E7
import Door29.E8

/-!
## Combining the arithmetic and the explicit coefficient models

For G and F the coefficients come from products of the listed positive
roots. For E the inputs are the full alternating arrays of the unsquared
discriminants in the three main frames. The convolution in Orbit.square
uses the determinant sign. No prime enumeration is necessary.
-/
namespace Door21
open Orbit

theorem small_root_lists :
    rootsG.map (List.map Int.ofNat) = Roots.positiveG2 ∧
    rootsF.map (List.map Int.ofNat) = Roots.positiveF4 := by decide +kernel

/-- Two witnesses suffice whenever their gcd is smooth up to h.
The exponent k is only a divisibility bound. -/
theorem two_entries (g : TypeId) (c : List Nat → Int)
    {a b : List Nat} {x y : Nat} (ha : entry c a = x) (hb : entry c b = y)
    (hla : a.length = g.n) (hwa : wt a = degree g)
    (hlb : b.length = g.n) (hwb : wt b = degree g)
    (k : Nat) (hc : Nat.gcd x y ∣ fac (h g)^k) :
    mixed g c ∣ fac (h g)^k := by
  rw [← ha, ← hb] at hc
  exact Nat.dvd_trans (Nat.dvd_gcd (mixed_dvd_entry g c a hla hwa)
    (mixed_dvd_entry g c b hlb hwb)) hc

def frameCoeff (g : TypeId) : List Nat → Int :=
  match g.fam with
  | .G | .F => smallCoeff g
  | .E => if g.n = 6 then coeffE6 else if g.n = 7 then coeffE7 else coeffE8
  | _ => scaledCoeff g

/-- Mixed coefficient gcd on the indicated frame. -/
def frameMixed (g : TypeId) : Nat := mixed g (frameCoeff g)

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem cut_G2 : frameMixed ⟨.G,2⟩ ∣ fac 6 ^ 32 :=
  two_entries ⟨.G,2⟩ _ small_g1 small_g2 rfl rfl rfl rfl 32 (by decide +kernel)

theorem cut_F4 : frameMixed ⟨.F,4⟩ ∣ fac 12 ^ 32 :=
  two_entries ⟨.F,4⟩ _ small_f1 small_f2 rfl rfl rfl rfl 32 (by decide +kernel)

theorem cut_E6 : frameMixed ⟨.E,6⟩ ∣ fac 12 ^ 32 :=
  two_entries ⟨.E,6⟩ _ E6_middle E6_top rfl rfl rfl rfl 32 (by decide +kernel)

theorem cut_E7 : frameMixed ⟨.E,7⟩ ∣ fac 18 ^ 32 :=
  two_entries ⟨.E,7⟩ _ E7_middle E7_top rfl rfl rfl rfl 32 (by decide +kernel)

theorem cut_E8 : frameMixed ⟨.E,8⟩ ∣ fac 30 ^ 32 :=
  two_entries ⟨.E,8⟩ _ E8_middle E8_top rfl rfl rfl rfl 32 (by decide +kernel)

theorem exceptional_cut (g : TypeId) (hg : Valid g) (hc : ¬ Classical g) :
    frameMixed g ∣ fac (h g)^32 := by
  obtain ⟨f,n⟩ := g
  cases f with
  | A | B | C | D => simp [Classical] at hc
  | G => change n = 2 at hg; subst n; exact cut_G2
  | F => change n = 4 at hg; subst n; exact cut_F4
  | E =>
    change n = 6 ∨ n = 7 ∨ n = 8 at hg
    rcases hg with rfl | rfl | rfl
    · exact cut_E6
    · exact cut_E7
    · exact cut_E8

theorem exceptional_upper (g : TypeId) (hg : Valid g) (hc : ¬ Classical g)
    {q : Nat} (hp : Prime q) (hq : h g < q) : ¬ q ∣ frameMixed g := by
  intro hd
  have he := Nat.dvd_trans hd (exceptional_cut g hg hc)
  exact Nat.not_le_of_gt hq ((prime_fac_iff hp _).mp (prime_dvd_pow hp _ _ he))

theorem classical_coeff (g : TypeId) (hc : Classical g) :
    frameCoeff g = scaledCoeff g := by
  obtain ⟨f,n⟩ := g
  cases f <;> first | rfl | simp [Classical] at hc

theorem mixed_support (g : TypeId) (hg : Valid g) {q : Nat} (hp : Prime q) :
    q ∣ frameMixed g ↔ q ≤ h g := by
  by_cases hc : Classical g
  · rw [frameMixed, classical_coeff g hc]
    exact scaled_support g hg hc hp
  exact ⟨fun hd => Nat.le_of_not_gt fun hq => exceptional_upper g hg hc hp hq hd,
    mixed_lower g hg (frameCoeff g) hp⟩

/-- Transfer to any integral coefficient frame containing these witnesses. -/
theorem support_of_frame (g : TypeId) (hg : Valid g) (c : List Nat → Int)
    (hs : mixed g c ∣ frameMixed g) {q : Nat} (hp : Prime q) :
    q ∣ mixed g c ↔ q ≤ h g :=
  ⟨fun hd => (mixed_support g hg hp).mp (Nat.dvd_trans hd hs), mixed_lower g hg c hp⟩

theorem dual_support (g : TypeId) (hg : Valid g) {q : Nat} (hp : Prime q) :
    q ∣ frameMixed (dual g) ↔ q ∣ frameMixed g := by
  rw [mixed_support _ (valid_dual g hg) hp, mixed_support _ hg hp, h_dual]

/-- Both binary possibilities in the Door 21 report have the same support. -/
def L8 : Nat := 2^212 * 3^99 * 5^45 * 7^28 * 11^16 * 13^12 * 17^8 * 19^6 * 23^4 * 29^2

theorem E8_binary_support (M : Nat) (hM : M = L8 ∨ M = 2 * L8)
    {q : Nat} (hp : Prime q) : q ∣ M ↔ q ≤ 30 := by
  have low : fac 30 ∣ M := by rcases hM with rfl | rfl <;> decide +kernel
  have high : M ∣ fac 30 ^ 32 := by rcases hM with rfl | rfl <;> decide +kernel
  exact ⟨fun hd => (prime_fac_iff hp _).mp (prime_dvd_pow hp _ _ (Nat.dvd_trans hd high)),
    fun hq => Nat.dvd_trans ((prime_fac_iff hp _).mpr hq) low⟩

end Door21
