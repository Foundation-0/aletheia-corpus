import Door29.FiniteProperties
import Door29.Transfer
import Door29.GroupRing
import Door29.Parabolic

/-! # The mixed prime cutoff on the whole coroot lattice -/
namespace Door21
open Torus

/-- The squared product of the positive root forms, in fundamental coordinates. -/
def squaredCoeff (n : Nat) (rs : List (List Nat)) (a : List Nat) : Int :=
  Packing.coeff a (Packing.expand n (rs ++ rs))

/-- The finite torus argument. The size parameter is a multiple of the orbit
cardinality. The proof needs only that all its prime factors are at most h. -/
theorem torus_upper {n q b : Nat} (rs : List (List Nat)) (A : Fin n → V n) (rho : V n)
    (hd : DenData A (rs.map (parse n)) rho (h ⟨.E,n⟩))
    (hs : ∀ i j, A i j = A j i)
    (hr : ∀ r ∈ rs.map (parse n), ∃ i, Orbit (refl A) (basis i) r)
    (hc : ∀ i, (((rs.map (parse n) ++ (rs.map (parse n)).map neg).map
      fun v => dot (A i) v * dot (A i) v).sum) = ((4 * h ⟨.E,n⟩ : Nat) : Int))
    (hw : Chain.Spread (refl A) rho n b) (hb : b ∣ fac (h ⟨.E,n⟩)^2)
    (hlen : (rs ++ rs).length = degree ⟨.E,n⟩) (hrs : ∀ r ∈ rs, r.length = n)
    (hp : Prime q) (hq : h ⟨.E,n⟩ < q) : ¬ q ∣ mixed ⟨.E,n⟩ (squaredCoeff n rs) := by
  have hmin : 4 ≤ h ⟨.E,n⟩ := by simp only [h]; split <;> first | decide | split <;> decide
  have ho : ¬ q ∣ 2 := fun e => by have := Nat.le_of_dvd (by decide : 0 < 2) e; omega
  have nd : ¬ q ∣ 4 * h ⟨.E,n⟩ := by
    intro hdv
    rcases hp.2 _ _ hdv with e | e
    · have := Nat.le_of_dvd (by decide : 0 < 4) e
      omega
    · exact Nat.not_le_of_gt hq (Nat.le_of_dvd (by omega) e)
  have hn (L : List (V n)) (hl : L.Nodup) (he : ∀ x, x ∈ L ↔ Orbit (refl A) rho x) :
      ¬ q ∣ L.length := by
    intro e
    have hle := Chain.size (Weyl.r_twice hd.diag) hw hl he
    exact Nat.not_le_of_gt hq ((prime_fac_iff hp _).mp
      (prime_dvd_pow hp _ _ (Nat.dvd_trans (Nat.dvd_trans e hle) hb)))
  obtain ⟨R,r,s,⟨B⟩⟩ := exists_algebra n hp
  have nz := denominator_nonzero hd hq ho hp hn B
  intro hdiv
  refine Transfer.survives B hp nd hd.diag hs hd.signed_perm hc rs hr nz ?_
  apply eval_zero ⟨.E,n⟩ hp _ hlen _ hdiv
  · exact Transfer.nilpotent B hp (Transfer.original B) _ _
  · intro r hmem
    exact hrs r (or_self_iff.mp (List.mem_append.mp hmem))

def exceptionalRows (n : Nat) : Roots.Rows :=
  if n = 6 then Roots.positiveE6 else if n = 7 then Roots.positiveE7 else Roots.positiveE8

def rootCoeff (n : Nat) :=
  squaredCoeff n ((exceptionalRows n).map (List.map Int.toNat))

def rootGcd (n : Nat) :=
  Frame.frameGcd ⟨.E,n⟩ (rootCoeff n) (Frame.rows n (eCartan n))

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem root_support_E (n : Nat) (hn : Valid ⟨.E,n⟩) {q : Nat} (hp : Prime q) :
    q ∣ rootGcd n ↔ q ≤ h ⟨.E,n⟩ := by
  constructor
  · intro hdiv
    apply Nat.le_of_not_gt
    intro hq
    have hd := (e_good_prime n hn (rootCoeff n) hp hq).mp hdiv
    change n = 6 ∨ n = 7 ∨ n = 8 at hn
    rcases hn with rfl | rfl | rfl
    · exact torus_upper (Roots.positiveE6.map (List.map Int.toNat)) A6 rho6 den6
        symm6 reach6 sq6 (Chain.spread6 _) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) hp hq hd
    · exact torus_upper (Roots.positiveE7.map (List.map Int.toNat)) A7 rho7 den7
        symm7 reach7 sq7 (Chain.spread7 _) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) hp hq hd
    · exact torus_upper (Roots.positiveE8.map (List.map Int.toNat)) A8 rho8 den8
        symm8 reach8 sq8 (Chain.spread8 _) (by decide +kernel) (by decide +kernel)
        (by decide +kernel) hp hq hd
  · intro hl
    exact Nat.dvd_trans (mixed_lower ⟨.E,n⟩ hn (rootCoeff n) hp hl)
      (Frame.mixed_dvd_frameGcd ⟨.E,n⟩ _ _)

end Door21

namespace Door21
open Frame Roots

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

theorem cut_G2 : mixed ⟨.G,2⟩ (smallCoeff ⟨.G,2⟩) ∣ fac 6 ^ 32 :=
  two_entries ⟨.G,2⟩ _ small_g1 small_g2 rfl rfl rfl rfl 32 (by decide +kernel)

theorem cut_F4 : mixed ⟨.F,4⟩ (smallCoeff ⟨.F,4⟩) ∣ fac 12 ^ 32 :=
  two_entries ⟨.F,4⟩ _ small_f1 small_f2 rfl rfl rfl rfl 32 (by decide +kernel)

theorem actual_G2 {q : Nat} (hp : Prime q) :
    q ∣ frameGcd ⟨.G,2⟩ (smallCoeff ⟨.G,2⟩) (rows 2 cartanG2) ↔ q ≤ 6 := by
  rw [corootG_eq]
  exact ⟨fun hd => (prime_fac_iff hp 6).mp (prime_dvd_pow hp _ _ (Nat.dvd_trans hd cut_G2)),
    mixed_lower ⟨.G,2⟩ rfl _ hp⟩

theorem actual_F4 {q : Nat} (hp : Prime q) :
    q ∣ frameGcd ⟨.F,4⟩ (smallCoeff ⟨.F,4⟩) (rows 4 cartanF4) ↔ q ≤ 12 := by
  rw [corootF_eq]
  exact ⟨fun hd => (prime_fac_iff hp 12).mp (prime_dvd_pow hp _ _ (Nat.dvd_trans hd cut_F4)),
    mixed_lower ⟨.F,4⟩ rfl _ hp⟩

/-- The mixed generator on the full lattice. Classical types use the
sum congruence in the determinant coordinates. Exceptional types use the
Cartan rows in the fundamental coordinates of the squared root product. -/
def M (g : TypeId) (hg : Valid g) : Nat :=
  match g.fam with
  | .G => frameGcd ⟨.G,2⟩ (smallCoeff ⟨.G,2⟩) (rows 2 cartanG2)
  | .F => frameGcd ⟨.F,4⟩ (smallCoeff ⟨.F,4⟩) (rows 4 cartanF4)
  | .E => rootGcd g.n
  | _ => classicalGcd g hg

theorem forced_lattice (g : TypeId) (hg : Valid g) (c : List Nat → Int)
    {k : Nat} (B : Fin k → Frame.Vec g.n) : fac (h g) ∣ frameGcd g c B :=
  Nat.dvd_trans (height_forced g hg c) (mixed_dvd_frameGcd g c B)

theorem forced_M (g : TypeId) (hg : Valid g) : fac (h g) ∣ M g hg := by
  obtain ⟨f,n⟩ := g
  cases f with
  | A | B | C | D => exact forced_lattice _ hg _ _
  | G => change n = 2 at hg; subst n; exact forced_lattice ⟨.G,2⟩ rfl _ _
  | F => change n = 4 at hg; subst n; exact forced_lattice ⟨.F,4⟩ rfl _ _
  | E => exact forced_lattice ⟨.E,n⟩ hg _ _

theorem mixed_support (g : TypeId) (hg : Valid g) {q : Nat} (hp : Prime q) :
    q ∣ M g hg ↔ q ≤ h g := by
  obtain ⟨f,n⟩ := g
  cases f with
  | A | B | C | D => exact classical_lattice_support _ hg (by simp [Classical]) hp
  | G => exact actual_G2 hp
  | F => exact actual_F4 hp
  | E => exact root_support_E _ hg hp

theorem dual_support (g : TypeId) (hg : Valid g) {q : Nat} (hp : Prime q) :
    q ∣ M (dual g) (valid_dual g hg) ↔ q ∣ M g hg := by
  rw [mixed_support _ _ hp, mixed_support _ _ hp, h_dual]

theorem prime_collapse (g : TypeId) (hg : Valid g) {q : Nat} (hp : Prime q) :
    (q ∣ fixed g ↔ q ≤ g.n * h g) ∧ (q ∣ M g hg ↔ q ≤ h g) ∧
    (q ∣ fixed g ∧ ¬ q ∣ M g hg ↔ h g < q ∧ q ≤ g.n * h g) := by
  refine ⟨fixed_support g hg hp,mixed_support g hg hp,?_⟩
  rw [fixed_support g hg hp,mixed_support g hg hp,degree]
  omega

end Door21
