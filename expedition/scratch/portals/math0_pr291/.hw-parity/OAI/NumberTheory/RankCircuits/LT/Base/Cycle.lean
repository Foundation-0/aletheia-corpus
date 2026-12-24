/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.LT.Base.Good
public import OAI.NumberTheory.RankCircuits.LT.Base.Rift
public import OAI.NumberTheory.RankCircuits.XL.North.Current

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
variable {p : Nat.Primes}


namespace Good
variable (h : Good K p)
include h

lemma frob_power (g : GLoc p) : ∃ n : ℕ, ∀ a : Emb K, loc p (frob p) ^ n • a = loc p g • a := by
  let φ := (MulAction.toPermHom GQ (Emb K)).comp (loc p)
  let H := (Subgroup.zpowers (φ (frob p))).comap φ
  have hc : IsClosed (H : Set (GLoc p)) := by
    refine isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun x hx => ?_)
    filter_upwards [eventually_all.mpr fun a : Emb K =>
      ((continuous_loc p).tendsto x).eventually (a.eventually_smul _)] with y hy
    change φ y ∉ Subgroup.zpowers _
    rw [show φ y = φ x from Equiv.ext hy]
    exact hx
  have hi : inertia p ≤ H := by
    intro x hx
    change φ x ∈ Subgroup.zpowers _
    rw [show φ x = 1 from Equiv.ext (h.fixed x hx)]
    exact one_mem _
  have hg : g ∈ H := by rw [(froben_frob p).generates H hc hi (Subgroup.mem_zpowers _)]; trivial
  obtain ⟨n,he⟩ := mem_powers_iff_mem_zpowers.mpr
    (show φ g ∈ Subgroup.zpowers (φ (frob p)) from hg)
  refine ⟨n,fun a => ?_⟩
  rw [← map_pow]
  change φ ((frob p)^n) a = φ g a
  rw [map_pow]
  exact DFunLike.congr_fun he a

lemma same {a b : Emb K} :
    Spot.of (some p) a = Spot.of (some p) b ↔ ∃ n : ℕ, loc p (frob p) ^ n • a = b := by
  rw [Spot.of_eq]
  constructor
  · rintro ⟨g,rfl⟩
    obtain ⟨n,e⟩ := h.frob_power g
    exact ⟨n,e a⟩
  · rintro ⟨n,rfl⟩
    exact ⟨frob p ^ n, by rw [map_pow]; rfl⟩

lemma period (a : Emb K) : MulAction.period (loc p (frob p)) a = (Spot.of (some p) a).deg := by
  let f := loc p (frob p)
  have hpos : 0 < MulAction.period f a :=
    Function.minimalPeriod_pos_of_mem_periodicPts
      (Function.Injective.mem_periodicPts (MulAction.injective f) a)
  have e : (Spot.of (some p) a).fiber =
      (Finset.range (MulAction.period f a)).image (fun n => f ^ n • a) := by
    ext b
    rw [Spot.mem_fiber, eq_comm, h.same, Finset.mem_image]
    constructor
    · rintro ⟨n,rfl⟩
      exact ⟨_, Finset.mem_range.mpr (Nat.mod_lt n hpos), MulAction.pow_mod_period_smul _⟩
    · rintro ⟨n,_,he⟩; exact ⟨n,he⟩
  rw [Spot.deg, e, Finset.card_image_iff.mpr _, Finset.card_range]
  simpa [smul_iterate, MulAction.period_eq_minimalPeriod] using Function.iterate_injOn_Iio_minimalPeriod (f:=fun a => f • a) (x:=a)

lemma fix_iff (a : Emb K) (m : ℕ) :
    loc p (frob p) ^ m • a = a ↔ (Spot.of (some p) a).deg ∣ m := by
  rw [MulAction.pow_smul_eq_iff_period_dvd, h.period]

lemma fix_deg (a : Emb K) : loc p (frob p) ^ (Spot.of (some p) a).deg • a = a :=
  (h.fix_iff _ _).mpr dvd_rfl

end Good

namespace Flight

variable (t : Flight K L) (good : Good L p) {v : Spot K (some p)} {w : Spot L (some p)}
include good

lemma split_iff_fix (b : Emb L) (h : Spot.of (some p) (b.comp t.i) = v) :
    t.Split v ↔ loc p (frob p) ^ v.deg • b = b := by
  rw [good.fix_iff, t.deg (v:=v) (by rwa [Spot.under_of]), stretch]
  split
  · simpa
  · rename_i hs
    simp only [hs, false_iff]
    exact Nat.not_dvd_of_pos_of_lt v.deg_pos (lt_mul_of_one_lt_right v.deg_pos t.prime.one_lt)
