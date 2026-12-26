module
public import OAI.NumberTheory.BSD.RADCOM.ST.Transfer
import OAI.NumberTheory.BSD.RADCOM.ST.PNT
public import OAI.NumberTheory.RankCircuits.XL.Seed.Load
import all OAI.NumberTheory.Transcendence.Arith.Prime.Tauberian
open Real Filter Set Topology
open OAI.NumberTheory.RankCircuits DirSeries XL.Seed
open OAI.NumberTheory.Transcendence.Arith.Prime.PIT
open scoped Classical
namespace OAI.NumberTheory.BSD.RADCOM.Chebot
/-- Replace all higher powers at once. Their logarithmic derivative is
absolutely convergent in a neighborhood of the boundary. -/
private lemma prime_boundary {m : Nat.Primes → ℝ} {C : ℝ}
    (hw : Tauberian.Weight m C) (h : Score (fun p => ↑(m p)) 1) : Boundary m := by
  obtain ⟨E,hE,eq⟩ := h
  let A : Echo := ⟨fun q => if q.2 = 1 then ↑(m q.1) else 0, C, hw.c, fun q => by
    dsimp
    split
    · simpa [Real.norm_eq_abs, abs_of_nonneg (hw.nn _)] using hw.bound q.1
    · simpa using hw.c⟩
  have val (q : PP) : A q = if q.2 = 1 then ↑(m q.1) else 0 := rfl
  have ht : (E - A).Load 0 := Echo.load_small (eq.mono fun p hp => by rw [Echo.sub_apply, val, hp]; simp)
  have ha : A.Load 1 := by simpa using hE.sub ht
  obtain ⟨F,hF,hA⟩ := ha
  refine ⟨F,hF,fun s hs => ?_⟩
  rw [← hA s hs]
  have inj : Function.Injective (fun p : Nat.Primes => ((p,1) : PP)) :=
    fun _ _ e => congrArg Prod.fst e
  refine ((inj.hasSum_iff ?_).mpr (A.slope_hasSum hs)).congr_fun fun p => ?_
  · rintro ⟨p,k⟩ hk
    have hn : k ≠ 1 := fun he => hk ⟨p,by simp [he]⟩
    simp [val, hn]
  · simp [val, wt, ppn, PP.p, PP.k, PNT.logp, mul_assoc]

/-- Use the Tauberian estimate before removing the logarithmic weight.
After the change of variables the tilted interval sum is just a
difference of two weighted counting functions. -/
private lemma of_boundary {m : Nat.Primes → ℝ} {C : ℝ}
    (hw : Tauberian.Weight m C) (h : Boundary m) :
    ∀ ⦃a b : ℝ⦄, a < b →
      Tendsto (fun n ↦ ∑ p ∈ logWindow n (Ioc a b), exp (logPrime p - n) * (m p * pWeight p))
        atTop (𝓝 (exp b - exp a)) := by
  have part (b : ℝ) :
      Tendsto (fun n : ℝ => Tauberian.theta m (exp (b+n)) / exp n) atTop (𝓝 (exp b)) := by
    have ht := (hw.theta_tendsto h).comp (tendsto_exp_atTop.comp
      (tendsto_atTop_add_const_left _ b tendsto_id))
    simpa [Function.comp_def, exp_add, mul_div_mul_left, exp_ne_zero, ← mul_div_assoc]
      using ht.const_mul (exp b)
  intro a b hab
  refine ((part b).sub (part a)).congr fun n => ?_
  have mem (p : Nat.Primes) (t : ℝ) :
      p ∈ primes ⌊exp (t+n)⌋₊ ↔ logPrime p - n ≤ t := by
    rw [mem_primes, Nat.le_floor_iff (exp_pos _).le, sub_le_iff_le_add,
      logPrime, log_le_iff_le_exp (by exact_mod_cast p.prop.pos)]
  have win : logWindow n (Ioc a b) = primes ⌊exp (b+n)⌋₊ \ primes ⌊exp (a+n)⌋₊ := by
    ext p
    rw [mem_logWindow bddAbove_Ioc, mem_Ioc, Finset.mem_sdiff, mem, mem, not_le, and_comm]
  have sub : primes ⌊exp (a+n)⌋₊ ⊆ primes ⌊exp (b+n)⌋₊ :=
    fun p hp => (mem p b).mpr (((mem p a).mp hp).trans hab.le)
  rw [Tauberian.theta, Tauberian.theta, ← sub_div, ← Finset.sum_sdiff_eq_sub sub, ← win,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [exp_sub, exp_logPrime, pWeight, logPrime]
  have hp : (p.val : ℝ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  field_simp

/-- Convert the existing finite-quotient score to a logarithmic density. -/
public lemma of_score {G : Type} [Group G] [Fintype G]
    (f : Nat.Primes → G) (g : G)
    (h : Score (fun p => ∑ x, if x⁻¹ * f p * x = g then 1 else 0) 1) :
    LogDensity (hits f g) 1 := by
  let S := fun p => Finset.univ.filter fun x => x⁻¹ * f p * x = g
  let m := fun p => ((S p).card : ℝ)
  have hw : Tauberian.Weight m (Fintype.card G) :=
    ⟨fun _ => Nat.cast_nonneg _,fun p => Nat.cast_le.mpr (Finset.card_le_univ _),
      Nat.cast_nonneg _⟩
  have hm : Score (fun p => ↑(m p)) 1 := by
    refine h.congr (Eventually.of_forall fun p => ?_)
    simp [m,S]
  have he : hits f g = fun p => m p * pWeight p := by
    funext p
    rw [hits, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [he]
  exact logDensity_of_tilt (fun p => mul_nonneg (hw.nn p) (pWeight_pos p).le)
    (of_boundary hw (prime_boundary hw hm))
end OAI.NumberTheory.BSD.RADCOM.Chebot
