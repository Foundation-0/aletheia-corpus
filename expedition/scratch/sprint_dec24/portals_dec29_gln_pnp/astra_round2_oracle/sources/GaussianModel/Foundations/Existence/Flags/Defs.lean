import GaussianModel.Foundations.Nullstellensatz.Spins.Power
import GaussianModel.Foundations.Nullstellensatz.Shadow.Lattice
import GaussianModel.Foundations.Nullstellensatz.Shadow.Entropy
import GaussianModel.Foundations.Galois.Label.JointLabel

noncomputable section
namespace GaussianFoundations.Existence.Flags
open _root_.GaussianFoundations.Flag Galois MeasureTheory Set Filter Topology Equiv
open scoped ENNReal
export Nullstellensatz (RankOneConstantFlag img IsWeight IsState entropy times logMeanExp boltzmannNormalizedExp IsShadow shadowOf)
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {I Ω : Type*} {L : Lin}

def Bdd (y : Flag α) : Prop := ∃ a b, y.LawSupportedIn (Icc a b)

def flagExp (y : Flag α) : Flag α := y.comp _ (Nullstellensatz.Shadow.score_exp_min_sub (Classical.epsilon fun b => y.LawSupportedIn (Iic b)) 0)

def flagLog (y : Flag α) : Flag α :=
  y.comp _ (Nullstellensatz.Shadow.score_log_max (Real.exp_pos (Classical.epsilon fun a => y.LawSupportedIn (Ici (Real.exp a)))))

variable (α) in
@[ext] structure Op where
  toFun : α → α
  bot : toFun ⊥ = ⊥
  exc_le (A B) : exc (toFun A) (toFun B) ≤ exc A B

namespace Op
instance : CoeFun (Op α) fun _ => α → α := ⟨toFun⟩
attribute [simp] bot
variable (f : Op α) {A B : α}

@[gcongr] theorem mono (h : A ≤ B) : f A ≤ f B := excess_eq_zero₂.1 (((f.exc_le A B).trans_eq (excess_eq_zero₂.2 h)).antisymm (exc_nonneg ..))

theorem dist_le (A B : α) : dist (f A) (f B) ≤ dist A B := add_le_add (f.exc_le ..) (f.exc_le ..)

theorem rk_le (A : α) : rk (f A) ≤ rk A := by simpa using f.exc_le A ⊥

@[fun_prop] theorem continuous : Continuous f := (LipschitzWith.mk_one f.dist_le).continuous

end Op

open Classical in
def push (f : Op α) (y : Flag α) : Flag α := by
  refine ofSteps (fun t => if t ≤ 0 ∧ f ⊤ ≠ ⊤ then ⊤ else f (y t)) (.of_le (g := fun k => tails y k) (fun s t l => ?_)
    (summable_of_sum_range_le (c := ‖y‖ ^ 2) (fun _ => mul_nonneg (by positivity) (tails_nonneg ..)) fun n => ?_) ?_) fun t => tendsto_rk ?_
  · split_ifs <;> first | exact le_top | exact f.mono (y.antitone l) | grind
  · cases n; exacts [by simp, sum_tails_le ..]
  · filter_upwards [eventually_gt_atTop 0] with k p
    refine add_le_add (by simpa [p.ne'] using f.rk_le _) ?_
    dsimp only; split_ifs with h
    · simp [rk_le_top]
    · simpa [show f ⊤ = ⊤ by simpa using h, excess_of_ge₂] using f.exc_le ⊤ (y (-k))
  · have e : ∀ᶠ s in 𝓝[<] t, s ≤ 0 ↔ t ≤ 0 := (le_or_gt t 0).elim (fun h => eventually_nhdsWithin_of_forall (by grind))
      fun h => ((lt_mem_nhds h).filter_mono nhdsWithin_le_nhds).mono (by grind)
    split_ifs with h
    · exact tendsto_const_nhds.congr' (e.mono fun s e => by simp [e, h])
    · exact ((f.continuous.tendsto _).comp (y.tendsto_lt t)).congr' (e.mono fun s e => by simp only [e, h]; rfl)

def idem (A B X : α) : α := (X ⊔ B) ⊓ A

def cut [Ranked L] {T : Type*} [MeasurableSpace T] (u : Label L T) (V : Set T) : Op (L.Sub Unit) :=
  ⟨idem (u V) (u Vᶜ), by by_cases h : MeasurableSet V; exacts [by simpa [idem] using (u.isCompl h).symm.inf_eq_bot, by simp [idem, u.junk h]],
    fun _ _ => (excess_inf_right_le ..).trans (excess_sup_right_le ..)⟩

def fsum [CompleteSpace α] (s : Finset I) (y : I → Flag α) : Flag α := (s.toList.map y).sum

def fprod (s : Finset I) (y : I → Flag α) : Flag α := (s.toList.map y).foldr times (const 1)

section
variable [Sited L] [Complete L]

structure Spread (S : I → Set Site) (y : I → RankOneConstantFlag L) : Prop where
  disjoint : Pairwise fun i j => Disjoint (S i) (S j)
  «on» (i t) : On (S i) (y i t)

def total (π : I → Perm Site) (s : Finset I) (z : RankOneConstantFlag L) : RankOneConstantFlag L := fsum s fun i => img (perm (π i)) z

def power (π : I → Perm Site) (s : Finset I) (ζ : RankOneConstantFlag L) : RankOneConstantFlag L := fprod s fun i => img (perm (π i)) ζ

end

structure Gain (P : α → Prop) (θ : α → ℝ) (a b : ℝ) : Prop where
  lat : IsLat P
  bot : θ ⊥ = 0
  add_le {A B} : P A → P B → θ A + θ B ≤ θ (A ⊔ B) + θ (A ⊓ B)
  closed (c) : IsClosed {A | P A ∧ c ≤ θ A}
  le {A} : P A → θ A ≤ b * rk A
  ge {A} : P A → a * (rk (⊤ : α) - rk A) ≤ θ ⊤ - θ A

structure IsHeight (H : α → ℝ≥0∞) : Prop where
  bot : H ⊥ = 0
  top : H ⊤ = 0
  add_le (A B) : H (A ⊔ B) + H (A ⊓ B) ≤ H A + H B
  lower : LowerSemicontinuous H

def layer (H : α → ℝ≥0∞) (y : Flag α) : ℝ≥0∞ := ∫⁻ s in Ioi 0, H (y s)

def OnGrid (δ : ℝ) (y : Flag α) : Prop := y.LawSupportedIn (range fun n : ℕ => n * δ)

variable [MeasurableSpace Ω]

structure Random (y : Ω → Flag α) (a b : ℝ) : Prop where
  measurable : StronglyMeasurable y
  lawSupportedIn₂ (ω) : (y ω).LawSupportedIn (Icc a b)

def bary (μ : Measure Ω) (y : Ω → Flag α) : Flag α := shadowOf (fun _ => True) fun A => ∫ ω, (y ω).meanOn A ∂μ

variable [Tensor L] {ι : Type} [Finite ι]

structure Integral (u : Label L Ω) (S : Set Site) (y : Ω → Flag (L.Sub ι)) (Y : Flag (L.Sub ι)) : Prop where
  label : u.In (On S)
  «on» (ω s) : On Sᶜ (y ω s)
  bounded : ∃ a b, ∀ ω, (y ω).LawSupportedIn (Icc a b)
  step (s) : u.HasIntegral (y · s) (Y s)

def flagIntegral (u : Label L Ω) (y : Ω → Flag (L.Sub ι)) : Flag (L.Sub ι) := Classical.epsilon fun Y => ∀ s, u.integral (y · s) = Y s

end GaussianFoundations.Existence.Flags
