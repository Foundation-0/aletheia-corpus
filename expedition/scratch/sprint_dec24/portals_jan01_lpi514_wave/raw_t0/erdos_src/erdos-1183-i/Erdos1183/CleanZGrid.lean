import Erdos1183.CleanOpeningPass
import Erdos1183.CleanZQuote
import Erdos1183.CleanCatalog

/-!
The complete finite family for the supermask opening of an epoch.
Its synthetic prices read only the initial words and targets. Remote
histories affect the realized conditional demand but never the
synthetic price or any classification of fresh sites.
-/
namespace Erdos1183.Near.Opening
open Finset Law Schedule
open scoped Classical
noncomputable section

variable {Ω W M ι τ : Type*} {κ : ι → Type*} {J : ℕ}

structure Gate (Ω W M ι : Type*) (κ : ι → Type*) (J : ℕ) where
  size : ℕ
  height : ℕ
  R : ℝ
  scale : Scale J height size R
  key : Fin size → W
  main : Fin size → M
  parts : ℕ
  part : Fin size → Fin parts
  onto : Function.Surjective part
  double : Double part
  q : Fin parts → Finset ι
  mask : (∀ i, κ i) → Sites size
  read : ∀ i, Reads (q (part i)) (fun x => i ∈ mask x)
  sep : Separate univ q
  word : Ω → Word size
  target : Ω → Word size

theorem rate (J : ℕ) : Zrate J/2 ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (Zrate_pos _).le (by norm_num),by linarith only [Zrate_le J]⟩

namespace Gate
variable (a : Gate Ω W M ι κ J)

def bound := quota J a.height a.size a.R 0
def loss := excess a.R a.height
def risk := Real.exp (-Zrate J*a.size/32)
def freshFee := freshPrice a.size a.size a.loss 2 * a.risk

theorem positive : 1 ≤ (a.size:ℝ) := by
  have h := a.scale.length_lo
  have ht : 0 < 2*(a.size:ℝ) := lt_of_lt_of_le (by positivity) h
  exact_mod_cast (show 0 < a.size from Nat.cast_pos.mp (pos_of_mul_pos_right ht (by norm_num)))

theorem enough : 80*(a.bound:ℝ) ≤ Zrate J*a.size := a.scale.z_round

def row (x : Ω) : ZRow ι κ where
  length := a.size
  parts := a.parts
  key := a.part
  onto := a.onto
  double := a.double
  q := a.q
  mask := a.mask
  read := a.read
  sep := a.sep
  word := a.word x
  target := a.target x
  threshold := a.bound
  large := a.loss
  eligible := True

def quoteAt (x : Ω) :=
  quoteZ (rate J) a.part a.bound a.loss (a.word x) (a.target x)

theorem quote_nn (x : Ω) : 0 ≤ a.quoteAt x := quoteZ_nn _ _ _ _ _ _

theorem fallback (x : Ω) : a.quoteAt x ≤ a.risk :=
  quoteZ_short a.double a.enough _ _

end Gate

structure Grid (Ω τ W M ι : Type*) (κ : ι → Type*) [∀ i, Fintype (κ i)] (J : ℕ) where
  gate : τ → Gate Ω W M ι κ J
  names : τ → ℕ → Finset M
  law : Ω → ∀ i, Law (κ i)

namespace Grid
variable [∀ i, Fintype (κ i)] [Fintype ι] [DecidableEq ι]
  [DecidableEq W] [DecidableEq M] (v : Grid Ω τ W M ι κ J)

def stage (x : Ω) : Stage τ ι κ := ZRow.stage (v.law x) (fun j => (v.gate j).row x)
def hits (_ : Ω) (j : τ) : Finset W := univ.image (v.gate j).key

def stale (h : List τ) (j : τ) := univ.filter fun i =>
  (v.gate j).main i ∈ priorScope (fun _ k => v.names k (v.gate j).height) h

def fresh (h : List τ) (j : τ) :=
  Function.Injective (v.gate j).main ∧ (v.stale h j).card ≤ 2

def quoteAt (k : W) (j : τ) (x : Ω) :=
  if k ∈ v.hits x j then (v.gate j).quoteAt x else 0

def price (k : W) (h : List τ) (j : τ) :=
  if k ∈ univ.image (v.gate j).key then
    if v.fresh h j then (v.gate j).freshFee else (v.gate j).risk
  else 0

omit [Fintype ι] [DecidableEq ι] in
theorem price_nn (k : W) (h : List τ) (j : τ) : 0 ≤ v.price k h j := by
  unfold price
  split
  · split
    · exact mul_nonneg (freshPrice_nn (v.gate j).positive _ _ _) (Real.exp_pos _).le
    exact (Real.exp_pos _).le
  exact le_rfl

omit [Fintype ι] [DecidableEq ι] [DecidableEq M] in
theorem quote_nn (k : W) (j : τ) (x : Ω) : 0 ≤ v.quoteAt k j x := by
  unfold quoteAt
  split
  · exact (v.gate j).quote_nn x
  exact le_rfl

def marginals [Fintype Ω] (μ : Law Ω) :=
  ∀ x, 0 < μ.mass x → ∀ j, ((v.gate j).row x).Marginals (v.law x) (Zrate J)

variable {v} [Fintype Ω] {μ : Law Ω}

omit [DecidableEq M] in
theorem marginals.quote (h : v.marginals μ) (k : W) (j : τ) (x : Ω) (hx : 0 < μ.mass x) :
    Stage.anchored v.stage v.hits k j x ≤ v.quoteAt k j x := by
  unfold Stage.anchored quoteAt
  split
  · exact ((v.gate j).row x).replace (h x hx j) (rate J)
  exact le_rfl

end Grid
end
end Erdos1183.Near.Opening
