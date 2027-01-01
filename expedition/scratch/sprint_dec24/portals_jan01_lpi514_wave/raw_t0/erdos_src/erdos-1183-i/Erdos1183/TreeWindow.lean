import Erdos1183.TreeRows

/-! Reduce all numerical slice inputs to the one largest reciprocal.
Both AP lengths are chosen by this same profile. -/

namespace Erdos1183.Tree.Dyadic
open Finset Terminal Many
open scoped Classical

variable {Ω β : Type*} [Fintype Ω] [DecidableEq β]
    {μ : Law Ω} {key : ℕ → β} {S : Ω → Finset ℕ} {W : Finset ℕ}
    {n m B c d e e₀ h a p D k : ℕ}

theorem start_mono (B : ℕ) (h : c ≤ d) : sliceStart B c ≤ sliceStart B d :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)

theorem slice_mono (B : ℕ) (h : c ≤ d) : sliceBase B c ≤ sliceBase B d := by
  have hx : sliceRate B c ≤ sliceRate B d :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ h)
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (start_mono B h)) _)
  exact Nat.mul_le_mul hx (Nat.mul_le_mul_left _ hx)

namespace Profile
variable {F : Profile B} {X : Finset ℕ} {g : Local X m}

structure Suitable (F : Profile B) (g : Local X m) : Prop where
  ratio : g.B = B
  cap : g.cap ≤ 2^(units m F.c)
  slow : (g.j+1)^2*(gridLoss g.i g.D g.T+1)*sliceBase B F.R ≤ m
  depth : sliceStart B F.R ≤ g.j

theorem Suitable.ready (s : F.Suitable g) (hd : 0 < d) (hh : d ≤ F.R) :
    g.Ready d (units m d) := by
  refine ⟨hd,(Nat.le_succ _).trans (units_low hd _),?_,?_⟩
  · rw [s.ratio]
    exact (Nat.mul_le_mul_left _ (slice_mono _ hh)).trans s.slow
  · rw [s.ratio]
    exact (start_mono _ hh).trans s.depth

def Tests (F : Profile B) (n : ℕ) (X : Finset ℕ) : Prop :=
  let m := Nat.log 2 n
  Active.Starts X (threshold B F.X m) (block (units m F.c)) (Dyadic.ratio (units m F.Y)) ∧
  Active.Starts X (threshold B F.U m) (block (units m 144)) (Dyadic.ratio (units m F.G))

def window (hn : F.Large n) {g : Local X (Nat.log 2 n)}
    (s : F.Suitable g) (ht : F.Tests n X) : hn.params.Window X where
  g := g
  cap := s.cap
  fine := s.ready (d := F.X) F.positive.2.2.2.1 (by have := F.chain;omega)
  coarse := s.ready (d := F.U) F.positive.1 (by have := F.chain;omega)
  low := s.ready (d := F.R) F.positive.2.2.2.2.2.1 le_rfl
  test := by rw [s.ratio];exact ht.1
  test' := by rw [s.ratio];exact ht.2


def NoTiny (F : Profile B) (n e₀ : ℕ) (X : Finset ℕ) : Prop :=
  SmallFree X (threshold B F.X (Nat.log 2 n)) e₀ ∧
  SmallFree X (threshold B F.U (Nat.log 2 n)) e₀

structure Geometry (F : Profile B) (key : ℕ → β) (W : Finset ℕ) (n e₀ D : ℕ) : Prop where
  diameter : ∀ x ∈ W, ∀ y ∈ W, x ≤ y+n
  size : W.card ≤ n
  loads : Loads key W D
  slow : D ≤ 2^units (Nat.log 2 n) F.R
  rows : ∀ h ≤ 2*Nat.log 2 n, ∀ e, 0 < e → e₀ ≤ e →
    ∀ x, Terminal.row x e h ⊆ W → Loads key (Terminal.row x e h) 2

theorem risk_one (f : Geometry F key W n e₀ D)
    (hs : ∀ ω, S ω ⊆ W) (hμ : Exposure μ key W S)
    (hn : 0 < n) (hm : (k+4)*(Nat.log 2 n+1) ≤ 2^a)
    (hh : h ≤ 2*Nat.log 2 n) (h₁ : units (Nat.log 2 n) F.R ≤ p)
    (hr : Large.RowsFit h a p) :
    μ.P (Many.failure S e₀ h (block a) (Dyadic.ratio p)) * n^k ≤ 1 :=
  polynomial hn f.size (μ.P_nn _) hm
    (many_risk f.diameter f.loads (f.rows h hh) hr.low hr.high
      (f.slow.trans (two_mono h₁)) hr.room hs hμ)

theorem risk_both (hn : F.Large n) (hB : 0 < B) (f : Geometry F key W n e₀ D)
    (hs : ∀ ω, S ω ⊆ W) (hμ : Exposure μ key W S)
    (hk : (k+4)*F.c*F.c ≤ Nat.log 2 n) :
    μ.P {ω | F.NoTiny n e₀ (S ω) ∧ ¬ F.Tests n (S ω)} * n^k ≤ 2 := by
  let m := Nat.log 2 n
  let A := Many.failure S e₀ (threshold B F.X m) (block (units m F.c)) (Dyadic.ratio (units m F.Y))
  let C := Many.failure S e₀ (threshold B F.U m) (block (units m 144)) (Dyadic.ratio (units m F.G))
  let T := {ω | F.NoTiny n e₀ (S ω) ∧ ¬ F.Tests n (S ω)}
  have hm := hn.margin hk
  have h₁ := hn.params.reserve
  have h₂ := hn.params.scales.powers
  have ha : μ.P A * n^k ≤ 1 :=
    risk_one f hs hμ hn.1 hm (threshold_upper _ _ _)
      (show hn.params.r ≤ hn.params.p by omega) (hn.fine_rows hB)
  have hc : μ.P C * n^k ≤ 1 :=
    risk_one f hs hμ hn.1 (hm.trans (two_mono (show hn.params.a ≤ hn.params.u by omega)))
      (threshold_upper _ _ _) (show hn.params.r ≤ hn.params.b by omega) (hn.coarse_rows hB)
  have ht : μ.P T ≤ μ.P A + μ.P C := by
    rw [← μ.P_split T A]
    rw [add_comm]
    refine add_le_add (μ.P_mono Set.inter_subset_right) (μ.P_mono ?_)
    rintro ω ⟨⟨h₀,ht⟩,hA⟩
    exact ⟨h₀.2,fun hC => hA ⟨h₀.1,fun h => ht ⟨h,hC⟩⟩⟩
  refine (mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ n^k)).trans ?_
  rw [add_mul]
  linarith only [ha,hc]

end Profile
end Erdos1183.Tree.Dyadic


