import Erdos1183.TerminalConicTest
import Erdos1183.TerminalRecipeNode

/-! The two deterministic tests that supply the incompatible-item
input to every dyadic band. The entropy allowance is shared between
the active cube exclusion and the shift count of the carried factor. -/

namespace Erdos1183.Terminal.Run.Recipe

open Finset Conic Growth Growth.Design Word _root_.Erdos1183.Tree Tree.Dyadic
open scoped Classical
noncomputable section

variable {P : Recipe} {i m e h K V C D E k : ℕ} {v : Kit h} {S X : Finset ℕ}

structure GridBudget (P : Recipe) (K V C D E k : ℕ) : Prop where
  columns : 0 < K
  stride : 0 < V
  long : 2^32*(K+1)^9 ≤ P.f
  step : ∀ b, 0 < b → b ≤ C → b ∣ P.Q
  margin : P.Q*P.Q*(P.f/2) ≤ V*P.h
  room : P.cap < (P.f-P.f/2)*(C+1)
  count : (D+E+1)*(V*K) ≤ P.p+1
  cube : ProductBound 2 (P.p+1) k D

structure GridTests {γ : Type*} (P : Recipe) (i K V : ℕ) (key : ℤ → γ) (S : Finset ℕ) : Prop where
  thin : ∀ d, (P.plan i).Allowed d → GridThin key S d P.f K
  cap : ∀ d, (P.plan i).Allowed d → ∀ b t, b ≤ max K V → b*t = d → RowBound S t P.cap

theorem GridTests.sub {γ : Type*} {key : ℤ → γ}
    (ht : P.GridTests i K V key S) (hx : X ⊆ S) : P.GridTests i K V key X :=
  ⟨fun d hd => (ht.thin d hd).sub hx,fun d hd b t hb he _ _ hy =>
    ht.cap d hd b t hb he (hy.trans hx)⟩

theorem Valid.broad (H : P.Valid) : Broad P.f P.F ((P.F^200:ℕ):ℤ) := by
  refine ⟨H.bits,?_,?_⟩
  · have := H.flat; have := H.room; have := H.cap; have := H.bits; omega
  exact_mod_cast P.power (by decide : 32 ≤ 200)

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α] {wt : α → ℕ}

theorem Valid.grid (H : P.Valid) (hb : P.GridBudget K V C D E k)
    (hm : Reach e (P.F^200))
    (ht : P.GridTests i K V (v.book.W m e) S)
    (he : SparseAnti wt (P.p+1) (D+E))
    {a : ℕ} (hs : ∀ I, IsIdeal I → a+weight wt I ∈ S) :
    ∀ d, (P.plan i).Allowed d → AntichainBound wt d P.Q P.h P.f P.p := by
  intro d hd
  have hR : v.book.Ready m e (P.F^200) (P.F^48) :=
    v.ready _ (Nat.pow_pos P.positive) (H.twice.trans (Nat.le_self_pow (by decide) _))
      hm ((P.power (by decide : 48 ≤ 200)).trans hm)
  have hg := (ht.thin d hd).strip H.broad hR.frame hb.long hd.1 (ht.cap d hd) hb.room
  exact he.bound hs hg hb.columns hb.stride hb.step hb.margin hb.count

variable {Q : Node α} {w : ℕ → Bool} {b : Bool} {N : ℕ}

theorem GridBudget.entropy (hb : P.GridBudget K V C D E k)
    (hw : ∀ x, 0 < wt x) (hs : Q.Feasible wt w b N)
    (hc : CubeFree (colour w b Q.base (Q.length wt)) k)
    (ht : (Q.shifts wt).card ≤ 2^E) :
    SparseAnti (combined (Q.subwt wt) (Q.carrywt wt)) (P.p+1) (D+E) := by
  have hl := SparseAnti.of_cube hc hb.cube (Q.subwt_pos hw) (hit hs)
  refine hl.combine (SparseAnti.of_shifts (a:=0) ht ?_)
  intro I hi
  rw [zero_add]
  exact Node.carry_mem I hi

theorem Valid.directions (H : P.Valid) (hb : P.GridBudget K V C D E k)
    (hm : Reach e (P.F^200)) (ht : P.GridTests i K V (v.book.W m e) S)
    (hx : Q.places wt ⊆ S)
    (hw : ∀ x, 0 < wt x) (hs : Q.Feasible wt w b N)
    (hc : CubeFree (colour w b Q.base (Q.length wt)) k)
    (hu : (Q.shifts wt).card ≤ 2^E) :
    ∀ d, (P.plan i).Allowed d →
      AntichainBound (combined (Q.subwt wt) (Q.carrywt wt)) d P.Q P.h P.f P.p :=
  H.grid hb hm (ht.sub hx) (hb.entropy hw hs hc hu) (Q.combined wt)

end
end Erdos1183.Terminal.Run.Recipe
