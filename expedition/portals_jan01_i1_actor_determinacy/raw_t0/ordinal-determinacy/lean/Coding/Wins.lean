import Coding.Plays
import Coding.Pairing

namespace VerificationMaster.Coding
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Classical
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 2100000


open Companion Boundary.ChoiceGame
variable {r : Seat} {ι : Type} {W : Z} {σ : Strat}

def Run (r : Seat) (D W F x : Z) :=
  IsFunc W W x ∧ ∀ j ∈ W, (∃ i ∈ W, TurnIndex r D W i j) →
    ∃ h ∈ D, IsFunc j W h ∧ (∀ z ∈ h, z ∈ x) ∧ ∃ v ∈ W, pair j v ∈ x ∧ pair h v ∈ F

theorem run_code (r : Seat) (w f x : ι) :
    Expressible (fun D v => Run r D (v w) (v f) (v x)) := by
  cases r <;> firstOrder

theorem history_eq (h : IsFunc omegaZ omegaZ x) (e : i ∈ omegaZ)
    (f : IsFunc i omegaZ F) (s : F ⊆ x) : F = graphOn i (ev x) := by
  have sub : i ⊆ omegaZ := fun _ a =>
    (show omegaZ.IsOrdinal from isOrdinal_toZFSet _).mem_trans a e
  apply graph_ext f (graph_fn (fun _ b => value h (sub b)))
  intro j a
  rw [ev_graph a]
  exact (ev_eq (isFunc_iff.mp h).2.1 (s (entry f a))).symm

theorem run_iff (m : ModelsZF D) (e : x ∈ D) :
    Run r D omegaZ (strategyZ σ) x ↔ x ∈ replies D r σ := by
  rw [replies,mem_sep]
  constructor
  · rintro ⟨p,u⟩
    refine ⟨Game.play_mem e p,?_⟩
    intro j hj
    have k := (mem_sep.mp hj).1
    obtain ⟨F,_,f,s,v,_,b,a⟩ := u _ k ((on_turn m k).mpr hj)
    rwa [← history_eq p k f (fun _ z => s _ z),ev_eq (isFunc_iff.mp p).2.1 b]
  rintro ⟨p,u⟩
  have h := Game.play_fn p
  refine ⟨h,?_⟩
  intro j a b
  have s : j ⊆ omegaZ := fun _ g =>
    (show omegaZ.IsOrdinal from isOrdinal_toZFSet _).mem_trans g a
  refine ⟨_,graph_mem m (m.trans _ m.omega_mem a) (q := ev x) (by model),
    graph_fn (fun _ g => value h (s g)),?_,_,value h a,entry h a,u _ ((on_turn m a).mp b)⟩
  intro z hz
  obtain ⟨i,k,rfl⟩ := mem_graphOn.mp hz
  exact entry h (s k)

def Verdict (r : Seat) (A B y z : Z) :=
  match r with
  | .first => (y ∈ A ↔ z ∈ B)
  | .second => ¬(y ∈ B ↔ z ∈ A)

def Win (r : Seat) (D W A B : Z) :=
  ∃ P ∈ D, Board D W P ∧ ∃ F ∈ D, IsFunc P W F ∧
    ∀ x ∈ D, Run r D W F x → ∀ y ∈ D, ∀ z ∈ D,
      Reads .first D W x y → Reads .second D W x z → Verdict r A B y z

theorem win_code (r : Seat) (w a b : ι) :
    Expressible (fun D v => Win r D (v w) (v a) (v b)) := by
  cases r <;> firstOrder

theorem win_iff (m : ModelsZF D) :
    Win r D omegaZ A B ↔ ∃ σ : Strat, strategyZ σ ∈ D ∧
      ∀ x ∈ replies D r σ, Verdict r A B (side .first x) (side .second x) := by
  constructor
  · rintro ⟨P,h,p,F,b,f,q⟩
    obtain rfl := (board_iff m h).mp p
    obtain ⟨σ,rfl⟩ := graph_strategy m f
    refine ⟨_,b,?_⟩
    intro x e
    have old := Game.play_old (seq e)
    have g := Game.play_fn (seq e)
    exact q _ old ((run_iff m old).mpr e)
      _ (mem_powers.mp (side_real m .first old)).1
      _ (mem_powers.mp (side_real m .second old)).1
      ((reads_iff m g).mpr rfl) ((reads_iff m g).mpr rfl)
  rintro ⟨σ,h,p⟩
  have k := positions_in m m.omega_mem
  refine ⟨_,k,(board_iff m k).mpr rfl,_,h,strategy_graph m σ,?_⟩
  intro x e q y _ z _ t l
  rw [(reads_iff m q.1).mp t,(reads_iff m q.1).mp l]
  exact p _ ((run_iff m e).mp q)

end
end VerificationMaster.Coding
