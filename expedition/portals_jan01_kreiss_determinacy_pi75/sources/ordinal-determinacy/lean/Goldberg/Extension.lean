import Goldberg.Words

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l E O M N : Z}

def RepresentsStep (A R H : Z) (f : Z → Z) (n b y : Z) :=
  y ∈ A ∧ pair b y ∈ R ∧ ∀ i ∈ n, ev (ev H b) i = f (pair H (pair i y))

def Pending (D A R H : Z) (f : Z → Z) (n : Z) :=
  ∀ x ∈ A, ∀ z ∈ Cantor D, ∃ y, RepresentsStep A R H f n (pair x z) y

def nextSignals (A R K H : Z) (f : Z → Z) (n b : Z) :=
  K.sep fun u => ∃ y ∈ A, RepresentsStep A R H f n b y ∧ f (pair H (pair n y)) = u

def advance (D A R K : Z) (f : Z → Z) (n H : Z) := graphOn (prod A (Cantor D)) fun b =>
  graphOn omegaZ fun i => if i = n then firstIn (nextSignals A R K H f n b) else ev (ev H b) i

variable {f : Z → Z}

theorem advance_fn (m : ModelsZF D) (a : A ∈ D) (r : R ∈ D) (d : K ∈ D)
    (h : Fn D f) : Fn D fun v => advance D A R K f (left v) (right v) := by
  have p := m.product a (cantor_mem m)
  have w := m.omega_mem
  have t : Fn D left := by unfold left; model
  have u : Fn D right := by unfold right; model
  unfold advance firstIn nextSignals RepresentsStep
  repeat' first | apply h.use | modelStep

theorem advance_agree (p : n ∈ omegaZ) :
    Progresses D A n H (advance D A R K f n H) := by
  intro x t y l i j
  have e := (show omegaZ.IsOrdinal from isOrdinal_toZFSet _).mem_trans j p
  have v : i ≠ n := by rintro rfl; exact mem_irrefl _ j
  rw [advance,ev_graph (pair_mem_prod.mpr ⟨t,l⟩),ev_graph e,ite_eq_right v]

theorem first_reply (o : K.IsOrdinal)
    (k : ∀ y ∈ A, f (pair H (pair n y)) ∈ K) (h : ∃ y, RepresentsStep A R H f n b y) :
    firstIn (nextSignals A R K H f n b) ∈ nextSignals A R K H f n b := by
  obtain ⟨y,v⟩ := h
  exact (Heights.minimum o sep_subset ⟨_,mem_sep.mpr ⟨k _ v.1,_,v.1,v,rfl⟩⟩).1

theorem advance_typed (m : ModelsZF D) (a : A ∈ D) (r : R ∈ D) (d : K ∈ D)
    (v : Fn D f) (p : n ∈ omegaZ) (o : K.IsOrdinal)
    (k : ∀ y ∈ A, f (pair H (pair n y)) ∈ K)
    (h : Assign D A K H) (u : Pending D A R H f n) :
    Assign D A K (advance D A R K f n H) := by
  have g := (advance_fn m a r d v).val (m.ordered (m.trans _ m.omega_mem p) h.1)
  simp only [left_pair,right_pair] at g
  refine ⟨g,?_⟩
  intro x j z t
  have w := m.ordered (m.trans _ a j) (mem_powers.mp t).1
  have y := (show Fn D (ev (advance D A R K f n H)) by model).val w
  apply stream.mpr
  refine ⟨y,?_⟩
  rw [advance,ev_graph (pair_mem_prod.mpr ⟨j,t⟩)]
  apply graph_fn
  intro i l
  split
  · exact sep_subset (first_reply o k (u _ j _ t))
  exact value (stream.mp (h.2 _ j _ t)).2 l

end
end VerificationMaster.Goldberg
