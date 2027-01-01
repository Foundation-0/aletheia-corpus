import V3Reflection.Programs
namespace V3Reflection
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open UniversalDet.OrdinalDefinition CanonicalContinuum.Definition
open CanonicalContinuum CanonicalContinuum.Labels
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "W₀" => omegaZ
local notation "Ω₀" => Ordinal.omega0
local notation "T₀" => Fixed M x

open UniversalDet.Stronger.Cone UniversalDet.Boundary UniversalDet.Boundary.Machine
open UniversalDet.Measure

structure Ideal (M I : Z) : Prop where
  mem : I ∈ M
  sub : I ⊆ reals M
  nonempty : I.Nonempty
  down : ∀ ⦃x y⦄, x ∈ I → Computes x y → y ∈ I
  direct : ∀ ⦃x y⦄, x ∈ I → y ∈ I → ∃ z ∈ I, Computes z x ∧ Computes z y

def Succeeds (I A : Z) (i : Seat) (p : Stream) :=
  ∀ z : Stream, playZ (track (other i) z) ∈ I → Follows i (policy p) z →
    Companion.Outcome i A (playZ z)
def Settled (I A : Z) :=
  ∃ i, ∃ p : Stream, playZ p ∈ I ∧ Succeeds I A i p

def WinningIdeal (M I : Z) :=
  ∀ A, IsPayoff M W₀ A → OD M A → Settled I A

theorem Ideal.zip (h : Ideal M I) {p q : Stream} (a : playZ p ∈ I) (b : playZ q ∈ I) :
    playZ (zipped p q) ∈ I := by
  obtain ⟨r,k,u,v⟩ := h.direct a b
  exact h.down k (computes_zip u v)

theorem Ideal.outcome (h : Ideal M I) {i : Seat} {p z : Stream} (a : playZ p ∈ I)
    (b : playZ (track (other i) z) ∈ I) (d : Follows i (policy p) z) : playZ z ∈ I := by
  obtain ⟨r,k,u,v⟩ := h.direct a b
  obtain ⟨r,_,rfl⟩ := as_play (h.sub k)
  exact h.down k (outcome_rec d u v)

theorem Ideal.record (h : Ideal M I) {i : Seat} {p q u z : Stream}
    (a : playZ p ∈ I) (b : playZ q ∈ I) (c : playZ u ∈ I)
    (d : Runs i (policy p) (sendPair q) u z) : playZ z ∈ I := by
  have w : track (other i) z = zipped u q := funext d.2
  exact h.outcome a (w.symm ▸ h.zip c b) d.1

theorem Ideal.enacted (h : Ideal M I) (i : Seat) {p q : Stream}
    (a : playZ p ∈ I) (b : playZ q ∈ I) : playZ (enact i p q) ∈ I := by
  obtain ⟨r,k,u,v⟩ := h.direct a b
  obtain ⟨r,_,rfl⟩ := as_play (h.sub k)
  exact h.down k (enact_rec i u v)

theorem Ideal.diagonal {p u : Stream} (i : Seat) (a : Computes (playZ u) (playZ p)) :
    ∃ z : Stream, Follows i (policy p) z ∧ track (other i) z = u ∧
      Computes (playZ u) (playZ z) ∧ Computes (playZ z) (playZ u) := by
  obtain ⟨z,h,d⟩ := external_run i p (fun _ v => v) u
  have t : track (other i) z = u := funext d
  exact ⟨z,h,t,outcome_rec h a (t.symm ▸ (show Computes (playZ u) (playZ u) from
    ⟨_,_,rfl,rfl,TuringReducible.refl _⟩)),t ▸ track_le (other i) z⟩

theorem real_ideal (m : ModelsZF M) : Ideal M (reals M) := by
  have r : Fn M (fun _ => natZ 0) := Tm.const (natZ_mem m _)
  have c : playZ (fun _ => digit 0) = graphOn W₀ (fun _ => natZ 0) := by
    ext z
    rw [mem_graphOn]
    constructor
    · intro h
      obtain ⟨n,rfl⟩ := mem_range.mp h
      exact ⟨_,natZ_in_omega n,rfl⟩
    rintro ⟨i,h,rfl⟩
    obtain ⟨n,rfl⟩ := omegaZ_cases h
    exact (at_nat _ _).mpr rfl
  refine ⟨sequences_in m m.omega_mem,fun _ h => h,⟨_,(play_mem _).mpr (c.symm ▸
    graph_mem (q := fun _ => natZ 0) m m.omega_mem r)⟩,?_,fun _ _ i j => join m i j⟩
  intro x y h d
  obtain ⟨p,q,rfl,rfl,a⟩ := d
  exact (play_mem _).mpr (computed_mem m (word.mp h).1 ⟨p,q,rfl,rfl,a⟩)

def lower (M x : Z) := (reals M).sep (Computes x)

theorem lower_iff (m : ModelsZF M) (i : x ∈ reals M) :
    y ∈ lower M x ↔ Computes x y :=
  ⟨fun h => (mem_sep.mp h).2,fun h => mem_sep.mpr ⟨(real_ideal m).down i h,h⟩⟩

theorem lower_same (m : ModelsZF M) (d : ModelsZF D) (i : x ∈ reals M) (j : x ∈ reals D) :
    lower M x = lower D x := by
  ext y
  rw [lower_iff m i,lower_iff d j]

theorem lower_mem (m : ModelsZF M) (i : x ∈ reals M) : lower M x ∈ M := by
  let v := ![W₀,numTable M,x]
  have d := (reduction_code (some 0) (some 1) (some 2) none).sep m (real_ideal m).mem v
    (by intro j;fin_cases j;exact m.omega_mem;exact Boundary.table_mem m;exact (word.mp i).1)
  have e : lower M x = (reals M).sep (Reduction M W₀ (numTable M) x) := by
    ext y
    rw [lower,mem_sep,mem_sep]
    exact and_congr_right fun j => (reduced m i j).symm
  exact e.symm ▸ d

theorem lower_ideal (m : ModelsZF M) (i : x ∈ reals M) : Ideal M (lower M x) := by
  have a := (lower_iff m i).mpr (Computes.refl i)
  refine ⟨lower_mem m i,sep_subset,⟨_,a⟩,?_,?_⟩
  · exact fun _ _ h d => (lower_iff m i).mpr (((lower_iff m i).mp h).trans d)
  exact fun _ _ h k => ⟨_,a,(lower_iff m i).mp h,(lower_iff m i).mp k⟩

end
end V3Reflection
