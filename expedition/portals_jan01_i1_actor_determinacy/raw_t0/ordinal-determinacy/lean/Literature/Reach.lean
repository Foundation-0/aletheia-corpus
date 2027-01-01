import Literature.Tags
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 2100000
open Boundary.ChoiceGame Stronger.Cone Companion Classical
variable {M N T W : Z} {p : ℕ → Z}
open Game
namespace CodesAD


/-- Reach a leaf by following edges. The least fixed point is an
internal intersection, so there is no external path assumption. -/
def step (B F i H x : Z) := i ∈ ev B x ∨ ∃ y ∈ ev F x, y ∈ H
def covers (D B F i H : Z) := ∀ x ∈ Cantor D, step B F i H x → x ∈ H
def sources (D B F i : Z) := (Cantor D).sep fun x =>
  ∀ H ∈ powers D (Cantor D), covers D B F i H → x ∈ H
def decode (D I B F x : Z) := I.sep fun i => x ∈ sources D B F i

theorem sources_fn (m : ModelsZF D) (b : B ∈ D) (f : F ∈ D) :
    Fn D (sources D B F) := by
  have c := cantor_mem m
  have p := m.power _ c
  unfold sources covers step
  model

theorem decode_fn (m : ModelsZF D) (o : I ∈ D) (b : B ∈ D) (f : F ∈ D) :
    Fn D (decode D I B F) := by
  have k := sources_fn m b f
  unfold decode
  generalize sources D B F = g at k ⊢
  model

theorem fixed (m : ModelsZF D) (b : B ∈ D) (f : F ∈ D) (r : i ∈ D) (h : x ∈ Cantor D) :
    x ∈ sources D B F i ↔ step B F i (sources D B F i) x := by
  let A := sources D B F i
  have c := cantor_mem m
  have o : A ∈ D := (sources_fn m b f).val r
  have closed : covers D B F i A := by
    intro z v e
    refine mem_sep.mpr ⟨v,fun H a l => l z v ?_⟩
    rcases e with u|⟨y,w,k⟩
    · exact .inl u
    exact .inr ⟨_,w,(mem_sep.mp k).2 H a l⟩
  refine ⟨?_,closed x h⟩
  intro y
  let T := (Cantor D).sep (step B F i A)
  have t : T ∈ powers D (Cantor D) := mem_powers.mpr
    ⟨Rel.sep m c (by unfold step; model),sep_subset⟩
  have q : covers D B F i T := by
    intro z v e
    apply mem_sep.mpr
    refine ⟨v,?_⟩
    rcases e with u|⟨j,w,k⟩
    · exact .inl u
    exact .inr ⟨_,w,closed j (mem_sep.mp k).1 (mem_sep.mp k).2⟩
  exact (mem_sep.mp ((mem_sep.mp y).2 _ t q)).2

theorem decode_iff (m : ModelsZF D) (o : I ∈ D) (b : B ∈ D) (f : F ∈ D)
    (r : i ∈ I) (h : x ∈ Cantor D) : i ∈ decode D I B F x ↔
      i ∈ ev B x ∨ ∃ y ∈ ev F x, i ∈ decode D I B F y := by
  simp only [decode,mem_sep,and_iff_right r]
  exact fixed m b f (m.trans _ o r) h


end CodesAD

end
end UniversalDet.Literature
