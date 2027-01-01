import Boundary.ClubGames
import Boundary.Push
import Comparison.Controlled

/-!
Elementary consequences for measures in the introduction. The countable
list need not be a hull trace. The game convention takes the payoff to
be the winning set for I, so the explicit payoff for II to target S is
the union game on its relative complement.
-/
namespace UniversalDet.Revised.Measures
noncomputable section
open ZFSet Forcing Search.Code Search.Code.Small Measure TA Companion
variable {D X I H Y U S p a x : Z}

theorem least_point (m : ModelsZF D) (o : I.IsOrdinal) (u : IsMeasure D I U)
    (s : S ∈ CountableIn D (powers D I)) (closed : ∀ B ∈ S, I \ B ∈ S) :
    ∃! b, TA.Least I U S b ∧ ∀ B ∈ S, b ∈ B ↔ B ∈ U := by
  obtain ⟨b,h⟩ := least_exists m o u s
  refine ⟨b,⟨h,?_⟩,fun _ k => k.1.unique o h⟩
  intro B k
  refine ⟨fun t => ?_,h.2.1 _ k⟩
  exact (u.decides B ((countable_parts s).2 k)).resolve_right fun z =>
    (mem_sdiff.mp (h.2.1 _ (closed B k) z)).2 t

/-- No elementarity of the hull is needed to evaluate the point mass. -/
theorem point_answers (m : ModelsZF D) (hi : I ∈ D) (ha : a ∈ I) :
    IsMeasure D I (Boundary.point D I a) ∧
    ∀ B ∈ powers D I, B ∈ Boundary.point D I a ↔ a ∈ B :=
  ⟨Boundary.point_measure m hi ha,fun _ h => mem_sep.trans (and_iff_right h)⟩

/-- Even if the hull is not transitive, the common member of all
sets in the point mass is definable using the point mass alone. -/
theorem missing_point (m : ModelsZF D) (hi : I ∈ D) (ha : a ∈ I) (h : Hull H Y)
    (missing : a ∉ H) : Boundary.point D I a ∉ H := by
  intro present
  have one : ({a} : Z) ∈ Boundary.point D I a :=
    ((point_answers m hi ha).2 _ (mem_powers.mpr
      ⟨m.sing (m.trans _ hi ha),fun _ k => (mem_singleton.mp k).symm ▸ ha⟩)).mpr
      (mem_singleton.mpr rfl)
  have ay := h.trans _ (h.trans _ (h.sub present) one) (mem_singleton.mpr rfl)
  have f : Expressible (fun _ (v : Option (Fin 1) → Z) =>
      ∀ B ∈ v (some 0), v none ∈ B) := by firstOrder
  apply missing
  apply h.unique f ![Boundary.point D I a] (by intro i; fin_cases i; exact present) ay
  change ∀ y ∈ Y, (∀ B ∈ Boundary.point D I a, y ∈ B) ↔ y = a
  exact fun _ _ => ⟨fun z => mem_singleton.mp (z _ one),
    by rintro rfl B k; exact (mem_sep.mp k).2⟩

/-- A legal union play has an actual countable union in D. -/
def result (D X p : Z) := ⋃₀ (Control.values (CountableIn D X) p)

theorem result_small (m : ModelsZF D) (dc : DC D) (hx : X ∈ D)
    (hp : p ∈ sequences D (CountableIn D X)) :
    result D X p ∈ CountableIn D X :=
  union_small m dc hx (Control.values_small m (countable_in m hx) hp)

theorem mem_result :
    x ∈ result D X p ↔ ∃ n ∈ omegaZ, ∃ B ∈ CountableIn D X, pair n B ∈ p ∧ x ∈ B := by
  constructor
  · intro h
    obtain ⟨B,k,b⟩ := mem_sUnion.mp h
    obtain ⟨t,n,l,e⟩ := mem_sep.mp k
    exact ⟨n,l,B,t,e,b⟩
  rintro ⟨n,l,B,t,e,b⟩
  exact mem_sUnion.mpr ⟨B,mem_sep.mpr ⟨t,n,l,e⟩,b⟩

theorem play_test (m : ModelsZF D) (dc : DC D) (hx : X ∈ D) (s : S ⊆ CountableIn D X)
    (hp : p ∈ sequences D (CountableIn D X)) :
    p ∈ unionGame D X S ↔ result D X p ∈ S := by
  constructor
  · intro e
    obtain ⟨B,k,h⟩ := (mem_sep.mp e).2
    have eq : B = result D X p := by
      ext z
      by_cases t : z ∈ X
      · exact (h z t).trans mem_result.symm
      exact iff_of_false (fun a => t ((countable_parts (s k)).2 a))
        (fun a => t ((countable_parts (result_small m dc hx hp)).2 a))
    exact eq ▸ k
  exact fun e => mem_sep.mpr ⟨hp,_,e,fun _ _ => mem_result⟩

def against (D X S : Z) := unionGame D X (CountableIn D X \ S)

theorem second_outcome (m : ModelsZF D) (dc : DC D) (hx : X ∈ D)
    (hp : p ∈ sequences D (CountableIn D X)) :
    Weak.Outcome .second p (against D X S) ↔ result D X p ∈ S := by
  change p ∉ unionGame D X (CountableIn D X \ S) ↔ _
  rw [play_test m dc hx (fun _ h => (mem_sdiff.mp h).1) hp,mem_sdiff,
    and_iff_right (result_small m dc hx hp),not_not]

theorem second_target (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hx : X ∈ D) (hs : S ∈ powers D (CountableIn D X)) :
    IsPayoff D (CountableIn D X) (against D X S) ∧
    (S ∈ quasi D X ↔ Weak.Can D (CountableIn D X) (against D X S) .second) := by
  let C := CountableIn D X
  have hc := countable_in m hx
  have old := m.difference hc (mem_powers.mp hs).1
  have sub : C \ S ⊆ C := fun _ e => (mem_sdiff.mp e).1
  have pay := union_payoff m hx old
  refine ⟨pay,⟨fun h => ?_,?_⟩⟩
  · exact (ta _ hc ⟨_,empty_small m⟩ _ pay).resolve_left fun t =>
      (quasi_ultra m dc ta hx).measure.excludes h
        ((Boundary.quasi_games m dc ta hx (mem_powers.mpr ⟨old,sub⟩)).1.mpr t)
  rintro ⟨w,k⟩
  apply Prepare.large m hx hs
  apply (union_win m dc hx sub k).refine_of
  intro Y _ _ H t _ z
  exact Classical.byContradiction fun n => z (mem_sdiff.mpr ⟨trace_small m hx t,n⟩)

/-- The semantic characterization with II aiming at S, including
the empty alphabet X of the underlying countable subsets. -/
theorem second_iff (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hx : X ∈ D) (hs : S ∈ powers D (CountableIn D X)) :
    S ∈ quasi D X ↔ ∃ w : Weak.Program D (CountableIn D X),
      ∀ z : Play (Letter (CountableIn D X)), playZ z ∈ D →
      ∀ r : Play (Letter w.state), playZ r ∈ D →
        w.Transcript .second z r → result D X (playZ z) ∈ S := by
  rw [(second_target m dc ta hx hs).2]
  exact exists_congr fun _ => ⟨fun h z hz r hr t =>
    (second_outcome m dc hx (all_sequences z hz)).mp (h z hz r hr t),
    fun h z hz r hr t =>
      (second_outcome m dc hx (all_sequences z hz)).mpr (h z hz r hr t)⟩

/-- A single legal move containing x forces the outcome to contain x.
This implication needs neither determinacy nor any choice. -/
theorem first_suffices (z : Play (Letter (CountableIn D X))) (h : x ∈ (z 1).val) :
    x ∈ result D X (playZ z) ∧
    Weak.Outcome .second (playZ z) (against D X ((CountableIn D X).sep (fun s => x ∈ s))) := by
  have e : pair (natZ 1) (z 1).val ∈ playZ z := (seqZ_apply _ _ _).mpr rfl
  have hX := (countable_parts (z 1).property).2 h
  refine ⟨mem_result.mpr ⟨_,natZ_in_omega 1,_,(z 1).property,e,h⟩,?_⟩
  intro bad
  unfold against unionGame at bad
  obtain ⟨s,hs,p⟩ := (mem_sep.mp bad).2
  obtain ⟨c,n⟩ := mem_sdiff.mp hs
  exact n (mem_sep.mpr ⟨c,(p x hX).mpr ⟨_,natZ_in_omega 1,_,(z 1).property,e,h⟩⟩)

/-- A constant instruction is total even at histories off the play.
It exhibits a concrete first reply by II. -/
theorem singleton_reply (m : ModelsZF D) (hx : X ∈ D) (k : x ∈ X) :
    let C := CountableIn D X
    let S := C.sep (fun s => x ∈ s)
    S ∈ powers D C ∧ IsPayoff D C (against D X S) ∧
      ∃ w : Weak.Program D C,
        (∀ z r, w.Transcript .second z r → (z 1).val = ({x} : Z)) ∧
        w.Wins .second (against D X S) := by
  let C := CountableIn D X
  let S := C.sep (fun s => x ∈ s)
  let a : Z := {x}
  have hc : C ∈ D := countable_in m hx
  have sm : a ∈ C := adjoin_countable m hx (empty_small m) k
  have old := m.trans _ hx k
  have code : Expressible (fun _ (v : Option (Fin 1) → Z) => v (some 0) ∈ v none) :=
    Expressible.member _ _
  have hs : S ∈ D := code.sep m hc ![x] (by intro i; fin_cases i; exact old)
  let H := prod (prod (Positions D C) C) ({pair a a} : Z)
  have hh : H ∈ D :=
    m.product (m.product (positions_in m hc) hc) (m.sing (m.ordered (m.sing old) (m.sing old)))
  have total : ∀ (l : List (Letter C)) (r : Letter C),
      (Weak.request C C H (posZ l) r.val).Nonempty := by
    intro l r
    exact ⟨pair a a,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨sm,sm⟩,
      pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨position m hc l,r.property⟩,mem_singleton.mpr rfl⟩⟩⟩
  let w : Weak.Program D C := ⟨C,⟨a,sm⟩,H,hc,hh,total⟩
  have move : ∀ z r, w.Transcript .second z r → (z 1).val = a := by
    intro z r t
    have step := (t.2 1).1 (by decide)
    change pair (r (1+1)).val (z 1).val ∈ Weak.request C C H (posZ (prefixAt z 1)) (r 1).val at step
    unfold Weak.request at step
    have p : pair (r (1+1)).val (z 1).val ∈ ({pair a a} : Z) :=
      (pair_mem_prod.mp (mem_sep.mp step).2).2
    exact (pair_inj.mp (mem_singleton.mp p)).2
  refine ⟨mem_powers.mpr ⟨hs,sep_subset⟩,union_payoff m hx (m.difference hc hs),w,move,?_⟩
  intro z _ r _ t
  exact (first_suffices z (x := x) (by rw [move z r t]; exact mem_singleton.mpr rfl)).2

example (m : ModelsZF D) (o : I.IsOrdinal) (u : IsMeasure D I U)
    (s : S ∈ CountableIn D (powers D I)) (closed : ∀ B ∈ S, I \ B ∈ S) :
    ∃! b, (b ∈ I ∧ (∀ A ∈ S, A ∈ U → b ∈ A) ∧
      ∀ i ∈ b, ¬ (∀ A ∈ S, A ∈ U → i ∈ A)) ∧
      ∀ A ∈ S, b ∈ A ↔ A ∈ U :=
  least_point m o u s closed

example (m : ModelsZF D) (hi : I ∈ D) (ha : a ∈ I)
    (h : Hull H Y) (outside : a ∉ H) :
    (powers D I).sep (fun A => a ∈ A) ∉ H :=
  missing_point m hi ha h outside

example (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hx : X ∈ D) (hs : S ∈ powers D (CountableIn D X)) :
    let C := CountableIn D X
    IsPayoff D C (unionGame D X (C \ S)) ∧
    (S ∈ quasi D X ↔ Weak.Can D C (unionGame D X (C \ S)) .second) :=
  second_target m dc ta hx hs

example (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hx : X ∈ D) (hs : S ∈ powers D (CountableIn D X)) :
    S ∈ quasi D X ↔ ∃ w : Weak.Program D (CountableIn D X),
      ∀ z : Play (Letter (CountableIn D X)), playZ z ∈ D →
      ∀ r : Play (Letter w.state), playZ r ∈ D →
        w.Transcript .second z r →
          ⋃₀ ((CountableIn D X).sep (fun B => ∃ n ∈ omegaZ, pair n B ∈ playZ z)) ∈ S :=
  second_iff m dc ta hx hs

example (m : ModelsZF D) (hx : X ∈ D) (k : x ∈ X) :
    let C := CountableIn D X
    let S := C.sep (fun s => x ∈ s)
    S ∈ powers D C ∧ IsPayoff D C (unionGame D X (C \ S)) ∧
      ∃ w : Weak.Program D C,
        (∀ z r, w.Transcript .second z r → (z 1).val = ({x} : Z)) ∧
        w.Wins .second (unionGame D X (C \ S)) :=
  singleton_reply m hx k

end
end UniversalDet.Revised.Measures
