import Revised.Extras.Extend

/-! Referee elimination with a countable opponent alphabet B inside a
possibly uncountable ambient alphabet X. The transcript is internal
for every internal play by the ordinary strategy against moves in B. -/
namespace UniversalDet.Revised.Extras
noncomputable section
open ZFSet Forcing Iteration TA Search.Code Search.Code.Small Companion Weak
variable {D X B C J A R : Z} {b : Seat}

theorem eliminate (m : ModelsZF D) (dc : DC D) (hx : X ∈ D)
    (hb : B ∈ CountableIn D X) (w : Program D X) (b : Seat) :
    ∃ s : Strategy (Letter X), strategyZ s ∈ D ∧
      ∀ x, playZ x ∈ D → Follows b s x → (∀ n, turn n ≠ b → (x n).val ∈ B) →
        ∃ r, playZ r ∈ D ∧ w.Transcript b x r := by
  obtain ⟨Y,_,H,hh,⟨start,av⟩,seed⟩ := Prepare.some_hull m dc
    (Prepare.both m dc (Prepare.referee m dc hx w) (Prepare.seed hx hb))
  let R := H ∩ w.state
  let J := H ∩ X
  have hr : R ∈ D := (countable_parts (trace_small m w.states hh)).1
  have hj : J ∈ D := (countable_parts (trace_small m hx hh)).1
  have rs : R ⊆ w.state := fun _ h => (mem_inter.mp h).2
  have sub : J ⊆ X := fun _ h => (mem_inter.mp h).2
  have sb : B ⊆ J := fun _ h => mem_inter.mpr ⟨seed h,(countable_parts hb).2 h⟩
  let v : Program D J := ⟨R,⟨_,start⟩,w.rule,hr,w.instructions,fun l r => by
    obtain ⟨z,h,a⟩ := av l _ r.property
    exact ⟨_,mem_sep.mpr ⟨h,a⟩⟩⟩
  have sq : prod R J ⊆ prod H H := by
    intro z h
    obtain ⟨_,a,_,c,rfl⟩ := mem_prod.mp h
    exact pair_mem_prod.mpr ⟨(mem_inter.mp a).1,(mem_inter.mp c).1⟩
  have small := square_small (Y := prod H H) m hh (fun _ h => h)
  obtain ⟨d⟩ := Boundary.countable_device m hj v
    (subset_count m small (m.product hr hj) sq (Y := prod R J) (fun _ h => h))
  obtain ⟨s,hs,range,same⟩ := extend_strategy m hx hj sub (d.strategy b)
    (d.strategy_mem m hj hr b)
  refine ⟨s,hs,?_⟩
  intro x xD fl legal
  have inside (n : ℕ) : (x n).val ∈ J := by
    by_cases t : turn n = b
    · rw [fl n t]
      exact range _
    exact sb (legal n t)
  let y : Play (Letter J) := fun n => ⟨_,inside n⟩
  have hist (i : ℕ) : posZ (prefixAt x i) = posZ (prefixAt y i) := by
    have e : prefixAt x i = (prefixAt y i).map (incl sub) := by
      simp only [prefixAt,List.map_ofFn]
      rfl
    rw [e,same_pos]
  have follow : Follows b (d.strategy b) y := by
    intro n h
    apply Subtype.ext
    change (x n).val = _
    rw [fl n h]
    exact same _ _ (hist n)
  let r := d.path b y
  have run : v.Transcript b y r := d.transcript y follow
  refine ⟨fun n => incl rs (r n),d.path_mem m hj hr b y xD,?_,?_⟩
  · exact Subtype.ext (congrArg (fun z : Letter v.state => z.val) run.1)
  intro n
  constructor
  · intro h
    have k := (run.2 n).1 h
    unfold Program.ask request at k ⊢
    rw [hist]
    exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨rs (r (n+1)).property,(x n).property⟩,
      (mem_sep.mp k).2⟩
  exact fun h => congrArg (incl rs) ((run.2 n).2 h)

theorem win_against (m : ModelsZF D) (dc : DC D) (hx : X ∈ D)
    (hb : B ∈ CountableIn D X) (a : Weak.Can D X A b) :
    ∃ s : Strategy (Letter X), strategyZ s ∈ D ∧
      ∀ x, playZ x ∈ D → Follows b s x → (∀ n, turn n ≠ b → (x n).val ∈ B) →
        Companion.Outcome b A (playZ x) := by
  obtain ⟨w,win⟩ := a
  obtain ⟨s,hs,e⟩ := eliminate m dc hx hb w b
  refine ⟨s,hs,?_⟩
  intro x h f l
  obtain ⟨r,a,c⟩ := e x h f l
  have t := win x h r a c
  cases b <;> exact t

end
end UniversalDet.Revised.Extras
