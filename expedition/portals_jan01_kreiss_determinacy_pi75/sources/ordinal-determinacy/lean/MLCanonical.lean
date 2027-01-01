import MLRow

/-! Every transported graph appears literally as a canonical row.
    The reservoir bound is needed only for individual values. -/
namespace UniversalDet.MitchellChoice.Relabel
noncomputable section
open ZFSet Forcing Iteration TA Search.Code Row
variable {M P R g p x y t A U N L F X : Z} {γ δ : Ord}
variable (c : Context M P R γ δ) (hu : U ∈ M)
    (top : IsTop P R t) (res : Reservoir M P R t δ.toZFSet U)
    (f : Flip M P R A) (hl : L ∈ M)
    (d : Canonical M P R γ.toZFSet δ.toZFSet U L)
local notation "𝓡" => rolled M P R γ.toZFSet δ.toZFSet U A L
include c hu top res f hl d

theorem active_roll (gen : Generic M P R g) :
    Active 𝓡 g x y ↔ Active L (Iteration.pull P A g) x y := by
  constructor
  · rintro ⟨p,hp,w,h,rfl⟩
    exact ((triple_roll c hu f hl d.1).mp h).2.2.2 _ gen hp
  intro h
  have b := c.base
  have m := b.model
  have k := d.valid c hu hl (f.generic _ gen)
  have bd := Frame.value_bounded (x := x) (y := y) (k.2.1 h)
  obtain ⟨hx,hy⟩ := pair_mem_prod.mp bd
  rw [f.same b gen] at hy
  obtain ⟨v,hv,ev⟩ := res.covers b top gen c.high hu hy
  obtain ⟨l,z,dep⟩ := d.1.name m hl
  have w := ((act_recursive m f.inside).total z).1
  have a := m.trans _ (m.product c.row c.high) hx
  have names : InModel M ![check t x,v,act A l] := by
    intro i; fin_cases i
    · exact check_mem m (b.point top.1) a
    · exact m.trans _ hu hv
    exact w
  have u := (linked (x := x) (y := v) b f.bound z hl dep d.1 f.inside (top.member gen)).mpr
    (ev.symm ▸ h)
  obtain ⟨p,hp,q⟩ := (b.truth gen (.link 0 1 2) _ names).mp u
  refine ⟨p,hp,v,(triple_roll c hu f hl d.1).mpr ⟨gen.cond _ hp,hx,hv,?_⟩,ev⟩
  intro H e r
  exact (linked b f.bound z hl dep d.1 f.inside (top.member e)).mp
    (b.sound e r _ _ names q)

theorem active_eq (gen : Generic M P R g) :
    active 𝓡 g = active L (Iteration.pull P A g) :=
  Set.ext fun _ => active_roll c hu top res f hl d gen

theorem roll_valid (gen : Generic M P R g) : Valid M γ δ 𝓡 g := by
  have h := d.valid c hu hl (f.generic _ gen)
  unfold Valid at h ⊢
  rw [f.same c.base gen] at h
  rw [active_eq c hu top res f hl d gen]
  exact h

theorem canonical_roll : Canonical M P R γ.toZFSet δ.toZFSet U 𝓡 := by
  have n := roll_mem c hu f.inside hl
  have ty : Typed P (slot γ δ) U 𝓡 := by unfold rolled Typed; exact sep_subset
  refine ⟨ty,(norm_iff c.base.model (space_mem c hu) n).mpr
    (typed_ext ty normal_typed ?_)⟩
  intro p x y
  rw [triple_roll c hu f hl d.1,normal_iff c hu n ty]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h g w a
    exact ⟨roll_valid c hu top res f hl d w,(active_roll c hu top res f hl d w).mpr (h _ w a)⟩
  intro h g w a
  exact (active_roll c hu top res f hl d w).mp (h _ w a).2

omit top res f hl d in
theorem canonical_ext (l : L ∈ M) (k : F ∈ M) (u : Canonical M P R γ.toZFSet δ.toZFSet U L)
    (v : Canonical M P R γ.toZFSet δ.toZFSet U F)
    (e : ∀ g, Generic M P R g → active L g = active F g) : L = F := by
  apply typed_ext u.1 v.1
  intro p x y
  have eq := (norm_iff c.base.model (space_mem c hu) l).mp u.2
  have eq' := (norm_iff c.base.model (space_mem c hu) k).mp v.2
  rw [eq,eq',normal_iff c hu l u.1,normal_iff c hu k v.1]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h g w a
    exact ⟨v.valid c hu k w,show (x,val g y) ∈ active F g from e g w ▸ (show
      (x,val g y) ∈ active L g from (h g w a).2)⟩
  intro h g w a
  exact ⟨u.valid c hu l w,show (x,val g y) ∈ active L g from (e g w).symm ▸ (show
    (x,val g y) ∈ active F g from (h g w a).2)⟩

theorem roll_empty (e : L = ∅) : 𝓡 = ∅ := by
  refine canonical_ext c hu (roll_mem c hu f.inside hl) c.base.model.empty
    (canonical_roll c hu top res f hl d) (canonical_empty c hu) ?_
  intro g w
  rw [active_eq c hu top res f hl d w,e]
  ext u
  simp [active,Active]

#print axioms canonical_roll
#print axioms canonical_ext
#print axioms roll_empty
end
end UniversalDet.MitchellChoice.Relabel
