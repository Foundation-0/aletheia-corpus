import SmallRange.Choice

namespace VerificationMaster.SmallRange
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Foundations
variable {M D N I K A B S R X Y F G U u v s t a b z x y i j : Z} {κ α β : Ord} {ι : Type}
open Classical
set_option maxHeartbeats 1000000

def rows (M I K X : Z) := (powers M (prod I X)).sep fun F =>
  IsFunc I X F ∧ Few M K (im I (ev F))

def Below (U F G : Z) := AE U fun i => ev F i ∈ ev G i

def Same (U F G : Z) := AE U fun i => ev F i = ev G i

def edges (U S : Z) := (prod S S).sep fun z =>
  ∃ x ∈ S, ∃ y ∈ S, z = pair x y ∧ Below U y x

theorem edge (a : F ∈ S) (b : G ∈ S) : pair F G ∈ edges U S ↔ Below U G F := by
  rw [edges,mem_sep,and_iff_right (pair_mem_prod.mpr ⟨a,b⟩)]
  constructor
  · rintro ⟨_,_,_,_,e,t⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact t
  exact fun t => ⟨_,a,_,b,rfl,t⟩

theorem edges_mem (m : ModelsZF M) (a : U ∈ M) (b : S ∈ M) : edges U S ∈ M := by
  unfold edges Below
  apply Rel.sep m (m.product b b)
  model

theorem as_row (r : Rep M I K F) (l : ∀ i ∈ I, ev F i ∈ X) : F ∈ rows M I K X :=
  mem_sep.mpr ⟨mem_powers.mpr ⟨r.old,(r.into l).1⟩,r.into l,r.few⟩

theorem row_rep (m : ModelsZF M) (a : X ∈ M) (r : F ∈ rows M I K X) :
    Rep M I K F := by
  obtain ⟨h,g,f⟩ := mem_sep.mp r
  refine ⟨(mem_powers.mp h).1,⟨?_,g.2⟩,f⟩
  intro z b
  obtain ⟨_,k,_,j,rfl⟩ := mem_prod.mp (g.1 b)
  exact pair_mem_prod.mpr ⟨k,m.trans _ a j⟩

theorem row_at (r : F ∈ rows M I K X) (l : i ∈ I) : ev F i ∈ X :=
  value (mem_sep.mp r).2.1 l

theorem few_code (m : ModelsZF M) (k : K ∈ M) :
    Few M K (im I (ev F)) ↔ K = ∅ ∨
      ∃ b ∈ K, ∃ G ∈ M, ∀ i ∈ I, ∃ j ∈ b, ev G j = ev F i := by
  unfold Few
  apply or_congr_right
  constructor
  · rintro ⟨b,t,G,h,y,l⟩
    refine ⟨b,t,G,h,?_⟩
    intro i a
    obtain ⟨j,p,u⟩ := l _ (im_iff.mpr ⟨i,a,rfl⟩)
    exact ⟨_,p,ev_eq y u⟩
  rintro ⟨b,t,G,h,l⟩
  have a : Fn M (ev G) := by model
  refine ⟨b,t,_,graph_mem m (m.trans _ k t) a,?_,?_⟩
  · exact fun _ _ _ x y => (pair_graphOn.mp x).2.trans (pair_graphOn.mp y).2.symm
  intro y e
  obtain ⟨i,p,rfl⟩ := im_iff.mp e
  obtain ⟨j,q,z⟩ := l _ p
  exact ⟨_,q,pair_graphOn.mpr ⟨q,z.symm⟩⟩

theorem rows_mem (m : ModelsZF M) (i : I ∈ M) (k : K ∈ M) (x : X ∈ M) :
    rows M I K X ∈ M := by
  apply Rel.sep m (m.power _ (m.product i x))
  apply Rel.conj
  · apply Rel.func m <;> model
  have e := m.empty
  refine Rel.iff_of (P := fun v : Unit → Z => K = ∅ ∨
      ∃ b ∈ K, ∃ G ∈ M, ∀ i ∈ I, ∃ j ∈ b, ev G j = ev (v ()) i) ?_
    (fun _ _ => (few_code m k).symm)
  model

theorem Frame.founded (w : Frame M I K U) (S : Z) : Lift.Founded M S (edges U S) := by
  intro f p d
  have m := w.model
  let H := playZ f
  let P := fun n i => ev (ev H (insert n n)) i ∈ ev (ev H n) i
  have read' (n : ℕ) : ev H (natZ n) = (f n).val :=
    ev_eq (isFunc_iff.mp (play_isFunc f)).2.1 ((seqZ_apply _ _ _).mpr rfl)
  have eq (n : ℕ) : P (natZ n) = fun i => ev (f (n+1)).val i ∈ ev (f n).val i := by
    unfold P
    rw [← natZ_step,read',read']
  have a (n : Z) (hn : n ∈ omegaZ) : AE U (P n) := by
    obtain ⟨n,rfl⟩ := omegaZ_cases hn
    rw [eq]
    exact (edge (f n).property (f (n+1)).property).mp (d n)
  have c : Rel M (fun v : Option Unit → Z => P (v (some ())) (v none)) := by
    unfold P H
    model
    apply Tm.adjoin m <;> model
  obtain ⟨i,_,t⟩ := (AE.count m w.law (omega_small m (fun _ k => k)) c a).get w.law
  have no (z : Z) : ∀ n, ev (f n).val i = z → False := by
    induction z using ZFSet.inductionOn with
    | _ z ih =>
      rintro n rfl
      have h := t _ (natZ_in_omega n)
      rw [eq] at h
      exact ih _ h (n+1) rfl
  exact no _ 0 rfl

end
end VerificationMaster.SmallRange
