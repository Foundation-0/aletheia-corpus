import Foundations.Levy
import Foundations.SectionZF

/-! For a uniformly described transitive class, the two ZF schemes
follow from closure under definitions over individual rank cuts. -/
namespace UniversalDet.Foundations.Levy
noncomputable section
open ZFSet Search.Code Construct
variable {M : Z} {ι : Type} {D : Expanded} {L : Language} {P : Ord → Prop}

theorem localize [Fintype ι] (o : Often M P) (m : ModelsZF M) (h : Describes L M D)
    {v : ι → Z} (hv : InModel D.carrier v) :
    ∃ δ : Ord, δ.toZFSet ∈ M ∧ P δ ∧ InModel (rankIn D.carrier δ) v := by
  classical
  suffices ∀ s : Finset ι, ∃ α : Ord, α.toZFSet ∈ M ∧ ∀ i ∈ s, (v i).rank ≤ α by
    obtain ⟨α,k,b⟩ := this Finset.univ
    obtain ⟨δ,l,d,_,r⟩ := o.above m k
    exact ⟨δ,d,r,fun i => rankIn_iff.mpr ⟨hv i,(b _ (Finset.mem_univ _)).trans_lt l⟩⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simpa using m.empty,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨α,k,b⟩ := ih
    obtain ⟨β,l,u,d⟩ := larger m k (m.rankOrdinal (h.sub (hv i)))
    refine ⟨β,d,fun j t => ?_⟩
    rcases Finset.mem_insert.mp t with rfl|e
    · exact u.le
    exact (b j e).trans l.le

def Definitions (M J : Z) :=
  ∀ δ : Ord, δ.toZFSet ∈ M → ∀ B, Definable (rankIn J δ) ∅ B → B ∈ J

variable (m : ModelsZF M) (h : Describes L M D) (t : D.carrier.IsTransitive)
  (d : Definitions M D.carrier)
include m h t d

theorem separates : Separates D.carrier := by
  intro n p v hv a ha
  have u : InModel D.carrier (bindVar a v) := by rintro (_|i); exact ha; exact hv i
  obtain ⟨δ,k,r,b⟩ := localize (pure m h p) m h u
  have sub := rankIn_trans t δ
  have c : Expressible (fun W (w : Option (Option (Fin n)) → Z) =>
      w none ∈ w (some none) ∧ Holds W p (bindVar (w none) (w ∘ some ∘ some))) := by
    apply Expressible.conj
    · firstOrder
    refine Block.change (Forcing.pure_expr p (Option.map some)) ?_
    intro W z
    rw [show z ∘ Option.map some = bindVar (z none) (z ∘ some ∘ some)
      from funext fun i => by cases i <;> rfl]
  apply d _ k
  apply as_definition c sub (bindVar a v) b
  intro z
  have eq (e : z ∈ a) := r (bindVar z v) (by
    rintro (_|i); exact sub _ (b none) e; exact b (some i))
  exact ⟨fun l => ⟨sub _ (b none) (mem_sep.mp l).1,(mem_sep.mp l).1,
    (eq (mem_sep.mp l).1).mpr (mem_sep.mp l).2⟩,
    fun l => mem_sep.mpr ⟨l.2.1,(eq l.2.1).mp l.2.2⟩⟩

theorem replaces : Replaces D.carrier := by
  intro n p v hv a ha tot
  have u : InModel D.carrier (bindVar a v) := by rintro (_|i); exact ha; exact hv i
  obtain ⟨δ,k,⟨r,e⟩,b⟩ := localize ((pure m h p).and (pure m h (.ex p)) m) m h u
  let J := rankIn D.carrier δ
  have sub : J.IsTransitive := rankIn_trans t δ
  have small (x : Z) (hx : x ∈ a) : InModel J (bindVar x v) := by
    rintro (_|i); exact sub _ (b none) hx; exact b (some i)
  have eq (x : Z) (hx : x ∈ a) (y : Z) (hy : y ∈ J) :=
    r (bindVar y (bindVar x v)) (by rintro (_|i); exact hy; exact small x hx i)
  let B := J.sep fun y => ∃ x ∈ a, Holds J p (bindVar y (bindVar x v))
  refine ⟨B,d _ k _ (as_definition (range_code p) sub (bindVar a v) b (fun _ => mem_sep)),?_⟩
  intro y
  rw [show B = J.sep (fun y => ∃ x ∈ a, Holds J p (bindVar y (bindVar x v))) from rfl,mem_sep]
  constructor
  · rintro ⟨hy,x,hx,l⟩
    exact ⟨(rankIn_iff.mp hy).1,x,hx,(eq x hx y hy).mp l⟩
  rintro ⟨hy,x,hx,l⟩
  obtain ⟨z,hz,g⟩ := (e _ (small x hx)).mpr ⟨y,hy,l⟩
  have yz := (tot _ hx).unique ⟨hy,l⟩ ⟨(rankIn_iff.mp hz).1,(eq x hx z hz).mp g⟩
  rw [yz]
  exact ⟨hz,x,hx,g⟩

end
end UniversalDet.Foundations.Levy
