import UniversalDet.ReadTable
import UniversalDet.CutTransfer
/-! No new plays on old alphabets. A single generic member decides
all values. Choice is only dependent choice in the ground. -/
namespace UniversalDet.Forcing
noncomputable section
open ZFSet Iteration Search.Code

def HasValue (M X T n q : Z) :=
  ∃ y ∈ X, ∃ a ∈ M, a = pair n y ∧ pair a q ∈ T

def scan (M P R X T : Z) :=
  (prod omegaZ P).sep fun z => ∃ n ∈ omegaZ, ∃ p ∈ P, z = pair n p ∧
    (HasValue M X T n p ∨ ¬ ∃ q ∈ P, relates R q p ∧ HasValue M X T n q)

variable {M P R X T τ g V : Z}

theorem scan_mem (b : Base M P R) (hx : X ∈ M) (ht : T ∈ M) :
    scan M P R X T ∈ M := by
  let v := ![omegaZ,P,R,X,T]
  have hv : InModel M v := by
    intro i; fin_cases i
    · exact b.model.omega_mem
    · exact b.order.conditions
    · exact b.order.order
    · exact hx
    · exact ht
  have e : Expressible (fun W (w : Option (Fin 5) → Z) =>
      ∃ n ∈ w (some 0), ∃ p ∈ w (some 1), w none = pair n p ∧
        (HasValue W (w (some 3)) (w (some 4)) n p ∨ ¬ ∃ q ∈ w (some 1),
          relates (w (some 2)) q p ∧ HasValue W (w (some 3)) (w (some 4)) n q)) := by
    unfold HasValue relates
    firstOrder
  exact e.sep b.model (b.model.product b.model.omega_mem b.order.conditions) v hv

theorem scan_dense (b : Base M P R) : ListDense P R (scan M P R X T) := by
  intro n hn p hp
  by_cases h : ∃ q ∈ P, relates R q p ∧ HasValue M X T n q
  · obtain ⟨q,hq,l,w⟩ := h
    refine ⟨q,hq,l,?_⟩
    rw [scan,mem_sep]
    exact ⟨pair_mem_prod.mpr ⟨hn,hq⟩,n,hn,q,hq,rfl,.inl w⟩
  · refine ⟨p,hp,b.reflexive hp,?_⟩
    rw [scan,mem_sep]
    exact ⟨pair_mem_prod.mpr ⟨hn,hp⟩,n,hn,p,hp,rfl,.inr h⟩

theorem TableFor.decision (a : TableFor P R g (prod omegaZ X) τ T)
    (b : Base M P R) (gen : Generic M P R g) (hx : X ∈ M)
    (f : Play (Letter X)) (eq : val g τ = playZ f)
    {r : Z} (hr : r ∈ g) (all : MeetsList P R (scan M P R X T) r) (i : ℕ) :
    pair (pair (natZ i) (f i).val) r ∈ T := by
  have h := natZ_in_omega i
  have k := pair_mem_prod.mpr ⟨h,(f i).property⟩
  obtain ⟨p,hp,l,d⟩ := all _ h
  have pg := gen.upward _ hr _ hp l
  rw [scan,mem_sep] at d
  obtain ⟨_,n,_,u,_,e,w⟩ := d
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  rcases w with ⟨y,hy,z,_,rfl,read⟩ | no
  · have a' := pair_mem_prod.mpr ⟨h,hy⟩
    have e := (a.truth _ a').mpr ⟨p,pg,read⟩
    rw [eq] at e
    have v : (f i).val = y := (seqZ_apply _ _ _).mp e
    rw [v]
    exact a.decreasing _ a' _ hp _ (gen.cond _ hr) l read
  · have mem : pair (natZ i) (f i).val ∈ val g τ := by
      rw [eq]
      exact mem_range.mpr ⟨i,rfl⟩
    obtain ⟨q,hq,w⟩ := (a.truth _ k).mp mem
    obtain ⟨s,hs,o,m⟩ := gen.directed _ pg _ hq
    have j := a.decreasing _ k _ (gen.cond _ hq) _ (gen.cond _ hs) m w
    exact (no ⟨s,gen.cond _ hs,o,_,(f i).property,_,
      b.model.ordered (natZ_mem b.model _) (b.model.trans _ hx (f i).property),rfl,j⟩).elim

theorem TableFor.old (a : TableFor P R g (prod omegaZ X) τ T)
    (b : Base M P R) (dc : DC M) (closed : LiteralClosed M P R)
    (gen : Generic M P R g) (hx : X ∈ M) (ht : T ∈ M)
    (f : Play (Letter X)) (eq : val g τ = playZ f) : playZ f ∈ M := by
  obtain ⟨r,hr,k⟩ := meet_list b dc closed gen (scan_mem b hx ht) (scan_dense b)
  have he : playZ f = (prod omegaZ X).sep (fun z => pair z r ∈ T) := by
    ext z
    rw [mem_sep]
    constructor
    · intro h
      refine ⟨(play_isFunc f).1 h,?_⟩
      obtain ⟨i,rfl⟩ := mem_range.mp h
      exact a.decision b gen hx f eq hr k i
    · rintro ⟨hz,h⟩
      rw [← eq]
      exact (a.truth _ hz).mpr ⟨r,hr,h⟩
  rw [he]
  exact (Expressible.link (α := Option (Fin 2)) none (some 0) (some 1)).sep b.model
    (b.model.product b.model.omega_mem hx) ![r,T]
      (by intro i; fin_cases i; exact b.point (gen.cond _ hr); exact ht)

theorem Base.old (b : Base M P R) (dc : DC M) (closed : LiteralClosed M P R)
    (gen : Generic M P R g) (ev : Evaluates M V g) : OldPlays M V := by
  intro X hx f hf
  obtain ⟨τ,hτ,w⟩ := (ev _).mp hf
  obtain ⟨t,ht⟩ := gen.nonempty
  have bound := b.model.product b.model.omega_mem hx
  exact (reads b gen ht hτ bound).old b dc closed gen hx
    (table_mem b (b.point (gen.cond _ ht)) hτ bound) f w

end
end UniversalDet.Forcing
