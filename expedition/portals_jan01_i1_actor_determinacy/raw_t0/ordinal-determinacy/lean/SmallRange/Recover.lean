import SmallRange.Descend

namespace VerificationMaster.SmallRange.Prefix
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Foundations
open Classical Forcing Iteration
variable {D H A B P R T I U X Y W N E F p q r s t k n u g z y x : Z} {ι : Type}
set_option maxHeartbeats 1500000

/- Take one hull containing all parameters for this formula. The measure itself need not be named. -/

theorem recover [Fintype ι] (d : ModelsZF D) (a : A ∈ D)
    (closed : D = Construct.sectionL D (Cantor D) ∅)
    (o : GroundOrder (L D A) P R) (top : Forcing.IsTop P R t)
    (h : T ∈ L D A) (b : B ∈ D) (w : Tickets D (L D A) P R T B)
    (q : X ∈ L D A) (φ : Form (Option ι)) (v : ι → Z) (u : InModel (L D A) v) :
    X.sep (fun y => Holds D φ (bindVar y v)) ∈ L D A := by
  let params : Set Z := insert A (insert P (insert R (insert t
    (insert T (insert B (insert X (Set.range v)))))))
  have sub : L D A ⊆ D := Construct.subset _ _ _
  have k : params ⊆ (D : Set Z) := by
    rintro y (rfl|rfl|rfl|rfl|rfl|rfl|rfl|⟨i,rfl⟩)
    · exact a
    · exact sub o.conditions
    · exact sub o.order
    · exact d.trans _ (sub o.conditions) top.1
    · exact sub h
    · exact b
    · exact sub q
    exact sub (u i)
  have c : params.Countable :=
    (((((((Set.countable_range v).insert X).insert B).insert T).insert t).insert R).insert P).insert A
  obtain ⟨W,π,e,f,_⟩ := Limit.map_in d.trans d.omega_mem k c (fun _ _ => False)
  have hits (i) : ∃ x ∈ W, π x = v i := f _ (by simp [params])
  choose v' vw images using hits
  have ev : π ∘ v' = v := funext images
  have ha := f A (by simp [params])
  have hp := f P (by simp [params])
  have hr := f R (by simp [params])
  have ht := f t (by simp [params])
  have hh := f T (by simp [params])
  have hb := f B (by simp [params])
  have hx := f X (by simp [params])
  obtain ⟨_,aw,rfl⟩ := ha
  obtain ⟨_,pw,rfl⟩ := hp
  obtain ⟨_,rw',rfl⟩ := hr
  obtain ⟨_,tw,rfl⟩ := ht
  obtain ⟨_,hw,rfl⟩ := hh
  obtain ⟨_,bw,rfl⟩ := hb
  obtain ⟨_,xw,rfl⟩ := hx
  subst v
  exact recover_named d e aw pw rw' tw hw bw xw closed o top h w q φ v' vw u

theorem recover_trace [Fintype ι] (d : ModelsZF D) (a : A ∈ D)
    (closed : D = Construct.sectionL D (Cantor D) ∅)
    (o : GroundOrder (L D A) P R) (top : Forcing.IsTop P R t)
    (h : T ∈ L D A) (b : B ∈ D) (w : Tickets D (L D A) P R T B)
    (m : IsMeasure D I U) (i : I ∈ L D A)
    (φ : Form (Option ι)) (v : ι → Z) (u : InModel (L D A) v)
    (f : ∀ y ∈ powers (L D A) I, y ∈ U ↔ Holds D φ (bindVar y v)) :
    U ∩ L D A ∈ L D A := by
  have e : U ∩ L D A = (powers (L D A) I).sep (fun y => Holds D φ (bindVar y v)) := by
    ext y
    rw [mem_inter,mem_sep]
    constructor
    · rintro ⟨j,k⟩
      have l := mem_powers.mpr ⟨k,(m.parts j).2⟩
      exact ⟨l,(f y l).mp j⟩
    exact fun l => ⟨(f y l.1).mpr l.2,(mem_powers.mp l.1).1⟩
  rw [e]
  exact recover d a closed o top h b w ((L.model d a).power _ i) φ v u

end
end VerificationMaster.SmallRange.Prefix
