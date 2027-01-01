import Foundations.MeasureOrder

/-! A relation in J that agrees with the order of distinct external
ordinals yields an internal enumeration by an ordinal of J. -/
namespace UniversalDet.Foundations.Point
noncomputable section
open ZFSet Search.Code Search.Code.Listing
variable {J B R A x : Z} {r : Z → Z}

def choices (J B R : Z) :=
  (prod (B.powerset ∩ J) B).sep fun p =>
    ∃ A ∈ B.powerset ∩ J, ∃ x ∈ A, p = pair A x ∧ ∀ y ∈ A, pair y x ∉ R

theorem choices_mem (m : ModelsZF J) (hb : B ∈ J) (hr : R ∈ J) : choices J B R ∈ J := by
  have c : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ A ∈ v (some 0), ∃ x ∈ A, v none = pair A x ∧ ∀ y ∈ A, pair y x ∉ v (some 1)) := by
    firstOrder
  have p := m.power _ hb
  exact c.sep m (m.product p hb) ![B.powerset ∩ J,R] (by intro i; fin_cases i; exact p; exact hr)

theorem choices_iff (ha : A ∈ J) (s : A ⊆ B) :
    pair A x ∈ choices J B R ↔ x ∈ A ∧ ∀ y ∈ A, pair y x ∉ R := by
  have p := mem_inter.mpr ⟨mem_powerset.mpr s,ha⟩
  refine ⟨?_,fun h => mem_sep.mpr ⟨pair_mem_prod.mpr ⟨p,s h.1⟩,_,p,_,h.1,rfl,h.2⟩⟩
  intro k
  obtain ⟨_,_,_,l,e,t⟩ := (mem_sep.mp k).2
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  exact ⟨l,t⟩

theorem selects (m : ModelsZF J) (hb : B ∈ J) (hr : R ∈ J)
    (ord : ∀ U ∈ B, (r U).IsOrdinal) (inj : ∀ U ∈ B, ∀ V ∈ B, r U = r V → U = V)
    (eq : ∀ U ∈ B, ∀ V ∈ B, pair U V ∈ R ↔ r U ∈ r V) :
    ∃ s : Selection J B, s.graph = choices J B R := by
  refine ⟨⟨_,choices_mem m hb hr,?_⟩,rfl⟩
  intro A ha sub ne
  obtain ⟨x,hx⟩ := ne
  obtain ⟨_,⟨y,hy,rfl⟩,l⟩ := ZFSet.mem_wf.has_min {z | ∃ y ∈ A, r y = z} ⟨r x,x,hx,rfl⟩
  have k (z : Z) (hz : z ∈ A) : r z ∉ r y := l _ ⟨_,hz,rfl⟩
  refine ⟨y,hy,(choices_iff ha sub).mpr ⟨hy,fun z hz e =>
    k z hz ((eq z (sub hz) y (sub hy)).mp e)⟩,?_⟩
  intro z h
  obtain ⟨hz,t⟩ := (choices_iff ha sub).mp h
  rcases (ord _ (sub hz)).mem_trichotomous (ord _ (sub hy)) with a|a|a
  · exact (k z hz a).elim
  · exact inj _ (sub hz) _ (sub hy) a
  exact (t y hy ((eq y (sub hy) z (sub hz)).mpr a)).elim

theorem enumerate (m : ModelsZF J) (hb : B ∈ J) (hr : R ∈ J)
    (ord : ∀ U ∈ B, (r U).IsOrdinal) (inj : ∀ U ∈ B, ∀ V ∈ B, r U = r V → U = V)
    (eq : ∀ U ∈ B, ∀ V ∈ B, pair U V ∈ R ↔ r U ∈ r V) :
    ∃ μ : Ord, μ.toZFSet ∈ J ∧ ∃ F ∈ J, Onto μ.toZFSet B F ∧
      ∀ i k U : Z, pair i U ∈ F → pair k U ∈ F → i = k := by
  obtain ⟨s,_⟩ := selects m hb hr ord inj eq
  obtain ⟨D,hd,F,hf,p,t,c⟩ := Limit.Packing.listing m hb s
  have o := ordinal_iff.mp p.1
  refine ⟨D.rank,?_,F,hf,?_,fun _ _ _ a b => index_unique s ((t _ _).mp a) ((t _ _).mp b)⟩
  · rwa [o.toZFSet_rank_eq]
  rw [o.toZFSet_rank_eq]
  exact ⟨p.2.1,c⟩

end
end UniversalDet.Foundations.Point
