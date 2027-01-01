import Boundary.Wellorders

namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}

variable {K L : Z}
local notation "C" => Cantor

def Club (K B : Z) :=
  B ⊆ K ∧ (∀ a ∈ K, ∃ b ∈ B, a ∈ b) ∧
    ∀ a ∈ K, a.Nonempty → (∀ i ∈ a, ∃ b ∈ B, i ∈ b ∧ b ∈ a) → a ∈ B

def clubFilter (D K : Z) := (powers D K).sep fun A => ∃ B ∈ D, Club K B ∧ B ⊆ A

def RegressiveNormal (D K U : Z) := ∀ F ∈ D, IsFunc K K F →
  (AE U fun i => ev F i ∈ i) → ConstantOn U (ev F)

def Solovay :=
  ∀ D, ModelsZF D → AD D → ∀ K, OmegaOne D K →
    IsMeasure D K (clubFilter D K) ∧ RegressiveNormal D K (clubFilter D K)

/-- The countable admissible ordinals relative to any fixed real
contain a club. Sacks realizes each by an oracle above that real.
The computable order types are exactly the ordinals below it. -/
def Sacks :=
  ∀ D, ModelsZF D → AD D → ∀ K, OmegaOne D K → ∀ x ∈ C D,
    ∃ B ∈ D, Club K B ∧ ∀ a ∈ B, (∀ b ∈ a, ∃ c ∈ a, b ∈ c) ∧
      ∃ y ∈ C D, Computes y x ∧
        ∀ b ∈ K, (b ∈ a ↔ ∃ z ∈ degree D y, Codes D z b)

def ck (D K d : Z) := ⋃₀ (im d (readOrd D K))

theorem ck_fn (m : ModelsZF D) (k : OmegaOne D K) : Fn D (ck D K) :=
  Tm.union m (Tm.image (q := fun _ => readOrd D K) m (Tm.var ())
    ((read_fn m k.old).use (Tm.var none)))

theorem ck_iff (m : ModelsZF D) (k : OmegaOne D K) :
    i ∈ ck D K s ↔ ∃ a ∈ K, i ∈ a ∧ ∃ z ∈ s, Codes D z a := by
  rw [ck,mem_sUnion]
  constructor
  · rintro ⟨a,h,b⟩
    obtain ⟨x,hx,rfl⟩ := im_iff.mp h
    by_cases q : ∃ y ∈ D, y ∈ K ∧ Codes D x y
    · obtain ⟨y,_,e,r⟩ := q
      rw [read_eq m k e r] at b
      exact ⟨_,e,b,_,hx,r⟩
    · rw [readOrd,pickValue,dite_eq_right q] at b
      exact (notMem_empty _ b).elim
  · rintro ⟨a,e,b,z,r,t⟩
    exact ⟨a,im_iff.mpr ⟨_,r,read_eq m k e t⟩,b⟩

theorem ck_club (sacks : Sacks) (m : ModelsZF D) (ad : AD D)
    (k : OmegaOne D K) (a : x ∈ C D) :
    ∃ B ∈ D, Club K B ∧ ∀ i ∈ B, ∃ d ∈ degrees D, x ∈ d ∧ ck D K d = i := by
  obtain ⟨B,hb,l,q⟩ := sacks D m ad K k x a
  refine ⟨B,hb,l,?_⟩
  intro i h
  obtain ⟨lim,y,b,t,r⟩ := q i h
  refine ⟨_,im_iff.mpr ⟨_,b,rfl⟩,mem_sep.mpr ⟨a,t⟩,?_⟩
  ext j
  rw [ck_iff m k]
  constructor
  · rintro ⟨z,e,p,g⟩
    exact (k.ord.mem (l.1 h)).mem_trans p ((r _ e).mpr g)
  · intro p
    obtain ⟨z,e,u⟩ := lim _ p
    have w := k.ord.mem_trans e (l.1 h)
    exact ⟨_,w,u,(r _ w).mp e⟩

theorem ck_bounded (sacks : Sacks) (m : ModelsZF D) (ad : AD D)
    (k : OmegaOne D K) (a : s ∈ degrees D) : ck D K s ∈ K := by
  obtain ⟨x,hx,rfl⟩ := im_iff.mp a
  obtain ⟨B,_,l,q⟩ := ck_club sacks m ad k hx
  obtain ⟨i,t,_⟩ := l.2.1 _ (zero_in m k)
  obtain ⟨d,b,c,rfl⟩ := q i t
  obtain ⟨y,_,rfl⟩ := im_iff.mp b
  have sub := (degree_le hx).mpr (mem_sep.mp c).2
  have o : (ck D K (degree D x)).IsOrdinal := by
    apply union_ord
    intro z e
    obtain ⟨_,_,rfl⟩ := im_iff.mp e
    exact k.ord.mem (read_maps m k _)
  by_contra h
  have le := (o.notMem_iff_subset k.ord).mp h
  have z := (ck_iff m k).mp (le (l.1 t))
  obtain ⟨_,r,e,w,v,g⟩ := z
  exact mem_irrefl _ ((ck_iff m k).mpr ⟨_,r,e,w,sub v,g⟩)

theorem club_projection (sacks : Sacks) (sol : Solovay) (mt : MartinTheorem)
    (m : ModelsZF D) (ad : AD D) (k : OmegaOne D K) :
    Projects D K (degrees D) (clubFilter D K) (martin D) (ck D K) := by
  have v := mt D m ad
  have u := (sol D m ad K k).1
  have b := fun (d : Z) (a : d ∈ degrees D) => ck_bounded sacks m ad k a
  have p := ck_fn m k
  refine ⟨graph_mem m (dom v) p,b,agree m (push_measure m v k.old p (AE.of_all v b)) u ?_⟩
  intro A a
  obtain ⟨r,t⟩ := mem_sep.mp a
  obtain ⟨x,e,h⟩ := martin_base t
  obtain ⟨B,hb,l,q⟩ := ck_club sacks m ad k e
  refine mem_sep.mpr ⟨r,_,hb,l,?_⟩
  intro i f
  obtain ⟨_,d,c,rfl⟩ := q _ f
  exact h _ d c

theorem club_free (m : ModelsZF D) (k : OmegaOne D K) : ¬ Principal D K (clubFilter D K) := by
  rintro ⟨i,h,e⟩
  have q : ({i} : Z) ∈ clubFilter D K := by
    rw [e]
    exact mem_sep.mpr ⟨mem_powers.mpr ⟨m.sing (m.trans _ k.old h),fun _ z => (mem_singleton.mp z).symm ▸ h⟩,mem_singleton.mpr rfl⟩
  obtain ⟨A,_,p,s⟩ := (mem_sep.mp q).2
  obtain ⟨j,a,b⟩ := p.2.1 _ h
  exact mem_irrefl _ ((mem_singleton.mp (s a)) ▸ b)

theorem club_separation (cat : CategoryUnion) (pet : CategoryDifference)
    (code : OracleCoding) (mt : MartinTheorem) (sacks : Sacks) (sol : Solovay)
    (m : ModelsZF D) (ad : AD D) (k : OmegaOne D K) :
    IsMeasure D K (clubFilter D K) ∧ RegressiveNormal D K (clubFilter D K) ∧
    ¬ Principal D K (clubFilter D K) ∧
    Projects D K (degrees D) (clubFilter D K) (martin D) (ck D K) ∧
    ¬ Square D K (degrees D) (clubFilter D K) (martin D) :=
  ⟨(sol D m ad K k).1,(sol D m ad K k).2,club_free m k,club_projection sacks sol mt m ad k,
    real_image_failure cat pet code mt m ad (.ordinal m k.old k.ord)
      (sol D m ad K k).1 (omega_image m k) (club_free m k)⟩


end
end UniversalDet.Boundary

