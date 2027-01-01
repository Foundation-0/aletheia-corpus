import SmallRange.BitNames

namespace VerificationMaster.SmallRange.Prefix
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Foundations
open Classical Forcing Iteration
variable {D H A B P R T I U X Y W N E F p q r s t k n u g z y x : Z} {ι : Type}
set_option maxHeartbeats 1500000

/- The extension shares the ordinal height of D. Its own real set need not equal the named one. -/

variable {S : ℕ → Z}

theorem Schedule.real (w : Tickets D H P R T B) (l : Schedule D H P R B p S)
    (top : t ∈ filter P B S) {i : ℕ} (b : k ∈ omegaZ) (h : y ∈ Cantor D)
    (e : pair k y ∈ S i) : val (filter P B S) (column P T t k) = y := by
  ext z
  rw [column_val top (show filter P B S ⊆ P from sep_subset)]
  exact ⟨fun q => (l.read w b h e q.1).mpr q.2,
    fun q => ⟨(mem_powers.mp h).2 q,(l.read w b h e ((mem_powers.mp h).2 q)).mp q⟩⟩

theorem Schedule.exactReals (w : Tickets D H P R T B) (l : Schedule D H P R B p S)
    (top : t ∈ filter P B S) : val (filter P B S) (allReals P T t) = Cantor D := by
  ext y
  rw [all_iff top]
  constructor
  · rintro ⟨k,h,rfl⟩
    obtain ⟨j,z,q,v⟩ := l.total _ h
    rw [l.real w top h q v]
    exact q
  intro e
  obtain ⟨j,k,b,v⟩ := l.cover _ e
  exact ⟨_,b,l.real w top b e v⟩

theorem Tickets.through (d : ModelsZF D) (ct : (D : Set Z).Countable) (sub : H ⊆ D)
    (o : Forcing.IsTop P R t) (w : Tickets D H P R T B) (b : p ∈ P) :
    ∃ g, Generic H P R g ∧ p ∈ g ∧ val g (allReals P T t) = Cantor D := by
  obtain ⟨S,l⟩ := w.schedule d ct sub b
  have j := l.generic w b
  exact ⟨_,j,mem_sep.mpr ⟨b,0,l.root⟩,l.exactReals w (o.member j)⟩

theorem same_section (d : ModelsZF D) (a : A ∈ D)
    (closed : D = Construct.sectionL D (Cantor D) ∅)
    (o : Base (L D A) P R) (j : Generic (L D A) P R g)
    (r : Cantor D ∈ extension (L D A) g) :
    Construct.sectionL (extension (L D A) g) (Cantor D) ∅ = D := by
  ext x
  rw [Construct.mem_section (o.zf j) r (o.zf j).empty]
  have u : x ∈ D ↔ ∃ α : UniversalDet.Ord, α.toZFSet ∈ D ∧
      x ∈ Construct.stage (Cantor D) ∅ α := by
    rw [←Construct.mem_section d (cantor_mem d) d.empty,←closed]
  rw [u]
  apply exists_congr
  intro α
  refine and_congr ?_ Iff.rfl
  exact ⟨fun e => Construct.subset _ _ _ (Rows.old_ordinal o.model e),
    fun e => o.ground j (L.all d a e (isOrdinal_toZFSet _))⟩

end
end VerificationMaster.SmallRange.Prefix
