import SieveInventory
import TransportVopenka

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

open Boundary TA Search.Code Search.Code.Small Measure
variable {I J U V Q T H R L G F : Z}

theorem large_iff {p : Z → Prop} : Sieve.large I U p ↔ I.sep p ∈ U := by
  constructor
  · rintro ⟨a,h,e⟩
    have k : a = I.sep p := ZFSet.ext fun z => (e z).trans mem_sep.symm
    exact k ▸ h
  · exact fun h => ⟨_,h,fun _ => mem_sep⟩

theorem event (m : ModelsZF W) (u : IsMeasure W I U) {p q : Z → Prop}
    (hq : Pred W q) (k : ∀ i ∈ I, p i ↔ q i) : Sieve.large I U p ↔ AE U q := by
  have eq : I.sep p = I.sep q := by
    ext i
    exact mem_sep.trans ((and_congr_right (k i)).trans mem_sep.symm)
  rw [large_iff,eq]
  exact ⟨AE.of_sep,fun a => a.to_sep u (Rel.sep m (dom u) hq)⟩

theorem sep_inter (a : A ⊆ I) :
    I.sep (fun i => i ∈ A ∧ i ∈ B) = A ∩ B := by
  ext z
  rw [mem_sep,mem_inter,and_iff_right_of_imp]
  exact fun k => a k.1

theorem seq_all (s : ℕ → Z) (x : Z) :
    (∀ i A, Sieve.atGraph (seqZ s) i A → x ∈ A) ↔ ∀ n, x ∈ s n := by
  refine ⟨fun p n => p _ _ (at_iff.mpr ((seqZ_apply _ _ _).mpr rfl)),?_⟩
  intro p i A h
  obtain ⟨n,e⟩ := mem_range.mp (at_iff.mp h)
  exact (pair_inj.mp e).2 ▸ p n

theorem measure_iff (m : ModelsZF W) :
    Sieve.measure (Sieve.inside W) I U ↔ IsMeasure W I U := by
  constructor
  · rintro ⟨⟨hi,hu,t,sub,c,d,b⟩,n,hn,p⟩
    obtain ⟨_,rfl⟩ := omega_iff.mp hn
    refine ⟨⟨fun A h => mem_powers.mpr ⟨m.trans _ hu h,fun _ => (sub A h).1 _⟩,
      t,?_,?_,?_,?_,?_⟩,hu⟩
    · intro h
      obtain ⟨x,hx⟩ := (sub _ h).2
      exact notMem_empty x hx
    · intro A ha B hb s
      obtain ⟨u,v⟩ := mem_powers.mp hb
      exact d _ _ ha u (fun _ hz => s hz) (fun _ hz => v hz)
    · intro A ha B hb
      have h := large_iff.mp (c _ _ ha hb)
      rwa [sep_inter (fun _ => (sub _ ha).1 _)] at h
    · intro A ha
      obtain ⟨u,v⟩ := mem_powers.mp ha
      rcases b _ u (fun _ hz => v hz) with k|k
      · exact Or.inl k
      · exact Or.inr (large_iff.mp k)
    · intro s hs e
      obtain ⟨n,hn,g⟩ := (seq_iff m (Sieve.inside U)).mpr ⟨hs,s,rfl,e⟩
      obtain rfl := (omega_iff.mp hn).2
      simpa only [meet,seq_all] using large_iff.mp (p _ g)
  · intro u
    refine ⟨⟨dom u,u.internal,u.unit,fun A h =>
      ⟨fun _ hz => (u.parts h).2 hz,u.nonempty h⟩,?_,?_,?_⟩,
      omegaZ,omega_iff.mpr ⟨m.omega_mem,rfl⟩,?_⟩
    · intro A B ha hb
      rw [large_iff,sep_inter (u.parts ha).2]
      exact u.inter _ ha _ hb
    · exact fun A B a b s t => u.upward _ a _ (mem_powers.mpr ⟨b,fun _ => t _⟩) (fun _ => s _)
    · intro A ha sub
      exact (u.decides _ (mem_powers.mpr ⟨ha,fun _ => sub _⟩)).imp_right large_iff.mpr
    · intro f hf
      obtain ⟨hw,s,rfl,h⟩ := (seq_iff m (Sieve.inside U)).mp ⟨_,omega_iff.mpr ⟨m.omega_mem,rfl⟩,hf⟩
      simp only [large_iff,seq_all]
      exact u.complete s hw h

theorem fam_iff (m : ModelsZF W) :
    Sieve.families (Sieve.inside W) I J F ↔ Boundary.Family W I J F := by
  have eq : Sieve.measure (Sieve.inside W) J = Sieve.inside (measures W J) :=
    funext fun _ => propext ((measure_iff m).trans measures_iff.symm)
  rw [Sieve.families,eq]
  exact maps_iff

theorem diag_iff (sub : ∀ i ∈ I, i ⊆ X) :
    Sieve.diagonal (Sieve.inside W) X I U ↔
      ∀ f ∈ W, IsFunc X U f → I.sep (fun i => ∀ x ∈ i, ∃ A ∈ U, pair x A ∈ f ∧ i ∈ A) ∈ U := by
  have eq (f : Z) (g : IsFunc X U f) :
      I.sep (fun i => ∀ x A, x ∈ i → Sieve.atGraph f x A → i ∈ A) =
      I.sep (fun i => ∀ x ∈ i, ∃ A ∈ U, pair x A ∈ f ∧ i ∈ A) := by
    ext i
    rw [mem_sep,mem_sep]
    apply and_congr_right
    intro hi
    constructor
    · intro h x hx
      obtain ⟨A,k,_⟩ := g.2 _ (sub i hi hx)
      exact ⟨A,(pair_mem_prod.mp (g.1 k)).2,k,h _ _ hx (at_iff.mpr k)⟩
    · intro h x A hx ha
      obtain ⟨a,_,p,r⟩ := h _ hx
      exact (isFunc_iff.mp g).2.1 p (at_iff.mp ha) ▸ r
  refine ⟨fun h f hw g => ?_,fun h f u => ?_⟩
  · rw [←eq f g]
    exact large_iff.mp (h _ (maps_iff.mpr ⟨hw,g⟩))
  · obtain ⟨hw,g⟩ := maps_iff.mp u
    rw [large_iff,eq _ g]
    exact h f hw g

theorem normal_iff (m : ModelsZF W) (o : I.IsOrdinal) :
    Sieve.normal (Sieve.inside W) I U ↔ OrdNormal W I U := by
  rw [Sieve.normal,measure_iff m,diag_iff o.isTransitive]
  simp only [large_iff]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun u => ⟨u.toIsMeasure,u.tails,u.diagonal⟩⟩

theorem fine_iff (m : ModelsZF W) :
    Sieve.fineNormal (Sieve.inside W) X (CountableIn W X) U ↔ FineMeasure W X U := by
  rw [Sieve.fineNormal,measure_iff m,diag_iff (fun _ h => (countable_parts h).2)]
  simp only [large_iff]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun u => ⟨u.measure,u.fine,u.normal⟩⟩

theorem inter_iff : Sieve.intersect X Y A ↔ A = X ∩ Y :=
  ⟨fun h => ZFSet.ext fun x => (h x).trans mem_inter.symm,by rintro rfl; exact fun _ => mem_inter⟩
theorem tests_iff :
    Sieve.tests (Sieve.inside W) I J A ↔ A ∈ powers W (prod I J) := by
  rw [mem_powers]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h x hx
    obtain ⟨i,j,a,b,t⟩ := h x hx
    exact mem_prod.mpr ⟨i,a,j,b,pair_iff.mp t⟩
  · intro h x hx
    obtain ⟨i,a,j,b,t⟩ := mem_prod.mp (h hx)
    exact ⟨i,j,a,b,pair_iff.mpr t⟩

end
end SieveTransport
