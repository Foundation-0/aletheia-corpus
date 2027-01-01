import Erdos1183.TerminalOrdinary

/-! Restricting designated maxima to the common heavy block preserves
their multiplicity. The same witnesses control the exterior boundary,
jointly over all defining steps. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
variable {F B H Y I : Finset α} {wt : α → ℕ} {E : Finset (Finset α)}
variable {d g h p b Q : ℕ} {D : Finset ℕ}

omit [Fintype α] in
theorem Peaks.project (hp : Peaks wt d I H) :
    Peaks (inducedWeight wt F) d (Tree.restrict F I) (Tree.restrict F H) := by
  constructor
  · intro x y hxy hy
    exact Tree.mem_restrict.mpr (hp.ideal hxy (Tree.mem_restrict.mp hy))
  · exact fun _ hx => Tree.mem_restrict.mpr (hp.sub (Tree.mem_restrict.mp hx))
  · exact fun x hx => hp.equal _ (Tree.mem_restrict.mp hx)
  · intro x y hx hy hxy
    exact Subtype.ext (hp.maximal (Tree.mem_restrict.mp hx) (Tree.mem_restrict.mp hy) hxy)

omit [Fintype α] [DecidableEq α] in
theorem Peaks.listed_on (hp : Peaks wt d I H) (hf : H ⊆ F) (hd : Disjoint H B) :
    Listed B F I H := by
  intro x hx
  refine Or.inl ⟨hf hx,?_,disjoint_left.mpr ?_⟩
  · exact fun _ hy => hp.ideal (mem_below.mp hy).2 (hp.sub hx)
  · intro y hy hi
    have hxy := hp.maximal hx hi (mem_above.mp hy).2
    exact disjoint_left.mp hd (hxy ▸ hx) (mem_above.mp hy).1

omit [Fintype α] in
theorem Anti.extend {X : Finset ↥F} (ha : Anti X) : Anti (Tree.extend X) := by
  intro x y hx hy hxy
  obtain ⟨a,ha',rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb',rfl⟩ := mem_image.mp hy
  exact congrArg Subtype.val (ha ha' hb' hxy)

omit [Fintype α] in
theorem Apart.extend {X Z : Finset ↥F} (ha : Apart X Z) :
    Apart (Tree.extend X) (Tree.extend Z) := by
  intro x y hx hy hxy
  obtain ⟨a,ha',rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb',rfl⟩ := mem_image.mp hy
  exact ha ha' hb' hxy

theorem AntichainBound.project (ha : AntichainBound wt d Q h b p) (F : Finset α) :
    AntichainBound (inducedWeight wt F) d Q h b p := by
  intro X hx hx' Z hz hza hzc
  have he : Tree.extend Z ⊆ incompatible wt d Q h := by
    intro x hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    have ht := mem_incompatible.mp (hz hx)
    exact mem_incompatible.mpr ht
  rw [← extend_card Z]
  exact ha _ hx.extend (by rwa [extend_card]) _ he hza.extend hzc.extend

def HasPeaks (wt : α → ℕ) (E : Finset (Finset α)) (F : Finset α) (D : Finset ℕ)
    (b : ℕ) : Prop :=
  ∀ I ∈ E, ∃ d ∈ D, ∃ H ⊆ F, Peaks wt d I H ∧ b ≤ H.card

omit [Fintype α] [DecidableEq α] in
theorem HasPeaks.ideal (hp : HasPeaks wt E F D b) : ∀ I ∈ E, IsIdeal I := by
  intro I hi
  obtain ⟨_,_,_,_,h,_⟩ := hp I hi
  exact h.ideal

omit [Fintype α] in
theorem HasPeaks.rich (hp : HasPeaks wt E F D b) :
    ∀ I ∈ project E F, ∃ d ∈ D, Rich (inducedWeight wt F) d b I := by
  intro I hi
  obtain ⟨J,hj,rfl⟩ := mem_image.mp hi
  obtain ⟨d,hd,H,hf,hpk,hc⟩ := hp _ hj
  exact ⟨d,hd,Tree.restrict F H,hpk.project,by rw [← extend_card,Tree.extend_restrict hf]; exact hc⟩

theorem HasPeaks.boundary (hp : HasPeaks wt E F D (2*b))
    (hg : 0 < g) (hF : F.card*2 < 2^g) (hB : B.card ≤ 2^g)
    (hd : Disjoint F B) (ha : ∀ d ∈ D, AntichainBound wt d Q h b p)
    (hi : ∀ d ∈ D, B ⊆ incompatible wt d Q h) :
    (traces E B).card ≤ 2^((g+1)*(16*g*(p+1))) := by
  refine joint_trace_count (h := b) hg hF hB ?_ ?_
  · exact fun _ hI _ _ _ _ hxy hy => hp.ideal _ hI hxy hy
  intro I hI
  obtain ⟨d,hD,H,hf,hpk,hc⟩ := hp I hI
  refine ⟨H,by omega,hpk.listed_on hf (hd.mono_left hf),?_⟩
  intro C hC hsize Z hZ hza hzc
  exact ha d hD C (hpk.restrict hC).flat hsize Z (hZ.trans (hi d hD)) hza hzc

omit [PartialOrder α] [DecidableEq α] in
theorem tiny_incompatible (hw : ∀ x, 0 < wt x) (hQ : 0 < Q)
    (hs : ∀ x ∈ B, Q*wt x < d) : B ⊆ incompatible wt d Q h := by
  intro x hx
  exact mem_incompatible.mpr fun m =>
    (Nat.not_le_of_lt (hs x hx)) (Nat.le_of_dvd (Nat.mul_pos hQ (hw _)) m.1)

end Erdos1183.Terminal
