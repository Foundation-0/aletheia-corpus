import Literature.CountableCut
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Cuts
open Pullback.CutTree
variable {S T E R' U' V' O : Z}
variable {n : ℕ}


theorem choice (m : ModelsZF D) (f : Boundary.Injects I omegaZ F) (h : F ∈ D) :
    moves I (Cantor D) (powers D I) (edgeSet D) (live D I F) := by
  intro s k A t
  obtain ⟨d,l⟩ := mem_powers.mp k
  obtain ⟨a,b⟩ := mem_powers.mp t
  let B := im A (ev F)
  have old : B ∈ D := im_mem m a (by model)
  have eq (i) (e : i ∈ I) : ev F i ∈ B ↔ i ∈ A := by
    rw [show B = im A (ev F) from rfl,im_iff]
    exact ⟨fun ⟨_,u,g⟩ => f.2 _ (b u) _ e g ▸ u,fun u => ⟨_,u,rfl⟩⟩
  have j : s ∩ B ∈ Cantor D :=
    mem_powers.mpr ⟨m.intersection d old,fun _ e => l (mem_inter.mp e).1⟩
  have q : s \ B ∈ Cantor D :=
    mem_powers.mpr ⟨m.difference d old,fun _ e => l (mem_sdiff.mp e).1⟩
  by_cases e : pair s (s ∩ B) ∈ edgeSet D
  · refine ⟨_,j,e,.inl fun x y => ?_⟩
    rw [live_iff j y,live_iff k y,mem_inter,eq _ y]
  refine ⟨_,q,?_,.inr fun x y => ?_⟩
  · rw [next_iff k j] at e
    push Not at e
    obtain ⟨i,r,z⟩ := e
    obtain ⟨v,w⟩ := mem_inter.mp r
    apply (next_iff k q).mpr
    intro x y
    obtain ⟨g,n⟩ := mem_sdiff.mp y
    obtain ⟨u,rfl⟩ := omegaZ_cases (l v)
    obtain ⟨a,rfl⟩ := omegaZ_cases (l g)
    rcases lt_trichotomy u a with h|rfl|h
    · exact ⟨_,v,natZ_lt.mpr h⟩
    · exact (n w).elim
    exact (z _ g (natZ_lt.mpr h)).elim
  rw [live_iff q y,live_iff k y,mem_sdiff,eq _ y]

theorem countable (m : ModelsZF D) (k : I ∈ CountableIn D K) :
    Available D I := by
  obtain ⟨F,h,f⟩ := count_emb m k
  have old := (countable_parts k).1
  have c := cantor_mem m
  have z := m.empty
  have a : edgeSet D ∈ D := by
    apply Rel.sep m (m.product c c)
    unfold left right
    uniform
  have b : live D I F ∈ D := by
    apply Rel.sep m (m.product c old)
    unfold left right
    uniform
  have w : omegaZ ∈ Cantor D := mem_powers.mpr ⟨m.omega_mem,fun _ v => v⟩
  exact ⟨_,a,_,b,⟨_,w,fun _ j => (live_iff w j).mpr (f.1 _ j)⟩,choice m f h,win f⟩

theorem below (m : ModelsZF D) (k : OmegaOne D K) : ∀ i ∈ K, Available D i :=
  fun _ h => countable m (k.small _ h)

end Cuts
end
end UniversalDet.Literature
