import Erdos1183.TreeWindows

/-! Shared strict and relaxed site sets. Only a count of projected
weights and a density estimate in one interval per weight are required. -/

namespace Erdos1183.Tree
open Finset
open scoped Classical BigOperators

structure Tests (T : ℕ) where
  radius : ℕ
  local_radius : radius ≤ T
  names : ℕ → Finset ℕ
  tight : ℕ → ℕ → ℕ → Prop
  relaxed : ℕ → ℕ → ℕ → Prop
  near : ∀ j y x, tight j y x → ∀ z, z ≤ x+radius → x ≤ z+radius → relaxed j y z

namespace Tests

variable {T : ℕ} (C : Tests T) (D : Axis) (a A : ℕ)
  {j y t x z : ℕ} {M ρ : ℝ}

noncomputable def part (j y : ℕ) :=
  (D.region a A T j y).filter (C.relaxed j y)

noncomputable def pieces (j : ℕ) := (C.names j).biUnion (C.part D a A j)

noncomputable def sites := (range D.count).biUnion (C.pieces D a A)

def TrueAt (x : ℕ) : Prop := ∃ t ≤ D.h, ∃ y ∈ C.names (D.groupAt t),
  D.Inside a A T t y x ∧ C.tight (D.groupAt t) y x

noncomputable def core := (C.sites D a A).filter (C.TrueAt D a A)

variable {C D a A}

theorem mem_sites (ht : t ≤ D.h) (hy : y ∈ C.names (D.groupAt t))
    (hx : D.Inside a A T t y x) (hz : z ≤ x+T) (hu : x ≤ z+T)
    (hs : C.relaxed (D.groupAt t) y z) : z ∈ C.sites D a A :=
  mem_biUnion.mpr ⟨_,mem_range.mpr (D.valid _),mem_biUnion.mpr
    ⟨_,hy,mem_filter.mpr ⟨D.region_mem ht hx hz hu,hs⟩⟩⟩

theorem TrueAt.padded (hx : C.TrueAt D a A x) (hz : z ≤ x+C.radius) (hu : x ≤ z+C.radius) :
    z ∈ C.sites D a A := by
  obtain ⟨t,ht,y,hy,hi,hs⟩ := hx
  exact mem_sites ht hy hi (hz.trans (Nat.add_le_add_left C.local_radius _))
    (hu.trans (Nat.add_le_add_left C.local_radius _)) (C.near _ _ _ hs _ hz hu)

theorem mem_core (ht : t ≤ D.h) (hy : y ∈ C.names (D.groupAt t))
    (hx : D.Inside a A T t y x) (hs : C.tight (D.groupAt t) y x) :
    x ∈ C.core D a A := by
  have h : C.TrueAt D a A x := ⟨t,ht,y,hy,hx,hs⟩
  exact mem_filter.mpr ⟨h.padded (Nat.le_add_right _ _) (Nat.le_add_right _ _),h⟩

theorem padded (hx : x ∈ C.core D a A) (hz : z ≤ x+C.radius) (hu : x ≤ z+C.radius) :
    z ∈ C.sites D a A :=
  TrueAt.padded (mem_filter.mp hx).2 hz hu

/-- The density estimate is imposed only on the finite menus at the
chosen crossing parent. -/
structure Sparse (C : Tests T) (D : Axis) (M ρ : ℝ) : Prop where
  nonneg : 0 ≤ ρ
  count : ∀ j < D.count, ((C.names j).card : ℝ) ≤ M
  density : ∀ j < D.count, ∀ y ∈ C.names j, ∀ b L, T ≤ L →
    (((range L).filter fun u => C.relaxed j y (b+u)).card : ℝ) ≤ ρ * L

theorem Sparse.part_bound (h : C.Sparse D M ρ) (hj : j < D.count) (hy : y ∈ C.names j)
    (a A : ℕ) : ((C.part D a A j y).card : ℝ) ≤ ρ * D.extent A T j := by
  have hs : C.part D a A j y ⊆
      (((range (D.extent A T j)).filter fun u =>
        C.relaxed j y (D.start a T j y + u)).image (D.start a T j y + ·)) := by
    intro z hz
    obtain ⟨hz,hs⟩ := mem_filter.mp hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,hs⟩,rfl⟩
  exact (Nat.cast_le.mpr ((card_le_card hs).trans card_image_le)).trans
    (h.density _ hj _ hy _ _ (D.extent_min A T j))

theorem Sparse.pieces_bound (h : C.Sparse D M ρ) (hj : j < D.count) (a A : ℕ) :
    ((C.pieces D a A j).card : ℝ) ≤ M * ρ * D.extent A T j := by
  have hc : (C.pieces D a A j).card ≤ ∑ y ∈ C.names j, (C.part D a A j y).card :=
    card_biUnion_le
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum (fun _ hy => h.part_bound hj hy a A)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.count _ hj) (mul_nonneg h.nonneg (Nat.cast_nonneg _))

theorem Sparse.sites_bound (h : C.Sparse D M ρ) (hM : 0 ≤ M) (a A : ℕ)
    (ht : D.count*T ≤ 3*(D.size+1)) :
    ((C.sites D a A).card : ℝ) ≤ M * ρ * (((3*A+10)*(D.size+1) :  ℕ) : ℝ) := by
  have hc : (C.sites D a A).card ≤ ∑ j ∈ range D.count, (C.pieces D a A j).card :=
    card_biUnion_le
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum (fun _ hj => h.pieces_bound (mem_range.mp hj) a A)).trans ?_
  rw [← mul_sum,← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (D.total_span A ht))
    (mul_nonneg hM h.nonneg)

end Tests
end Erdos1183.Tree

