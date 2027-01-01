import Continuum.Representatives
namespace CanonicalContinuum.Coding
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Matrix
noncomputable section
variable {M I R K C D B E F G J H U V X A L x y z t u i j a b c : Z}

variable {κ : UniversalDet.Ord} {p q r s T : Z}
local notation "λ₀" => κ.toZFSet
local notation "P₀" => poset M I R λ₀ I
local notation "S₀" => inclusion P₀

local notation "A₀" => prod I λ₀
local notation "L₀" => order I R λ₀
local notation "F₀" => space M A₀

variable {W Y : Z}
local notation "Q₀" => preserving M I R λ₀ C B H
local notation "U₀" => assignments M I H

variable {N : Z}
local notation "g₀" => realized I λ₀ G
local notation "x₀" => readBits λ₀ G T
local notation "z₀" => classes M I λ₀ W g₀

local notation "V₀" => extension M G
local notation "Y₁" => tags M I λ₀

namespace Setting
variable (d : Setting M I R κ)
include d

theorem same_regions (g : Generic M P₀ S₀ G) : Region V₀ I R J ↔ Region M I R J :=
  ⟨fun u => ⟨d.short_absolute g d.toBoard.all.1 d.size u.1 u.2.1,u.2⟩,
    fun u => ⟨(d.forcing d.toBoard.all.1).ground g u.1,u.2⟩⟩

theorem same_lattice (g : Generic M P₀ S₀ G) : lattice V₀ I R = lattice M I R := by
  ext J
  rw [lattice,lattice,mem_sep,mem_sep,in_space,in_space]
  exact and_congr (and_congr_right fun k =>
    ⟨fun u => d.short_absolute g d.toBoard.all.1 d.size u k,
      fun u => (d.forcing d.toBoard.all.1).ground g u⟩) Iff.rfl

theorem same_filters (g : Generic M P₀ S₀ G) :
    AllFilters V₀ I R W ↔ AllFilters M I R W := by
  have eq := d.same_lattice g
  constructor
  · rintro ⟨w,s,f⟩
    rw [eq] at s
    exact ⟨d.subsets_old g w s,s,f.top,
      fun j h => f.up ((d.same_regions g).mpr j) ((d.same_regions g).mpr h),
      fun j h => f.meet ((d.same_regions g).mpr j) ((d.same_regions g).mpr h)⟩
  rintro ⟨w,s,f⟩
  rw [← eq] at s
  exact ⟨(d.forcing d.toBoard.all.1).ground g w,s,f.top,
    fun j h => f.up ((d.same_regions g).mp j) ((d.same_regions g).mp h),
    fun j h => f.meet ((d.same_regions g).mp j) ((d.same_regions g).mp h)⟩

theorem no_new_families (g : Generic M P₀ S₀ G)
    (a : X ∈ V₀) (k : ∀ W ∈ X, AllFilters V₀ I R W) : X ∈ M := by
  apply d.families_old g a
  intro W h
  have f := (d.same_filters g).mp (k _ h)
  exact in_space.mpr ⟨f.2.1,f.1⟩

theorem degrees (g : Generic M P₀ S₀ G) :
    ∃ F ∈ M, Approx.Surjects λ₀ Y₁ F ∧
      (∀ W, AllFilters V₀ I R W → representative M I λ₀ F G W ∈ V₀ ∧
        representative M I λ₀ F G W ⊆ λ₀ ∧
        ∀ J, Region V₀ I R J → (representative M I λ₀ F G W ∈ intermediateModel M I R λ₀ J G ↔ J ∈ W)) ∧
      (∀ W X, AllFilters V₀ I R W → AllFilters V₀ I R X →
        (Below M V₀ (representative M I λ₀ F G W) (representative M I λ₀ F G X) ↔ X ⊆ W)) ∧
      (∀ x ∈ V₀, x ⊆ λ₀ → ∃! W, AllFilters V₀ I R W ∧
        Below M V₀ x (representative M I λ₀ F G W) ∧ Below M V₀ (representative M I λ₀ F G W) x) := by
  obtain ⟨F,a,h,k,o,u⟩ := d.classification g
  refine ⟨F,a,h,?_,fun _ _ f y => o _ _ ((d.same_filters g).mp f) ((d.same_filters g).mp y),?_⟩
  · intro W w
    obtain ⟨v,s,q⟩ := k _ ((d.same_filters g).mp w)
    exact ⟨v,s,fun _ j => q _ ((d.same_regions g).mp j)⟩
  intro x hx s
  obtain ⟨W,⟨v,t⟩,q⟩ := u _ hx s
  exact ⟨W,⟨(d.same_filters g).mpr v,t⟩,fun X y => q X ⟨(d.same_filters g).mp y.1,y.2⟩⟩

end Setting

end
end CanonicalContinuum.Coding
