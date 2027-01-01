import Erdos1183.TerminalNear
import Erdos1183.TerminalPhysical

/-! Symmetric scaled integer boxes. Coefficients may have arbitrary
size; only the allowed digit ranges enter the support count. -/

namespace Erdos1183.Terminal.Neighbourhood

open Finset
open scoped Classical

variable {J : Type*} [Fintype J] {g : J → ℤ} {r : J → ℕ}
variable {d : ℤ} {s b m : ℕ} {x : ℤ}

noncomputable def sumsBox (g : J → ℤ) (r : J → ℕ) (m : ℕ) :=
  (Fintype.piFinset fun j => signedRange (m*r j)).image
    (fun f : J → ℤ => ∑ j, g j*f j)

@[simp] theorem mem_sumsBox : x ∈ sumsBox g r m ↔
    ∃ f : J → ℤ, (∀ j, (f j).natAbs ≤ m*r j) ∧ ∑ j, g j*f j = x := by
  simp only [sumsBox,mem_image,Fintype.mem_piFinset,mem_signedRange]

noncomputable def box (g : J → ℤ) (r : J → ℕ) : Neighbourhood where
  sets := sumsBox g r
  zero m := mem_sumsBox.mpr ⟨fun _ => 0,by simp,by simp⟩
  mono := by
    intro i j hij x hx
    obtain ⟨f,hf,rfl⟩ := mem_sumsBox.mp hx
    exact mem_sumsBox.mpr ⟨f,fun t => (hf t).trans (Nat.mul_le_mul_right _ hij),rfl⟩
  neg := by
    intro i x hx
    obtain ⟨f,hf,rfl⟩ := mem_sumsBox.mp hx
    exact mem_sumsBox.mpr ⟨fun j => -f j,by simpa using hf,by simp [sum_neg_distrib]⟩
  add := by
    intro i j x y hx hy
    obtain ⟨f,hf,rfl⟩ := mem_sumsBox.mp hx
    obtain ⟨u,hu,rfl⟩ := mem_sumsBox.mp hy
    refine mem_sumsBox.mpr ⟨fun t => f t + u t,?_,by simp [mul_add,sum_add_distrib]⟩
    intro t
    rw [Nat.add_mul]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hf t) (hu t))

theorem card_box (g : J → ℤ) (r : J → ℕ) (m : ℕ) :
    ((box g r).sets m).card ≤ ∏ j, (2*(m*r j)+1) := by
  change (sumsBox g r m).card ≤ _
  exact card_image_le.trans (by simp [Fintype.card_piFinset])

noncomputable def plus (D T : Neighbourhood) : Neighbourhood where
  sets n := (D.sets n ×ˢ T.sets n).image fun p => p.1+p.2
  zero n := mem_image.mpr ⟨(0,0),mem_product.mpr ⟨D.zero _,T.zero _⟩,by simp⟩
  mono := by
    intro i j hij
    exact image_mono _ (product_subset_product (D.mono hij) (T.mono hij))
  neg := by
    intro i x hx
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    exact mem_image.mpr ⟨(-a,-b),mem_product.mpr ⟨D.neg ha,T.neg hb⟩,by simp; ring⟩
  add := by
    intro i j x y hx hy
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨c,e⟩,hq,rfl⟩ := mem_image.mp hy
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    obtain ⟨hc,he⟩ := mem_product.mp hq
    exact mem_image.mpr ⟨(a+c,b+e),mem_product.mpr ⟨D.add ha hc,T.add hb he⟩,by dsimp; ring⟩

theorem mem_plus {D T : Neighbourhood} {x y : ℤ}
    (hx : x ∈ D.sets m) (hy : y ∈ T.sets m) : x+y ∈ (D.plus T).sets m :=
  mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩

theorem card_plus (D T : Neighbourhood) (m : ℕ) :
    ((D.plus T).sets m).card ≤ (D.sets m).card*(T.sets m).card :=
  card_image_le.trans_eq (card_product _ _)

noncomputable def line (d : ℤ) (s : ℕ) := box (fun _ : Unit => d) (fun _ => s)

theorem mem_line (d : ℤ) (hx : x.natAbs ≤ m*s) : d*x ∈ (line d s).sets m :=
  mem_sumsBox.mpr ⟨fun _ => x,fun _ => hx,by simp⟩

theorem card_line (d : ℤ) (s m : ℕ) : ((line d s).sets m).card ≤ 2*(m*s)+1 := by
  simpa [line] using card_box (fun _ : Unit => d) (fun _ => s) m

noncomputable def verticalBox (g : J → ℤ) (r : J → ℕ) (d : ℤ) (s b : ℕ) :=
  ((line d s).plus (line 1 b)).plus (box g r)

theorem mem_verticalBox {u v : ℤ} {f : J → ℤ}
    (hu : u.natAbs ≤ s) (hv : v.natAbs ≤ b)
    (hf : ∀ j, (f j).natAbs ≤ r j) :
    d*u+v+∑ j, g j*f j ∈ (verticalBox g r d s b).sets 1 := by
  have h1 : d*u ∈ (line d s).sets 1 := mem_line _ (by simpa using hu)
  have h2 : v ∈ (line 1 b).sets 1 := by
    simpa using mem_line 1 (show v.natAbs ≤ 1*b by simpa using hv)
  exact mem_plus (mem_plus h1 h2) (mem_sumsBox.mpr ⟨f,by simpa using hf,rfl⟩)

theorem card_verticalBox (g : J → ℤ) (r : J → ℕ) (d : ℤ) (s b m : ℕ) :
    ((verticalBox g r d s b).sets m).card ≤
    (2*(m*s)+1)*(2*(m*b)+1)*∏ j, (2*(m*r j)+1) :=
  (card_plus _ _ _).trans (Nat.mul_le_mul
    ((card_plus _ _ _).trans (Nat.mul_le_mul (card_line _ _ _) (card_line _ _ _))) (card_box _ _ _))

end Erdos1183.Terminal.Neighbourhood
