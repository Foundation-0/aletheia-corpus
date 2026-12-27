module

public import LineAllEvenRecord38.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

noncomputable section

namespace LineEven38

abbrev G := ℤ × ℤ × ℤ

def points : List G :=
  [(0,0,-1), (2,0,-1), (0,2,-1), (0,0,1),
   (-2,-2,-1), (-2,-2,1), (2,0,1), (0,2,1),
   (-5,-3,0), (-4,-5,0),
   (-3,-3,0), (-3,-2,0), (-3,-1,0), (-3,0,0), (-3,1,0),
   (-1,-4,0), (-1,-2,0), (-1,-1,0), (-1,0,0),
   (-1,1,0), (-1,4,0),
   (0,-3,0), (0,-1,0), (0,1,0), (0,3,0),
   (1,-2,0), (1,0,0), (1,1,0), (1,3,0),
   (2,-1,0), (2,1,0), (2,3,0), (2,5,0),
   (3,-2,0), (3,0,0), (3,3,0), (4,3,0), (5,1,0)]

def diff (a b : G) : G :=
  (a.1 - b.1, a.2.1 - b.2.1, a.2.2 - b.2.2)

def key (d x : G) : G :=
  (x.1 * d.2.1 - x.2.1 * d.1,
   x.1 * d.2.2 - x.2.2 * d.1,
   x.2.1 * d.2.2 - x.2.2 * d.2.1)

def tally : List G → ℕ
  | [] => 0
  | x :: xs => tally xs + if xs.contains x then 0 else 1

def test (P : List G) (a b : G) : Bool :=
  tally (P.map (key (diff a b))) % 2 == 0

def scan (P : List G) : List G → Bool
  | [] => true
  | a :: xs => xs.all (test P a) && scan P xs

theorem tally_map (f : G → G) (xs : List G) :
    tally (xs.map f) = (xs.toFinset.image f).card := by
  induction xs with
  | nil => simp [tally]
  | cons a xs ih =>
    rw [List.map_cons, tally, ih, List.toFinset_cons,
      Finset.image_insert]
    have h :
        (xs.map f).contains (f a) = true ↔
          f a ∈ xs.toFinset.image f := by
      simp only [List.contains_iff_mem, List.mem_map,
        Finset.mem_image, List.mem_toFinset]
    split_ifs with hc
    · rw [Nat.add_zero, Finset.insert_eq_of_mem (h.mp hc)]
    · rw [Finset.card_insert_of_notMem (mt h.mpr hc)]

theorem scan_cons {P xs : List G} {a : G}
    (h : xs.all (test P a) = true)
    (ht : scan P xs = true) :
    scan P (a :: xs) = true := by
  rw [scan, Bool.and_eq_true]
  exact ⟨h, ht⟩

theorem covered (P xs : List G)
    (ok : scan P xs = true)
    {a b : G} (ha : a ∈ xs) (hb : b ∈ xs) (hne : a ≠ b) :
    test P a b = true ∨ test P b a = true := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rw [scan, Bool.and_eq_true, List.all_eq_true] at ok
    rcases List.mem_cons.mp ha with hx | hx
    · subst x
      exact Or.inl
        (ok.1 b ((List.mem_cons.mp hb).resolve_left (Ne.symm hne)))
    rcases List.mem_cons.mp hb with hy | hy
    · subst x
      exact Or.inr (ok.1 a hx)
    exact ih ok.2 hx hy

theorem size_certificate :
    points.toFinset.card = 38 := by
  decide +kernel

theorem parity_certificate :
    scan points points = true := by
  unfold points
  repeat
    apply scan_cons
    · decide +kernel
  decide +kernel

def pt (a : G) : E :=
  WithLp.toLp 2 ![(a.1 : ℝ), (a.2.1 : ℝ), (a.2.2 : ℝ)]

def castG (a : G) : ℝ × ℝ × ℝ :=
  (a.1, a.2.1, a.2.2)

lemma pt0 (a : G) : pt a 0 = (a.1 : ℝ) := rfl
lemma pt1 (a : G) : pt a 1 = (a.2.1 : ℝ) := rfl
lemma pt2 (a : G) : pt a 2 = (a.2.2 : ℝ) := rfl

lemma addAt (x y : E) (i : Fin 3) :
    (x + y) i = x i + y i := rfl

lemma subAt (x y : E) (i : Fin 3) :
    (x - y) i = x i - y i := rfl

lemma smulAt (c : ℝ) (x : E) (i : Fin 3) :
    (c • x) i = c * x i := rfl

lemma ext3 {x y : E}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem castG_injective : Function.Injective castG := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
  simpa [castG] using h

theorem pt_injective : Function.Injective pt := by
  intro a b h
  apply castG_injective
  change (pt a 0, pt a 1, pt a 2) =
    (pt b 0, pt b 1, pt b 2)
  rw [h]

lemma pt_diff (a b : G) :
    pt (diff a b) = pt a - pt b := by
  apply ext3 <;>
    simp only [subAt, pt0, pt1, pt2, diff, Int.cast_sub]

def wedge (d x : E) : ℝ × ℝ × ℝ :=
  (x 0 * d 1 - x 1 * d 0,
   x 0 * d 2 - x 2 * d 0,
   x 1 * d 2 - x 2 * d 1)

lemma cast_key (d x : G) :
    castG (key d x) = wedge (pt d) (pt x) := by
  simp [castG, key, wedge, pt0, pt1, pt2]

lemma line_eq (d x y : E) :
    line d x = line d y ↔ ∃ t : ℝ, x = y + t • d := by
  constructor
  · intro h
    have hx : x ∈ line d x := ⟨0, by simp⟩
    rw [h] at hx
    exact hx
  · rintro ⟨t, rfl⟩
    ext z
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨t + s, by rw [add_smul, add_assoc]⟩
    · rintro ⟨s, rfl⟩
      refine ⟨s - t, ?_⟩
      rw [sub_smul, add_assoc, add_comm (t • d), sub_add_cancel]

lemma mkQ_eq_iff_line_eq (d x y : E) :
    (Submodule.span ℝ {d}).mkQ x = (Submodule.span ℝ {d}).mkQ y ↔ line d x = line d y := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
    Submodule.mem_span_singleton, line_eq]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, eq_add_of_sub_eq' ht.symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, by abel⟩

lemma line_scale {c : ℝ} (hc : c ≠ 0) (d x : E) :
    line (c • d) x = line d x := by
  ext z
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨s * c, by rw [mul_smul]⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s / c, by rw [smul_smul, div_mul_cancel₀ _ hc]⟩

lemma wedge_eq {d : E} (hd : d ≠ 0) (x y : E) :
    wedge d x = wedge d y ↔ line d x = line d y := by
  rw [line_eq]
  simp only [wedge, Prod.mk.injEq]
  constructor
  · rintro ⟨h01, h02, h12⟩
    have ratio (i j : Fin 3) (hi : d i ≠ 0)
        (h : x i * d j - x j * d i =
             y i * d j - y j * d i) :
        x j = (y + ((x i - y i) / d i) • d) j := by
      rw [addAt, smulAt]
      apply mul_right_cancel₀ hi
      rw [add_mul, mul_right_comm ((x i - y i) / d i) (d j) (d i),
        div_mul_cancel₀ _ hi, sub_mul]
      linarith only [h]
    by_cases h0 : d 0 = 0
    · by_cases h1 : d 1 = 0
      · have h2 : d 2 ≠ 0 := by
          intro hz
          exact hd (ext3 (x := d) (y := 0) h0 h1 hz)
        refine ⟨(x 2 - y 2) / d 2, ?_⟩
        apply ext3
        · apply ratio 2 0 h2
          linarith only [h02]
        · apply ratio 2 1 h2
          linarith only [h12]
        · exact ratio 2 2 h2 (by ring)
      · refine ⟨(x 1 - y 1) / d 1, ?_⟩
        apply ext3
        · apply ratio 1 0 h1
          linarith only [h01]
        · exact ratio 1 1 h1 (by ring)
        · exact ratio 1 2 h1 h12
    · refine ⟨(x 0 - y 0) / d 0, ?_⟩
      apply ext3
      · exact ratio 0 0 h0 (by ring)
      · exact ratio 0 1 h0 h01
      · exact ratio 0 2 h0 h02
  · rintro ⟨t, rfl⟩
    simp only [addAt, smulAt]
    exact ⟨by ring, by ring, by ring⟩

theorem image_card_congr
    {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (s : Finset α) (f : α → β) (g : α → γ)
    (h : ∀ x y, f x = f y ↔ g x = g y) :
    (s.image f).card = (s.image g).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hm : f a ∈ s.image f ↔ g a ∈ s.image g := by
      simp only [Finset.mem_image, h]
    rw [Finset.image_insert, Finset.image_insert]
    by_cases hf : f a ∈ s.image f
    · rw [Finset.insert_eq_of_mem hf,
        Finset.insert_eq_of_mem (hm.mp hf), ih]
    · rw [Finset.card_insert_of_notMem hf,
        Finset.card_insert_of_notMem (mt hm.mpr hf), ih]

theorem certificate_sound (P : List G)
    (hn : P.toFinset.card % 2 = 0)
    (ok : scan P P = true) :
    IsLineAllEven (pt '' (↑P.toFinset : Set G)) := by
  classical
  intro d _hd
  let f : G → Set E := fun x => line d (pt x)
  rw [Set.image_image]
  change Even (f '' (↑P.toFinset : Set G)).ncard
  rw [← Finset.coe_image, Set.ncard_coe_finset, Nat.even_iff]
  have step (a b : G) (hne : a ≠ b)
      (he : f a = f b) (ht : test P a b = true) :
      (P.toFinset.image f).card % 2 = 0 := by
    obtain ⟨c, hc⟩ := (line_eq d (pt a) (pt b)).mp he
    have heq : pt (diff a b) = c • d := by
      rw [pt_diff, hc, add_sub_cancel_left]
    have nz : pt (diff a b) ≠ 0 := by
      rw [pt_diff]
      exact sub_ne_zero.mpr (fun h => hne (pt_injective h))
    have hcn : c ≠ 0 := by
      intro hz
      apply nz
      rw [heq, hz, zero_smul]
    have rel (x y : G) :
        key (diff a b) x = key (diff a b) y ↔ f x = f y := by
      calc
        _ ↔ castG (key (diff a b) x) =
            castG (key (diff a b) y) :=
          castG_injective.eq_iff.symm
        _ ↔ line d (pt x) = line d (pt y) := by
          rw [cast_key, cast_key, wedge_eq nz, heq,
            line_scale hcn, line_scale hcn]
    have hcard := image_card_congr P.toFinset (key (diff a b)) f rel
    unfold test at ht
    rw [beq_iff_eq, tally_map, hcard] at ht
    exact ht
  by_cases hc : ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ f a = f b
  · obtain ⟨a, ha, b, hb, hne, he⟩ := hc
    rcases covered P P ok ha hb hne with ht | ht
    · exact step a b hne he ht
    · exact step b a (Ne.symm hne) he.symm ht
  · have hi : Set.InjOn f (↑P.toFinset : Set G) := by
      intro a ha b hb he
      by_contra hne
      exact hc ⟨a, List.mem_toFinset.mp ha, b,
        List.mem_toFinset.mp hb, hne, he⟩
    rw [Finset.card_image_of_injOn hi]
    exact hn

def cloud : Set E := pt '' (↑points.toFinset : Set G)

theorem cloud_finite : cloud.Finite :=
  points.toFinset.finite_toSet.image pt

theorem cloud_card : cloud.ncard = 38 := by
  classical
  unfold cloud
  rw [← Finset.coe_image, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ pt_injective,
    size_certificate]

theorem cloud_nonempty : cloud.Nonempty :=
  ⟨pt (0, 0, -1), (0, 0, -1), List.mem_toFinset.mpr (by decide), rfl⟩

theorem cloud_even : IsLineAllEven cloud := by
  apply certificate_sound points
  · norm_num [size_certificate]
  · exact parity_certificate

theorem cloud_even_fc : IsLineAllEvenFC cloud := by
  classical
  refine ⟨cloud_finite, cloud_nonempty, fun u hu => ?_⟩
  have h1 : Even (line u '' cloud).ncard := cloud_even u hu
  unfold lineCountFC cloud at *
  rw [Set.image_image] at h1 ⊢
  have h1_eq : ((fun x => line u (pt x)) '' (↑points.toFinset : Set G)).ncard =
      (points.toFinset.image (fun x => line u (pt x))).card := by
    rw [← Finset.coe_image, Set.ncard_coe_finset]
  have h2_eq : ((fun x => (Submodule.span ℝ {u}).mkQ (pt x)) '' (↑points.toFinset : Set G)).ncard =
      (points.toFinset.image (fun x => (Submodule.span ℝ {u}).mkQ (pt x))).card := by
    rw [← Finset.coe_image, Set.ncard_coe_finset]
  rw [h1_eq] at h1
  rw [h2_eq]
  have hcong := image_card_congr points.toFinset
    (fun x => (Submodule.span ℝ {u}).mkQ (pt x))
    (fun x => line u (pt x))
    (fun a b => mkQ_eq_iff_line_eq u (pt a) (pt b))
  rwa [hcong]

theorem cloud_spans : affineSpan ℝ cloud = ⊤ := by
  have inc (a : G) (ha : a ∈ points) :
      pt a ∈ affineSpan ℝ cloud := by
    apply subset_affineSpan
    exact ⟨a, List.mem_toFinset.mpr ha, rfl⟩
  have hp := inc (0,0,-1) (by decide +kernel)
  have hq := inc (2,0,-1) (by decide +kernel)
  have hr := inc (0,2,-1) (by decide +kernel)
  have hs := inc (0,0,1) (by decide +kernel)
  have move (t : ℝ) {u v w : E}
      (hu : u ∈ affineSpan ℝ cloud)
      (hv : v ∈ affineSpan ℝ cloud)
      (hw : w ∈ affineSpan ℝ cloud) :
      t • (u - v) + w ∈ affineSpan ℝ cloud := by
    change t • (u -ᵥ v) +ᵥ w ∈ affineSpan ℝ cloud
    apply (affineSpan ℝ cloud).smul_vsub_vadd_mem <;> assumption
  apply top_unique
  intro x _
  have hx : x =
      (x 0 / 2) • (pt (2,0,-1) - pt (0,0,-1)) +
      ((x 1 / 2) • (pt (0,2,-1) - pt (0,0,-1)) +
      (((x 2 + 1) / 2) • (pt (0,0,1) - pt (0,0,-1)) +
      pt (0,0,-1))) := by
    apply ext3 <;>
      simp only [addAt, subAt, smulAt, pt0, pt1, pt2] <;>
      linarith
  rw [hx]
  exact move _ hq hp (move _ hr hp (move _ hs hp hp))

theorem record_38 :
    ∃ S : Set (EuclideanSpace ℝ (Fin 3)),
      S.Finite ∧ S.ncard = 38 ∧
      affineSpan ℝ S = ⊤ ∧ IsLineAllEven S :=
  ⟨cloud, cloud_finite, cloud_card, cloud_spans, cloud_even⟩

/-- Exact DeepMind `FormalConjectures` upper-bound theorem (`n = 38 < 40`). -/
theorem non_planar_line_all_even_38 :
    ∃ S : Set (EuclideanSpace ℝ (Fin 3)),
      IsLineAllEvenFC S ∧ affineSpan ℝ S = ⊤ ∧ S.ncard = 38 :=
  ⟨cloud, cloud_even_fc, cloud_spans, cloud_card⟩

end LineEven38

end
