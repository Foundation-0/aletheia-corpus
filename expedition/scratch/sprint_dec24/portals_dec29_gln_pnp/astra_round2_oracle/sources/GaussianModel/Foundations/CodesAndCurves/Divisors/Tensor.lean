import GaussianModel.Foundations.CodesAndCurves.Divisors.TwistedDegree
import GaussianModel.Foundations.Sheaves.Slopes.Product

noncomputable section
namespace GaussianFoundations.Parts
open Lin.Sub Sheaf Places Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site} {X X' : L.Sub ι} {Y Y' : L.Sub κ}
  {B : L.Sheaf ι} {C : L.Sheaf κ}

theorem lies_box {I : ι → L.Sheaf Unit} (o : ∀ i, Lies S (I i)) : Lies S (box I) := (Lies S).inter fun i => (Lies S).comap (o i)

theorem box_product {I : ι → L.Sheaf Unit} {I' : κ → L.Sheaf Unit} (o : ∀ i, Lies S (I i)) (o' : ∀ k, Lies Sᶜ (I' k)) (s : ∀ i, sat (I i) = ⊤)
    (s' : ∀ k, sat (I' k) = ⊤) : box I ⊠ box I' = box fun p => I p.1 * I' p.2 := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  have a := Lies.apart_compl (lies_box o) (lies_box o')
  have b i k := Lies.apart_compl (o i) (o' k)
  refine eq_of_le (fun x h => mem_box.2 fun p => ?_) (by rw [sat_product a, sat_box s, sat_box s']; intro _; simp) ?_
  · have := product_mono (F := (box I).map (.pull fun _ : Unit => p.1)) (G := (box I').map (.pull fun _ : Unit => p.2))
      (Lies.apart_compl (o p.1) (Class.map _ (lies_box o'))) (b p.1 p.2) (map_le_iff.2 fun x h => by simp_all) (map_le_iff.2 fun x h => by simp_all)
    rw [map_product_map _ _ a] at this
    rw [mul_def, smul_def]; simpa using this ⟨x, h, rfl⟩
  · rw [height_product a, sat_box s, sat_box s']
    simp [height_mul (b _ _), s, s', Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.mul_sum]

structure Within (S : Set Site) (B : L.Sheaf ι) (X : L.Sub ι) : Prop where
  lies : Lies S B
  full : sat B = ⊤
  on : On S X
  bdl : Bdl X

namespace Within

theorem sat_eq (x : Within S B X) : sat (sheaf X ⊓ B) = X := by simp [x.full, x.bdl]

theorem inf (x : Within S B X) : Lies S (sheaf X ⊓ B) := Class.inf _ (lies_sheaf x.on) x.lies

theorem saturated (x' : Within S B X') (x : Within S B X) (l : X' ≤ X) : sheaf X ⊓ B ⊓ sheaf (sat (sheaf X' ⊓ B)) = sheaf X' ⊓ B := by
  rw [x'.sat_eq, inf_right_comm, inf_eq_right.2 (sheaf_mono x.bdl l)]

theorem H0_le (x' : Within S B X') (x : Within S B X) (l : X' ≤ X) {w m : ℝ}
    (h : ∀ Z, Bdl Z → X' ≤ Z → Z ≤ X → height (sheaf X' ⊓ B) - height (sheaf Z ⊓ B) + w * (rk Z - rk X') ≤ m) :
    H0 (sheaf X' ⊓ B) (sheaf X ⊓ B) w ≤ m := Sheaf.H0_le (inf_le_inf_right _ (sheaf_mono x.bdl l)) fun G a b => by
  rw [x'.sat_eq]
  linarith [h _ (isBundle_sat G) (x'.sat_eq ▸ sat.mono a) (x.sat_eq ▸ sat.mono b), height_anti (le_inf (le_sheaf_sat G) (b.trans inf_le_right)) (by simp)]

theorem tens (x : Within S B X) (y : Within Sᶜ C Y) : sheaf (X.tens Y) ⊓ B ⊠ C = (sheaf X ⊓ B) ⊠ (sheaf Y ⊓ C) := by
  rw [inf_comm _ B, inf_sheaf_product ⟨S, x.lies, y.inf⟩ ⟨S, lies_sheaf x.on, y.inf⟩, inf_comm _ C,
    product_inf_sheaf ⟨S, x.lies, y.lies⟩ ⟨S, x.lies, lies_sheaf y.on⟩, sheaf_tens x.bdl y.bdl, Lin.Sub.tens]
  order

theorem height_tens (x : Within S B X) (y : Within Sᶜ C Y) :
    height (sheaf (X.tens Y) ⊓ B ⊠ C) = rk Y * height (sheaf X ⊓ B) + rk X * height (sheaf Y ⊓ C) := by
  rw [x.tens y, height_product ⟨S, x.inf, y.inf⟩, x.sat_eq, y.sat_eq]

variable (x' : Within S B X') (x : Within S B X) (y' : Within Sᶜ C Y') (y : Within Sᶜ C Y) (l : X' ≤ X) (k : Y' ≤ Y)
include x' x y' y l k

theorem sup : sheaf (X'.tens Y ⊔ X.tens Y') ⊓ B ⊠ C = (sheaf X' ⊓ B) ⊠ (sheaf Y ⊓ C) ⊔ (sheaf X ⊓ B) ⊠ (sheaf Y' ⊓ C) := by
  rw [← saturated_quotProduct x'.inf x.inf y'.inf y.inf (x'.saturated x l) (y'.saturated y k), sat_quotProduct x'.inf x.inf y'.inf y.inf,
    x.sat_eq, y.sat_eq, x'.sat_eq, y'.sat_eq, ← x.tens y, inf_right_comm,
    inf_eq_right.2 (sheaf_mono (Bdl.tens x.bdl y.bdl) (sup_le (by gcongr) (by gcongr)))]

theorem height_sup : height (sheaf (X'.tens Y ⊔ X.tens Y') ⊓ B ⊠ C) =
    height (sheaf (X'.tens Y) ⊓ B ⊠ C) + height (sheaf (X.tens Y') ⊓ B ⊠ C) - height (sheaf (X'.tens Y') ⊓ B ⊠ C) := by
  have := height_quotProduct x'.inf x.inf y'.inf y.inf (x'.saturated x l) (y'.saturated y k)
  rw [← sup x' x y' y l k, ← x.tens y, x.sat_eq, y.sat_eq, x'.sat_eq, y'.sat_eq] at this
  linarith [x.height_tens y, x'.height_tens y, x.height_tens y', x'.height_tens y']

theorem slopes {Z} (z : Bdl Z) (a : X'.tens Y ⊔ X.tens Y' ≤ Z) (b : Z ≤ X.tens Y) (v w : ℝ) :
    height (sheaf (X'.tens Y ⊔ X.tens Y') ⊓ B ⊠ C) - height (sheaf Z ⊓ B ⊠ C) + (v + w) * (rk Z - rk (X'.tens Y ⊔ X.tens Y')) ≤
      (rk Y - rk Y') * H0 (sheaf X' ⊓ B) (sheaf X ⊓ B) v + (rk X - rk X') * H0 (sheaf Y' ⊓ C) (sheaf Y ⊓ C) w := by
  have := H0_quotProduct_le x'.inf x.inf y'.inf y.inf (x'.saturated x l) (y'.saturated y k) v w
  rw [← sup x' x y' y l k, ← x.tens y, x.sat_eq, y.sat_eq, x'.sat_eq, y'.sat_eq] at this
  have s : sat (B ⊠ C) = ⊤ := by rw [sat_product ⟨S, x.lies, y.lies⟩, x.full, y.full]; ext; simp
  simpa [s, z, Bdl.sup (Bdl.tens x'.bdl y.bdl) (Bdl.tens x.bdl y'.bdl)] using
    (le_H0 (inf_le_inf_right _ (sheaf_mono z a)) (inf_le_inf_right _ (sheaf_mono (Bdl.tens x.bdl y.bdl) b)) _).trans this

end Within

variable [Places L] {J : ι → L.Place → ℝ} {J' : κ → L.Place → ℝ}

def Uniform (J : ι → L.Place → ℝ) (c : ℕ → ℝ) (B : ℕ → L.Sheaf ι) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ X, Bdl X → |twistDeg J X - (rk X * c n - height (sheaf X ⊓ B n))| < ε

theorem Uniform.tendsto {c B} (h : Uniform J c B) (X) (x : Bdl X := by in_class) :
    Tendsto (fun n => rk X * c n - height (sheaf X ⊓ B n)) atTop (𝓝 (twistDeg J X)) :=
  Metric.tendsto_nhds.2 fun ε p => (h ε p).mono fun _ k => (dist_comm ..).trans_lt (k X x)

variable (h : ∀ i, Good (J i)) (h' : ∀ k, Good (J' k))
include h h'

theorem exists_uniform (o' : On S X') (o : On S X) (p' : On Sᶜ Y') (p : On Sᶜ Y) (x' : Bdl X') (x : Bdl X) (y' : Bdl Y') (y : Bdl Y) :
    ∃ R c d B C, Uniform J c B ∧ Uniform J' d C ∧ Uniform (fun p : ι × κ => J p.1 + J' p.2) (fun n => c n + d n) (fun n => B n ⊠ C n) ∧
      ∀ n, Within R (B n) X' ∧ Within R (B n) X ∧ Within Rᶜ (C n) Y' ∧ Within Rᶜ (C n) Y := by
  obtain ⟨T, l, c, q⟩ := On.exists_countable_family (X := fun b => cond b Y Y') (Bool.forall_bool.2 ⟨p', p⟩)
  obtain ⟨K, _, F, -⟩ := exists_frame h
  obtain ⟨K', _, G, -⟩ := exists_frame h'
  obtain ⟨I, F, a⟩ := F.off c
  obtain ⟨A, c', r', r, a'⟩ := Site.exists_large ((eventually_on X').and ((eventually_on X).and
    (eventually_countable_forall.2 fun n => eventually_all.2 fun i => eventually_lies (I n i))))
  obtain ⟨I', G, b⟩ := G.off c'
  replace a n i := Lies.inter (a' n i) (a n i)
  replace b n k : Lies (A ∩ Tᶜ)ᶜ (I' n k) := Lies.mono (b n k) (by grind)
  have u {X : L.Sub ι} (o : On S X) (r : On A X) (x) n : Within (A ∩ Tᶜ) (box (I n)) X := ⟨lies_box (a n), F.sat n, On.mono (On.inter r o) (by grind), x⟩
  have w {Y : L.Sub κ} (o : On T Y) (y) n : Within (A ∩ Tᶜ)ᶜ (box (I' n)) Y := ⟨lies_box (b n), G.sat n, On.mono o (by grind), y⟩
  refine ⟨_, _, _, _, _, fun _ => F.uniform, fun _ => G.uniform, fun ε e => ?_, fun n => ⟨u o' r' x' n, u o r x n, w (q false) y' n, w (q true) y n⟩⟩
  have H : Frame atTop (fun p : ι × κ => J p.1 + J' p.2) _ fun n p => I n p.1 * I' n p.2 :=
    ⟨F.1.add G.1, fun p => ((F.2 p.1).mul (G.2 p.2) fun n => ⟨_, a n _, b n _⟩).of_eq (by simp; grind)⟩
  obtain ⟨_, i⟩ := F.1
  obtain ⟨_, j⟩ := G.1
  refine (H.uniform e).mono fun n k => ?_
  beta_reduce
  rwa [box_product (a n) (b n) (fun i => (F.2 i).2 n) fun k => (G.2 k).2 n, ← integral_add (i.1 n) (j.1 n)]

theorem twistDeg_tens (o : On S X) (p : On Sᶜ Y) (x : Bdl X) (y : Bdl Y) :
    twistDeg (fun p : ι × κ => J p.1 + J' p.2) (X.tens Y) = rk Y * twistDeg J X + rk X * twistDeg J' Y := by
  obtain ⟨R, c, d, B, C, F, G, H, w⟩ := exists_uniform h h' o o p p x x y y
  refine tendsto_nhds_unique ((H.tendsto (X.tens Y)).congr fun n => ?_) (((F.tendsto X).const_mul _).add ((G.tendsto Y).const_mul _))
  rw [(w n).1.height_tens (w n).2.2.1, Tensor.rk_tens o p]; ring

variable (o' : On S X') (o : On S X) (p' : On Sᶜ Y') (p : On Sᶜ Y) (x' : Bdl X') (x : Bdl X) (y' : Bdl Y') (y : Bdl Y) (l : X' ≤ X) (k : Y' ≤ Y)
include o' o p' p x' x y' y l k

theorem twistDeg_sup : letI d := twistDeg fun p : ι × κ => J p.1 + J' p.2
    d (X'.tens Y ⊔ X.tens Y') = d (X'.tens Y) + d (X.tens Y') - d (X'.tens Y') := by
  obtain ⟨R, c, d, B, C, -, -, H, w⟩ := exists_uniform h h' o' o p' p x' x y' y
  refine tendsto_nhds_unique ((H.tendsto (X'.tens Y ⊔ X.tens Y')).congr fun n => ?_)
    (((H.tendsto (X'.tens Y)).add (H.tendsto (X.tens Y'))).sub (H.tendsto (X'.tens Y')))
  have r := rk_sup_add_inf (X'.tens Y) (X.tens Y')
  rw [show X'.tens Y ⊓ X.tens Y' = X'.tens Y' from le_antisymm (inf_le_inf inf_le_left inf_le_right) (le_inf (by gcongr) (by gcongr))] at r
  rw [(w n).1.height_sup (w n).2.1 (w n).2.2.1 (w n).2.2.2 l k, eq_sub_of_add_eq r]; ring

theorem twistDeg_slopes {a b : ℝ} (s : ∀ Z, Bdl Z → X' ≤ Z → Z ≤ X → twistDeg J Z - twistDeg J X' ≤ a * (rk Z - rk X'))
    (t : ∀ Z, Bdl Z → Y' ≤ Z → Z ≤ Y → twistDeg J' Z - twistDeg J' Y' ≤ b * (rk Z - rk Y')) {Z} (z : Bdl Z) (lo : X'.tens Y ⊔ X.tens Y' ≤ Z)
    (hi : Z ≤ X.tens Y) : letI d := twistDeg fun p : ι × κ => J p.1 + J' p.2
    d Z - d (X'.tens Y ⊔ X.tens Y') ≤ (a + b) * (rk Z - rk (X'.tens Y ⊔ X.tens Y')) := by
  obtain ⟨R, c, d, B, C, F, G, H, w⟩ := exists_uniform h h' o' o p' p x' x y' y
  refine le_of_forall_pos_le_add fun δ e => ?_
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt e (2 * (1 + (rk X - rk X') + (rk Y - rk Y')))
  obtain ⟨n, F, G, H⟩ := ((F ε e).and ((G ε e).and (H ε e))).exists
  obtain ⟨u', u, w', w⟩ := w n
  simp only [abs_lt] at F G H
  have i := u'.H0_le u l (w := c n - a) (m := 2 * ε) fun Z z lo hi => by linarith [s Z z lo hi, (F Z z).1, (F X' x').2]
  have j := w'.H0_le w k (w := d n - b) (m := 2 * ε) fun Z z lo hi => by linarith [t Z z lo hi, (G Z z).1, (G Y' y').2]
  linarith [u'.slopes u w' w l k z lo hi (c n - a) (d n - b), (H Z z).2, (H _ (Bdl.sup (Bdl.tens x' y) (Bdl.tens x y'))).1,
    mul_le_mul_of_nonneg_left i (sub_nonneg.2 (rk_mono k)), mul_le_mul_of_nonneg_left j (sub_nonneg.2 (rk_mono l))]

end GaussianFoundations.Parts
