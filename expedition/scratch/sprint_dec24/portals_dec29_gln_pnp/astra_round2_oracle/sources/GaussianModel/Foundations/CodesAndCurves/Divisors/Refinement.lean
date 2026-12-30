import GaussianModel.Foundations.CodesAndCurves.Divisors.SimpleFunctions
import GaussianModel.Foundations.CodesAndCurves.Divisors.DegreeAxioms
import GaussianModel.Foundations.CodesAndCurves.Divisors.Tensor
import GaussianModel.Foundations.CodesAndCurves.Divisors.Length

noncomputable section
namespace GaussianFoundations.Parts
open Lin.Sub Sheaf Filter MeasureTheory Places Probe
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] (D : ι → simples L) (E : κ → simples L) {X : L.Sub ι}

omit [Finite ι] in
private theorem good (i) : Good (depth (D i)) := good_depth _

def newVol : L.Sub ι → ℝ := (exists_continuous (good D)).choose

@[fun_prop] theorem continuous_newVol : Continuous (newVol D) := (exists_continuous (good D)).choose_spec.1

theorem newVol_eq (x : Bdl X) : newVol D X = twistDeg (fun i => depth (D i)) X + ht X := (exists_continuous (good D)).choose_spec.2 X x

variable {D} in
theorem newVol_of_ae {J : ι → L.Place → ℝ} (e : ∀ i, ∀ᵐ v, depth (D i) v = J i v) (x : Bdl X) : newVol D X = twistDeg J X + ht X := by
  rw [newVol_eq D x, twistDeg_congr (good D) e x]

theorem newVol_add (E : simples L) : ∀ X, newVol (fun i => D i + E) X = newVol D X + rk X * ∫ v, depth E v := eq_of_eq_on_bundle₂ fun X x => by
  rw [newVol_of_ae (J := fun i => depth (D i) + depth E) (fun _ => depth_add ..) x, twistDeg_add (good D) (good_depth E) x, newVol_eq D x]; ring

theorem newVol_prod (X : L.Sub ι) (Y : L.Sub κ) : newVol (Sum.elim D E) (X.prod Y) = newVol D X + newVol E Y := by
  revert X; refine eq_of_eq_on_bundle₂ (fun X x => ?_) (by unfold Lin.Sub.prod; fun_prop)
  revert Y; refine eq_of_eq_on_bundle₂ (fun Y y => ?_) (by unfold Lin.Sub.prod; fun_prop)
  rw [newVol_of_ae (J := Sum.elim (fun i => depth (D i)) fun k => depth (E k)) (by simp) (Bdl.prod x y), twistDeg_prod (good D) (good E) x y,
    newVol_eq D x, newVol_eq E y, Degrees.ht_prod x y]; ring

theorem newDeg_tens {Z : L.Sub (ι × κ)} (z : Bdl Z) :
    newVol (fun p => D p.1 + E p.2) Z - ht Z = twistDeg (fun p => depth (D p.1) + depth (E p.2)) Z :=
  sub_eq_of_eq_add (newVol_of_ae (fun _ => depth_add ..) z)

theorem newDeg (x : Bdl X) : newVol D X - ht X = twistDeg (fun i => depth (D i)) X := sub_eq_of_eq_add (newVol_eq D x)

theorem newVol_exact {f : Mat ι κ} (h : f.Integral D E) (x : Bdl X) :
    newVol D X - ht X ≤ (newVol D (X ⊓ ker f) - ht (X ⊓ ker f)) + (newVol E (X.map f) - ht (X.map f)) := by
  classical
  rw [newDeg D x, newDeg D (by in_class), newDeg E (by in_class)]
  refine twistDeg_exact (good D) (good E) (fun i k z => depth_mono <| by_contra fun l => z ?_) x
  simpa [Mat.app_single] using h k (Pi.single i 1) fun j e => Pi.single_eq_of_ne (by rintro rfl; exact l e) _

theorem newVol_diagonal (D E : simples L) :
    newVol (Sum.elim (fun _ => D) fun _ => E) (ker (.fst - .snd) : L.Sub (Unit ⊕ Unit)) = ∫ v, (depth D ⊓ depth E) v := by
  rw [newVol_of_ae (J := Sum.elim (fun _ => depth D) fun _ => depth E) (by simp) (by in_class), twistDeg_diagonal (good_depth D) (good_depth E),
    (Neutral.comap Neutral.bot).2, add_zero]

def old : L.Div →ₗ[ℝ] simples L := ⟨⟨fun V => (Simple.const V).div, fun _ _ => rfl⟩, fun _ _ => rfl⟩

@[simp] theorem depth_eq_signed (V : L.Div) : depth (old V) = signed V := rfl

theorem newVol_original_eq_vol (V : ι → L.Div) : ∀ X, newVol (fun i => old (V i)) X = vol V X := eq_of_eq_on_bundle₂ fun X x => by
  obtain ⟨U, -, l⟩ := exists_abs_le V
  have p i := sub_nonneg.2 ((le_abs_self _).trans (l i))
  have a := newVol_add (fun i => old (-(U - V i))) (old U) X
  rw [newVol_of_ae (D := fun i => old (-(U - V i))) (J := fun i => -order (U - V i))
      (fun i => (signed_of_nonneg (p i)).mono fun v e => by rw [depth_eq_signed, signed_neg, Pi.neg_apply, e]; rfl) x,
    twistDeg_order p x, deg, sub_add_cancel, depth_eq_signed, integral_signed, ← vol_add_const] at a
  simpa using a

def Refined (L : Lin) : Lin := L

instance : Tensor (Refined L) := (inferInstance : Tensor L)

instance : Degrees (Refined L) where
  divisors := divisors L
  Bdl := Bdl (L := L)
  ht := ht (L := L)
  vol := newVol (L := L)
  dense := Degrees.dense (L := L)
  closed := Degrees.closed (L := L)
  ht_nonneg := Degrees.ht_nonneg (L := L)
  ht_top := Degrees.ht_top (L := L)
  ht_prod := Degrees.ht_prod (L := L)
  continuous_vol := continuous_newVol (L := L)
  vol_zero {ι} _ := show ∀ X : L.Sub ι, newVol (fun _ => 0) X = 0 from eq_of_eq_on_bundle₂ fun X x => by simp [newVol_eq _ x, twistDeg_zero x]
  vol_bot D := (newVol_eq (L := L) D Bdl.bot).trans (by simp [twistDeg_bot (good D)])
  vol_add := newVol_add (L := L)
  vol_prod := newVol_prod (L := L)
  vol_diagonal D E := (newVol_diagonal (L := L) D E).trans (integral_congr_ae (depth_inf D E)).symm
  exact := newVol_exact (L := L) _ _

instance : Invariant (Refined L) where
  bdl_perm := Invariant.bdl_perm (L := L)
  ht_perm := Invariant.ht_perm (L := L)
  vol_perm {ι} _ g (D : ι → simples L) := show ∀ X : L.Sub ι, newVol D (perm g X) = newVol D X from eq_of_eq_on_bundle₂ fun X x => by
    rw [newVol_eq D x, newVol_eq D (Invariant.bdl_perm g x), twistDeg_perm (good D) g x, Invariant.ht_perm g x]

instance : World (Refined L) where
  complete := Complete.complete (L := L)
  exists_packing := World.exists_packing (L := L)
  deg_tens {ι κ} _ _ (D : ι → simples L) (E : κ → simples L) S (X : L.Sub ι) (Y : L.Sub κ) o p (x : Bdl X) (y : Bdl Y) := by
    have := twistDeg_tens (good D) (good E) o p x y
    rw [← newDeg_tens D E (Bdl.tens x y), ← newDeg D x, ← newDeg E y] at this; exact this
  slopes_tens {ι κ} _ _ (D : ι → simples L) (E : κ → simples L) S (X' X : L.Sub ι) (Y' Y : L.Sub κ) o' o p' p
      (x' : Bdl X') (x : Bdl X) (y' : Bdl Y') (y : Bdl Y) l k := by
    refine ⟨?_, fun a b s t (Z : L.Sub _) (z : Bdl Z) lo hi => ?_⟩
    · have := twistDeg_sup (good D) (good E) o' o p' p x' x y' y l k
      iterate 4 rw [← newDeg_tens D E (by in_class)] at this
      exact this
    have := twistDeg_slopes (good D) (good E) o' o p' p x' x y' y l k (a := a) (b := b)
      (fun Z z => by rw [← newDeg D z, ← newDeg D x']; exact s Z z) (fun Z z => by rw [← newDeg E z, ← newDeg E y']; exact t Z z) z lo hi
    rw [← newDeg_tens D E z, ← newDeg_tens D E (by in_class)] at this; exact this

variable (L) in
def refine : Ext L (Refined L) where
  toEmb := Emb.id L
  bdl_iff := .rfl
  ht_eq _ := rfl
  div := old
  div_sup _ _ := rfl
  divisorDegree_div := integral_signed
  vol_eq := newVol_original_eq_vol
  map_perm _ _ := rfl

theorem deg_refine (V : ι → L.Div) (X : L.Sub ι) : deg (L := Refined L) (fun i => (refine L).div (V i)) X = deg V X :=
  congrArg (· - ht X) (newVol_original_eq_vol V X)

theorem conservative : (refine L).Conservative where
  slopes _ _ _ h X x a b := (congrArg (· + _) (deg_refine (L := L) _ X)).trans_le (h X x a b)
  hull _ h := h
  keeps _ _ _ _ _ _ _ _ _ h X x := (congrArg (· + _) (deg_refine (L := L) _ X)).trans_le (h X x)
  natural K w ψ h := ⟨K, w, ⟨.id K, .rfl, fun _ => rfl, .id, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, ψ,
    fun _ _ _ _ _ _ _ _ _ h => h, id, ⟨h.1, h.2⟩, fun _ => rfl⟩

open Classical in
def part (V : L.Div) (E : Set L.Place) : simples L := if h : Visible E then (Simple.indicator h V).div else 0

open Classical in
theorem part_apply (V : L.Div) (E : Set L.Place) (p) : (part V E).1 p = if Visible E ∧ p.1 ∈ E then V.1 p.2 else 0 := by
  by_cases h : Visible E <;> by_cases m : p.1 ∈ E <;> simp [part, Simple.div, h, m]

theorem depth_part {V : L.Div} {E : Set L.Place} (p : 0 ≤ V) (h : Visible E) : ∀ᵐ v, depth (part V E) v = E.indicator (order V) v :=
  (signed_of_nonneg p).mono fun v e => by
    rw [part, dite_eq_left h]; change signed (E.indicator (fun _ => V) v) v = _
    by_cases m : v ∈ E <;> simp [m, e]

variable (L) in
def cuts : Cuts L (Refined L) where
  φ := refine L
  surjective Y := ⟨Y, rfl⟩
  conservative := conservative
  hasSwaps h := h
  cut := part
  nonneg {V} E h (p : L.Place × _) := show 0 ≤ (part V E).1 p by rw [part_apply]; split; exacts [h _, le_rfl]
  divisorDegree_cut p h := (integral_congr_ae (depth_part p h)).trans (integral_indicator h.measurableSet)
  cut_smul t V E := Subtype.ext <| funext fun (p : L.Place × _) => show (part (t • V) E).1 p = t * (part V E).1 p by simp [part_apply]
  cut_inf {V V' E E'} h h' d := Subtype.ext <| funext fun (p : L.Place × _) => show min ((part V E).1 p) ((part V' E').1 p) = 0 by
    have a : 0 ≤ V.1 p.2 := h _
    have b : 0 ≤ V'.1 p.2 := h' _
    have c : min (V.1 p.2) (V'.1 p.2) = 0 ∨ (p.1 ∈ E → p.1 ∉ E') := d.imp (fun e => congrArg (fun U : L.Div => U.1 p.2) e) fun d m => d.notMem_of_mem_left m
    simp only [part_apply]; clear d h h'; grind
  lenAt_cut {ι κ _ _} f {X V E} p h x := neg_eq_iff_eq_neg.2 <|
    (newVol_of_ae (L := L) (D := Sum.elim (fun _ : ι => 0) fun _ : κ => -part V E) (J := Sum.elim (fun _ => 0) fun _ => -E.indicator (order V))
      (Sum.rec (by simp) fun _ => (depth_part p h).mono (by simp)) (Bdl.map (f := .pair 1 f) x)).trans <| by
        rw [twistDeg_graph f (h.good p) (Set.indicator_nonneg fun v _ => order_nonneg V v) x, ← height_sheaf (Bdl.map x), sheaf_graph f x,
          height_graph, height_sheaf x]; ring

end GaussianFoundations.Parts
