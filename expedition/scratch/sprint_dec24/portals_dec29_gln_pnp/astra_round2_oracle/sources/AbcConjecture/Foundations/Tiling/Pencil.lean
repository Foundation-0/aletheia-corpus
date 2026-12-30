module

public import AbcConjecture.Foundations.Tiling.WeightedTensorLaws
public import AbcConjecture.Foundations.Tiling.IntrinsicCalculus
import AbcConjecture.Foundations.Tiling.PencilLaws.LimitRankFunction
import AbcConjecture.Foundations.Preliminaries.Ends.Flip

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling

variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat)

namespace End
section
set_option linter.unusedSectionVars false
theorem rad_nonneg (e : End A) : 0 ≤ e.rad := Real.iSup_nonneg fun _ => norm_nonneg _
theorem norm_le_rad (e : End A) (l) : ‖e.d l‖ ≤ e.rad :=
  le_ciSup (f := fun l => ‖e.d l‖) (Finite.bddAbove_range _) l
theorem rad_mul (e : End A) (e' : End B) : (e.mul e').rad = max e.rad e'.rad := by
  refine le_antisymm (Real.iSup_le ?_ (le_max_of_le_left e.rad_nonneg)) (max_le ?_ ?_)
  · rintro (l | l)
    exacts [le_max_of_le_left (e.norm_le_rad l), le_max_of_le_right (e'.norm_le_rad l)]
  · exact Real.iSup_le (fun l => (e.mul e').norm_le_rad (.inl l)) (rad_nonneg _)
  · exact Real.iSup_le (fun l => (e.mul e').norm_le_rad (.inr l)) (rad_nonneg _)
theorem rad_pi {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, End (A p)) : (pi e).rad ≤ ∑ p, (e p).rad := by
  have h0 (p) : 0 ≤ (e p).rad := Real.iSup_nonneg fun _ => norm_nonneg _
  refine Real.iSup_le (fun l => le_trans ?_ (single_le_sum (fun p _ => h0 p) (mem_univ l.1)))
    (sum_nonneg fun p _ => h0 p)
  exact le_ciSup (f := fun l' => ‖(e l.1).d l'‖) (Finite.bddAbove_range _) l.2
theorem rad_scale (e : End A) {t : ℝ} (ht : 0 ≤ t) : (e.scale t).rad = t * e.rad :=
  Eq.symm ((Real.mul_iSup_of_nonneg ht _).trans (iSup_congr fun l => (norm_smul_of_nonneg ht (e.d l)).symm))
theorem rad_flip (e : End A) : e.flip.rad = e.rad :=
  iSup_congr fun l => show ‖refl2 (e.d l)‖ = ‖e.d l‖ by simp [refl2, EuclideanSpace.norm_eq]
omit [Fintype A] in
theorem Img.refl (e : End A) : e.Img e := Relation.ReflTransGen.refl
omit [Fintype A] in
theorem Img.trans {e e' e'' : End A} (h : e.Img e') (h' : e'.Img e'') : e.Img e'' := Relation.ReflTransGen.trans h h'
theorem Img.of_reads {e e' : End A} (h : e'.L → e.L) (hd : ∀ l, e'.d l = e.d (h l))
    (hn : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l) (f : ∀ l, e.X l → ℚ) (r : ∀ l, e.X (h l) → e'.X l)
    (hT : ∀ ω z, e.T ω z = (∏ l, f l (z l)) * e'.T ω fun l => r l (z (h l)))
    (hw : ∀ ω z, e.T ω z ≠ 0 → e.tot z ≤ e'.tot fun l => r l (z (h l))) : e.Img e' :=
  (Loc.of_pull _ (fun l _ _ hx => congrArg (r l) (hx (h l) (hd l).symm)) _
    (prod_mem_localKernelSubmonoid _ fun l _ => LocAt.mem (z := e.d l) fun _ _ _ _ hx _ => congrArg (f l) (hx l rfl)) hT hw).img hn
theorem Img.comap {e e' : End A} (h : e.Img e') (f : B → A) : (e.comap f).Img (e'.comap f) :=
  h.lift (End.comap · f) fun _ _ ho hl => ⟨ho, hl.comap f⟩
theorem Img.up {e e' : End A} (h : e.Img e') {c c' : ℝ} (hc : c ≤ c') : (e.up c).Img (e'.up c') :=
  (h.lift (End.up · c) fun _ _ ho hl => ⟨ho, hl.up le_rfl⟩).trans (((Loc.refl e').up hc).img (HasNoNewPlace.refl e'))
theorem Img.mul {e e' : End A} {f f' : End B} (h : e.Img e') (h' : f.Img f') : (e.mul f).Img (e'.mul f') :=
  (h.lift (End.mul · f) fun _ _ ho hl => ⟨ho.mul (HasNoNewPlace.refl f), hl.mul (Loc.refl f)⟩).trans
    (h'.lift e'.mul fun _ _ ho hl => ⟨(HasNoNewPlace.refl e').mul ho, (Loc.refl e').mul hl⟩)
theorem Img.flip {e e' : End A} (h : e.Img e') : e.flip.Img e'.flip :=
  h.lift End.flip fun _ _ ho hl => ⟨fun l => (ho l).imp (fun h => (congrArg refl2 h).trans refl2_zero)
    fun ⟨l', h⟩ => ⟨l', congrArg refl2 h⟩, hl.flip⟩
theorem Img.scale {e e' : End A} (h : e.Img e') {t : ℝ} (ht : 0 ≤ t) : (e.scale t).Img (e'.scale t) :=
  h.lift (End.scale · t) fun _ _ ho hl => ⟨fun l => (ho l).imp (fun h => (congrArg (t • ·) h).trans (smul_zero t))
    fun ⟨l', h⟩ => ⟨l', congrArg (t • ·) h⟩, hl.scale ht⟩

private theorem plain_of_equiv (e : End A) (hd : ∀ l, e.d l = 0) (hw : ∀ x, e.tot x = 0) (φ : (∀ l, e.X l) ≃ A)
    (hT : ∀ ω x, e.T ω x = chi (φ x = ω)) : e.Plain := by
  have hp (ω : A) (z) : (plain A).T ω z = chi (z () = ω) := (ite_eq_chi_mul 1).trans (mul_one _)
  have hp' (z) : (plain A).tot z = 0 := (add_zero _).trans sum_const_zero
  constructor
  · exact (Loc.of_pull (e' := plain A) (fun x _ => φ x) (fun _ _ _ h => congrArg φ (funext fun l => h l (hd l)))
      (fun _ => 1) (const_mem_localKernelSubmonoid 1) (fun ω x => (hT ω x).trans ((one_mul _).trans (hp ω fun _ => φ x)).symm)
      fun _ x _ => ((hw x).trans (hp' _).symm).le).img fun l => Or.inl (hd l)
  · exact (Loc.of_pull (e := plain A) (fun x => φ.symm (x ())) (fun l _ _ h => by rw [h () (hd l).symm])
      (fun _ => 1) (const_mem_localKernelSubmonoid 1) (fun ω x => by rw [hT, one_mul, φ.apply_symm_apply (x ())]; exact hp ω x)
      fun _ x _ => by rw [hw, hp']).img fun _ => Or.inl rfl

theorem plain_mul : ((plain A).mul (plain B)).Plain := by
  refine plain_of_equiv _ (by rintro (l | l) <;> rfl) (fun x => (tot_mul ..).trans (by simp [tot, plain]))
    ⟨fun x => (x (.inl ()), x (.inr ())), fun p => Sum.rec (fun _ => p.1) fun _ => p.2,
      fun x => funext (by rintro (l | l) <;> rfl), fun _ => rfl⟩ fun ω x => ?_
  refine (congrArg₂ (· * ·) (ite_eq_chi_mul 1) (ite_eq_chi_mul 1)).trans ?_
  rw [mul_one, mul_one, ← chi_and]
  exact congrArg chi (propext ⟨fun h => Prod.ext h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩)
theorem plain_pi {P : Type} [Fintype P] [DecidableEq P] (A : P → Type) [∀ p, Fintype (A p)] :
    (pi fun p => plain (A p)).Plain := by
  refine plain_of_equiv _ (fun _ => rfl) (fun x => (tot_pi ..).trans (by simp [tot, plain]))
    ⟨fun x p => x ⟨p, ()⟩, fun ω l => ω l.1, fun _ => rfl, fun _ => rfl⟩ fun ω x => ?_
  refine (prod_congr rfl fun p _ => (ite_eq_chi_mul 1).trans (mul_one _)).trans ((chi_forall _).symm.trans ?_)
  exact congrArg chi (propext funext_iff.symm)
theorem plain_flip : (plain A).flip.Plain :=
  plain_of_equiv _ (fun _ => refl2_zero) (fun _ => (add_zero _).trans sum_const_zero) (Equiv.funUnique Unit A)
    fun _ _ => (ite_eq_chi_mul 1).trans (mul_one _)
theorem plain_scale (t : ℝ) : ((plain A).scale t).Plain :=
  plain_of_equiv _ (fun _ => smul_zero t) (fun _ => (tot_scale ..).trans (by simp [tot, plain]))
    (Equiv.funUnique Unit A) fun _ _ => (ite_eq_chi_mul 1).trans (mul_one _)
end
end End

theorem pair_img {s : ℝ} {t t' u u' : End A} (h : t.Img t') (h' : u.Img u') : (pair s t u).Img (pair s t' u') :=
  (link_img h h' _).up _
theorem pencil_img {s : ℝ} {b b' : κ → End A} {a a' : ι → End A} (h : ∀ k, (b k).Img (b' k))
    (h' : ∀ i, (a i).Img (a' i)) (m : Matrix κ ι ℚ) : (pencil s b a m).Img (pencil s b' a' m) :=
  (link_img (End.blk_img h) (End.blk_img h') _).up _
theorem ex_pencil_comap (e : B ≃ A) (s G : ℝ) (b : κ → End A) (a : ι → End A) (m : Matrix κ ι ℚ) :
    (pencil s (fun k => (b k).comap e) (fun i => (a i).comap e) m).ex F G = (pencil s b a m).ex F G := by
  classical
  refine congrArg (WeightedPlacedTensor.ex F G) (congrArg₂ WeightedPlacedTensor.up ?_ (by rw [Fintype.card_congr e]))
  refine link_comap s (End.blk b) (End.blk a) (Prod.map id e) (Prod.map id e) fun f => ?_
  refine Fintype.sum_equiv ((Equiv.refl κ).prodCongr e) _ _ fun β =>
    Fintype.sum_equiv ((Equiv.refl ι).prodCongr e) _ _ fun α => ?_
  exact congrArg (· * _) (if_congr e.injective.eq_iff.symm rfl rfl)
theorem ex_pencil_one (s G : ℝ) (t u : End A) :
    (pencil s (fun _ : Unit => t) (fun _ : Unit => u) 1).ex F G = (pair s t u).ex F G := by
  refine WeightedPlacedTensor.ex_eq_of_img F G ?_ ?_
  · convert pencil_single_img (s := s) (fun _ : Unit => t) (fun _ : Unit => u) () () 1
    ext
    simp
  · convert img_pencil_single (s := s) (fun _ : Unit => t) (fun _ : Unit => u) () ()
    ext
    simp
theorem ex_pair_plain [Nonempty A] {s : ℝ} (hs : 0 ≤ s) (G : ℝ) :
    (pair s (End.plain A) (End.plain A)).ex F G = 1 := by
  classical
  let y : Unit ⊕ Unit → E2 := Sum.elim (fun _ => 0 + !₂[0, s]) fun _ => 0
  have hT (c c' : A) : ∑ β, ∑ α, (if β = α then (1 : ℚ) else 0) * (if c = β then 1 else 0) * (if c' = α then 1 else 0) =
      if c = c' then 1 else 0 := by simp [eq_comm]
  have hU (z : Unit ⊕ Unit → A) : (WeightedPlacedTensor.unit A y).T z = if z (.inl ()) = z (.inr ()) then 1 else 0 := by
    refine if_congr ⟨fun h => h _ _, fun h => ?_⟩ rfl rfl
    rintro (l | l) (l' | l')
    exacts [rfl, h, h.symm, rfl]
  have hw (z) : (WeightedPlacedTensor.unit A y).tot z = 0 := (add_zero _).trans sum_const_zero
  have hw' (k z) : (link s (End.plain A) (End.plain A) k).tot z = 0 :=
    (tot_link ..).trans (by simp [End.tot, End.plain])
  have h0 : (WeightedPlacedTensor.unit A y).T ≠ 0 := fun h =>
    one_ne_zero (((hU _).trans (ite_eq_left rfl)).symm.trans (congrFun h fun _ => Classical.arbitrary A))
  have hV : Flat.V1 y = s := by
    rw [V1_congr_range y ![!₂[0, s], 0] (by simp [y, Set.union_comm]), V1_pair]
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs]
  rw [pair, WeightedPlacedTensor.ex_up, WeightedPlacedTensor.ex_eq_of_img F G (b := WeightedPlacedTensor.unit A y), WeightedPlacedTensor.ex, ite_eq_right h0, WeightedPlacedTensor.value_unit_eq_V1_mul_log_card, hV, ← Real.exp_add,
    neg_div, neg_add_cancel, Real.exp_zero]
  · refine WeightedPlacedTensor.Img.of_reads id (fun _ => rfl) (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_)
      fun z _ => ((hw' _ z).trans (hw _).symm).le
    rw [prod_const_one, one_mul]
    exact Eq.symm ((hU _).trans (hT _ _).symm)
  · refine WeightedPlacedTensor.Img.of_reads id (fun _ => rfl) (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_)
      fun z _ => ((hw z).trans (hw' _ _).symm).le
    rw [prod_const_one, one_mul]
    exact (hU _).trans (hT _ _).symm
theorem ex_pencil_scale (hF : F.Homog) {t : ℝ} (ht : 0 < t) (s G : ℝ) (b : κ → End A) (a : ι → End A)
    (m : Matrix κ ι ℚ) : (pencil (t * s) (fun k => (b k).scale t) (fun i => (a i).scale t) m).ex F (t * G) =
      (pencil s b a m).ex F G := by
  refine Eq.trans (congrArg (WeightedPlacedTensor.ex F (t * G)) ?_) (WeightedPlacedTensor.ex_scale F hF (pencil s b a m) ht)
  have h {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
      (pencil s b a m).at_ y w c = (pencil s b a m).at_ y' w' c' := by rw [hy, hw, hc]
  refine h (funext ?_) (funext ?_) ?_
  · have e : (!₂[0, t * s] : E2) = t • !₂[0, s] := by
      ext i
      fin_cases i <;> simp
    rintro ((_ | l) | (_ | l))
    · exact (congrArg₂ (· + ·) (smul_zero t).symm e).trans (smul_add ..).symm
    · exact (congrArg _ e).trans (smul_add ..).symm
    · exact (smul_zero t).symm
    · rfl
  · rintro ((_ | l) | (_ | l))
    · rfl
    · exact funext fun o => o.rec (mul_zero t).symm fun _ => rfl
    · rfl
    · exact funext fun o => o.rec (mul_zero t).symm fun _ => rfl
  · change 0 + 0 + -(t * s * _) = t * (0 + 0 + -(s * _))
    ring
omit [Fintype A] in
private theorem blk_flip (a : ι → End A) : (End.blk a).flip = End.blk fun i => (a i).flip := by
  simp only [End.flip, End.blk]
  congr 1
  funext o
  cases o
  exacts [End.refl2_zero, rfl]
theorem ex_pencil_flip {F F' : Flat} (h : IsMirror F F') (s G : ℝ) (b : κ → End A) (a : ι → End A)
    (m : Matrix κ ι ℚ) : (pencil s b a m).ex F' G =
      (pencil s (fun i => (a i).flip) (fun k => (b k).flip) m.transpose).ex F G := by
  classical
  rw [pencil, pencil, WeightedPlacedTensor.ex_up, WeightedPlacedTensor.ex_up, WeightedPlacedTensor.ex_flip h, link_flip, ex_link_swap, neg_neg, blk_flip, blk_flip]
  congr 3
  exact funext₂ fun α β => if_congr eq_comm rfl rfl
theorem ex_pencil_le {s R G : ℝ} (hs : 0 ≤ s) (b : κ → End A) (a : ι → End A) (m : Matrix κ ι ℚ)
    (hb : ∀ k, (b k).rad ≤ R) (ha : ∀ i, (a i).rad ≤ R) (hR : 0 ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (pencil s b a m).ex F G ≤ ∑ k, ∑ i, (pair s (b k) (a i)).ex F G :=
  ex_pencil_le_pairs F b a hs m hR (fun k l => ((b k).norm_le_rad l).trans (hb k))
    (fun i l => ((a i).norm_le_rad l).trans (ha i)) hG h0

variable {S C R : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]

theorem exists_isRk (𝒰 : Ultrafilter S) {s : ℝ} (hs : 0 < s) (u : C → ∀ σ, End (𝒜 σ)) (t : R → ∀ σ, End (𝒜 σ))
    (hu : Shrinks (𝒰 : Filter S) u) (ht : Shrinks (𝒰 : Filter S) t)
    (hb : ∀ c r, ∃ B : ℝ, ∀ᶠ σ in (𝒰 : Filter S), (pair s (t r σ) (u c σ)).ex F s ≤ B) :
    ∃ r : HeightedRankFunction C R, IsRk F 𝒰 s u t r ∧ r.Shifts := by
  refine PencilLaws.exists_rk hs hu ht (fun b a m => (ulim 𝒰 fun σ => (PencilLaws.stage s u t b a m σ).ex F s).toNNReal)
    fun b a m => ?_
  obtain ⟨B, hB⟩ := PencilLaws.stage_bdd hs hu ht hb b a m
  have h := tendsto_ultralimit_of_bounded 𝒰 hB
  rwa [Real.coe_toNNReal _ (ge_of_tendsto' h fun _ => WeightedPlacedTensor.ex_nonneg ..)]

theorem IsRk.one {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, End (𝒜 σ)} {t : R → ∀ σ, End (𝒜 σ)} {r : HeightedRankFunction C R}
    (h : IsRk F 𝒰 s u t r) (c : C) (k : R) :
    Tendsto (fun σ => (pair s (t k σ) (u c σ)).ex F s) 𝒰 (𝓝 (r.one ⟨k, 0⟩ ⟨c, 0⟩)) :=
  (h (fun _ : Unit => ⟨k, 0⟩) (fun _ : Unit => ⟨c, 0⟩) 1).congr fun σ => by simp [ex_pencil_one, ex_pair_up]

theorem IsRk.congr {𝒰 : Filter S} {s : ℝ} (hs : 0 < s) {u u' : C → ∀ σ, End (𝒜 σ)} {t t' : R → ∀ σ, End (𝒜 σ)}
    {r : HeightedRankFunction C R} (h : IsRk F 𝒰 s u t r) (hu : ∀ c, ∀ᶠ σ in 𝒰, (u c σ).Eqv (u' c σ))
    (ht : ∀ k, ∀ᶠ σ in 𝒰, (t k σ).Eqv (t' k σ)) : IsRk F 𝒰 s u' t' r := by
  have _ := hs
  intro ι κ _ _ b a m
  refine (h b a m).congr' ?_
  filter_upwards [eventually_all.2 fun i => hu (a i).c, eventually_all.2 fun k => ht (b k).c] with σ hσ hσ'
  exact WeightedPlacedTensor.ex_eq_of_img F s (pencil_img (fun k => (hσ' k).1.up le_rfl) (fun i => (hσ i).1.up le_rfl) m)
    (pencil_img (fun k => (hσ' k).2.up le_rfl) (fun i => (hσ i).2.up le_rfl) m)

def Tag.mapHom {C C' : Type} (f : C → C') : Tag C →o Tag C' := ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩

theorem IsRk.pull {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, End (𝒜 σ)} {t : R → ∀ σ, End (𝒜 σ)} {r : HeightedRankFunction C R}
    (h : IsRk F 𝒰 s u t r) {C' R' : Type} (f : C' → C) (g : R' → R) :
    IsRk F 𝒰 s (u ∘ f) (t ∘ g) (r.pull (Tag.mapHom f) (Tag.mapHom g)) :=
  fun b a m => h (Tag.map g ∘ b) (Tag.map f ∘ a) m

theorem IsRk.flip {F F' : Flat} (hm : IsMirror F F') {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, End (𝒜 σ)}
    {t : R → ∀ σ, End (𝒜 σ)} {r : HeightedRankFunction C R} (h : IsRk F 𝒰 s u t r) :
    IsRk F' 𝒰 s (fun k σ => (t k σ).flip) (fun c σ => (u c σ).flip) r.flip := by
  intro ι κ _ _ b a m
  rw [TwoSided.flip_N]
  refine (h (Tag.neg ∘ a) (Tag.neg ∘ b) m.transpose).congr fun σ => ?_
  rw [ex_pencil_flip hm]
  simp only [EndAlg.flip_up, End.flip_flip, Function.comp, Tag.neg, mul_neg, neg_neg]

end AbcFoundations.Tiling
