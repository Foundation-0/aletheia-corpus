module

public import AbcConjecture.Foundations.Tiling.Cuts
public import AbcConjecture.Foundations.Tiling.IteratedLimits

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling.LevelOne

variable {A B ι κ : Type} {F F' : Flat} {s G : ℝ}

theorem refl2_refl2 (p : E2) : refl2 (refl2 p) = p := by
  ext i
  fin_cases i <;> simp [refl2]

theorem refl2_smul (t : ℝ) (p : E2) : refl2 (t • p) = t • refl2 p := by
  ext i
  fin_cases i <;> simp [refl2]

theorem flip_flip (e : End A) : e.flip.flip = e :=
  congrArg (fun d => { e with d := d }) (funext fun l => refl2_refl2 (e.d l))

theorem flip_scale (e : End A) (t : ℝ) : (e.scale t).flip = e.flip.scale t :=
  congrArg (fun d => { e.scale t with d := d }) (funext fun l => refl2_smul t (e.d l))

theorem flip_mul (e : End A) (f : End B) : (e.mul f).flip = e.flip.mul f.flip := by
  have hd : (e.mul f).flip.d = (e.flip.mul f.flip).d := by
    funext l
    rcases l with l | l <;> rfl
  exact congrArg (fun d => { e.mul f with d := d }) hd

theorem up_zero (e : End A) : e.up 0 = e := congrArg (fun w => { e with w0 := w }) (add_zero e.w0)

theorem eqv_refl (e : End A) : e.Eqv e := ⟨End.Img.refl e, End.Img.refl e⟩

theorem eqv_symm {e e' : End A} (h : e.Eqv e') : e'.Eqv e := ⟨h.2, h.1⟩

theorem eqv_trans {e e' e'' : End A} (h : e.Eqv e') (h' : e'.Eqv e'') : e.Eqv e'' :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

variable [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

theorem eqv_up {e e' : End A} (h : e.Eqv e') (c : ℝ) : (e.up c).Eqv (e'.up c) := ⟨h.1.up le_rfl, h.2.up le_rfl⟩

theorem eqv_flip {e e' : End A} (h : e.Eqv e') : e.flip.Eqv e'.flip := ⟨h.1.flip, h.2.flip⟩

theorem eqv_mul {e e' : End A} {f f' : End B} (h : e.Eqv e') (h' : f.Eqv f') : (e.mul f).Eqv (e'.mul f') :=
  ⟨h.1.mul h'.1, h.2.mul h'.2⟩

theorem plain_flip_of {e : End A} (h : e.Plain) : e.flip.Plain := eqv_trans (eqv_flip h) End.plain_flip

theorem ex_pair_congr (hG : 0 < G) {t t' u u' : End A} (ht : t.Eqv t') (hu : u.Eqv u') :
    (pair s t u).ex F G = (pair s t' u').ex F G :=
  le_antisymm ((pair_img ht.1 hu.1).ex_le F hG) ((pair_img ht.2 hu.2).ex_le F hG)

theorem ex_pencil_congr (hG : 0 < G) {b b' : κ → End A} {a a' : ι → End A} (hb : ∀ k, (b k).Eqv (b' k))
    (ha : ∀ i, (a i).Eqv (a' i)) (m : Matrix κ ι ℚ) : (pencil s b a m).ex F G = (pencil s b' a' m).ex F G :=
  le_antisymm ((pencil_img (fun k => (hb k).1) (fun i => (ha i).1) m).ex_le F hG)
    ((pencil_img (fun k => (hb k).2) (fun i => (ha i).2) m).ex_le F hG)

theorem ex_pair_flip (hm : IsMirror F F') (t u : End A) : (pair s t u.flip).ex F G = (pair s u t.flip).ex F' G := by
  rw [← ex_pencil_one, ← ex_pencil_one, ex_pencil_flip hm, Matrix.transpose_one]
  simp only [flip_flip]

theorem ex_pair_le_of_gain (hG : 0 < G) {τ : End A} (hτ : τ.gain F ≤ 0) (u : End A) :
    (pair s τ u).ex F G ≤ (pair s (End.plain A) u).ex F G := by
  have hcut : ((pair 0 τ (End.plain A)).shift !₂[0, s]).ex F G ≤ 1 := by
    unfold WeightedPlacedTensor.ex
    split_ifs with h
    · exact zero_le_one
    · rw [WeightedPlacedTensor.value_shift_eq F (pair 0 τ (End.plain A)) h]
      exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg hτ hG.le)
  refine ((pair_cut s τ u).ex_le F hG).trans ?_
  rw [WeightedPlacedTensor.ex_mul]
  exact mul_le_of_le_one_right (WeightedPlacedTensor.ex_nonneg F G _) hcut

theorem tendsto_snd_iter {D S : Type} (𝒟 : Ultrafilter D) (𝒱 : Ultrafilter S) :
    Tendsto Prod.snd (iter 𝒟 𝒱 : Filter (D × S)) 𝒱 :=
  fun _ hp => eventually_iter.2 (Eventually.of_forall fun _ => hp)

theorem filter_hy_le_atTop : (hy : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop

variable {C R : Type} (r : HeightedRankFunction C R)

theorem flip_one (c : C) (k : R) : r.flip.one ⟨c, 0⟩ ⟨k, 0⟩ = r.one ⟨k, 0⟩ ⟨c, 0⟩ := by
  simp only [TwoSided.one, TwoSided.flip_N, Matrix.transpose_one, Function.comp_def, Tag.neg, neg_zero]

end AbcFoundations.Tiling.LevelOne
