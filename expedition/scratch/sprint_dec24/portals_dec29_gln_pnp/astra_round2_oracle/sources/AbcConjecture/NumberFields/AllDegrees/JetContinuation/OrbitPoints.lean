import AbcConjecture.NumberFields.AllDegrees.ContinuedJets

open Filter
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations AbcFoundations.WittJets
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA)

namespace OrbitPointsOf
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem pow_dvd_val_sub {N : ℕ} {x : ZMod (p ^ (m + 1))} (h : (N : ZMod (p ^ (m + 1))) = x) :
    (p : Witt p) ^ (m + 1) ∣ (x.val : Witt p) - N := by
  have e : x.val ≡ N [MOD p ^ (m + 1)] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, h]
  have d := map_dvd (Int.castRingHom (Witt p)) e.symm.dvd
  simpa using d

theorem p_dvd_of_coeff_zero (z : Witt p) (h : z.coeff 0 = 0) : (p : Witt p) ∣ z := by
  by_cases hz : z = 0
  · exact hz ▸ dvd_zero _
  obtain ⟨n, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul z hz
  cases n with
  | zero => exact absurd (by simpa using h) hb
  | succ n => exact ⟨(p : Witt p) ^ n * b, by ring⟩

theorem exists_digits (x : Witt p) (n : ℕ) : ∃ L : List (ℕ × Kb p),
    (p : Witt p) ^ n ∣ x - (L.map fun d => (p : Witt p) ^ d.1 * WittVector.teichmuller p d.2).sum := by
  induction n with
  | zero => exact ⟨[], by simp⟩
  | succ n ih =>
    obtain ⟨L, z, hz⟩ := ih
    obtain ⟨y, hy⟩ := p_dvd_of_coeff_zero (z - WittVector.teichmuller p (z.coeff 0)) (by
      rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
        WittVector.teichmuller_coeff_zero, sub_self])
    refine ⟨L ++ [(n, z.coeff 0)], y, ?_⟩
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    linear_combination hz + (p : Witt p) ^ n * hy

theorem congr_refl (v : WittVec p) : v.Congr (m + 1) v := fun l => by simp

theorem congr_symm {v v' : WittVec p} (h : v.Congr (m + 1) v') : v'.Congr (m + 1) v := fun l => by
  rw [← neg_sub]
  exact dvd_neg.2 (h l)

theorem congr_trans {v v' v'' : WittVec p} (h : v.Congr (m + 1) v') (h' : v'.Congr (m + 1) v'') :
    v.Congr (m + 1) v'' := fun l => by
  rw [← sub_add_sub_cancel _ (v' l)]
  exact dvd_add (h l) (h' l)

theorem congr_add {v v' w w' : WittVec p} (h : v.Congr (m + 1) v') (h' : w.Congr (m + 1) w') :
    (v + w).Congr (m + 1) (v' + w') := fun l => by
  rw [Finsupp.add_apply, Finsupp.add_apply, add_sub_add_comm]
  exact dvd_add (h l) (h' l)

theorem congr_smul (c : Witt p) {v v' : WittVec p} (h : v.Congr (m + 1) v') : (c • v).Congr (m + 1) (c • v') :=
  fun l => by
    rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub]
    exact dvd_mul_of_dvd_right (h l) c

theorem liftVec_apply (a : AA p m) (l : ℕ) : liftVec a l = ((a l).val : Witt p) := rfl

theorem wordVec_nil : wordVec ([] : List (AA p m × Kb p)) = 0 := rfl

theorem wordVec_cons (x : AA p m × Kb p) (u : List (AA p m × Kb p)) :
    wordVec (x :: u) = WittVector.teichmuller p x.2 • liftVec x.1 + wordVec u := by
  simp [wordVec]

theorem wordVec_append (u u' : List (AA p m × Kb p)) : wordVec (u ++ u') = wordVec u + wordVec u' := by
  simp [wordVec]


def digitWord (l : ℕ) (L : List (ℕ × Kb p)) : List (AA p m × Kb p) :=
  L.map fun d => ((p : ZMod (p ^ (m + 1))) ^ d.1 • eA l, d.2)

theorem wordVec_digitWord (l : ℕ) (L : List (ℕ × Kb p)) : wordVec (digitWord (m := m) l L) =
    Finsupp.single l (L.map fun d =>
      WittVector.teichmuller p d.2 * (((p : ZMod (p ^ (m + 1))) ^ d.1).val : Witt p)).sum := by
  induction L with
  | nil => simp [digitWord, wordVec_nil]
  | cons d L ih =>
    rw [digitWord, List.map_cons, wordVec_cons, ← digitWord, ih, List.map_cons, List.sum_cons, Finsupp.single_add]
    congr 1
    simp only [liftVec, Finsupp.mapRange_single, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem digitWord_zero {l : ℕ} (hl : l ≠ 0) (L : List (ℕ × Kb p)) : ∀ y ∈ digitWord (m := m) l L, y.1 0 = 0 := by
  intro y hy
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 hy
  simp [hl]

theorem digits_congr (L : List (ℕ × Kb p)) : (p : Witt p) ^ (m + 1) ∣
    (L.map fun d => WittVector.teichmuller p d.2 * (((p : ZMod (p ^ (m + 1))) ^ d.1).val : Witt p)).sum -
      (L.map fun d => (p : Witt p) ^ d.1 * WittVector.teichmuller p d.2).sum := by
  induction L with
  | nil => simp
  | cons d L ih =>
    simp only [List.map_cons, List.sum_cons]
    have h := pow_dvd_val_sub (m := m) (N := p ^ d.1) (x := (p : ZMod (p ^ (m + 1))) ^ d.1) (by push_cast; rfl)
    push_cast at h
    have e : ∀ a b c e : Witt p, a + b - (c + e) = (a - c) + (b - e) := fun _ _ _ _ => by ring
    rw [e]
    refine dvd_add ?_ ih
    have e' : WittVector.teichmuller p d.2 * (((p : ZMod (p ^ (m + 1))) ^ d.1).val : Witt p) -
        (p : Witt p) ^ d.1 * WittVector.teichmuller p d.2 =
        WittVector.teichmuller p d.2 * ((((p : ZMod (p ^ (m + 1))) ^ d.1).val : Witt p) - (p : Witt p) ^ d.1) := by
      ring
    rw [e']
    exact dvd_mul_of_dvd_right h _

theorem exists_word_single (l : ℕ) (x : Witt p) : ∃ L : List (ℕ × Kb p),
    (wordVec (digitWord (m := m) l L)).Congr (m + 1) (Finsupp.single l x) := by
  obtain ⟨L, hL⟩ := exists_digits x (m + 1)
  refine ⟨L, fun l' => ?_⟩
  rw [wordVec_digitWord]
  by_cases e : l' = l
  · subst e
    rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
    have h := dvd_sub (digits_congr (m := m) L) hL
    rwa [sub_sub_sub_cancel_right] at h
  · simp [Ne.symm e]

theorem exists_word (w : WittVec p) (hw : w 0 = 0) : ∃ u : List (AA p m × Kb p), (∀ y ∈ u, y.1 0 = 0) ∧
    (wordVec u).Congr (m + 1) w := by
  revert hw
  refine Finsupp.induction w (fun _ => ⟨[], by simp, by rw [wordVec_nil]; exact congr_refl _⟩) ?_
  intro l x f hl hx ih hw
  have hf0 : f 0 = 0 ∨ l = 0 := by
    by_cases h : l = 0
    · exact .inr h
    · left
      simpa [Finsupp.single_apply, Ne.symm h] using hw
  have hl0 : l ≠ 0 := by
    rintro rfl
    apply hx
    simpa [Finsupp.notMem_support_iff.1 hl] using hw
  obtain ⟨u, hu, hc⟩ := ih (hf0.resolve_right hl0)
  obtain ⟨L, hL⟩ := exists_word_single (m := m) l x
  refine ⟨digitWord l L ++ u, fun y hy => ?_, ?_⟩
  · rcases List.mem_append.1 hy with h | h
    · exact digitWord_zero hl0 L y h
    · exact hu y h
  · rw [wordVec_append]
    exact congr_add hL hc

theorem moveVec_add (g : FinitaryGLZModPow p m) (v v' : WittVec p) : moveVec g (v + v') = moveVec g v + moveVec g v' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

theorem moveVec_smul (g : FinitaryGLZModPow p m) (c : Witt p) (v : WittVec p) : moveVec g (c • v) = c • moveVec g v := by
  rw [moveVec, Finsupp.sum_smul_index' fun k => zero_smul (Witt p) (liftVec (g.1 (eA k))), moveVec, Finsupp.smul_sum]
  simp only [smul_eq_mul, mul_smul]

theorem moveVec_sub (g : FinitaryGLZModPow p m) (v v' : WittVec p) : moveVec g (v - v') = moveVec g v - moveVec g v' :=
  Finsupp.sum_sub_index fun _ _ _ => sub_smul _ _ _

theorem moveVec_apply (g : FinitaryGLZModPow p m) (v : WittVec p) (l : ℕ) :
    moveVec g v l = v.sum fun k x => x * liftVec (g.1 (eA k)) l := by
  rw [moveVec, Finsupp.sum_apply]
  simp only [Finsupp.smul_apply, smul_eq_mul]

theorem moveVec_congr (g : FinitaryGLZModPow p m) {v v' : WittVec p} (h : v.Congr (m + 1) v') :
    (moveVec g v).Congr (m + 1) (moveVec g v') := fun l => by
  rw [← Finsupp.sub_apply, ← moveVec_sub, moveVec_apply, Finsupp.sum]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (by rw [Finsupp.sub_apply]; exact h k) _

theorem moveVec_liftVec (g : FinitaryGLZModPow p m) (a : AA p m) : (moveVec g (liftVec a)).Congr (m + 1) (liftVec (g.1 a)) :=
  fun l => by
    have hs : (liftVec a).support ⊆ a.support := Finsupp.support_mapRange
    rw [moveVec_apply, Finsupp.sum_of_support_subset _ hs _ fun k _ => zero_mul (liftVec (g.1 (eA k)) l), liftVec_apply]
    simp only [liftVec_apply]
    have key : ((∑ k ∈ a.support, (a k).val * (g.1 (eA k) l).val : ℕ) : ZMod (p ^ (m + 1))) = g.1 a l := by
      conv_rhs => rw [← Finsupp.sum_single a]
      rw [map_finsuppSum, Finsupp.sum_apply, Finsupp.sum]
      push_cast [ZMod.natCast_zmod_val]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have h := pow_dvd_val_sub key
    push_cast at h
    rw [← dvd_neg, neg_sub]
    exact h

theorem moveVec_wordVec (g : FinitaryGLZModPow p m) (u : List (AA p m × Kb p)) :
    (moveVec g (wordVec u)).Congr (m + 1) (wordVec (u.map fun x => (g.1 x.1, x.2))) := by
  induction u with
  | nil =>
    rw [wordVec_nil, List.map_nil, wordVec_nil, moveVec, Finsupp.sum_zero_index]
    exact congr_refl _
  | cons x u ih =>
    rw [wordVec_cons, moveVec_add, moveVec_smul, List.map_cons, wordVec_cons]
    exact congr_add (congr_smul _ (moveVec_liftVec g x.1)) ih

omit [Fact p.Prime] in
theorem apply_zero_of_zero {g : FinitaryGLZModPow p m} (hH : mv g (hyp 1 0) = hyp 1 0) {v : AA p m} (hv : v 0 = 0) : g.1 v 0 = 0 :=
  mem_hyp.1 (hH.le (Submodule.mem_map_of_mem (mem_hyp.2 hv)))

omit [Fact p.Prime] in
theorem apply_eq {g : FinitaryGLZModPow p m} (hg : g.1 (eA 0) = eA 0) (v : AA p m) : g.1 v = v 0 • eA 0 + g.1 (v.erase 0) := by
  conv_lhs => rw [← Finsupp.single_add_erase 0 v]
  rw [map_add, ← Finsupp.smul_single_one, map_smul, hg]

omit [Fact p.Prime] in
theorem mul_shear_eq_shear_mul {g : FinitaryGLZModPow p m} (hg : g.1 (eA 0) = eA 0) (hH : mv g (hyp 1 0) = hyp 1 0) (u : AA p m) :
    g * basisShear 0 u = basisShear 0 (g.1 u) * g := by
  have off : ∀ v : AA p m, g.1 (v.erase 0) 0 = 0 := fun v => apply_zero_of_zero hH Finsupp.erase_same
  have zero : ∀ v : AA p m, g.1 v 0 = v 0 := fun v => by
    rw [apply_eq hg v, Finsupp.add_apply, off, add_zero, Finsupp.smul_apply, smul_eq_mul]
    simp
  have erase : (g.1 u).erase 0 = g.1 (u.erase 0) := by
    rw [apply_eq hg u, Finsupp.erase_add, Finsupp.erase_of_notMem_support (f := g.1 (u.erase 0)) (by simpa using off u)]
    simp
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  change g.1 ((basisShear 0 u).1 v) = (basisShear 0 (g.1 u)).1 (g.1 v)
  rw [basisShear_apply, basisShear_apply, map_add, map_smul, zero, erase]

section Action
variable {Ω : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ} (X : ExactModuleSystem m Ω κ) {g : FinitaryGLZModPow p m}

theorem a_mul_gam (hg : g.1 (eA 0) = eA 0) (hH : mv g (hyp 1 0) = hyp 1 0) (u : AA p m) (D : ℕ) (t : Kb p) :
    X.a g * X.gam 0 u D t = X.gam 0 (g.1 u) D t * X.a g := by
  have fix : X.mvL g (X.nl 0) = X.nl 0 := by
    rw [← X.level_zero_eq_nameLevel, X.moveLevel_level hH (u := 0) (by simpa using hg) 0]
    simp
  have comm : ∀ s : (Kb p)ˣ, X.a g * ofUnit ((X.nl 0).tor p D s) = ofUnit ((X.nl 0).tor p D s) * X.a g :=
    fun s => by rw [X.a_mul_tor, fix]
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨s, rfl⟩
  · rw [X.gam_zero, X.gam_zero, mul_one, one_mul]
  · simp only [ExactModuleSystem.gam, s.ne_zero, dite_false, Units.mk0_val]
    rw [← map_inv]
    simp only [mul_assoc]
    rw [← mul_assoc (X.a g), comm, mul_assoc, ← mul_assoc (X.a g) (X.a (basisShear 0 u)), ← map_mul, mul_shear_eq_shear_mul hg hH,
      map_mul, mul_assoc, comm]

theorem action_mul_wordProd (hg : g.1 (eA 0) = eA 0) (hH : mv g (hyp 1 0) = hyp 1 0) (u : List (AA p m × Kb p)) (D : ℕ) :
    X.a g * X.gw D u = X.gw D (u.map fun x => (g.1 x.1, x.2)) * X.a g := by
  induction u with
  | nil => simp [ExactModuleSystem.gw]
  | cons x u ih =>
    simp only [ExactModuleSystem.gw, List.map_cons, List.prod_cons] at ih ⊢
    rw [← mul_assoc, a_mul_gam X hg hH, mul_assoc, ih, mul_assoc]

theorem action_smul_wordPoint (hg : g.1 (eA 0) = eA 0) (hH : mv g (hyp 1 0) = hyp 1 0) (u : List (AA p m × Kb p)) (D : ℕ) :
    X.a g • X.pw D u = X.pw D (u.map fun x => (g.1 x.1, x.2)) := by
  rw [ExactModuleSystem.pw, ExactModuleSystem.pw, ← mul_smul, action_mul_wordProd X hg hH, mul_smul, X.a_zeta g (.inl (Submodule.fg_span_singleton _))]
  congr 2
  rw [mv, Submodule.map_span, Set.image_singleton]
  simp [hg]

end Action

def scaleWord (a : ℕ) (t : Kb p) (u : List (AA p m × Kb p)) : List (AA p m × Kb p) :=
  u.flatMap fun x => [(x.1 - x.1 a • eA a, x.2), (x.1 a • eA a, t * x.2)]

theorem scaleWord_zero {a : ℕ} (ha : a ≠ 0) (t : Kb p) {u : List (AA p m × Kb p)} (hu : ∀ x ∈ u, x.1 0 = 0) :
    ∀ x ∈ scaleWord a t u, x.1 0 = 0 := by
  intro x hx
  obtain ⟨y, hy, hx⟩ := List.mem_flatMap.1 hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> simp [hu y hy, Ne.symm ha]

theorem wordVec_scaleWord (a : ℕ) (t : Kb p) (u : List (AA p m × Kb p)) (l : ℕ) :
    wordVec (scaleWord a t u) l = if l = a then WittVector.teichmuller p t * wordVec u l else wordVec u l := by
  induction u with
  | nil => simp [scaleWord, wordVec_nil]
  | cons x u ih =>
    rw [scaleWord, List.flatMap_cons, ← scaleWord, wordVec_append, wordVec_cons, wordVec_cons, wordVec_nil,
      wordVec_cons]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, liftVec_apply, ih, map_mul, add_zero]
    by_cases e : l = a
    · subst e
      simp only [↓reduceIte, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      simp
      ring
    · simp [e]

theorem congr_scaleWord {a : ℕ} (t : Kb p) {u : List (AA p m × Kb p)} {w : WittVec p}
    (h : (wordVec u).Congr (m + 1) w) :
    (wordVec (scaleWord a t u)).Congr (m + 1) (w.update a (WittVector.teichmuller p t * w a)) := fun l => by
  rw [wordVec_scaleWord, Finsupp.update_apply]
  split_ifs with e
  · subst e
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (h l) _
  · exact h l

def rootFamily (u : List (AA p m × Kb p)) : WittWord p m ℕ := u.map fun x => (x.1, fun i => rootLetter i x.2)

def namePart (a : ℕ) (u : List (AA p m × Kb p)) : IntMonoidRing (ℕ → Kb p) :=
  (u.map fun x => ((x.1 a).val : ℤ) • br fun i => rootLetter i x.2).sum

def restPart (a : ℕ) (u : List (AA p m × Kb p)) : FormalSum p m ℕ :=
  fs (u.map fun x => (x.1 - x.1 a • eA a, fun i => rootLetter i x.2))

theorem zsmul_val (c : ZMod (p ^ (m + 1))) (v : AA p m) : ((c.val : ℤ)) • v = c • v := by
  rw [← Int.cast_smul_eq_zsmul (ZMod (p ^ (m + 1))), Int.cast_natCast, ZMod.natCast_zmod_val]

theorem fs_rootFamily (a : ℕ) (u : List (AA p m × Kb p)) :
    fs (rootFamily u) = sm (namePart a u) (eA a) + restPart a u := by
  induction u with
  | nil => simp [rootFamily, namePart, restPart, fs, formalSmul_zero]
  | cons x u ih =>
    simp only [rootFamily, namePart, restPart, List.map_cons, List.sum_cons, fs_cons] at ih ⊢
    rw [ih, formalSmul_add, sm_zsmul_br_eq_single, zsmul_val]
    have e : (Finsupp.single (fun i => rootLetter i x.2) x.1 : FormalSum p m ℕ) =
        Finsupp.single (fun i => rootLetter i x.2) (x.1 a • eA a) +
          Finsupp.single (fun i => rootLetter i x.2) (x.1 - x.1 a • eA a) := by
      rw [← Finsupp.single_add, add_sub_cancel]
    rw [e]
    abel

theorem restPart_apply (a : ℕ) (u : List (AA p m × Kb p)) (s : ℕ → Kb p) : restPart a u s a = 0 := by
  classical
  induction u with
  | nil => simp [restPart, fs]
  | cons x u ih =>
    simp only [restPart, List.map_cons, fs_cons] at ih ⊢
    rw [Finsupp.add_apply, Finsupp.add_apply, ih, Finsupp.single_apply]
    split_ifs <;> simp

theorem rootLetter_mul (D : ℕ) (t s : Kb p) : rootLetter D (t * s) = rootLetter D t * rootLetter D s :=
  map_mul _ t s

theorem letterValue_mul_smul (r s : ℕ → Kb p) (z : ℤ) : br r * (z • br s) = z • br (r * s) := by
  rw [mul_smul_comm, br, br, br, MonoidAlgebra.single_mul_single, one_mul]

theorem fs_rootFamily_scaleWord (a : ℕ) (t : (Kb p)ˣ) (u : List (AA p m × Kb p)) :
    fs (rootFamily (scaleWord a (t : Kb p) u)) =
      sm ((br fun i => ((rootUnit i t : (Kb p)ˣ) : Kb p)) * namePart a u) (eA a) + restPart a u := by
  induction u with
  | nil => simp [rootFamily, scaleWord, namePart, restPart, fs, formalSmul_zero]
  | cons x u ih =>
    have e : (fun i => rootLetter i ((t : Kb p) * x.2)) =
        (fun i => ((rootUnit i t : (Kb p)ˣ) : Kb p)) * fun i => rootLetter i x.2 :=
      funext fun i => rootLetter_mul i _ _
    simp only [rootFamily, scaleWord, namePart, restPart, List.flatMap_cons, List.map_append, List.map_cons,
      List.map_nil, List.sum_cons, fs_append, fs_cons] at ih ⊢
    rw [ih, mul_add, formalSmul_add, letterValue_mul_smul, sm_zsmul_br_eq_single, zsmul_val, ← e, show fs ([] : WittWord p m ℕ) = 0 from rfl]
    abel

section Points
variable {Ω : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ} (X : ExactModuleSystem m Ω κ)

def wordPoints (u : List (AA p m × Kb p)) (D : ℕ) : Ω.F := X.pw D (rootWord D u)

def IsOrbitLimit (w : WittVec p) (y : Ω.F) : Prop := ∃ u : List (AA p m × Kb p), (∀ x ∈ u, x.1 0 = 0) ∧
  (wordVec u).Congr (m + 1) w ∧ TendsNear p (wordPoints X u) y

def orbitLimit (w : WittVec p) : Ω.F := @Classical.epsilon _ ⟨X.ζ ⊥⟩ (IsOrbitLimit X w)

omit [Fact p.Prime] in
theorem tendsNear_of_near {L : Type} [RkLat L] {x x' : ℕ → Fil L} {y : Fil L}
    (h : ∃ c : ℝ, ∀ᶠ D in atTop, Near (x D) (x' D) (c / (p : ℝ) ^ D)) (h' : TendsNear p x' y) : TendsNear p x y := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + c', (hc.and hc').mono fun D hD => add_div c c' ((p : ℝ) ^ D) ▸ hD.1.trans hD.2⟩

theorem tendsNear_orbitLimit (lim : NearLimit) (hcg : OrbitCongr X) (hca : OrbitCauchy X)
    (u : List (AA p m × Kb p)) (w : WittVec p) (hu : ∀ x ∈ u, x.1 0 = 0) (hw : (wordVec u).Congr (m + 1) w) :
    TendsNear p (wordPoints X u) (orbitLimit X w) := by
  obtain ⟨y, hy⟩ := (lim p Ω (wordPoints X u)).1 (hca u)
  obtain ⟨u', hu', hw', hl⟩ := Classical.epsilon_spec (p := IsOrbitLimit X w) ⟨y, u, hu, hw, hy⟩
  exact tendsNear_of_near (hcg u u' hu hu' (congr_trans hw (congr_symm hw'))) hl

theorem a_orbitLimit (lim : NearLimit) (hcg : OrbitCongr X) (hca : OrbitCauchy X) (g : FinitaryGLZModPow p m) (w : WittVec p)
    (hw : w 0 = 0) (hg : g.1 (eA 0) = eA 0) (hH : mv g (hyp 1 0) = hyp 1 0) :
    X.a g • orbitLimit X w = orbitLimit X (moveVec g w) := by
  obtain ⟨u, hu, hc⟩ := exists_word (m := m) w hw
  have hu' : ∀ x ∈ u.map (fun x => (g.1 x.1, x.2)), x.1 0 = 0 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact apply_zero_of_zero hH (hu y hy)
  have moved : TendsNear p (wordPoints X (u.map fun x => (g.1 x.1, x.2))) (X.a g • orbitLimit X w) := by
    obtain ⟨c, hc'⟩ := tendsNear_orbitLimit X lim hcg hca u w hu hc
    refine ⟨c, hc'.mono fun D hD => ?_⟩
    have e : wordPoints X (u.map fun x => (g.1 x.1, x.2)) D = X.a g • wordPoints X u D := by
      rw [wordPoints, wordPoints, action_smul_wordPoint X hg hH]
      simp [rootWord, List.map_map, Function.comp_def]
    rw [e]
    exact hD.smul _
  exact (lim p Ω _).2.1 _ _ moved (tendsNear_orbitLimit X lim hcg hca _ _ hu'
    (congr_trans (congr_symm (moveVec_wordVec g u)) (moveVec_congr g hc)))

theorem torus_near {a : ℕ} (ha : a ≠ 0) (t : (Kb p)ˣ) (u : List (AA p m × Kb p)) :
    ∃ c : ℝ, ∀ᶠ D in atTop, Near (ofUnit ((X.nl a).tor p D (rootUnit D t)) • wordPoints X u D)
      (wordPoints X (scaleWord a (t : Kb p) u) D) (c / (p : ℝ) ^ D) := by
  have s₁ := (X.wordProduct_sim_formalSumProduct (rootFamily u)).smul fun D i => ofUnit ((X.nl a).tor p D (rootUnit i t))
  rw [fs_rootFamily a u] at s₁
  have s₂ := X.torus_smul_px_sim_px_sm_br_mul ha (namePart a u) (restPart_apply a u) fun i => rootUnit i t
  have s₃ := X.wordProduct_sim_formalSumProduct (rootFamily (scaleWord a (t : Kb p) u))
  rw [fs_rootFamily_scaleWord a t u] at s₃
  obtain ⟨c, hc⟩ := s₁.trans (s₂.trans s₃.symm)
  have e : ∀ v : List (AA p m × Kb p), ∀ D, X.pf (rootFamily v) D D = wordPoints X v D := fun v D => by
    simp [ExactModuleSystem.pf, WittWord.at, rootFamily, wordPoints, rootWord, List.map_map, Function.comp_def]
  refine ⟨c, hc.mono fun D hD => ?_⟩
  have h := hD D
  simp only at h
  rwa [e, e] at h

theorem torus_orbitLimit (lim : NearLimit) (hcg : OrbitCongr X) (hca : OrbitCauchy X) {a : ℕ} (t : (Kb p)ˣ)
    (w : WittVec p) (ha : a ≠ 0) (hw : w 0 = 0) :
    TendsNear p (fun D => ofUnit ((X.nl a).tor p D (rootUnit D t)) • orbitLimit X w)
      (orbitLimit X (w.update a (WittVector.teichmuller p (t : Kb p) * w a))) := by
  obtain ⟨u, hu, hc⟩ := exists_word (m := m) w hw
  obtain ⟨c₁, h₁⟩ := tendsNear_orbitLimit X lim hcg hca u w hu hc
  obtain ⟨c₂, h₂⟩ := torus_near X ha t u
  obtain ⟨c₃, h₃⟩ := tendsNear_orbitLimit X lim hcg hca _ _ (scaleWord_zero ha _ hu) (congr_scaleWord (t : Kb p) hc)
  refine ⟨c₁ + c₂ + c₃, (h₁.and (h₂.and h₃)).mono fun D hD => ?_⟩
  have h := ((hD.1.smul (ofUnit ((X.nl a).tor p D (rootUnit D t)))).symm.trans hD.2.1).trans hD.2.2
  rwa [← add_div, ← add_div] at h

end Points

end OrbitPointsOf

open OrbitPointsOf in
theorem orbitPointsOf : OrbitPointsOf := by
  intro lim p _ m Ω κ X _ hcg hca
  exact ⟨{ pt := orbitLimit X
           word := fun u w hu hw => tendsNear_orbitLimit X lim hcg hca u w hu hw
           move := fun g w hw hg hH => a_orbitLimit X lim hcg hca g w hw hg hH
           torus := fun a t w ha hw => torus_orbitLimit X lim hcg hca t w ha hw }⟩

end AbcNumberFields.DegreeFree
