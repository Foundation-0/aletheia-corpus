module

public import AbcConjecture.Foundations.Places.Volume
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLength

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcFoundations
namespace VolMon
open Arith PP.Sub Matrix
variable {A : Arith} {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

theorem mem_perm {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} : x ∈ (perm e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  have act_perm : ∀ z : ι → A.M.W, act A.M.W (bijectionMatrix ℚ e) z = fun k => z (e.symm k) := fun z =>
    act_pick e.symm _ (fun k => by simp [bijectionMatrix]) (fun k i h => by simp [bijectionMatrix, ← Equiv.eq_symm_apply, h]) z
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [act_perm] using hz
  · exact fun h => ⟨_, h, by simp [act_perm]⟩

theorem mem_tensorDirectSum₂ {U : ι → A.M.Sub Unit} {x : ι → A.M.W} :
    x ∈ (HarderNarasimhan.directSumSub U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 := by
  rw [HarderNarasimhan.directSumSub, ← Finset.inf_univ_eq_iInf]
  refine mem_finset_inf.trans (forall_congr' fun j => ?_)
  refine (forall_prop_of_true (Finset.mem_univ j)).trans (mem_comap.trans (iff_of_eq ?_))
  exact congrArg (· ∈ (U j).1) (act_pick (fun _ => j) _ (by simp) (fun _ i h => by simp [h]) x)

omit [Fintype ι] [Fintype ι'] in
theorem eq_elim {W : Type} (x : ι ⊕ ι' → W) : Sum.elim (fun i => x (.inl i)) (fun k => x (.inr k)) = x := by
  ext (i | k) <;> rfl

abbrev swap (X : A.M.Sub (ι ⊕ ι')) : A.M.Sub (ι' ⊕ ι) := perm (Equiv.sumComm ι ι') X

theorem swap_osum_eq_osum_comm (S : A.M.Sub ι) (S' : A.M.Sub ι') : swap (subDirectSum S S') = subDirectSum S' S :=
  ext_mem fun _ => by rw [mem_perm]; exact and_comm

theorem swap_ker (S : A.M.Sub ι) (S' : A.M.Sub ι') (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ) :
    swap (subDirectSum S S' ⊓ PP.Sub.comap (fromCols t t') ⊥) = subDirectSum S' S ⊓ PP.Sub.comap (fromCols t' t) ⊥ :=
  ext_mem fun _ => by
    simp only [mem_perm, mem_inf, mem_oplus, mem_comap, act_fromCols, Equiv.sumComm_apply, Sum.swap_inl,
      Sum.swap_inr]
    rw [add_comm, and_comm (a := _ ∈ S.1)]

theorem word_inf_comap_bot {S : A.M.Sub ι} (hS : A.Word S) (t : Matrix κ ι ℚ) : A.Word (S ⊓ PP.Sub.comap t ⊥) :=
  word_inf hS (word_comap t word_bot)

omit [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] in
theorem normLe_fromBlocks {a : Matrix κ ι ℚ} {b : Matrix κ ι' ℚ} {c : Matrix κ' ι ℚ} {e : Matrix κ' ι' ℚ} {N : ℝ}
    (ha : NormLe a N) (hb : NormLe b N) (hc : NormLe c N) (he : NormLe e N) : NormLe (fromBlocks a b c e) N := by
  rintro (k | k) (i | i)
  exacts [ha k i, hb k i, hc k i, he k i]

omit [Fintype ι] [Fintype κ] in
theorem normLe_zero : NormLe (0 : Matrix κ ι ℚ) 1 := fun _ _ => by simp

omit [Fintype ι] in
theorem normLe_one [DecidableEq ι] : NormLe (1 : Matrix ι ι ℚ) 1 := fun k i => by
  rw [one_apply]; split_ifs <;> simp

omit [Fintype ι] [Fintype κ] in
theorem normLe_smul {g : Matrix κ ι ℚ} {N : ℝ} (hg : NormLe g N) (x : ℚ) : NormLe (x • g) (|(x : ℝ)| * N) :=
  fun k i => by
    rw [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hg k i) (abs_nonneg _)

omit [Fintype ι] [Fintype κ] in
theorem normLe_mono {g : Matrix κ ι ℚ} {N N' : ℝ} (hg : NormLe g N) (h : N ≤ N') : NormLe g N' :=
  fun k i => (hg k i).trans h

theorem exists_rat_normLe {g : Matrix κ ι ℚ} {N : ℝ} (hN : 0 < N) (hg : NormLe g N) :
    ∃ x : ℚ, 0 < x ∧ (x : ℝ) ≤ N ∧ NormLe g x := by
  obtain ⟨q, hq₀, hqN⟩ := exists_rat_btwn hN
  let s : Finset ℚ := insert q (Finset.univ.image fun p : κ × ι => |g p.1 p.2|)
  have hs : s.Nonempty := Finset.insert_nonempty _ _
  refine ⟨s.max' hs, ?_, ?_, fun k i => ?_⟩
  · exact (Rat.cast_pos.1 hq₀).trans_le (s.le_max' q (Finset.mem_insert_self _ _))
  · rcases Finset.mem_insert.1 (s.max'_mem hs) with h | h
    · rw [h]; exact hqN.le
    · obtain ⟨p, -, h⟩ := Finset.mem_image.1 h
      rw [← h, Rat.cast_abs]
      exact hg _ _
  · rw [← Rat.cast_abs, Rat.cast_le]
    exact s.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(k, i), Finset.mem_univ _, rfl⟩))

theorem natCast_mul_log_two_le_margin (m : ℕ) : m * Real.log 2 ≤ mg m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [mg]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact mul_le_mul_of_nonneg_left (Real.log_le_log two_pos (by linarith)) (by positivity)

theorem sumLogRowSupport_le (g : Matrix ι ι ℤ) : sumLogRowSupport g ≤ mg (Fintype.card ι) := by
  classical
  rw [sumLogRowSupport, mg, ← nsmul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun k _ => Real.log_le_log (by positivity) ?_
  have h₁ : (1 : ℝ) ≤ (Finset.univ : Finset ι).card := by exact_mod_cast Finset.card_pos.2 ⟨k, Finset.mem_univ k⟩
  have h₂ : ((Finset.univ.filter fun i => g k i ≠ 0).card : ℝ) ≤ (Finset.univ : Finset ι).card := by
    exact_mod_cast Finset.card_filter_le _ _
  linarith

theorem log_supNorm_matrixNumer_le {g : Matrix κ ι ℚ} (hg : NormLe g 1) :
    Real.log (supNorm (matrixNumer g)) ≤ Real.log (matrixDenom g) := by
  have hd := matrixDenom_pos g
  have le : supNorm (matrixNumer g) ≤ matrixDenom g := Finset.sup_le fun p _ => by
    have e : ((matrixNumer g p.1 p.2 : ℤ) : ℚ) = matrixDenom g * g p.1 p.2 := congrFun (congrFun (castMatrix_matrixNumer g) p.1) p.2
    have h : |g p.1 p.2| ≤ 1 := by exact_mod_cast hg p.1 p.2
    have : |((matrixNumer g p.1 p.2 : ℤ) : ℚ)| ≤ matrixDenom g := by
      rw [e, abs_mul, Nat.abs_cast]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) h
    rw [← Int.cast_abs, ← Int.natCast_natAbs] at this
    exact_mod_cast this
  rcases (supNorm (matrixNumer g)).eq_zero_or_pos with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast le)

variable (d : Degree A) {S : A.M.Sub ι} {S' : A.M.Sub ι'}

theorem ratVolume_le_margin_of_leftInverse [DecidableEq ι] (hS : A.Word S) {g s : Matrix ι ι ℚ} (hs : s * g = 1) (hg : NormLe g 1) :
    d.ratVolume S g ≤ mg (Fintype.card ι) := by
  have hd : (matrixDenom g : ℚ) ≠ 0 := by exact_mod_cast (matrixDenom_pos g).ne'
  have hs' : ((matrixDenom g : ℚ)⁻¹ • s) * intCastMatrix₂ ℚ (matrixNumer g) = 1 := by
    rw [castMatrix_matrixNumer, smul_mul, mul_smul_comm, smul_smul, inv_mul_cancel₀ hd, one_smul, hs]
  have inj : Function.Injective (matrixNumer g).mulVec := by
    intro x y h
    have cast : ∀ z : ι → ℤ, (intCastMatrix₂ ℚ (matrixNumer g)).mulVec (fun i => (z i : ℚ)) = fun k => ((matrixNumer g).mulVec z k : ℚ) :=
      fun z => by ext k; simp [mulVec, dotProduct]
    have := congrArg (((matrixDenom g : ℚ)⁻¹ • s).mulVec) ((cast x).trans (h ▸ (cast y).symm))
    simp only [mulVec_mulVec, hs', one_mulVec] at this
    exact funext fun i => by exact_mod_cast congrFun this i
  have hker : ker (matrixNumer g) S = ⊥ := by rw [ker, ker_eq_bot hs', inf_bot_eq]
  have hlg : FiniteLengthSystem.lg (M := A.M) (S.map g) = FiniteLengthSystem.lg S := by
    rw [FiniteLengthSystem.length_eq_map_add_ker g S, ker_eq_bot hs, inf_bot_eq, FiniteLengthSystem.length_bot₂, add_zero]
  have := d.img (matrixNumer g) S hS inj
  have := sumLogRowSupport_le (matrixNumer g)
  have := mul_le_mul_of_nonneg_left (log_supNorm_matrixNumer_le hg) (FiniteLengthSystem.length_nonneg₃ S)
  rw [Degree.ratVolume, Degree.vol, hker, d.deg_bot, hlg]
  linarith

theorem ratVolume_fst_le_margin [DecidableEq ι] {X : A.M.Sub (ι ⊕ ι')} (hX : A.Word X) :
    d.ratVolume X (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) ≤ mg (Fintype.card ι + Fintype.card ι') := by
  have cast : intCastMatrix₂ ℚ (fstProjMatrix ι ι') = fromCols 1 0 := by
    ext i (j | j) <;> simp [fstProjMatrix, one_apply, eq_comm]
  have hflat : ∀ x : ι' → A.M.W, act A.M.W (intCastMatrix₂ ℚ (inrMatrix ι ι')) x = Sum.elim (0 : ι → A.M.W) x := fun x => by
    classical
    ext (i | k) <;> simp [act_apply, inrMatrix]
  have hker : ker (fstProjMatrix ι ι') X = subDirectSum ⊥ (flat X) := ext_mem fun x => by
    simp only [ker, cast, mem_inf, mem_comap, mem_oplus, mem_bot, act_fromCols, act_one, act_zero, add_zero, hflat]
    rw [and_comm]
    refine and_congr_right fun h => ?_
    rw [← h, eq_elim]
  have := d.cut X hX
  have := natCast_mul_log_two_le_margin (Fintype.card (ι ⊕ ι'))
  rw [← cast, d.ratVolume_cast hX, Degree.vol, hker, d.oplus _ _ word_bot (word_comap _ hX), d.deg_bot,
    ← Fintype.card_sum]
  linarith

theorem ratVolume_swap {X : A.M.Sub (ι ⊕ ι')} (hX : A.Word X) (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ) :
    d.ratVolume (swap X) (fromCols t' t) = d.ratVolume X (fromCols t t') := by
  rw [← d.ratVolume_perm (Equiv.sumComm ι ι') (Equiv.refl κ) hX]
  congr 1
  ext k (i | i) <;> rfl

theorem ratVolume_snd_le_margin [DecidableEq ι'] {X : A.M.Sub (ι ⊕ ι')} (hX : A.Word X) :
    d.ratVolume X (fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ)) ≤ mg (Fintype.card ι + Fintype.card ι') := by
  rw [← ratVolume_swap d hX, add_comm]
  exact ratVolume_fst_le_margin d (word_map _ hX)

theorem ratVolume_fromCols_eq_sub_fst [DecidableEq ι] (hS : A.Word S) (hS' : A.Word S') (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ)
    (h : (S.map t : A.M.Sub κ) ≤ S'.map t') :
    d.ratVolume (subDirectSum S S') (fromCols t t') = d.ratVolume S' t' -
      d.ratVolume (subDirectSum S S' ⊓ PP.Sub.comap (fromCols t t') ⊥) (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) := by
  rw [← ratVolume_swap d (word_osum_of_word hS hS'), swap_osum_eq_osum_comm, d.ratVolume_fromCols_eq_sub_snd hS' hS t' t h, ← swap_ker,
    ratVolume_swap d (word_inf_comap_bot (word_osum_of_word hS hS') _)]

theorem volQ_osum_snd_eq_zero [DecidableEq ι'] (hS : A.Word S) (hS' : A.Word S') :
    d.ratVolume (subDirectSum S S') (fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ)) = 0 := by
  have zero : ∀ {μ : Type} [Fintype μ] {X : A.M.Sub μ}, A.Word X → d.ratVolume X (0 : Matrix Unit μ ℚ) = 0 :=
    fun hX => d.ratVolume_eq_zero hX (le_bot_iff.1 (map_le_iff_le_comap.2 (by rw [comap_zero]; exact le_top)))
  have := d.ratVolume_fromCols_eq_sub_snd hS hS' (0 : Matrix Unit ι ℚ) 0
    ((map_le_iff_le_comap.2 (by rw [comap_zero]; exact le_top) : _ ≤ ⊥).trans bot_le)
  rw [fromCols_zero, zero (word_osum_of_word hS hS'), zero hS, comap_zero, inf_top_eq] at this
  linarith

theorem volQ_osum_fst_eq_zero [DecidableEq ι] (hS : A.Word S) (hS' : A.Word S') :
    d.ratVolume (subDirectSum S S') (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) = 0 := by
  rw [← ratVolume_swap d (word_osum_of_word hS hS'), swap_osum_eq_osum_comm, volQ_osum_snd_eq_zero d hS' hS]

theorem ratVolume_mul_of_fix [DecidableEq ι] (hS : A.Word S) (p : Matrix κ ι ℚ) {g : Matrix ι ι ℚ}
    (h : S ⊓ PP.Sub.comap (p * g) ⊥ ≤ PP.Sub.comap (g - 1) ⊥) :
    d.ratVolume S (p * g) = d.ratVolume S g + d.ratVolume (S.map g : A.M.Sub ι) p := by
  have hK := word_inf_comap_bot hS (p * g)
  rw [← d.ratVolume_mul hS p g, d.ratVolume_congr hK h, d.ratVolume_one hK, add_zero]

theorem ratVolume_zero_fromCols (hS : A.Word S) (hS' : A.Word S') (t' : Matrix κ ι' ℚ) :
    d.ratVolume (subDirectSum S S') (fromCols (0 : Matrix κ ι ℚ) t') = d.ratVolume S' t' := by
  classical
  have := d.ratVolume_mul (word_osum_of_word hS hS') t' (fromCols (0 : Matrix ι' ι ℚ) 1)
  have hker : subDirectSum S S' ⊓ PP.Sub.comap (fromCols (0 : Matrix κ ι ℚ) t') ⊥ = subDirectSum S (S' ⊓ PP.Sub.comap t' ⊥) :=
    ext_mem fun x => by
      simp only [mem_inf, mem_comap, mem_oplus, act_fromCols, act_zero, zero_add, and_assoc]
  have hmap : (subDirectSum S S').map (fromCols (0 : Matrix ι' ι ℚ) 1) = S' := by
    rw [map_fromCols, PP.Sub.map_one, sup_eq_right]
    exact map_le_iff_le_comap.2 (by rw [comap_zero]; exact le_top)
  rwa [mul_fromCols, Matrix.mul_zero, Matrix.mul_one, hker, hmap, volQ_osum_snd_eq_zero d hS hS',
    volQ_osum_snd_eq_zero d hS (word_inf_comap_bot hS' _), add_zero, zero_add] at this

theorem ratVolume_fromRows_zero (hS : A.Word S) (t : Matrix κ ι ℚ) :
    d.ratVolume S (fromRows t (0 : Matrix κ' ι ℚ)) = d.ratVolume S t := by
  classical
  have := d.ratVolume_mul hS (fromCols (1 : Matrix κ κ ℚ) (0 : Matrix κ κ' ℚ)) (fromRows t 0)
  have hmap : S.map (fromRows t (0 : Matrix κ' ι ℚ)) = subDirectSum (S.map t) ⊥ := ext_mem fun y => by
    simp only [mem_map, mem_oplus, mem_bot, act_fromRows, act_zero]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨⟨x, hx, e⟩, e'⟩
      exact ⟨x, hx, by rw [e, ← e', eq_elim]⟩
  have hzero : d.ratVolume (S ⊓ PP.Sub.comap t ⊥) (fromRows t (0 : Matrix κ' ι ℚ)) = 0 :=
    d.ratVolume_eq_zero (word_inf_comap_bot hS t) <| le_bot_iff.1 <| map_le_iff_le_comap.2 fun x hx => by
      rw [mem_comap, mem_bot, act_fromRows, act_zero, mem_bot.1 (mem_comap.1 hx.2), Sum.elim_zero_zero]
  rw [fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_zero, add_zero, hzero, hmap,
    volQ_osum_fst_eq_zero d (word_map t hS) word_bot] at this
  linarith

end VolMon
end AbcFoundations
