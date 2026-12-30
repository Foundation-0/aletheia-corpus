module

public import AbcConjecture.Foundations.Tiling.TileCover.BreakPoints
public import AbcConjecture.Foundations.Tiling.TileCover.AbstractCover

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling.TileCover

variable {I I' : Finset Bit} {x x' : LeveledPartitionParty Bit} {j m n : ℕ} {E : Finset ℝ} {R δ : ℝ}

def transl (g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))) (c : Fin m) (ω : Words (I ∪ I') j) :
    Words I j × Words I' j :=
  ((g c).1 • ω.res subset_union_left, (g c).2 • ω.res subset_union_right)

variable {g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))}

theorem transl_injective (c : Fin m) : Function.Injective (transl g c : Words (I ∪ I') j → _) := fun _ _ h =>
  Words.split_injective subset_union_left subset_union_right subset_rfl
    (Prod.ext (MulAction.injective _ (Prod.mk.inj h).1) (MulAction.injective _ (Prod.mk.inj h).2))

private theorem label_smul_inj_iff (σ : Equiv.Perm (Fin (2 ^ j))) (Y : Var Bit) (ω ω' : Words I j) :
    (σ • ω).lab Y = (σ • ω').lab Y ↔ ω.lab Y = ω'.lab Y := by
  rw [Words.label_smul₂, Words.label_smul₂]
  exact ⟨fun h => funext fun i => by simpa using congrFun h (σ i), fun h => by rw [h]⟩

theorem label_translate_eq_iff (hx : ChainPartitionOn I x) (hx' : ChainPartitionOn I' x') {e : ℝ} (he : 0 < e) (c : Fin m) (ω ω' : Words (I ∪ I') j) :
    ω.lab (x.add x' e) = ω'.lab (x.add x' e) ↔ (transl g c ω).1.lab (x e) = (transl g c ω').1.lab (x e) ∧
      (transl g c ω).2.lab (x' e) = (transl g c ω').2.lab (x' e) := by
  rw [add_of_pos he, Words.label_inf_eq_iff subset_union_left subset_union_right (hx.2.pos e he) (hx'.2.pos e he)]
  exact and_congr (label_smul_inj_iff _ _ _ _).symm (label_smul_inj_iff _ _ _ _).symm

def lat (E : Finset ℝ) (j : ℕ) (e : E) : E2 := !₂[e * wd j, 0]

structure Fits (I I' : Finset Bit) (E : Finset ℝ) (x x' : LeveledPartitionParty Bit) : Prop where
  on : ChainPartitionOn I x
  on' : ChainPartitionOn I' x'
  sub : breakPoints x ⊆ E
  sub' : breakPoints x' ⊆ E
  sub_add : breakPoints (x.add x') ⊆ E

private theorem near_partyEnd (hx : x.Plus) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) :
    Near (R * wd j) (partyEndAtLevels I j x E) (partyEnd I j x) :=
  partyEndAtLevels_le hx (breaksIn_breakPoints_of_plus hx) (fun e he => (hE e he).1) fun e he =>
    mul_le_mul_of_nonneg_right (hE e he).2 (wd_pos j).le

private theorem rad_le (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) : (partyEndAtLevels I j x E).rad ≤ R * wd j :=
  rad_partyEndAtLevels_le hR fun e he => (abs_of_pos (hE e he).1).trans_le (hE e he).2

private theorem rad_mul_le (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R) :
    ((partyEndAtLevels I j x E).mul (partyEndAtLevels I' j x' E)).rad ≤ R * wd j :=
  (End.rad_mul _ _).trans_le (max_le (rad_le hR hE) (rad_le hR hE))

private theorem covers_low (h : Fits I I' E x x') (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R)
    {φ : (Words I j × Words I' j) × Fin n → Words (I ∪ I') j × Fin m} (hφ : Function.Injective φ)
    (hg : ∀ β, transl g (φ β).2 (φ β).1 = β.1)
    (hδ : |latWt (x.add x') (I ∪ I') j - (latWt x I j + latWt x' I' j)| ≤ δ) (c : ℝ) :
    CoversNear φ (Fin m) (lat E j) δ (R * wd j) (((partyEnd I j x).mul (partyEnd I' j x')).up c)
      ((partyEnd (I ∪ I') j (x.add x')).up c) := by
  refine ⟨_, _, ((partyEndAtLevels_img h.sub).mul (partyEndAtLevels_img h.sub')).up le_rfl, ?_,
    (near_partyEnd (h.on.add h.on').1.1 hE).up c, rad_mul_le hR hE, rad_le (x := x.add x') (I := I ∪ I') hR hE⟩
  refine covers_of_det hφ (fun β => (φ β).2) _ (((det_partyEndAtLevels _ _ _ _).mul (det_partyEndAtLevels _ _ _ _)).up c)
    ((det_partyEndAtLevels _ _ _ _).up c) (fun _ _ H => H none rfl) ?_ ?_
  · have key : ∀ (e : E) β β', (φ β).2 = (φ β').2 → (φ β).1.lab (x.add x' e) = (φ β').1.lab (x.add x' e) →
        β.1.1.lab (x e) = β'.1.1.lab (x e) ∧ β.1.2.lab (x' e) = β'.1.2.lab (x' e) := fun e β β' hc H => by
      rw [← hg β, ← hg β', ← hc]
      exact (label_translate_eq_iff h.on h.on' (hE e e.2).1 _ _ _).1 H
    rintro ((_ | e) | (_ | e))
    exacts [.inl rfl, .inr ⟨⟨e, rfl⟩, fun β β' hc H => (key e β β' hc (H (some e) rfl)).1⟩,
      .inl rfl, .inr ⟨⟨e, rfl⟩, fun β β' hc H => (key e β β' hc (H (some e) rfl)).2⟩]
  · change -latWt x I j + -latWt x' I' j + c ≤ -latWt (x.add x') (I ∪ I') j + c + δ
    linarith [(abs_le.1 hδ).2]

private theorem covers_high (h : Fits I I' E x x') (hR : 0 ≤ R) (hE : ∀ e ∈ E, e ∈ Set.Ioc 0 R)
    {φ : Words (I ∪ I') j × Fin m → (Words I j × Words I' j) × Fin n} (hφ : Function.Injective φ)
    (hg : ∀ β, (φ β).1 = transl g β.2 β.1)
    (hδ : |latWt (x.add x') (I ∪ I') j - (latWt x I j + latWt x' I' j)| ≤ δ) (c : ℝ) :
    CoversNear φ (Fin m) (lat E j) δ (R * wd j) ((partyEnd (I ∪ I') j (x.add x')).up c)
      (((partyEnd I j x).mul (partyEnd I' j x')).up c) := by
  refine ⟨_, _, (partyEndAtLevels_img h.sub_add).up le_rfl, ?_,
    ((near_partyEnd h.on.1.1 hE).mul (near_partyEnd h.on'.1.1 hE)).up c, rad_le (x := x.add x') (I := I ∪ I') hR hE,
    rad_mul_le hR hE⟩
  refine covers_of_det hφ (fun β => β.2) _ ((det_partyEndAtLevels _ _ _ _).up c)
    (((det_partyEndAtLevels _ _ _ _).mul (det_partyEndAtLevels _ _ _ _)).up c)
    (fun _ _ H => Prod.ext (H (.inl none) rfl) (H (.inr none) rfl)) ?_ ?_
  · rintro (_ | e)
    · exact .inl rfl
    · refine .inr ⟨⟨e, rfl⟩, fun β β' hc H => (label_translate_eq_iff (g := g) h.on h.on' (hE e e.2).1 β.2 _ _).2 ?_⟩
      rw [← hg β, hc, ← hg β']
      exact ⟨H (.inl (some e)) rfl, H (.inr (some e)) rfl⟩
  · change -latWt (x.add x') (I ∪ I') j + c ≤ -latWt x I j + -latWt x' I' j + c + δ
    linarith [(abs_le.1 hδ).1]

private theorem exists_fits (hd : Disjoint I I') {ι : Type} [Fintype ι] (z : ι → LeveledPartitionParty Bit × LeveledPartitionParty Bit)
    (hz : ∀ i, ChainPartitionOn I (z i).1 ∧ ChainPartitionOn I' (z i).2) : ∃ (E : Finset ℝ) (R C : ℝ), 0 ≤ R ∧ (∀ e ∈ E, e ∈ Set.Ioc 0 R) ∧
      ∀ i, Fits I I' E (z i).1 (z i).2 ∧ ∀ j, #(I ∪ I') ≤ j → |latWt ((z i).1.add (z i).2) (I ∪ I') j -
        (latWt (z i).1 I j + latWt (z i).2 I' j)| ≤ C * (wd j * (j + 1)) := by
  choose C hC using fun i => latWt_add hd (hz i).1 (hz i).2
  let E := univ.biUnion fun i => breakPoints (z i).1 ∪ breakPoints (z i).2 ∪ breakPoints ((z i).1.add (z i).2)
  have sub : ∀ i, _ ⊆ E := fun i =>
    subset_biUnion_of_mem (fun i => breakPoints (z i).1 ∪ breakPoints (z i).2 ∪ breakPoints ((z i).1.add (z i).2)) (mem_univ i)
  refine ⟨E, ∑ e ∈ E, |e|, ∑ i, |C i|, sum_nonneg fun _ _ => abs_nonneg _, fun e he => ⟨?_, ?_⟩, fun i =>
    ⟨⟨(hz i).1, (hz i).2, (subset_union_left.trans subset_union_left).trans (sub i),
      (subset_union_right.trans subset_union_left).trans (sub i), subset_union_right.trans (sub i)⟩,
      fun j hj => (hC i j hj).trans ?_⟩⟩
  · obtain ⟨i, -, hi⟩ := mem_biUnion.1 he
    simp only [mem_union] at hi
    rcases hi with (hi | hi) | hi <;> exact pos_of_mem_breakPoints hi
  · exact (le_abs_self e).trans (single_le_sum (f := fun e : ℝ => |e|) (fun _ _ => abs_nonneg _) he)
  · have := wd_pos j
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (mem_univ i))) (by positivity)

private theorem log_sub_le {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ c * b) :
    Real.log a - Real.log b ≤ Real.log c := by
  rw [← Real.log_div ha.ne' hb.ne']
  exact Real.log_le_log (div_pos ha hb) ((div_le_iff₀ hb).2 h)

private theorem log_le_of_le_pow {m C j : ℕ} (hm : 0 < m) (h : m ≤ (2 ^ j) ^ C) :
    Real.log m ≤ C * (j + 1) := by
  have h₁ : Real.log m ≤ Real.log ((2 ^ j) ^ C) := Real.log_le_log (Nat.cast_pos.2 hm) (by exact_mod_cast h)
  rw [Real.log_pow, Real.log_pow] at h₁
  have h₂ : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ C.cast_nonneg)
  nlinarith [j.cast_nonneg (α := ℝ)]

private theorem eventually_small {η : ℝ} (hη : 1 < η) {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 1)) (C R C' L : ℝ) :
    ∀ᶠ j : ℕ in atTop, Real.exp (Real.log (f j) + 2 * (C * (wd j * (j + 1))) +
      2 * Real.pi * (R * wd j) * (C' * (j + 1)) + 14 * (R * wd j) * L) ≤ η := by
  have h := ((((hf.log one_ne_zero).add (tendsto_wd_mul.const_mul (2 * C))).add
    (tendsto_wd_mul.const_mul (2 * Real.pi * R * C'))).add (tendsto_wd.const_mul (14 * R * L))).rexp
  simp only [Real.log_one, mul_zero, add_zero, Real.exp_zero] at h
  exact (h.eventually_le_const hη).mono fun j hj => le_of_eq_of_le (by congr 1; ring) hj

theorem pencil_cover (F : Flat) (hd : Disjoint I I') {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : κ → Tag (LeveledPartitionParty Bit × LeveledPartitionParty Bit)) (a : ι → Tag (LeveledPartitionParty Bit × LeveledPartitionParty Bit)) (m : Matrix κ ι ℚ)
    (hb : ∀ k, ChainPartitionOn I (b k).c.1 ∧ ChainPartitionOn I' (b k).c.2) (ha : ∀ i, ChainPartitionOn I (a i).c.1 ∧ ChainPartitionOn I' (a i).c.2) {η : ℝ}
    (hη : 1 < η) : ∀ᶠ j in atTop,
    let P := (pencil 1 (fun k => (partyEnd (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
      (fun i => (partyEnd (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1
    let Q := (pencil 1 (fun k => ((partyEnd I j (b k).c.1).mul (partyEnd I' j (b k).c.2)).up (-(b k).h))
      (fun i => ((partyEnd I j (a i).c.1).mul (partyEnd I' j (a i).c.2)).up (a i).h) m).ex F 1
    P ≤ η * Q ∧ Q ≤ η * P := by
  classical
  obtain ⟨E, R, C, hR, hE, hfit⟩ := exists_fits hd (Sum.elim (fun k => (b k).c) fun i => (a i).c) (Sum.rec hb ha)
  obtain ⟨C', hC'⟩ := even_cover (subset_union_left (s₁ := I) (s₂ := I')) subset_union_right hd subset_rfl
  have half : Tendsto (fun j : ℕ => (1 / 2 ^ j : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have f₁ : Tendsto (fun j : ℕ => (1 + 1 / 2 ^ j : ℝ)) atTop (𝓝 1) := by simpa using half.const_add 1
  have f₂ : Tendsto (fun j : ℕ => (1 - 1 / 2 ^ j : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (half.const_sub 1).inv₀ (by simp)
  set L := Real.log (Fintype.card ι) + Real.log (Fintype.card κ)
  filter_upwards [eventually_ge_atTop (#(I ∪ I') + 1), eventually_small hη f₁ C R C' L,
    eventually_small hη f₂ C R C' L] with j hj s₁ s₂ P Q
  have hj' : #(I ∪ I') ≤ j := Nat.le_of_succ_le hj
  obtain ⟨n, lo, hi, g, hlo, hn, h₁, h₂, hcov⟩ := hC' j hj
  have := Words.nonempty hj'
  have := Words.nonempty ((card_le_card subset_union_left).trans hj')
  have := Words.nonempty ((card_le_card subset_union_right).trans hj')
  let S : Words I j × Words I' j → Finset (Fin n) := fun y => {c | ∃ ω, transl g c ω = y}
  have hS : ∀ y c, c ∈ S y ↔ ∃ ω, transl g c ω = y := fun y c => by simp [S]
  have hcov' : ∀ y, #(S y) ∈ Set.Icc lo hi := fun y => by
    convert hcov y.1 y.2 using 2
    ext c
    rw [hS, mem_filter_univ]
    rfl
  have y₀ : Words I j × Words I' j := Classical.arbitrary _
  have hi0 : 0 < hi := hlo.trans_le ((hcov' y₀).1.trans (hcov' y₀).2)
  have hn0 : 0 < n := hlo.trans_le ((hcov' y₀).1.trans ((card_le_univ _).trans_eq (Fintype.card_fin n)))
  have := Fin.pos_iff_nonempty.1 hlo
  have := Fin.pos_iff_nonempty.1 hi0
  have := Fin.pos_iff_nonempty.1 hn0
  have hRw : 0 ≤ R * wd j := mul_nonneg hR (wd_pos j).le
  have hq : ∀ e, ‖lat E j e‖ ≤ R * wd j := fun e => (norm_level _).trans_le <|
    (abs_of_pos (mul_pos (hE e e.2).1 (wd_pos j))).trans_le (mul_le_mul_of_nonneg_right (hE e e.2).2 (wd_pos j).le)
  have hμ : Real.log (Fintype.card (Fin n)) ≤ C' * (j + 1) := by
    rw [Fintype.card_fin]
    exact log_le_of_le_pow hn0 hn
  constructor
  · obtain ⟨φ, hφ, hg⟩ := exists_embed_high (transl g) transl_injective S hS fun y => (hcov' y).2
    refine (ex_pencil_coversNear F hφ hRw hq
      (fun k => covers_high (hfit (.inl k)).1 hR hE hφ hg ((hfit (.inl k)).2 j hj') _)
      (fun i => covers_high (hfit (.inr i)).1 hR hE hφ hg ((hfit (.inr i)).2 j hj') _) m
      (log_sub_le (by positivity) (by positivity) ?_) hμ).trans (mul_le_mul_of_nonneg_right s₁ (WeightedPlacedTensor.ex_nonneg _ _ _))
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    linarith
  · obtain ⟨φ, hφ, hg⟩ := exists_embed_low (transl g) S hS fun y => (hcov' y).1
    refine (ex_pencil_coversNear F hφ hRw hq
      (fun k => covers_low (hfit (.inl k)).1 hR hE hφ hg ((hfit (.inl k)).2 j hj') _)
      (fun i => covers_low (hfit (.inr i)).1 hR hE hφ hg ((hfit (.inr i)).2 j hj') _) m
      (log_sub_le (by positivity) (by positivity) ?_) hμ).trans (mul_le_mul_of_nonneg_right s₂ (WeightedPlacedTensor.ex_nonneg _ _ _))
    have hpos : (0 : ℝ) < 1 - 1 / 2 ^ j :=
      sub_pos.2 ((div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by omega)))
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    rw [le_inv_mul_iff₀ hpos]
    linarith

end AbcFoundations.Tiling.TileCover
