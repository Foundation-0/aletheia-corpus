import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.LengthStatement

noncomputable section
namespace AbcNumberFields.E.MachineQ
open AbcFoundations
open AbcFoundations.WittJets (LatticeWord Scale)
open scoped NNReal

namespace AtomBounds

variable {T : AbcNumberFields.Template} {s : Scale} {m : ℕ}

theorem half_le_one : (1 : ℝ≥0) / 2 ≤ 1 := by
  rw [← NNReal.coe_le_coe]; push_cast; norm_num

theorem single_le_one (β β' : G.Blk T.dep) : (Pi.single β (1 : ℝ≥0) : G.Blk T.dep → ℝ≥0) β' ≤ 1 := by
  rcases eq_or_ne β' β with rfl | hne
  · simp
  · simp [hne]

theorem exists_blk (h : T.IsWellFormedTemplate) (l : T.ι) : ∃ β : G.Blk T.dep, G.Blk.l β = l :=
  ⟨⟨(l, 0), (h.dep l).1⟩, rfl⟩

theorem card_blk_le (h : T.IsWellFormedTemplate) : Fintype.card (G.Blk T.dep) ≤ T.k ^ 2 := by
  have hinj : Fintype.card (G.Blk T.dep) ≤ Fintype.card (T.ι × Fin T.n) :=
    Fintype.card_le_of_injective
      (fun β : G.Blk T.dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (h.dep _).2⟩ : Fin T.n))) (by
        intro a b e
        simp only [Prod.mk.injEq, Fin.mk.injEq] at e
        exact Subtype.ext (Prod.ext e.1 e.2))
  rw [Fintype.card_prod, Fintype.card_fin] at hinj
  rw [sq]
  exact hinj.trans (Nat.mul_le_mul h.card.1 h.card.2.1)

theorem blockCount_le_sq (h : T.IsWellFormedTemplate) (U : Finset T.ι) : G.nb T.dep U ≤ T.k ^ 2 := by
  unfold G.nb
  exact (Finset.card_le_univ _).trans (card_blk_le h)

theorem one_le (h : Hyp T s m) : (1 : ℝ) ≤ m := by
  have : 1 ≤ m := (Nat.succ_le_of_lt h.wf.card.2.2).trans h.k
  exact_mod_cast this

theorem le_cube (h : Hyp T s m) : (m : ℝ) ≤ (m : ℝ) ^ 3 := by
  have h1 := one_le h
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ m)
    (mul_nonneg (by linarith : (0 : ℝ) ≤ m - 1) (by linarith : (0 : ℝ) ≤ m + 1))]

theorem abs_A_le (h : Hyp T s m) : |s.A| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := one_le h
  have h3 := le_cube h
  have hA := h.A
  have hA0 := s.A_pos
  rw [abs_le]; constructor <;> linarith

theorem abs_A_add_le (h : Hyp T s m) : |s.A + s.ε * s.N| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := one_le h
  have h3 := le_cube h
  have hA := h.A
  have hA0 := s.A_pos
  have hεN : s.ε * s.N ≤ 1 * s.N := mul_le_mul_of_nonneg_right h.e s.N_pos.le
  have hN := h.N
  have hεN0 : 0 < s.ε * s.N := mul_pos s.ε_pos s.N_pos
  rw [abs_le]; constructor <;> linarith

theorem abs_mul_N_le (h : Hyp T s m) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ m) : |γ * s.N| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := one_le h
  have h3 := le_cube h
  have hle : γ * s.N ≤ γ := mul_le_of_le_one_right hγ0 h.N
  have h0 : 0 ≤ γ * s.N := mul_nonneg hγ0 s.N_pos.le
  rw [abs_le]; constructor <;> linarith

theorem abs_near_le (h : Hyp T s m) (U : Finset T.ι) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ m) :
    |(G.nb T.dep U : ℝ) * s.A - θ * s.N| ≤ 2 * (m : ℝ) ^ 3 := by
  have h1 := one_le h
  have h3 := le_cube h
  have hnb : (G.nb T.dep U : ℝ) ≤ (m : ℝ) ^ 2 := by
    have : G.nb T.dep U ≤ m ^ 2 := (blockCount_le_sq h.wf U).trans (Nat.pow_le_pow_left h.k 2)
    exact_mod_cast this
  have hA := h.A
  have hA0 := s.A_pos
  have hnbA : (G.nb T.dep U : ℝ) * s.A ≤ (m : ℝ) ^ 2 * m := mul_le_mul hnb hA hA0.le (sq_nonneg _)
  have hcube : (m : ℝ) ^ 2 * m = (m : ℝ) ^ 3 := by ring
  have hnbA0 : 0 ≤ (G.nb T.dep U : ℝ) * s.A := mul_nonneg (Nat.cast_nonneg _) hA0.le
  have hθN : θ * s.N ≤ θ := mul_le_of_le_one_right hθ0 h.N
  have hθN0 : 0 ≤ θ * s.N := mul_nonneg hθ0 s.N_pos.le
  rw [abs_le]; constructor <;> linarith

theorem volume_atom_admissible_fixed (h : Hyp T s m) (β : G.Blk T.dep) {α : ℝ} (hα : |α| ≤ 2 * (m : ℝ) ^ 3) :
    At.IsOccurringAtom T m (G.Scale.vol (V := PointWithRole T) T.dep β α) ∧ At.Fixed T (G.Scale.vol (V := PointWithRole T) T.dep β α) := by
  refine ⟨?_, rfl, le_rfl⟩
  unfold At.IsOccurringAtom
  refine ⟨fun β' => ⟨single_le_one β β', single_le_one β β'⟩, ⟨β, Or.inl ?_⟩, hα, fun _ => h.wf.zero⟩
  show (1 : ℝ≥0) / 2 ≤ (Pi.single β (1 : ℝ≥0) : G.Blk T.dep → ℝ≥0) β
  rw [Pi.single_eq_same]
  exact half_le_one

theorem corner_atom_admissible_fixed (h : Hyp T s m) (β : G.Blk T.dep) :
    At.IsOccurringAtom T m (⟨0, 0, Pi.single β 1, 0⟩ : At T) ∧ At.Fixed T (⟨0, 0, Pi.single β 1, 0⟩ : At T) := by
  refine ⟨?_, rfl, fun _ => zero_le⟩
  unfold At.IsOccurringAtom
  refine ⟨fun β' => ⟨zero_le_one, single_le_one β β'⟩, ⟨β, Or.inr ?_⟩, ?_, fun _ => h.wf.zero⟩
  · show (1 : ℝ≥0) / 2 ≤ (Pi.single β (1 : ℝ≥0) : G.Blk T.dep → ℝ≥0) β
    rw [Pi.single_eq_same]
    exact half_le_one
  · have := le_cube h
    have := one_le h
    show |(0 : ℝ)| ≤ 2 * (m : ℝ) ^ 3
    rw [abs_zero]
    positivity

theorem cut_atom_admissible (h : Hyp T s m) {ω : T.ι → ℝ≥0} {γ : ℝ} (hω : ∀ l, ω l ≤ 1) (hω' : ∃ l, 1 / 2 ≤ ω l)
    (hγ : |γ * s.N| ≤ 2 * (m : ℝ) ^ 3) :
    At.IsOccurringAtom T m (G.Scale.cut (V := PointWithRole T) T.dep s ω γ) ∧ At.Fixed T (G.Scale.cut (V := PointWithRole T) T.dep s ω γ) := by
  refine ⟨?_, rfl, fun _ => zero_le⟩
  unfold At.IsOccurringAtom
  obtain ⟨l, hl⟩ := hω'
  obtain ⟨β, hβ⟩ := exists_blk h.wf l
  refine ⟨fun β' => ⟨zero_le_one, hω _⟩, ⟨β, Or.inr ?_⟩, hγ, fun _ => h.wf.zero⟩
  show 1 / 2 ≤ ω (G.Blk.l β)
  rw [hβ]
  exact hl

theorem near_atom_admissible (h : Hyp T s m) {y : PointWithRole T} {U : Finset T.ι} {θ : ℝ} (hU : U.Nonempty) (hθ0 : 0 ≤ θ)
    (hθ : θ ≤ T.k) (hy : y.2 = false → y.1 ∈ T.small) :
    At.IsOccurringAtom T m (G.Scale.near (V := PointWithRole T) T.dep s y U θ) := by
  unfold At.IsOccurringAtom
  obtain ⟨l, hl⟩ := hU
  obtain ⟨β, hβ⟩ := exists_blk h.wf l
  have hk : (T.k : ℝ) ≤ m := by exact_mod_cast h.k
  refine ⟨fun β' => ⟨?_, zero_le_one⟩, ⟨β, Or.inl ?_⟩, abs_near_le h U hθ0 (hθ.trans hk), hy⟩
  · show (if G.Blk.l β' ∈ U then (1 : ℝ≥0) else 0) ≤ 1
    split_ifs <;> simp
  · show (1 : ℝ≥0) / 2 ≤ if G.Blk.l β ∈ U then 1 else 0
    rw [hβ]
    simp only [hl, ↓reduceIte]
    exact half_le_one

theorem all_M (h : Hyp T s m) :
    (G.Scale.M (V := PointWithRole T) T.dep s).All (fun a => At.IsOccurringAtom T m a ∧ At.Fixed T a) := by
  have hmβ : ∀ β, (G.Scale.mβ (V := PointWithRole T) T.dep s β).All (fun a => At.IsOccurringAtom T m a ∧ At.Fixed T a) :=
    fun β => ⟨volume_atom_admissible_fixed h β (abs_A_le h), corner_atom_admissible_fixed h β⟩
  obtain ⟨l⟩ := h.wf.ne
  obtain ⟨β₀, -⟩ := exists_blk h.wf l
  have hne : (Finset.univ : Finset (G.Blk T.dep)).toList ≠ [] := fun e => by
    have := Finset.mem_toList.2 (Finset.mem_univ β₀)
    rw [e] at this
    simp at this
  unfold G.Scale.M
  split
  · rename_i he
    exact absurd he hne
  · exact (LatticeWord.all_infs ..).2 ⟨hmβ _, List.forall_mem_map.2 fun β _ => hmβ β⟩

theorem all_O (h : Hyp T s m) :
    (G.Scale.O (V := PointWithRole T) T.dep s).All (fun a => At.IsOccurringAtom T m a ∧ At.Fixed T a) := by
  obtain ⟨l⟩ := h.wf.ne
  exact ⟨all_M h, (LatticeWord.all_sups ..).2 ⟨cut_atom_admissible h (fun _ => le_rfl) ⟨l, half_le_one⟩
    (abs_mul_N_le h zero_le_one (one_le h)), List.forall_mem_map.2 fun β _ => volume_atom_admissible_fixed h β (abs_A_add_le h)⟩⟩

end AtomBounds

open AtomBounds

theorem scaleWordsAdmissible_holds : ScaleWordsAdmissible := fun _ _ _ h => ⟨all_M h, all_O h⟩

theorem smallWordsAdmissible_holds : SmallWordsAdmissible := by
  intro T s m h x hx
  have hk : (T.k : ℝ) ≤ m := by exact_mod_cast h.k
  have hfix : ∀ a : At T, At.IsOccurringAtom T m a ∧ At.Fixed T a → At.IsOccurringAtom T m a ∧ At.For T none a :=
    fun a ha => ⟨ha.1, by show a.y.2 = false; rw [ha.2.1]; rfl⟩
  refine LatticeWord.All.bind (fun ℓ hℓ => ?_) hx
  cases ℓ with
  | t z U θ =>
    have hℓ' : (U.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (T.k : ℝ)) ∧ z ∈ T.small := hℓ
    exact ⟨⟨LatticeWord.All.mono hfix (all_M h), ⟨near_atom_admissible h hℓ'.1.1 hℓ'.1.2.1 hℓ'.1.2.2 (fun _ => hℓ'.2), rfl⟩⟩,
      LatticeWord.All.mono hfix (all_O h)⟩
  | c ω γ =>
    have hℓ' : (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ (T.k : ℝ) := hℓ.1
    exact ⟨⟨LatticeWord.All.mono hfix (all_M h), hfix _ (cut_atom_admissible h hℓ'.1 hℓ'.2.1
      (abs_mul_N_le h hℓ'.2.2.1 (hℓ'.2.2.2.trans hk)))⟩, LatticeWord.All.mono hfix (all_O h)⟩

theorem movingWordsAdmissible_holds : MovingWordsAdmissible := by
  intro T s m h z U θ hok
  have hok' : U.Nonempty ∧ 0 ≤ θ ∧ θ ≤ (T.k : ℝ) := hok
  have hfix : ∀ a : At T, At.IsOccurringAtom T m a ∧ At.Fixed T a → At.IsOccurringAtom T m a ∧ At.For T (some z) a :=
    fun a ha => ⟨ha.1, Or.inr ha.2⟩
  exact ⟨⟨LatticeWord.All.mono hfix (all_M h),
    ⟨near_atom_admissible h hok'.1 hok'.2.1 hok'.2.2 (fun e => by simp at e), Or.inl rfl⟩⟩, LatticeWord.All.mono hfix (all_O h)⟩

end AbcNumberFields.E.MachineQ
