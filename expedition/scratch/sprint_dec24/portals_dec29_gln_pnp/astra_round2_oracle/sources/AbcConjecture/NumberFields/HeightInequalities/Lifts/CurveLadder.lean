import AbcConjecture.NumberFields.Effective.PolynomialLifts.StatementPrimeReadings

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.LiftsP
open AbcFoundations AbcFoundations.JetTheory AbcFoundations.JetTheory.LocalCut HCone

namespace CurveLadder

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {n : ℕ}

def coords {N : ℕ} (E : NameSampleSpace → Fin (n + 1) → ZMod N) (T : Finset (Fin (n + 1))) : NameSampleSpace → T → ZMod N :=
  fun ω b => E ω b

theorem indep_coords {N : ℕ} [NeZero N] {Δ : Type} {E : NameSampleSpace → Fin (n + 1) → ZMod N} {Z : NameSampleSpace → Δ} (hE : Unif E)
    (hEZ : Indep E Z) {T : Finset (Fin (n + 1))} {b : Fin (n + 1)} (hb : b ∉ T) :
    Indep (fun ω => E ω b) (pair (coords E T) Z) :=
  indep_rest (Unif.indep_of_ne (E := fun α ω => E ω α) hE (i := fun t : T => t.1) fun t h => hb (h ▸ t.2))
    (hEZ.mono (fun _ _ e => congrArg (fun f : Fin (n + 1) → ZMod N => (f b, fun t : T => f t)) e) fun _ _ e => e)

theorem unif_slide {N : ℕ} [NeZero N] {E : NameSampleSpace → Fin (n + 1) → ZMod N} (hE : Unif E) (i : Fin n) (v : ℤ) :
    Unif (slide E i v) := by
  let f : (Fin (n + 1) → ZMod N) →+ (Fin n → ZMod N) :=
    AddMonoidHom.mk' (fun e a => if a = i then e a.castSucc + v * e i.succ else e a.castSucc) fun e e' => by
      funext a
      by_cases ha : a = i <;> simp [ha]
      ring
  have hs : i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ : i.castSucc < i.succ).ne'
  have hf : Function.Surjective f := fun u => by
    refine ⟨fun b => (Fin.snoc u 0 : Fin (n + 1) → ZMod N) b -
      if b = i.castSucc then v * (Fin.snoc u 0 : Fin (n + 1) → ZMod N) i.succ else 0, ?_⟩
    funext a
    by_cases ha : a = i <;> simp [f, ha, hs, Fin.castSucc_inj]
  exact hE.comp (balanced_hom f hf)

variable {l : ℝ≥0} {η : ℝ} {D : Digits W}

theorem jet_mem (L : Levels D η l) (hpar : JetTheory.Par p η l) {j : ℕ} (hj : j ≤ n) {E : NameSampleSpace → ZMod (p ^ n)}
    (hE : Unif E) : InInvariantPolarCone (loNNReal η l • (L.G j).up n E) ∧ Fix E (loNNReal η l • (L.G j).up n E) :=
  have h := ((L.good j).read_up hpar hj).1
  ⟨(h.inN E hE).smul _, fix_smul (h.eqv.fix hE) _⟩

theorem hZ_boxSum_eq_smul_box (hBoxPeel : BoxPeel) (hCurveJet : CurveJet) (L : Levels D η l) {k : ℕ} {c : Fin k → ℤ}
    {E : NameSampleSpace → Fin (n + 1) → ZMod (p ^ n)} {Δ : Type} {Z : NameSampleSpace → Δ} {y : Fin k → W.M.F} (J : Fin n → W.M.F)
    (hJ : ∀ a, J a = loNNReal η l • (L.G (n - a)).up n fun ω => E ω a.castSucc) (hpar : JetTheory.Par p η l)
    (hc : Function.Injective fun a => (c a : ZMod p)) (hE : Unif E) (hEZ : Indep E Z) (hy : ∀ v, Fix Z (y v))
    (T : Finset (Fin n)) : hZ p c (fun v => finsetBoxSum T J ⊞₂ y v) 0 = (k : ℝ≥0) • finsetBoxSum T J ⊞₂ hZ p c y 0 := by
  have hunif : ∀ b : Fin (n + 1), Unif fun ω => E ω b := fun b => Unif.one (E := fun α ω => E ω α) hE b
  have hJm : ∀ a, InInvariantPolarCone (J a) ∧ Fix (fun ω => E ω a.castSucc) (J a) := fun a => by
    rw [hJ]; exact jet_mem L hpar (Nat.sub_le n a) (hunif _)
  have hind : IndepF fun a (ω : NameSampleSpace) => E ω (Fin.castSucc a) :=
    (unif_pi_iff.1 (Unif.reindex (E := fun α ω => E ω α) hE (Fin.castSucc_injective n))).2
  have hc' : Function.Injective fun a => ((c a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by rw [map_intCast, map_intCast]; exact h))
  induction T using Finset.induction_on with
  | empty => simp [finsetBoxSum]
  | insert a T ha ih =>
    have hi : Indep (fun ω => E ω a.castSucc) (pair (coords E (T.image Fin.castSucc)) Z) :=
      indep_coords hE hEZ (by simpa [Fin.castSucc_inj] using ha)
    have hT : Fix (pair (coords E (T.image Fin.castSucc)) Z) (finsetBoxSum T J) := (cone_fix _).1.finsetBoxSum₂ fun b hb =>
      (hJm b).2.mono fun _ _ e => congrFun (Prod.ext_iff.1 e).1 ⟨b.castSucc, Finset.mem_image_of_mem _ hb⟩
    have hy' : ∀ v, Fix (pair (coords E (T.image Fin.castSucc)) Z) (y v) := fun v =>
      (hy v).mono fun _ _ e => (Prod.ext_iff.1 e).2
    have hH : Fix (pair (coords E (T.image Fin.castSucc)) Z) (hZ p c y 0) := fix_integerNodeFiber hc' hy' 0
    rw [hBoxPeel hind (fun b => hJm b) (Finset.mem_insert_self a T), Finset.erase_insert ha]
    simp only [fun v => (N_cancel_var hi (hJm a).1 (hJm a).2 hT (hy' v)).2.symm]
    rw [hJ a, hCurveJet L hpar (Nat.sub_le n a) hc (hunif _) hi (fun v => fix_box hT (hy' v)) _ 0, ih, smul_box,
      mul_smul, ← hJ a]
    exact (N_cancel_var hi ((hJm a).1.smul k) (fix_smul (hJm a).2 k) (fix_smul hT k) hH).2

end CurveLadder

open CurveLadder in
theorem curveLadder_of (hBoxPeel : BoxPeel) (hCurveJet : CurveJet) (hCurvePair : CurvePair) : CurveLadder := by
  intro p _ _ W _ n k l t η Δ D L c E Z y i hpar ht hη hk hlk hc hE hEZ hy
  have hunif : ∀ b : Fin (n + 1), Unif fun ω => E ω b := fun b => Unif.one (E := fun α ω => E ω α) hE b
  have hin := i.isLt
  obtain ⟨O, hO⟩ : ∃ O : Finset (Fin n), ∀ a, a ∈ O ↔ a ≠ i ∧ (a : ℕ) ≠ i + 1 :=
    ⟨Finset.univ.filter fun a => a ≠ i ∧ (a : ℕ) ≠ i + 1, fun a => by simp⟩
  have hsucc : i.succ ∉ O.image Fin.castSucc := by
    simp only [Finset.mem_image, hO, not_exists, not_and]
    intro a ha e
    exact ha.2 (by simpa [Fin.ext_iff] using e)
  have hcast : i.castSucc ∉ insert i.succ (O.image Fin.castSucc) := by
    simp only [Finset.mem_insert, Finset.mem_image, hO, not_or, not_exists, not_and]
    exact ⟨(Fin.castSucc_lt_succ : i.castSucc < i.succ).ne, fun a ha e => ha.1 (Fin.castSucc_injective n e)⟩
  have h₁₂ : Indep (fun ω => E ω i.castSucc)
      (pair (fun ω => E ω i.succ) (pair (coords E (O.image Fin.castSucc)) Z)) :=
    (indep_coords hE hEZ hcast).mono (fun _ _ e => e) fun _ _ e =>
      Prod.ext (congrFun (Prod.ext_iff.1 e).1 ⟨i.succ, Finset.mem_insert_self _ _⟩)
        (Prod.ext (funext fun b => congrFun (Prod.ext_iff.1 e).1 ⟨b, Finset.mem_insert_of_mem b.2⟩)
          (Prod.ext_iff.1 e).2)
  have hind : Indep (pair (fun ω => E ω i.castSucc) fun ω => E ω i.succ)
      (pair (coords E (O.image Fin.castSucc)) Z) := (h₁₂.assoc (indep_coords hE hEZ hsucc)).1
  have hup : Unif (pair (fun ω => E ω i.castSucc) fun ω => E ω i.succ) :=
    unif_pair_iff.2 ⟨hunif _, hunif _, h₁₂.mono (fun _ _ e => e) fun _ _ e => (Prod.ext_iff.1 e).1⟩
  obtain ⟨x, hx⟩ : ∃ x : ℤ → W.M.F, ∀ s, x s = loNNReal η l • (L.G (n - (i + 1) + 1)).up n
      (ln (fun ω => E ω i.castSucc) (fun ω => E ω i.succ) s) ⊞₂
        loNNReal η l • (L.G (n - (i + 1))).up n fun ω => E ω i.succ := ⟨_, fun _ => rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : Fin n → W.M.F, ∀ a, J a = loNNReal η l • (L.G (n - a)).up n fun ω => E ω a.castSucc :=
    ⟨_, fun _ => rfl⟩
  have hJm : ∀ a, InInvariantPolarCone (J a) ∧ Fix (fun ω => E ω a.castSucc) (J a) := fun a => by
    rw [hJ]; exact jet_mem L hpar (Nat.sub_le n a) (hunif _)
  have hFixedDataRelation : Fix (pair (coords E (O.image Fin.castSucc)) Z) (finsetBoxSum O J) := (cone_fix _).1.finsetBoxSum₂ fun b hb =>
    (hJm b).2.mono fun _ _ e => congrFun (Prod.ext_iff.1 e).1 ⟨b.castSucc, Finset.mem_image_of_mem _ hb⟩
  have hln : ∀ v : ℤ, (fun ω => slide E i v ω i) = ln (fun ω => E ω i.castSucc) (fun ω => E ω i.succ) v :=
    fun v => by funext ω; simp [slide, ln]
  have hxfix : ∀ v, Fix (pair (fun ω => E ω i.castSucc) fun ω => E ω i.succ) (x v) := fun v => by
    have hS := ((unif_pi_iff (E := fun a ω => slide E i v ω a)).1 (unif_slide hE i v)).1 i
    rw [hln] at hS
    rw [hx]
    refine fix_box ((jet_mem L hpar (by omega) hS).2.mono fun ω ω' e => ?_)
      ((jet_mem L hpar (by omega) (hunif _)).2.mono fun _ _ e => (Prod.ext_iff.1 e).2)
    simp only [ln, pair, Prod.mk.injEq] at e ⊢
    rw [e.1, e.2]
  have hsplit : ∀ v : ℤ, InInvariantPolarCone (x v) ∧ ladder L n (slide E i v) = x v ⊞₂ finsetBoxSum O J := fun v => by
    obtain ⟨hS, hSi⟩ := (unif_pi_iff (E := fun a ω => slide E i v ω a)).1 (unif_slide hE i v)
    obtain ⟨Jv, hJv⟩ : ∃ Jv : Fin n → W.M.F, Jv = fun a : Fin n => loNNReal η l • (L.G (n - a)).up n fun ω => slide E i v ω a :=
      ⟨_, rfl⟩
    have hm : ∀ a, InInvariantPolarCone (Jv a) ∧ Fix (fun ω => slide E i v ω a) (Jv a) := fun a => by
      rw [hJv]; exact jet_mem L hpar (Nat.sub_le n a) (hS a)
    obtain ⟨𝒦, h𝒦, hmem, hN⟩ := N_flat hSi hm
    have hlad : ladder L n (slide E i v) = finsetBoxSum Finset.univ Jv := by rw [hJv]; rfl
    have hon : Jv i = loNNReal η l • (L.G (n - (i + 1) + 1)).up n
        (ln (fun ω => E ω i.castSucc) (fun ω => E ω i.succ) v) := by
      rw [hJv]; dsimp only
      rw [hln, show n - (↑i + 1) + 1 = n - ↑i by omega]
    have hO' : finsetBoxSum O Jv = finsetBoxSum O J := by
      simp only [finsetBoxSum]
      congr 1
      refine List.map_congr_left fun a ha => ?_
      rw [hJv, hJ]
      simp [slide, ((hO a).1 (Finset.mem_toList.1 ha)).1]
    rw [hlad, hBoxPeel hSi hm (Finset.mem_univ i)]
    rcases Nat.lt_or_ge (i + 1) n with h | h
    · have hi' : (⟨i + 1, h⟩ : Fin n) ∈ Finset.univ.erase i :=
        Finset.mem_erase.2 ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
      have hrest : (Finset.univ.erase i).erase ⟨i + 1, h⟩ = O := by
        ext a
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, hO, ne_eq, Fin.ext_iff]
        tauto
      have hjet : Jv ⟨i + 1, h⟩ = loNNReal η l • (L.G (n - (i + 1))).up n fun ω => E ω i.succ := by
        rw [hJv]
        simp only [slide, show (⟨i + 1, h⟩ : Fin n) ≠ i by simp [Fin.ext_iff], ↓reduceIte]
        rfl
      have hxv : x v = Jv i ⊞₂ Jv ⟨i + 1, h⟩ := by rw [hx, hon, hjet]
      refine ⟨hxv ▸ hN _ (h𝒦.box _ (hmem i) _ (hmem _)), ?_⟩
      rw [hBoxPeel hSi hm hi', ← FlatCone.assoc h𝒦 (hmem i) (hmem _)
        (IsCone.finsetBoxSum₂ ⟨h𝒦.zero, h𝒦.smul, h𝒦.box⟩ fun a _ => hmem a), hrest, hO', hxv]
    · have hrest : Finset.univ.erase i = O := by
        ext a
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, hO]
        exact ⟨fun ha => ⟨ha, by have := a.isLt; omega⟩, And.left⟩
      have hxv : x v = Jv i := by
        rw [hx, ← hon, show n - (↑i + 1) = 0 by omega, L.zero]
        simp only [UniformVariablePoint.up, HCone.smul_zero, box_zero]
      exact ⟨hxv ▸ hN _ (hmem i), by rw [hrest, hO', hxv]⟩
  have hkey : ∀ (v : ℤ) (w : W.M.F), Fix Z w → ladder L n (slide E i v) ⊞₂ w = x v ⊞₂ (finsetBoxSum O J ⊞₂ w) :=
    fun v w hw => by
      rw [(hsplit v).2]
      exact (N_cancel_var hind (hsplit v).1 (hxfix v) hFixedDataRelation (hw.mono fun _ _ e => (Prod.ext_iff.1 e).2)).2.symm
  have hc' : Function.Injective fun a => ((c a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by rw [map_intCast, map_intCast]; exact h))
  have hH : Fix Z (hZ p c y 0) := fix_integerNodeFiber hc' hy 0
  have hyZ : ∀ v, Fix (pair (coords E (O.image Fin.castSucc)) Z) (finsetBoxSum O J ⊞₂ y v) := fun v =>
    fix_box hFixedDataRelation ((hy v).mono fun _ _ e => (Prod.ext_iff.1 e).2)
  have hpair := hCurvePair L hpar (by omega) hk hc hup hind hyZ hx 0
  have hk0 : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [show (fun v => ladder L n (slide E i (c v)) ⊞₂ y v) = fun v => x (c v) ⊞₂ (finsetBoxSum O J ⊞₂ y v) from
      funext fun v => hkey _ _ (hy v), hpair.1, hZ_boxSum_eq_smul_box hBoxPeel hCurveJet L J hJ hpar hc hE hEZ hy O,
    hkey 0 _ (fix_smul hH _), smul_box, smul_box, smul_smul, inv_mul_cancel₀ hk0, one_smul]
  refine (dist_box _ _ _ _).trans ?_
  rw [dist_self, add_zero,
    show x 0 = (k : ℝ≥0)⁻¹ • (k : ℝ≥0) • x 0 by rw [smul_smul, inv_mul_cancel₀ hk0, one_smul], dist_smul',
    NNReal.coe_inv, NNReal.coe_natCast]
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hηt : η * t ^ 2 ≤ 1 := by
    calc η * t ^ 2 ≤ t⁻¹ ^ 2 * t ^ 2 := by gcongr
      _ = 1 := by field_simp
  have hsq : dist (hZ p c (fun v => x (c v)) 0) ((k : ℝ≥0) • x 0) ^ 2 * t ^ 2 ≤ (2 * k) ^ 2 := by
    rw [hpair.2, hi, lo]
    have hlk2 : (l : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ l.2 hlk 2
    calc (((l : ℝ) * (1 + η / 2)) ^ 2 - ((l : ℝ) * (1 - η / 4)) ^ 2) * t ^ 2 =
          ((l : ℝ) ^ 2 * (η * t ^ 2)) * (3 / 2 + 3 * η / 16) := by ring
      _ ≤ ((l : ℝ) ^ 2 * 1) * 2 := mul_le_mul (mul_le_mul_of_nonneg_left hηt (sq_nonneg _))
          (by linarith [hpar.η4]) (by linarith [hpar.η0]) (by positivity)
      _ ≤ (2 * k) ^ 2 := by nlinarith
  have hdd : dist (hZ p c (fun v => x (c v)) 0) ((k : ℝ≥0) • x 0) ≤ 2 * k / t := by
    rw [le_div_iff₀ ht]
    nlinarith [dist_nonneg (x := hZ p c (fun v => x (c v)) 0) (y := (k : ℝ≥0) • x 0)]
  calc (k : ℝ)⁻¹ * dist (hZ p c (fun v => x (c v)) 0) ((k : ℝ≥0) • x 0) ≤ (k : ℝ)⁻¹ * (2 * k / t) :=
        mul_le_mul_of_nonneg_left hdd (by positivity)
    _ = 2 / t := by field_simp

end AbcNumberFields.E.LiftsP
