import GaussianModel.Foundations.MovingDivisors.RegularDivisors.Main

noncomputable section
namespace GaussianFoundations.Parts
open Lin.Sub Sheaf Places Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {T T' ι : Type} [Finite ι] {l : Filter T} {I I' : T → L.Sheaf Unit}
  {K K' : T → L.Place → ℝ} {J J' : L.Place → ℝ} {V : L.Div}

structure Near (l : Filter T) (I : T → L.Sheaf Unit) (K : T → L.Place → ℝ) : Prop where
  integrable (n) : Integrable (K n)
  sat (n) : sat (I n) = ⊤
  lenMod : Tendsto (fun n => lenMod (K n) (I n)) l (𝓝 0)
  height : Tendsto (fun n => height (I n) - ∫ v, K n v) l (𝓝 0)

theorem liouville (i : Integrable J) {I : L.Sheaf Unit} (s : sat I = ⊤) : (∫ v, J v) - lenMod J I ≤ height I := by
  simpa [s] using ht_add_le_height i I

namespace Near

theorem of_le (i : ∀ n, Integrable (K n)) (s : ∀ n, Sheaf.sat (I n) = ⊤) (a : Tendsto (fun n => Places.lenMod (K n) (I n)) l (𝓝 0)) {u : T → ℝ}
    (t : Tendsto u l (𝓝 0)) (h : ∀ n, Sheaf.height (I n) - ∫ v, K n v ≤ u n) : Near l I K :=
  ⟨i, s, a, (neg_zero (G := ℝ) ▸ a.neg).squeeze t (fun n => by linarith [liouville (i n) (s n)]) h⟩

theorem top : Near l (fun _ => (⊤ : L.Sheaf Unit)) fun _ => 0 := ⟨by simp, by simp, by simp [tendsto_const_nhds], by simp [tendsto_const_nhds]⟩

protected theorem ideal (p : 0 ≤ V) : Near l (fun _ => ideal V) fun _ => order V :=
  ⟨fun _ => integrable_order V, by simp, by simp [lenMod_order p, show (ideal V).pow Unit = ideal V by ext; simp, tendsto_const_nhds],
    by simp [height_ideal p, integral_order p, tendsto_const_nhds]⟩

variable (h : Near l I K)
include h

theorem comp {l' : Filter T'} {f : T' → T} (t : Tendsto f l' l) : Near l' (fun n => I (f n)) fun n => K (f n) :=
  ⟨fun _ => h.1 _, fun _ => h.2 _, h.3.comp t, h.4.comp t⟩

protected theorem move (g : T → Equiv.Perm Site) : Near l (fun n => move (g n) (I n)) K :=
  ⟨h.1, by simp [h.2], by simpa using h.3, by simpa using h.4⟩

theorem perturb (i : ∀ n, Integrable (K' n)) (t : Tendsto (fun n => ∫ v, |K n v - K' n v|) l (𝓝 0)) : Near l I K' :=
  ⟨i, h.2, h.3.congr_dist (squeeze_zero (by simp) (fun n => by simpa [h.2, Real.dist_eq] using abs_lenMod_sub_le (h.1 n) (i n) (I n)) t),
    h.4.congr_dist (squeeze_zero (by simp) (fun n => by
      rw [dist_sub_left, Real.dist_eq, ← integral_sub (h.1 n) (i n)]; exact abs_integral_le_integral_abs) t)⟩

theorem congr (e : ∀ n, ∀ᵐ v, K n v = K' n v) : Near l I K' :=
  ⟨fun n => (h.1 n).congr (e n), h.2, h.3.congr fun n => lenMod_congr (e n) _, h.4.congr fun n => by rw [integral_congr_ae (e n)]⟩

theorem of_eq (e : ∀ n v, K n v = K' n v) : Near l I K' := h.congr fun n => .of_forall (e n)

variable (h' : Near l I' K')
include h'

theorem sup_inf : Near l (fun n => I n ⊔ I' n) (fun n => K n ⊓ K' n) ∧ Near l (fun n => I n ⊓ I' n) fun n => K n ⊔ K' n := by
  have i n := (h.1 n).inf (h'.1 n)
  have j n := (h.1 n).sup (h'.1 n)
  have s n : Sheaf.sat (I n ⊔ I' n) = ⊤ := by simp [h.2]
  have s' n : Sheaf.sat (I n ⊓ I' n) = ⊤ := by simp [h.2, h'.2]
  have t := h.3.add h'.3
  rw [add_zero] at t
  have a : Tendsto (fun n => Places.lenMod (K n ⊓ K' n) (I n ⊔ I' n)) l (𝓝 0) := squeeze_zero (by simp) (fun n => (lenMod_sup_le (i n) ..).trans <|
    add_le_add (lenMod_mono_left (h.1 n) (.of_forall fun _ => min_le_left ..) _) (lenMod_mono_left (h'.1 n) (.of_forall fun _ => min_le_right ..) _)) t
  have b := squeeze_zero (by simp) (fun n => Vanishing.lenMod_inf_le (h.1 n) (h'.1 n) (I n) (I' n)) t
  have e n : (∫ v, (K n ⊓ K' n) v) + ∫ v, (K n ⊔ K' n) v = (∫ v, K n v) + ∫ v, K' n v := by
    rw [← integral_add (i n) (j n), ← integral_add (h.1 n) (h'.1 n)]; simp
  have u := (h.4.add h'.4).add a
  have w := (h.4.add h'.4).add b
  simp only [add_zero] at u w
  exact ⟨of_le i s a w fun n => by linarith [e n, liouville (j n) (s' n), height_sup_add_inf (I n) (I' n)],
    of_le j s' b u fun n => by linarith [e n, liouville (i n) (s n), height_sup_add_inf (I n) (I' n)]⟩

end Near

theorem lenMod_smul_le {I : L.Sheaf Unit} {F : L.Sheaf ι} (s : Sheaf.Apart I F) (i : Integrable J) (i' : Integrable J') :
    lenMod (J + J') (I • F) ≤ Nat.card ι * lenMod J I + lenMod J' F :=
  (lenMod_mono_left (i.pos_part.add i'.pos_part) (.of_forall fun _ => add_le_add (le_max_left ..) (le_max_left ..)) _).trans <|
    (Vanishing.lenMod_smul_le s i.pos_part i'.pos_part (.of_forall (by simp)) (.of_forall (by simp))).trans_eq (by simp only [lenMod, lenTo_max_zero])

theorem Near.mul (h : Near l I K) (h' : Near l I' K') (s : ∀ n, Sheaf.Apart (I n) (I' n)) : Near l (fun n => I n * I' n) fun n => K n + K' n :=
  of_le (fun n => (h.1 n).add (h'.1 n)) (by simp [sat_mul (s _), h.2, h'.2])
    (squeeze_zero (by simp) (fun n => lenMod_smul_le (s n) (h.1 n) (h'.1 n)) (by simpa using h.3.add h'.3)) (add_zero (0 : ℝ) ▸ h.4.add h'.4)
    fun n => by simp [height_mul (s n), h.2, h'.2, integral_add (h.1 n) (h'.1 n)]; linarith

protected theorem Near.len (h : Near l I K) (h' : Near l I' K) : Tendsto (fun n => len (I n) (I' n)) l (𝓝 0) := by
  simpa [len] using h'.4.sub (h.sup_inf h').1.4

theorem Near.diagonal {I : ℕ → ℕ → L.Sheaf Unit} {K : ℕ → ℕ → L.Place → ℝ} (h : ∀ m, Near atTop (I m) (K m)) :
    ∃ N : ℕ → ℕ, ∀ f ≥ N, Near atTop (fun m => I m (f m)) fun m => K m (f m) := by
  choose N e using fun m : ℕ => eventually_atTop.1
    (((h m).3.eventually_le_const (Nat.one_div_pos_of_nat (n := m))).and ((h m).4.eventually_le_const (Nat.one_div_pos_of_nat (n := m))))
  exact ⟨N, fun f l => .of_le (fun m => (h m).1 _) (fun m => (h m).2 _)
    (squeeze_zero (by simp) (fun m => (e m _ (l m)).1) tendsto_one_div_add_atTop_nhds_zero_nat)
    tendsto_one_div_add_atTop_nhds_zero_nat fun m => (e m _ (l m)).2⟩

def Base (l : Filter T) (K : T → L.Place → ℝ) : Prop := ∃ I, Near l I K

theorem Base.add : Base l K → Base l K' → Base l fun n => K n + K' n
  | ⟨I, h⟩, ⟨I', h'⟩ => by choose g s using fun n => exists_apart (I n) (I' n); exact ⟨_, h.mul (h'.move g) s⟩

structure Good (J : L.Place → ℝ) : Prop where
  out : ∃ K : ℕ → L.Place → ℝ, Base atTop K ∧ Base atTop fun n => K n - J

theorem Base.good (h : Base (atTop : Filter ℕ) fun _ => J) : Good J := ⟨_, h, _, Near.top.of_eq (by simp)⟩

namespace Good

theorem integrable : Good J → Integrable J | ⟨_, ⟨_, h⟩, _, h'⟩ => by simpa using (h.1 0).sub (h'.1 0)

theorem zero : Good (0 : L.Place → ℝ) := Base.good ⟨_, .top⟩

protected theorem order (p : 0 ≤ V) : Good (order V) := Base.good ⟨_, .ideal p⟩

theorem congr : Good J → (∀ᵐ v, J v = J' v) → Good J' | ⟨K, b, I, h⟩, e => ⟨K, b, I, h.congr fun _ => e.mono (by simp)⟩

theorem neg : Good J → Good (-J) | ⟨_, ⟨I, h⟩, b⟩ => ⟨_, b, I, h.of_eq (by simp)⟩

theorem add : Good J → Good J' → Good (J + J') | ⟨_, a, b⟩, ⟨_, a', b'⟩ => ⟨_, a.add a', (b.add b').imp fun _ h => h.of_eq (by simp; grind)⟩

theorem sub (h : Good J) (h' : Good J') : Good (J - J') := h.add h'.neg

theorem sup : Good J → Good J' → Good (J ⊔ J')
  | ⟨_, a, b⟩, ⟨_, a', b'⟩ => have ⟨_, h⟩ := a.add b'; have ⟨_, h'⟩ := b.add a'; ⟨_, a.add a', _, (h.sup_inf h').1.of_eq (by simp; grind)⟩

theorem inf (h : Good J) (h' : Good J') : Good (J ⊓ J') := by simpa [neg_sup] using (h.neg.sup h'.neg).neg

theorem of_tendsto {U : ℕ → L.Place → ℝ} (h : ∀ m, Good (U m)) (i : Integrable J) (t : Tendsto (fun m => ∫ v, |J v - U m v|) atTop (𝓝 0)) :
    Good J := by
  choose K a b using fun m => (h m).out
  choose I a using a
  choose I' b using b
  obtain ⟨N, c⟩ := Near.diagonal a
  obtain ⟨N', c'⟩ := Near.diagonal b
  exact ⟨_, ⟨_, c (N ⊔ N') le_sup_left⟩, _, (c' (N ⊔ N') le_sup_right).perturb (fun m => ((a m).1 _).sub i) (by simpa using t)⟩

theorem of_dominated {U : ℕ → L.Place → ℝ} (h : ∀ m, Good (U m)) (i : Integrable J') (b : ∀ m v, |U m v| ≤ J' v)
    (t : ∀ v, Tendsto (U · v) atTop (𝓝 (J v))) : Good J := by
  have b' v := le_of_tendsto' (t v).abs (b · v)
  have j := i.mono' (aestronglyMeasurable_of_tendsto_ae _ (fun m => (h m).integrable.1) (.of_forall t)) (.of_forall b')
  refine of_tendsto h j ?_
  simpa using tendsto_integral_of_dominated_convergence _ (fun m => (j.sub (h m).integrable).abs.1) (i.add i)
    (fun m => .of_forall fun v => by simpa using (abs_sub ..).trans (add_le_add (b' v) (b m v))) (.of_forall fun v => ((t v).const_sub _).abs)

protected theorem quantile [Nonempty ι] {F : L.Sheaf ι} {t} (l : sheafCorank F < t) (p : 0 ≤ V) : Good (quantile F t ⊓ order V) := by
  obtain ⟨Φ, h, k, s⟩ : ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ Neutral Φ ∧ Sheaf.Apart F (sheaf Φ) := by
    obtain ⟨Φ, h, k⟩ := World.exists_packing (L := L) ι
    obtain ⟨g, s⟩ := exists_apart F (sheaf Φ)
    exact ⟨perm g Φ, h.perm g, (neutral_perm g).2 k, by simpa using s⟩
  obtain ⟨g, e⟩ := Vanishing.exists_separate_all (pack (sheaf Φ) F)
  obtain ⟨j, H⟩ := RegularDivisors.sorted (L := L) (t / Nat.card ι)
  have a := H _ g (by rw [h.corank_pack_sheaf k s]; exact div_lt_div_of_pos_right l (mod_cast Nat.card_pos)) e
  rw [h.quantile_pack k s] at a
  have b := a.sup (I' := fun _ => ideal V)
    ⟨integrable_order V, .of_forall (order_nonneg V), by simp [sheafCorank], (Near.ideal p).3, tendsto_sub_nhds_zero_iff.1 (Near.ideal p).4⟩
  exact Base.good ⟨_, fun _ => b.1, by simp, b.4, tendsto_sub_nhds_zero_iff.2 b.5⟩

end Good
end GaussianFoundations.Parts
