module

public import AbcConjecture.Foundations.HarderNarasimhan.PlaneUpperBound.BinaryFormCount
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Endomorphisms

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace AbcFoundations.HarderNarasimhan
namespace PlaneUpperBound
open PP.Sub FiniteLengthSystem HCone
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} (c : Cells M)

def cellAt (m : ℤ) : M.Sub Unit := c.z.step m ⊓ c.z'.step (-m)

structure IsProj (m : ℤ) (π : Module.End K M.W) : Prop where
  mem : ∀ w, (fun _ => π w) ∈ (cellAt c m).1
  fix : ∀ w, (fun _ => w) ∈ (cellAt c m).1 → π w = w
  sub : ∀ w, (fun _ => w) ∈ (c.z.step m).1 → (fun _ => w - π w) ∈ (c.z.step (m + 1)).1
  zero : ∀ w, (fun _ => w) ∈ (c.z.step (m + 1)).1 → π w = 0
  keep : ∀ S : M.Sub Unit, Fil.KeepsSub c.z c.z' S → ∀ w, (fun _ => w) ∈ S.1 → (fun _ => π w) ∈ S.1

theorem exists_proj (m : ℤ) : ∃ π, IsProj c m π := by
  obtain ⟨π, idem, orth, sum, img, up, -, keep⟩ := c.exists_idem
  have idem' : ∀ i w, (π i).1 ((π i).1 w) = (π i).1 w := fun i w =>
    LinearMap.congr_fun (congrArg Subtype.val (idem i)) w
  have orth' : ∀ i i', i ≠ i' → ∀ w, (π i).1 ((π i').1 w) = 0 := fun i i' h w =>
    LinearMap.congr_fun (congrArg Subtype.val (orth i i' h)) w
  have mem : ∀ i w, (fun _ => (π i).1 w) ∈ (cellAt c i).1 := fun i w => (img i).le ⟨fun _ => w, trivial, rfl⟩
  have kill : ∀ i n : ℤ, i < n → ∀ w, (fun _ => w) ∈ (c.z.step n).1 → (π i).1 w = 0 := fun i n h w hw => by
    have : c.z.step n ≤ mapEnd (1 - π i) ⊤ := (up n).trans_le <| iSup₂_le fun i' hi' => by
      rintro _ ⟨x, -, rfl⟩
      exact ⟨fun u => (π i').1 (x u), trivial, funext fun u => by simp [orth' i i' (by omega)]⟩
    obtain ⟨x, -, e⟩ := this hw
    rw [← congrFun e ()]
    simp [idem']
  refine ⟨(π m).1, mem m, fun w hw => ?_, fun w hw => ?_, fun w hw => kill m (m + 1) (by omega) w ?_,
    fun S hS w hw => (keep S).1 hS m ⟨_, hw, rfl⟩⟩
  · obtain ⟨x, -, e⟩ := (img m).ge hw
    rw [← congrFun e ()]
    exact idem' m _
  · have e : (fun _ : Unit => w - (π m).1 w) =
        ∑ i ∈ Finset.Icc (-(c.R : ℤ)) c.R, fun _ : Unit => (π i).1 (w - (π m).1 w) := by
      funext u
      simpa using (LinearMap.congr_fun (congrArg Subtype.val sum) (w - (π m).1 w)).symm
    rw [e]
    refine Submodule.sum_mem _ fun i _ => ?_
    rcases lt_trichotomy i m with h | rfl | h
    · rw [map_sub, kill i m h w hw, orth' i m h.ne, sub_zero]
      exact Submodule.zero_mem _
    · rw [map_sub, idem', sub_self]
      exact Submodule.zero_mem _
    · exact c.z.anti (by exact_mod_cast h) (mem i _).1
  · exact_mod_cast hw

theorem cellAt_inf (m : ℤ) : c.z.step (m + 1) ⊓ cellAt c m = ⊥ := by
  obtain ⟨π, hπ⟩ := exists_proj c m
  exact le_bot_iff.1 fun x hx => mem_bot.2 (funext fun _ => (hπ.fix _ hx.2).symm.trans (hπ.zero _ hx.1))

theorem cellAt_eq_bot {m : ℤ} (h : m < -c.R) : cellAt c m = ⊥ :=
  le_bot_iff.1 (inf_le_right.trans ((c.z'.anti (by exact_mod_cast (by omega : (c.R : ℤ) + 1 ≤ -m))).trans
    c.int'.2.2.le))

theorem sum_length_le_of_cells {T : M.Sub Unit} {Y : ℕ → M.Sub Unit} (N : ℕ) (hT : ∀ i < N, Y i ≤ T)
    (hY : ∀ i, Y i ≤ cellAt c (c.R - i)) : ∑ i ∈ Finset.range N, lg (Y i) ≤ lg T := by
  have h : ∀ n ≤ N, ∑ i ∈ Finset.range n, lg (Y i) ≤ lg (M := M) (T ⊓ c.z.step ((c.R - n : ℤ) + 1)) := by
    intro n hn
    induction n with
    | zero => simpa using length_nonneg₃ _
    | succ n ih =>
      have h₁ := length_modular₂ (M := M) (T ⊓ c.z.step ((c.R - n : ℤ) + 1)) (Y n)
      have h₂ : T ⊓ c.z.step ((c.R - n : ℤ) + 1) ⊓ Y n = ⊥ :=
        le_bot_iff.1 ((inf_le_inf inf_le_right (hY n)).trans (cellAt_inf c _).le)
      have h₃ : T ⊓ c.z.step ((c.R - n : ℤ) + 1) ⊔ Y n ≤ T ⊓ c.z.step ((c.R - (n + 1 : ℕ) : ℤ) + 1) :=
        sup_le (inf_le_inf_left _ (c.z.anti (by push_cast; linarith)))
          (le_inf (hT n hn) ((hY n).trans (inf_le_left.trans (c.z.anti (by push_cast; linarith)))))
      rw [h₂, length_bot₂] at h₁
      rw [Finset.sum_range_succ]
      linarith [ih (by omega), length_mono₂ h₃]
  exact (h N le_rfl).trans (length_mono₂ inf_le_left)

theorem cellAt_inf_le_box {x : M.F} {R q : ℕ} (hx : IsIntegerLabel x R) (hq : q ≠ 0) (m a : ℤ) :
    cellAt c m ⊓ x.step a ≤ (x ⊞₂ (q : ℝ≥0) • c.z').step (a - q * m : ℤ) := by
  rw [hx.box_step (c.int'.smul q)]
  refine le_iSup_of_le a (le_inf inf_le_right (inf_le_left.trans (inf_le_right.trans ?_)))
  rw [Fil.smul_step (by exact_mod_cast hq)]
  refine c.z'.anti (le_of_eq ?_)
  push_cast
  field_simp
  ring

theorem act_trunc {q e : ℕ} (x : Fin e → M.W) (i : Fin q) :
    act M.W (trunc K q e) x i = if h : (i : ℕ) < e then x ⟨i, h⟩ else 0 := by
  rw [act_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩ (fun j _ hj => by simp [trunc, Fin.ext_iff.not.1 hj.symm]) (by simp)]
    simp [trunc]
  · exact Finset.sum_eq_zero fun j _ => by rw [trunc, ite_eq_right (by omega), zero_smul]

theorem IsProj.lead_mem {𝔟 : Subbundle₂ M} {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {e : ℕ} {κ : Fin e → M.W}
    (hκ : act M.W (formMat g e) κ ∈ (𝔟.b e).1) {i : Fin e}
    (h : ∀ i' : Fin e, (fun _ => κ i') ∈ (c.z.step (c.R - i' + if (i' : ℕ) < i then 1 else 0)).1)
    {π} (hπ : IsProj c (c.R - i) π) : (fun _ => π (κ i)) ∈ (𝔟.subbundleGradedFiber g c).1 := by
  rcases lt_or_ge (2 * c.R) i with hi | hi
  · exact bot_le (a := 𝔟.subbundleGradedFiber g c) ((cellAt_eq_bot c (by omega)).le (hπ.mem _))
  have hcell : (fun _ => κ i) ∈ (𝔟.cell g c.z c.R i).1 := by
    refine le_sup_left (b := c.z.step (c.R - i + 1)) (a := PP.Sub.map _ _) ⟨act M.W (trunc K _ e) κ, ⟨?_, ?_⟩, ?_⟩
    · exact le_iSup (fun e => (((𝔟.b e).comap (formMat g e)).map (trunc K (2 * c.R + 1) e) : M.Sub _)) e ⟨κ, hκ, rfl⟩
    · refine (mem_directSumSub _ _).2 fun i' => ?_
      rw [act_trunc]
      by_cases h₁ : (i' : ℕ) < e
      · rw [dite_eq_left h₁]
        exact h ⟨i', h₁⟩
      · rw [dite_eq_right h₁]
        exact Submodule.zero_mem _
    · funext _
      rw [act_apply, Finset.sum_eq_single ⟨i, by omega⟩
        (fun j _ hj => by rw [coord, ite_eq_right fun h => hj (Fin.ext h), zero_smul]) (by simp)]
      simp [coord, act_trunc]
  rw [← Subbundle₂.subbundleGradedFiber_inf_sup hg 𝔟 c i hi] at hcell
  obtain ⟨y, hy, y', hy', e⟩ := mem_sup.1 hcell
  rw [← congrFun e (), Pi.add_apply, map_add, hπ.zero (y' ()) (by simpa using hy'), add_zero]
  exact hπ.keep _ (Subbundle₂.keeps_subbundleGradedFiber hg 𝔟 c) _ hy.1

theorem sum_sum_range (f : ℕ → ℝ) (N : ℕ) :
    ∑ d ∈ Finset.range N, ∑ i ∈ Finset.range (d + 1), f i = ∑ i ∈ Finset.range N, (N - i : ℝ) * f i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc,
      ← Finset.sum_add_distrib]
    push_cast
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · ring

variable {x : M.F} {R : ℕ}

theorem sum_steps (hx : IsIntegerLabel x R) {N : ℕ} (hN : 2 * R ≤ N) :
    ∑ i ∈ Finset.range N, lg (x.step (R - i)) = x.mean + (N - R) * M.mass ∧
    ∑ i ∈ Finset.range N, (N - i : ℝ) * lg (x.step (R - i)) =
      (nrm x ^ 2 + (2 * (N - R) + 1) * x.mean + (N - R) * (N - R + 1) * M.mass) / 2 := by
  induction N, hN using Nat.le_induction with
  | base =>
    have h₁ := hx.mean_eq
    have h₂ := hx.nrm_sq
    have e : ∑ i ∈ Finset.range (2 * R), ((2 * R : ℕ) - i : ℝ) * lg (x.step (R - i)) =
        (∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * lg (x.step (R - i)) +
          (2 * R + 1) * ∑ i ∈ Finset.range (2 * R), lg (x.step (R - i))) / 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by push_cast; ring
    rw [e, ← h₁, h₂]
    push_cast
    constructor <;> ring
  | succ N hN ih =>
    have top : lg (x.step (R - N)) = M.mass := by
      have : (2 * R : ℝ) ≤ N := by exact_mod_cast hN
      rw [top_unique (hx.2.1.ge.trans (x.anti (by linarith)))]
      rfl
    rw [← sum_sum_range] at ih ⊢
    rw [Finset.sum_range_succ _ N, Finset.sum_range_succ _ N, Finset.sum_range_succ _ N, ih.1, ih.2, top]
    push_cast
    constructor <;> ring

theorem sum_steps_le (hx : IsIntegerLabel x R) {a : ℝ} {s : ℕ} (ha : a + s = R) {n : ℕ} (hn : 2 * R ≤ n) :
    ∑ d ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (d + 1), lg (x.step (a - i)) ≤
      ((n + 2).choose 2 : ℕ) * M.mass - (n + 1) * JetTheory.firstBinomialMoment x a + JetTheory.secondBinomialMoment x a := by
  have h := (sum_steps hx (N := s + (n + 1)) (by omega)).2
  have h₀ : 0 ≤ ∑ i ∈ Finset.range s, ((s + (n + 1) : ℕ) - i : ℝ) * lg (x.step (R - i)) :=
    Finset.sum_nonneg fun i hi => mul_nonneg
      (sub_nonneg.2 (by have := Finset.mem_range.1 hi; exact_mod_cast (by omega))) (length_nonneg₃ _)
  have e : ∑ i ∈ Finset.range (n + 1), ((s + (n + 1) : ℕ) - (s + i : ℕ) : ℝ) * lg (x.step (R - (s + i : ℕ))) =
      ∑ i ∈ Finset.range (n + 1), ((n + 1 : ℕ) - i : ℝ) * lg (x.step (a - i)) :=
    Finset.sum_congr rfl fun i _ => by
      rw [show (R - (s + i : ℕ) : ℝ) = a - i by push_cast; linarith]
      push_cast
      ring
  rw [Finset.sum_range_add, e, ← ha] at h
  rw [← ha] at h₀
  rw [sum_sum_range, Nat.cast_choose_two, JetTheory.firstBinomialMoment, JetTheory.secondBinomialMoment]
  push_cast at h h₀ ⊢
  linarith

end PlaneUpperBound
end AbcFoundations.HarderNarasimhan
