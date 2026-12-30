module

public import AbcConjecture.Foundations.Places.Tags.Tower.DefinableSubmodules
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.ApproximateInclusion

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace AbcFoundations.TagTower
open PP PP.Sub
universe u
variable {R : Type} [CommRing R] {M : PreLen.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem iInf_congr_of_ge {f g : ℕ → ℝ≥0∞} (hf : Antitone f) (hg : Antitone g) (q : ℕ)
    (h : ∀ n, q ≤ n → f n = g n) : ⨅ n, f n = ⨅ n, g n :=
  le_antisymm (le_iInf fun n => iInf_le_of_le (max q n) ((h _ (le_max_left q n)).le.trans (hg (le_max_right q n))))
    (le_iInf fun n => iInf_le_of_le (max q n) ((h _ (le_max_left q n)).ge.trans (hf (le_max_right q n))))

variable (M) in
def len (A B : ℕ → M.toPP.Sub ι) : ℝ≥0∞ := ⨆ q, ⨅ q', M.rel (A q') (B q)

variable {A B C : ℕ → M.toPP.Sub ι}

theorem len_of_le (h : ∀ q, ∃ q', A q' ≤ B q) : len M A B = 0 :=
  le_zero_iff.1 (iSup_le fun q => (h q).elim fun q' hq => iInf_le_of_le q' (M.rel_of_le hq).le)

theorem len_congr {A' B' : ℕ → M.toPP.Sub κ} (hA : Antitone A) (hA' : Antitone A')
    (h : ∀ q q', q ≤ q' → M.rel (A q') (B q) = M.rel (A' q') (B' q)) : len M A B = len M A' B' :=
  iSup_congr fun q => iInf_congr_of_ge (fun _ _ h => M.rel_mono_left (hA h) _)
    (fun _ _ h => M.rel_mono_left (hA' h) _) q (h q)

theorem len_triangle (A B C : ℕ → M.toPP.Sub ι) : len M A C ≤ len M A B + len M B C := by
  refine iSup_le fun q => ?_
  refine le_trans ?_ (add_le_add le_rfl (le_iSup (fun q => ⨅ q', M.rel (B q') (C q)) q))
  rw [ENNReal.add_iInf]
  refine le_iInf fun q' => ?_
  refine le_trans ?_ (add_le_add (le_iSup (fun q => ⨅ q', M.rel (A q') (B q)) q') le_rfl)
  rw [ENNReal.iInf_add]
  exact le_iInf fun q'' => iInf_le_of_le q'' (M.rel_triangle _ _ _)

theorem len_add (hA : Antitone A) (hB : Antitone B) (hC : Antitone C) (hCB : ∀ q, C q ≤ B q)
    (hBA : ∀ q, B q ≤ A q) : len M A C = len M A B + len M B C := by
  refine le_antisymm (len_triangle A B C) ?_
  refine (ENNReal.iSup_add_iSup_of_monotone (f := fun q => ⨅ q', M.rel (A q') (B q))
    (g := fun q => ⨅ q', M.rel (B q') (C q)) (fun _ _ h => iInf_mono fun _ => M.rel_anti_right _ (hB h))
    fun _ _ h => iInf_mono fun _ => M.rel_anti_right _ (hC h)).trans_le ?_
  refine iSup_mono fun q => le_iInf fun n => ?_
  have hq : q ≤ max q n := le_max_left q n
  refine (add_le_add (iInf_le _ (max q n)) (iInf_le _ (max q n))).trans
    (le_trans ?_ (M.rel_mono_left (hA (le_max_right q n)) _))
  rw [← M.rel_sup_left (A _) (C q),
    M.rel_add (le_inf le_sup_right (hCB q) : C q ≤ (A (max q n) ⊔ C q) ⊓ B q) inf_le_left, M.rel_inf]
  exact add_le_add (M.rel_mono_left le_sup_left _)
    (M.rel_mono_left (le_inf ((hBA _).trans le_sup_left) (hB hq)) _)

variable {P : ℕ → M.toPP.Sub Unit} (hP : Antitone P)

theorem isPreLen : IsPreLen (sys hP) fun S T => len M (tow hP S) (tow hP T) where
  rel_of_le h := len_of_le fun q => ⟨q, tow_mono hP h q⟩
  rel_inf S T := len_congr (isTow_tow hP S).anti (isTow_tow hP S).anti fun q q' h => by
    rw [tow_inf]
    exact M.rel_congr (by rw [← inf_assoc, inf_eq_left.2 ((isTow_tow hP S).anti h)])
  rel_add {_ _ S T U} h h' := len_add (isTow_tow hP S).anti (isTow_tow hP T).anti (isTow_tow hP U).anti
    (tow_mono hP h) (tow_mono hP h')
  rel_map t S T := len_congr (isTow_tow hP _).anti (isTow_tow hP S).anti fun q q' h => by
    rw [tow_map_sup, tow_comap, sup_comm, M.rel_sup_of_le ((isTow_tow hP T).anti h), M.rel_map_left]

variable (M P) in
structure Rep where
  N : Len.{u} R
  lim : ∀ {ι : Type} [Fintype ι], (ℕ → M.toPP.Sub ι) → N.toPP.Sub ι
  rel : ∀ {ι} [Fintype ι] {A B : ℕ → M.toPP.Sub ι}, Antitone A → Antitone B →
    N.rel (lim A) (lim B) = len M A fun q => B q ⊔ (P q).pow ι
  bot : ∀ ι [Fintype ι], lim (fun _ => (⊥ : M.toPP.Sub ι)) = ⊥
  sup : ∀ {ι} [Fintype ι] {A B : ℕ → M.toPP.Sub ι}, Antitone A → Antitone B →
    lim (fun q => A q ⊔ B q) = lim A ⊔ lim B
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A : ℕ → M.toPP.Sub ι}, Antitone A →
    lim (fun q => (A q).map t) = (lim A).map t
  inf : ∀ {ι} [Fintype ι] {A B : ℕ → M.toPP.Sub ι}, IsTow P A → IsTow P B →
    lim (fun q => A q ⊓ B q) = lim A ⊓ lim B
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B : ℕ → M.toPP.Sub κ}, IsTow P B →
    lim (fun q => (B q).comap t) = (lim B).comap t

open Classical in
def mk' (A : ℕ → M.toPP.Sub ι) : (sys hP).Sub ι := if h : Antitone A then mk hP A h else ⊥

theorem coe_mk' (hA : Antitone A) : (mk' hP A).1 = toSub P A := by rw [mk', dite_eq_left hA]; rfl

include hP in
theorem exists_rep : Nonempty (Rep M P) := by
  obtain ⟨N, φ, hφ⟩ := (PreLen.of _ _ (isPreLen hP)).exists_completion
  refine ⟨{ N := N, lim := fun A => φ.app _ (mk' hP A), rel := ?_, bot := ?_, sup := ?_, map := ?_, inf := ?_,
            comap := ?_ }⟩
  · intro ι _ A B hA hB
    refine (hφ ι _ _).trans (len_congr (isTow_tow hP _).anti hA fun q q' h => ?_)
    rw [tow_eq hP (coe_mk' hP hA).symm, tow_eq hP (coe_mk' hP hB).symm, sup_comm,
      M.rel_sup_of_le ((pow_mono (hP h)).trans le_sup_right)]
  · intro ι _
    rw [← φ.app_bot]
    exact congrArg _ (Subtype.ext ((coe_mk' hP antitone_const).trans (toSub_bot P)))
  · intro ι _ A B hA hB
    rw [← φ.app_sup]
    refine congrArg _ (Subtype.ext ?_)
    rw [coe_sup, coe_mk' hP hA, coe_mk' hP hB, ← toSub_sup]
    exact coe_mk' hP (hA.sup hB)
  · intro ι κ _ _ t A hA
    rw [← φ.app_map]
    refine congrArg _ (Subtype.ext ?_)
    rw [coe_map, coe_mk' hP hA, coe_mk' hP fun _ _ h => map_mono t (hA h), toSub_map]
  · intro ι _ A B hA hB
    rw [← φ.app_inf]
    refine congrArg _ (Subtype.ext ?_)
    rw [coe_inf, coe_mk' hP hA.anti, coe_mk' hP hB.anti, coe_mk' hP (hA.inf hB).anti, toSub_inf hA hB]
  · intro ι κ _ _ t B hB
    rw [← φ.app_comap]
    refine congrArg _ (Subtype.ext ?_)
    rw [coe_comap, coe_mk' hP hB.anti, coe_mk' hP (hB.comap t).anti, toSub_comap t hB]

namespace Rep
variable (r : Rep M P)

theorem le_of_tendsto (hA : Antitone A) (hB : Antitone B)
    (h : ∀ q, Tendsto (fun q' => M.rel (A q') (B q ⊔ (P q).pow ι)) atTop (𝓝 0)) : r.lim A ≤ r.lim B := by
  refine r.N.strict ?_
  rw [r.rel hA hB]
  exact le_zero_iff.1 (iSup_le fun q => ge_of_tendsto' (h q) fun q' => iInf_le _ q')

theorem tendsto_of_le (hA : Antitone A) (hB : Antitone B) (h : r.lim A ≤ r.lim B) (q : ℕ) :
    Tendsto (fun q' => M.rel (A q') (B q ⊔ (P q).pow ι)) atTop (𝓝 0) := by
  have h₀ : ⨅ q', M.rel (A q') (B q ⊔ (P q).pow ι) = 0 := le_zero_iff.1
    ((le_iSup (fun q => ⨅ q', M.rel (A q') (B q ⊔ (P q).pow ι)) q).trans
      ((r.rel hA hB).symm.trans (r.N.rel_of_le h)).le)
  exact h₀ ▸ tendsto_atTop_iInf fun _ _ h => M.rel_mono_left (hA h) _

theorem le_of_exists (hA : Antitone A) (hB : Antitone B) (h : ∀ q, ∃ q', A q' ≤ B q ⊔ (P q).pow ι) :
    r.lim A ≤ r.lim B := r.N.strict ((r.rel hA hB).trans (len_of_le h))

theorem mono (hA : Antitone A) (hB : Antitone B) (h : ∀ q, A q ≤ B q) : r.lim A ≤ r.lim B :=
  r.le_of_exists hA hB fun q => ⟨q, (h q).trans le_sup_left⟩

theorem congr_of_ge (hA : Antitone A) (hB : Antitone B) (n : ℕ) (h : ∀ q, n ≤ q → A q = B q) :
    r.lim A = r.lim B :=
  le_antisymm
    (r.le_of_exists hA hB fun q => ⟨max n q, (h _ (le_max_left n q)).le.trans
      ((hB (le_max_right n q)).trans le_sup_left)⟩)
    (r.le_of_exists hB hA fun q => ⟨max n q, (h _ (le_max_left n q)).ge.trans
      ((hA (le_max_right n q)).trans le_sup_left)⟩)

include hP in
theorem sup_pow (hA : Antitone A) : r.lim (fun q => A q ⊔ (P q).pow ι) = r.lim A :=
  le_antisymm (r.le_of_exists (isTow_sup_pow hP hA).anti hA fun q => ⟨q, le_rfl⟩)
    (r.mono hA (isTow_sup_pow hP hA).anti fun _ => le_sup_left)
end Rep

end AbcFoundations.TagTower
