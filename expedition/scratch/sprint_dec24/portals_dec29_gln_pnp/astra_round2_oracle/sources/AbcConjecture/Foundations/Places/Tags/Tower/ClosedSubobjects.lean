module

public import AbcConjecture.Foundations.Places.Tags.Tower.ConstantTowers

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace AbcFoundations.TagTower
open PP PP.Sub
variable {N : NormSys.{0} ℤ} {ι κ : Type} [Fintype ι] [Fintype κ]

variable (N ι) in
structure FiniteVolumeTower where
  a : ℕ → N.L ι
  anti : Antitone a
  ge : ∀ q : ℕ, pwL N q ι ≤ a q

namespace FiniteVolumeTower
variable (A B : FiniteVolumeTower N ι) (C : FiniteVolumeTower N κ)

theorem isTow : IsTow (base N) fun q => (A.a q).1 := ⟨A.anti, fun q => (base_pow q).trans_le (A.ge q)⟩

def ofAnti (a : ℕ → N.L ι) (h : Antitone a) : FiniteVolumeTower N ι where
  a q := a q ⊔ pwL N q ι
  anti _ _ hq := sup_le_sup (h hq) (antitone_piPowO (Nat.cast_le.2 hq))
  ge _ := le_sup_right

def bot : FiniteVolumeTower N ι := ⟨fun q => pwL N q ι, fun _ _ hq => antitone_piPowO (Nat.cast_le.2 hq), fun _ => le_rfl⟩

def supL (D : N.L ι) : FiniteVolumeTower N ι :=
  ⟨fun q => A.a q ⊔ D, fun _ _ hq => sup_le_sup_right (A.anti hq) D, fun q => (A.ge q).trans le_sup_left⟩

def ofTow {s : ℕ → N.toPP.Sub ι} (hs : IsTow (base N) s) (mem : ∀ q, s q ∈ N.L ι) : FiniteVolumeTower N ι :=
  ⟨fun q => ⟨s q, mem q⟩, hs.anti, fun q => Subtype.coe_le_coe.1 ((base_pow q).ge.trans (hs.ge q))⟩

theorem isTow_mapSup (t : Matrix κ ι ℤ) : IsTow (base N) fun q => (A.a q).1.map t ⊔ (C.a q).1 :=
  ⟨fun _ _ hq => sup_le_sup (map_mono t (A.isTow.anti hq)) (C.isTow.anti hq),
    fun q => (C.isTow.ge q).trans le_sup_right⟩

def mapSup (t : Matrix κ ι ℤ) : FiniteVolumeTower N κ :=
  ofTow (A.isTow_mapSup C t) fun q => N.map_sup_mem t _ (A.a q).2 _ (C.a q).2

def infComap (t : Matrix κ ι ℤ) : FiniteVolumeTower N ι :=
  ofTow (A.isTow.inf (C.isTow.comap t)) fun q => N.inf_comap_mem t _ (A.a q).2 _ (C.a q).2

variable (r : Rep N.toPreLen (base N))

def lim : r.N.toPP.Sub ι := r.lim fun q => (A.a q).1

theorem lim_ofAnti (a : ℕ → N.L ι) (h : Antitone a) : (ofAnti a h).lim r = r.lim fun q => (a q).1 := by
  rw [← r.sup_pow base_anti (A := fun q => (a q).1) h]
  simp only [base_pow]
  rfl

theorem lim_bot : (bot : FiniteVolumeTower N ι).lim r = ⊥ := by
  rw [← r.bot, ← r.sup_pow base_anti antitone_const]
  simp only [base_pow, bot_sup_eq]
  rfl

theorem lim_sup_finiteVolume (D : N.L ι) : (A.supL D).lim r = A.lim r ⊔ emb r D.1 := r.sup A.isTow.anti antitone_const

theorem lim_mapSup (t : Matrix κ ι ℤ) : (A.mapSup C t).lim r = (A.lim r).map t ⊔ C.lim r := by
  rw [lim, lim, lim, ← r.map t A.isTow.anti]
  exact r.sup (fun _ _ hq => map_mono t (A.isTow.anti hq)) C.isTow.anti

theorem lim_infComap (t : Matrix κ ι ℤ) : (A.infComap C t).lim r = A.lim r ⊓ (C.lim r).comap t := by
  rw [lim, lim, lim, ← r.comap t C.isTow]
  exact r.inf A.isTow (C.isTow.comap t)

theorem anti_shift (s : ℝ) : Antitone fun q => N.shift s ι (A.a q) := fun _ _ hq => (N.shift s ι).monotone (A.anti hq)

def limShift (s : ℝ) : r.N.toPP.Sub ι := r.lim fun q => (N.shift s ι (A.a q)).1

variable {A B} in
theorem limShift_mono (s : ℝ) (h : A.lim r ≤ B.lim r) : A.limShift r s ≤ B.limShift r s := by
  refine r.le_of_tendsto (A.anti_shift s) (B.anti_shift s) fun q => ?_
  refine PreLen.Near.of_rel_le (r.tendsto_of_le A.isTow.anti B.isTow.anti h q) (.of_forall fun q' => ?_)
  rw [B.isTow.sup_pow, ← N.shift_rel s]
  exact N.rel_anti_right _ le_sup_left

theorem exists_window (D : N.L ι) : ∃ b ∈ N.L ι, emb r b = A.lim r ⊔ emb r D.1 := by
  obtain ⟨b, hb, le, lim⟩ := exists_inf (fun q => ((A.supL D).a q).2) (A.supL D).isTow.anti D fun _ => le_sup_right
  refine ⟨b, hb, ?_⟩
  rw [← lim_sup_finiteVolume]
  exact le_antisymm (r.mono antitone_const (A.supL D).isTow.anti le)
    (r.le_of_tendsto (A.supL D).isTow.anti antitone_const fun q =>
      PreLen.Near.of_rel_le lim (.of_forall fun _ => N.rel_anti_right _ le_sup_left))

theorem rel_lim : r.N.rel (A.lim r) (B.lim r) = ⨆ φ : ℕ, r.N.rel (A.lim r) (B.lim r ⊔ emb r (N.shiftedStandardLattice φ ι)) := by
  refine le_antisymm ?_ (iSup_le fun φ => r.N.rel_anti_right _ le_sup_left)
  rw [lim, lim, r.rel A.isTow.anti B.isTow.anti]
  refine iSup_mono fun q => ?_
  rw [emb, ← r.sup B.isTow.anti antitone_const,
    r.rel A.isTow.anti fun _ _ h => sup_le_sup_right (B.isTow.anti h) _]
  refine le_iSup_of_le q (iInf_mono fun q' => N.rel_anti_right _ ?_)
  simp only [base_pow, sup_assoc, sup_idem, le_refl]
end FiniteVolumeTower

variable (r : Rep N.toPreLen (base N))

theorem supClosed_range : SupClosed (Set.range fun A : FiniteVolumeTower N ι => A.lim r) := by
  classical
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  exact ⟨A.mapSup B 1, by simp only [FiniteVolumeTower.lim_mapSup, Sub.map_one]⟩

theorem infClosed_range : InfClosed (Set.range fun A : FiniteVolumeTower N ι => A.lim r) := by
  classical
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  exact ⟨A.infComap B 1, by simp only [FiniteVolumeTower.lim_infComap, comap_one]⟩

def imC (ι : Type) [Fintype ι] : Sublattice (r.N.toPP.Sub ι) :=
  ⟨Set.range fun A : FiniteVolumeTower N ι => A.lim r, supClosed_range r, infClosed_range r⟩

theorem map_mem_imC (t : Matrix κ ι ℤ) {S : r.N.toPP.Sub ι} (hS : S ∈ imC r ι) : S.map t ∈ imC r κ := by
  obtain ⟨A, rfl⟩ := hS
  exact ⟨A.mapSup .bot t, by simp only [FiniteVolumeTower.lim_mapSup, FiniteVolumeTower.lim_bot, sup_bot_eq]⟩

open Classical in
def pw (t : ℝ) (S : r.N.toPP.Sub ι) : r.N.toPP.Sub ι :=
  if h : ∃ A : FiniteVolumeTower N ι, A.lim r = S then h.choose.limShift r (-t) else S

theorem piPow_lim (t : ℝ) (A : FiniteVolumeTower N ι) : pw r t (A.lim r) = A.limShift r (-t) := by
  have h : ∃ B : FiniteVolumeTower N ι, B.lim r = A.lim r := ⟨A, rfl⟩
  rw [pw, dite_eq_left h]
  exact le_antisymm (FiniteVolumeTower.limShift_mono r _ h.choose_spec.le) (FiniteVolumeTower.limShift_mono r _ h.choose_spec.ge)

theorem pow_emb_eq_emb_shift (t : ℝ) (A : N.L ι) : pw r t (emb r A.1) = emb r (N.shift (-t) ι A).1 := by
  let B : FiniteVolumeTower N ι := .ofAnti (fun _ => A) antitone_const
  rw [show emb r A.1 = B.lim r from (FiniteVolumeTower.lim_ofAnti r _ _).symm, piPow_lim]
  have e : ∀ q : ℕ, (N.shift (-t) ι (B.a q)).1 = (N.shift (-t) ι A).1 ⊔ N.shiftedStandardLattice (q - -t) ι :=
    fun q => shift_sup_piPowO _ _ A
  refine le_antisymm (r.le_of_exists (B.anti_shift _) antitone_const fun q => ⟨q + ⌈-t⌉₊, ?_⟩)
    (r.mono antitone_const (B.anti_shift _) fun q => le_sup_left.trans (e q).ge)
  rw [e, base_pow]
  refine sup_le_sup_left (antitone_piPowO ?_) _
  push_cast
  linarith [Nat.le_ceil (-t)]

theorem piPow_emb_o (φ : ℝ) : pw r φ ((emb r N.o).pow ι) = emb r (N.shiftedStandardLattice φ ι) := by
  rw [← emb_pow]
  exact pow_emb_eq_emb_shift r φ ⟨_, N.o_mem ι⟩

theorem power_sup_power (t φ : ℝ) (A : FiniteVolumeTower N ι) :
    pw r t (A.lim r) ⊔ emb r (N.shiftedStandardLattice φ ι) = pw r t (A.lim r ⊔ emb r (N.shiftedStandardLattice (φ - t) ι)) := by
  rw [← coe_piPowFinite (φ - t), ← FiniteVolumeTower.lim_sup_finiteVolume, piPow_lim, piPow_lim, FiniteVolumeTower.limShift, FiniteVolumeTower.limShift, emb,
    ← r.sup (A := fun q => (N.shift (-t) ι (A.a q)).1) (A.anti_shift _) antitone_const]
  refine congrArg _ (funext fun q => ?_)
  rw [show (A.supL (pwL N (φ - t) ι)).a q = A.a q ⊔ pwL N (φ - t) ι from rfl, shift_sup_piPowO,
    show φ - t - -t = φ by ring]

variable (h : N.Tame)
include h

theorem exists_limit (S : ℕ → r.N.toPP.Sub ι) (hS : ∀ n, S n ∈ imL r h ι)
    (step : ∀ n, S n = S (n + 1) ⊔ emb r (N.shiftedStandardLattice n ι)) : ∃ T ∈ imC r ι, ∀ n : ℕ, T ⊔ emb r (N.shiftedStandardLattice n ι) = S n := by
  choose a ha e using hS
  have step' : ∀ n, a n = a (n + 1) ⊔ N.shiftedStandardLattice n ι := fun n => by
    have e' : emb r (a n) = emb r (a (n + 1) ⊔ N.shiftedStandardLattice n ι) := by rw [emb_sup, e, e, ← step]
    exact le_antisymm
      ((emb_le_iff r (tail_of_mem h ((N.L ι).supClosed (ha _) (piPowO_mem _)))).1 e'.le)
      ((emb_le_iff r (tail_of_mem h (ha n))).1 e'.ge)
  have tow : IsTow (base N) a := ⟨antitone_nat_of_succ_le fun q => le_sup_left.trans (step' q).ge,
    fun q => (base_pow q).le.trans (le_sup_right.trans (step' q).ge)⟩
  let A : FiniteVolumeTower N ι := .ofTow tow ha
  refine ⟨_, ⟨A, rfl⟩, fun n => ?_⟩
  rw [← coe_piPowFinite, ← FiniteVolumeTower.lim_sup_finiteVolume, ← e]
  refine r.congr_of_ge (A.supL _).isTow.anti antitone_const n fun q hq => ?_
  change a q ⊔ N.shiftedStandardLattice n ι = a n
  induction q, hq using Nat.le_induction with
  | base => exact sup_eq_left.2 ((base_pow n).ge.trans (tow.ge n))
  | succ q hq ih => rw [← ih, step' q, sup_assoc, sup_eq_right.2 (antitone_piPowO (Nat.cast_le.2 hq))]

def closed : Closed where
  toNormSys := norm r h
  C ι _ := imC r ι
  L_le ι _ := by
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨.ofAnti (fun _ => ⟨A, hA⟩) antitone_const, FiniteVolumeTower.lim_ofAnti r _ _⟩
  bot_mem' ι _ := ⟨.bot, FiniteVolumeTower.lim_bot r⟩
  map_mem'' t _ := map_mem_imC r t
  inf_comap t := by
    rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    exact ⟨A.infComap B t, A.lim_infComap B r t⟩
  oplus_mem'' S hS T hT := by
    classical
    rw [oplus_eq_sup]
    exact (imC r _).supClosed (map_mem_imC r _ hS) (map_mem_imC r _ hT)
  pw t _ _ := pw r t
  power_mem_aux t ι _ := by
    rintro _ ⟨A, rfl⟩
    exact ⟨.ofAnti _ (A.anti_shift (-t)), (FiniteVolumeTower.lim_ofAnti r _ _).trans (piPow_lim r t A).symm⟩
  power_eq_shift t ι _ S := by
    obtain ⟨A, rfl⟩ := (embL r h ι).surjective S
    exact (pow_emb_eq_emb_shift r t A).trans (coe_shiftL r h (-t) A rfl).symm
  powUniformizerLe t ht ι _ := by
    rintro _ ⟨A, rfl⟩
    refine (piPow_lim r t A).trans_le (r.mono (A.anti_shift _) A.isTow.anti fun q => ?_)
    have := h.chain t ht ι (N.shift (-t) ι (A.a q))
    rwa [← N.shift_add, add_neg_cancel, shift_zero] at this
  power_sup_power t φ ι _ := by
    rintro _ ⟨A, rfl⟩
    exact (congrArg _ (piPow_emb_o r φ)).trans ((power_sup_power r t φ A).trans (congrArg (fun X => pw r t (_ ⊔ X)) (piPow_emb_o r _).symm))
  window_mem φ ι _ := by
    rintro _ ⟨A, rfl⟩
    obtain ⟨b, hb, e⟩ := A.exists_window r (pwL N φ ι)
    exact ⟨b, hb, e.trans (congrArg _ (piPow_emb_o r φ).symm)⟩
  rel_window := by
    rintro ι _ _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    refine (A.rel_lim B r).trans (iSup_congr fun φ => ?_)
    rw [← piPow_emb_o, ← r.N.rel_sup_left, ← sup_assoc]
    rfl
  limit S hS step := by
    obtain ⟨T, hT, e⟩ := exists_limit r h S hS fun n => (step n).trans (congrArg _ (piPow_emb_o r n))
    exact ⟨T, hT, fun n => (congrArg _ (piPow_emb_o r n)).trans (e n)⟩
  tails := by
    rintro ι _ _ ⟨A, hA, rfl⟩
    refine (h.tails A hA).congr fun φ => ?_
    rw [← rel_emb r A (tail_of_mem h (piPowO_mem _)), ← rel_emb r _ (tail_of_mem h hA), ← piPow_emb_o, ← piPow_emb_o]
    rfl

end AbcFoundations.TagTower
