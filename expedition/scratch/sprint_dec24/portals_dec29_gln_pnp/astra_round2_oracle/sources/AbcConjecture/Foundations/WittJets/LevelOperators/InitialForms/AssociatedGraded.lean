module

public import AbcConjecture.Foundations.WittJets.LevelOperators.Shift

@[expose] public section

open Filter Topology
noncomputable section
namespace AbcFoundations.WittJets.InitialForms
open AbcFoundations.JetTheory
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

section General
variable {e f g : End M} {A B : M.Sub Unit}

theorem mapEnd_of_le_im (he : e * e = e) (h : A ≤ im e) : A.mapEnd e = A := by
  have fix : ∀ x ∈ A.1, (fun i => e.1 (x i)) = x := fun x hx =>
    funext ((PP.Sub.mem_mapEnd_top_of_idem he).1 (h hx))
  exact le_antisymm (PP.Sub.mapEnd_le_iff_mem.2 fun x hx => (fix x hx).symm ▸ hx) fun x hx => ⟨x, hx, fix x hx⟩

theorem le_ker_iff : A ≤ PP.Sub.comapEnd f ⊥ ↔ A.mapEnd f = ⊥ := by
  rw [← le_bot_iff]
  exact ((PP.Sub.gc_mapEnd f) A ⊥).symm

theorem rel_mapEnd_le (f : End M) (A B : M.Sub Unit) :
    ValLat.rel (L := M.Sub Unit) (A.mapEnd f) (B.mapEnd f) ≤ ValLat.rel A B := by
  rw [ValLat.rel_eq_sup, ValLat.rel_eq_sup, ← PP.Sub.mapEnd_sup]
  exact FiniteLengthSystem.length_mapEnd_sub_le f le_sup_right

theorem d1_mapEnd_le (f : End M) (A B : M.Sub Unit) :
    ValLat.d1 (L := M.Sub Unit) (A.mapEnd f) (B.mapEnd f) ≤ ValLat.d1 A B := by
  rw [ValLat.d1_eq, ValLat.d1_eq]
  exact add_le_add (rel_mapEnd_le f A B) (rel_mapEnd_le f B A)

theorem rel_le_d1 (A B : M.Sub Unit) : ValLat.rel A B ≤ ValLat.d1 A B := by
  rw [ValLat.d1_eq]
  exact le_add_of_nonneg_right (ValLat.rel_nonneg B A)

theorem length_mapEnd_le_relLength_of_mapEnd_eq_bot (h : B.mapEnd g = ⊥) (A : M.Sub Unit) : FiniteLengthSystem.lg (M := M) (A.mapEnd g) ≤ ValLat.rel A B := by
  have ker := FiniteLengthSystem.length_mono₂ (inf_le_inf_left A (le_ker_iff.2 h))
  rw [ValLat.rel, FiniteLengthSystem.val_eq_length, FiniteLengthSystem.val_eq_length]
  linarith [FiniteLengthSystem.length_eq_mapEnd_add_inf_ker g A]

theorem rk_sub_idem_le (he : e * e = e) (f : End M) :
    FiniteLengthSystem.rk (f - e) ≤ ValLat.rel (im f) (im e) + ValLat.rel (im (1 - f)) (im (1 - e)) := by
  have he' : IsIdempotentElem e := he
  have split : f - e = (1 - e) * f + -(e * (1 - f)) := by noncomm_ring
  rw [split]
  refine (FiniteLengthSystem.rk_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← length_im_eq_rank, im_mul]
    exact length_mapEnd_le_relLength_of_mapEnd_eq_bot (by rw [← im_mul, he'.one_sub_mul_self, im_eq_bot]) _
  · rw [FiniteLengthSystem.rk_neg, ← length_im_eq_rank, im_mul]
    exact length_mapEnd_le_relLength_of_mapEnd_eq_bot (by rw [← im_mul, he'.mul_one_sub_self, im_eq_bot]) _

theorem rk_sub_le (f g h : End M) : FiniteLengthSystem.rk (f - h) ≤ FiniteLengthSystem.rk (f - g) + FiniteLengthSystem.rk (g - h) := by
  simpa only [sub_add_sub_cancel] using FiniteLengthSystem.rk_add_le (f - g) (g - h)

theorem rk_sub_comm (f g : End M) : FiniteLengthSystem.rk (f - g) = FiniteLengthSystem.rk (g - f) := by rw [← neg_sub, FiniteLengthSystem.rk_neg]

theorem rk_smul_le (c : K) (f : End M) : FiniteLengthSystem.rk (c • f) ≤ FiniteLengthSystem.rk f :=
  FiniteLengthSystem.length_mono₂ (PP.Sub.mapEnd_smul_le c f ⊤)
end General

variable (G : IntGrading M) {φ ψ : End M} {S T : M.Sub Unit}

def inOp (φ : End M) : End M := (G.exists_sum fun i => G.π i * φ).choose

theorem inOp_mul_π (φ : End M) (i : ℤ) : inOp G φ * G.π i = G.π i * φ * G.π i :=
  (G.exists_sum fun i => G.π i * φ).choose_spec i

theorem inOp_one : inOp G 1 = 1 := G.ext_right fun i => by rw [inOp_mul_π, mul_one, G.idem, one_mul]

theorem inOp_zero : inOp G 0 = 0 := G.ext_right fun i => by simp [inOp_mul_π]

theorem inOp_add (φ ψ : End M) : inOp G (φ + ψ) = inOp G φ + inOp G ψ := G.ext_right fun i => by
  simp only [inOp_mul_π, add_mul, mul_add]

theorem inOp_sub (φ ψ : End M) : inOp G (φ - ψ) = inOp G φ - inOp G ψ := G.ext_right fun i => by
  simp only [inOp_mul_π, sub_mul, mul_sub]

theorem inOp_smul (c : K) (φ : End M) : inOp G (c • φ) = c • inOp G φ := G.ext_right fun i => by
  simp only [inOp_mul_π, smul_mul_assoc, mul_smul_comm]

theorem piece_mul_proj_Ici_succ (i : ℤ) : G.π i * G.pr (Set.Ici (i + 1)) = 0 := G.ext_right fun j => by
  rw [mul_assoc, G.proj_mul_piece, zero_mul]
  split_ifs with h
  exacts [G.orth i j (by simp only [Set.mem_Ici] at h; omega), mul_zero _]

variable {G} in
theorem proj_Ici_mul_mul_proj_of_stab {i : ℤ} (h : Stab φ (G.ge i)) :
    G.pr (Set.Ici i) * (φ * G.pr (Set.Ici i)) = φ * G.pr (Set.Ici i) := by
  rw [← im_le_iff (G.proj_mul_self₂ _), im_mul, ← G.ge_eq]
  exact h

variable {G} in
theorem piece_mul_mul_proj_Ici (h : ∀ i, Stab φ (G.ge i)) (i : ℤ) : G.π i * φ * G.pr (Set.Ici i) = G.π i * φ * G.π i := by
  have zero : G.π i * φ * G.pr (Set.Ici (i + 1)) = 0 := by
    rw [mul_assoc, ← proj_Ici_mul_mul_proj_of_stab (h (i + 1)), ← mul_assoc, piece_mul_proj_Ici_succ, zero_mul]
  rw [← sub_zero (G.π i * φ * G.pr (Set.Ici i)), ← zero, ← mul_sub, G.proj_Ici_sub_proj_Ici_succ]

variable {G} in
theorem inOp_mul (h : ∀ i, Stab φ (G.ge i)) (h' : ∀ i, Stab ψ (G.ge i)) :
    inOp G (φ * ψ) = inOp G φ * inOp G ψ := G.ext_right fun i => by
  have up : G.pr (Set.Ici i) * (ψ * G.π i) = ψ * G.π i := by
    rw [← im_le_iff (G.proj_mul_self₂ _), im_mul, ← G.ge_eq]
    exact (PP.Sub.mapEnd_mono ψ (G.im_π_le_ge le_rfl)).trans (h' i)
  calc inOp G (φ * ψ) * G.π i = G.π i * φ * (ψ * G.π i) := by simp only [inOp_mul_π, mul_assoc]
    _ = G.π i * φ * G.π i * (ψ * G.π i) := by rw [← piece_mul_mul_proj_Ici h, mul_assoc _ (G.pr _), up]
    _ = inOp G φ * inOp G ψ * G.π i := by rw [mul_assoc (inOp G φ), inOp_mul_π, ← inOp_mul_π]; simp only [mul_assoc]

def piece (S : M.Sub Unit) (i : ℤ) : M.Sub Unit := (S ⊓ G.ge i).mapEnd (G.π i)
def inSub (S : M.Sub Unit) : M.Sub Unit := ⨆ i, piece G S i

theorem inSub_mono (h : S ≤ T) : inSub G S ≤ inSub G T :=
  iSup_mono fun _ => PP.Sub.mapEnd_mono _ (inf_le_inf_right _ h)

theorem piece_le (S : M.Sub Unit) (i : ℤ) : piece G S i ≤ im (G.π i) := mapEnd_le_im _ _

theorem ge_inf_ker (i : ℤ) : G.ge i ⊓ PP.Sub.comapEnd (G.π i) ⊥ = G.ge (i + 1) := by
  refine le_antisymm ?_ (le_inf (G.antitone_ge (by omega)) (le_ker_iff.2 ?_))
  · set A := G.ge i ⊓ PP.Sub.comapEnd (G.π i) ⊥
    have fix : A.mapEnd (G.pr (Set.Ici i)) = A := mapEnd_of_le_im (G.proj_mul_self₂ _) (inf_le_left.trans (G.ge_eq i).le)
    rw [← fix, eq_add_of_sub_eq (G.proj_Ici_sub_proj_Ici_succ i), G.ge_eq (i + 1)]
    refine (PP.Sub.mapEnd_add_le _ _ A).trans (sup_le ?_ (mapEnd_le_im _ _))
    exact (le_ker_iff.1 inf_le_right).trans_le bot_le
  · rw [G.ge_eq, ← im_mul, piece_mul_proj_Ici_succ, im_eq_bot]

theorem length_piece₂ (S : M.Sub Unit) (i : ℤ) :
    FiniteLengthSystem.lg (piece G S i) = FiniteLengthSystem.lg (S ⊓ G.ge i) - FiniteLengthSystem.lg (S ⊓ G.ge (i + 1)) := by
  rw [FiniteLengthSystem.length_eq_mapEnd_add_inf_ker (G.π i) (S ⊓ G.ge i), inf_assoc, ge_inf_ker, add_sub_cancel_right, piece]

theorem length_pieces_Ico_eq_sub (S : M.Sub Unit) {a b : ℤ} (h : a ≤ b) :
    FiniteLengthSystem.lg (⨆ i ∈ Set.Ico a b, piece G S i) = FiniteLengthSystem.lg (S ⊓ G.ge a) - FiniteLengthSystem.lg (S ⊓ G.ge b) := by
  induction b, h using Int.leInduction with
  | base => simp [FiniteLengthSystem.length_bot₂]
  | succ b hb ih =>
    have ins : Set.Ico a (b + 1) = insert b (Set.Ico a b) := by
      ext i
      simp only [Set.mem_Ico, Set.mem_insert_iff]
      omega
    have disj : piece G S b ⊓ ⨆ i ∈ Set.Ico a b, piece G S i = ⊥ :=
      ((G.isCompl b).disjoint.mono ((piece_le G S b).trans (G.im_π_le_ge le_rfl))
        (iSup₂_le fun i hi => (piece_le G S i).trans (G.im_π_le_lt hi.2))).eq_bot
    have add := FiniteLengthSystem.length_modular₂ (piece G S b) (⨆ i ∈ Set.Ico a b, piece G S i)
    rw [disj, FiniteLengthSystem.length_bot₂, add_zero, ih, length_piece₂] at add
    rw [ins, iSup_insert, add]
    ring

theorem length_initialForm (S : M.Sub Unit) : FiniteLengthSystem.lg (inSub G S) = FiniteLengthSystem.lg S := by
  have mono : Monotone fun n : ℕ => ⨆ i ∈ Set.Ico (-n : ℤ) n, piece G S i := fun m n h =>
    biSup_mono fun i hi => ⟨by have := hi.1; omega, by have := hi.2; omega⟩
  have all : ⨆ n : ℕ, ⨆ i ∈ Set.Ico (-n : ℤ) n, piece G S i = inSub G S :=
    le_antisymm (iSup_le fun _ => iSup₂_le fun i _ => le_iSup _ i) (iSup_le fun i =>
      le_iSup_of_le (i.natAbs + 1) (le_iSup₂_of_le i ⟨by omega, by omega⟩ le_rfl))
  have lim := RkLat.tendsto_val_iSup mono
  rw [all] at lim
  have anti : Antitone fun i => S ⊓ G.ge i := fun _ _ h => inf_le_inf_left S (G.antitone_ge h)
  have low : Tendsto (fun n : ℕ => val (S ⊓ G.ge (-n))) atTop (𝓝 (val S)) := by
    have mono' : Monotone fun n : ℕ => G.ge (-n) := fun _ _ h => G.antitone_ge (by omega)
    have top : ⨆ n : ℕ, G.ge (-n) = ⊤ := top_le_iff.1 (G.iSup_ge.ge.trans (iSup_le fun i =>
      le_iSup_of_le i.natAbs (G.antitone_ge (by omega))))
    have := RkLat.tendsto_val_iSup (a := fun n : ℕ => S ⊓ G.ge (-n)) fun _ _ h => anti (by omega)
    rwa [← RkLat.inf_iSup_of_directed mono'.directed_le, top, inf_top_eq] at this
  have high : Tendsto (fun n : ℕ => val (S ⊓ G.ge n)) atTop (𝓝 0) := by
    have := RkLat.tendsto_val_iInf anti
    rw [← inf_iInf, G.iInf_ge, inf_bot_eq, RkLat.val_bot] at this
    exact this.comp tendsto_natCast_atTop_atTop
  refine tendsto_nhds_unique lim ?_
  simpa only [sub_zero, FiniteLengthSystem.val_eq_length, ← length_pieces_Ico_eq_sub G S (neg_le_self (Int.natCast_nonneg _))] using low.sub high

variable {G} in
theorem inSub_eq (h : ∀ i, Stab (G.π i) S) : inSub G S = S :=
  FiniteLengthSystem.eq_of_le_of_length_le₂ (iSup_le fun i => (PP.Sub.mapEnd_mono _ inf_le_left).trans (h i)) (length_initialForm G S).ge

theorem inSub_top : inSub G ⊤ = ⊤ := inSub_eq fun _ => le_top

variable {G} in
theorem mapEnd_inSub (h : ∀ i, Stab φ (G.ge i)) (S : M.Sub Unit) :
    (inSub G S).mapEnd (inOp G φ) ≤ inSub G (S.mapEnd φ) := by
  rw [inSub, FiniteLengthSystem.mapEnd_iSup]
  refine iSup_mono fun i => ?_
  have fix : (S ⊓ G.ge i).mapEnd (G.pr (Set.Ici i)) = S ⊓ G.ge i :=
    mapEnd_of_le_im (G.proj_mul_self₂ _) (inf_le_right.trans (G.ge_eq i).le)
  rw [piece, ← PP.Sub.mapEnd_mul, inOp_mul_π, ← piece_mul_mul_proj_Ici h, PP.Sub.mapEnd_mul, fix, PP.Sub.mapEnd_mul]
  exact PP.Sub.mapEnd_mono _ (le_inf (PP.Sub.mapEnd_mono φ inf_le_left)
    ((PP.Sub.mapEnd_mono φ inf_le_right).trans (h i)))

variable {G} in
theorem im_inOp_le (h : ∀ i, Stab φ (G.ge i)) : im (inOp G φ) ≤ inSub G (im φ) := by
  simpa only [inSub_top, im] using mapEnd_inSub h ⊤

variable {G} in
theorem rk_inOp_le (h : ∀ i, Stab φ (G.ge i)) : FiniteLengthSystem.rk (inOp G φ) ≤ FiniteLengthSystem.rk φ :=
  (FiniteLengthSystem.length_mono₂ (im_inOp_le h)).trans_eq (length_initialForm G _)

variable {G} in
theorem mapEnd_inSub_unit {u : (End M)ˣ} (h : ∀ i, Stab u.1 (G.ge i)) (h' : ∀ i, Stab u⁻¹.1 (G.ge i))
    (S : M.Sub Unit) : (inSub G S).mapEnd (inOp G u.1) = inSub G (S.mapEnd u.1) := by
  let v : (End M)ˣ := ⟨inOp G u.1, inOp G u⁻¹.1, by rw [← inOp_mul h h', Units.mul_inv, inOp_one],
    by rw [← inOp_mul h' h, Units.inv_mul, inOp_one]⟩
  refine FiniteLengthSystem.eq_of_le_of_length_le₂ (mapEnd_inSub h S) ?_
  rw [length_initialForm, length_mapEnd_unit u, ← length_initialForm G S]
  exact (length_mapEnd_unit v _).ge

end AbcFoundations.WittJets.InitialForms
