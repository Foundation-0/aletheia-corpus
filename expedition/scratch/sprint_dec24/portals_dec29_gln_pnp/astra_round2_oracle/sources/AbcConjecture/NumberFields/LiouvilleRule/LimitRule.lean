import AbcConjecture.NumberFields.LiouvilleRule.Statements

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.G
open AbcFoundations AbcFoundations.Heights
open AbcFoundations.WittJets (LatticeWord ExactnessPredicate Scale)

namespace RuleProof
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

def Fixed {A : Type} [Zero A] (x : Atom dep A) : Prop := x.y = 0 ∧ x.s ≤ x.t ∧ x.Pos

section Fix
variable (s : Scale) {A : Type} [Zero A]

theorem fixed_vol (β : Blk dep) (α : ℝ) : Fixed (Scale.vol dep β α : Atom dep A) :=
  ⟨rfl, le_rfl, .inl (by simp [Scale.vol])⟩

theorem fixed_mβ (β : Blk dep) : (Scale.mβ dep s β : LatticeWord (Atom dep A)).All Fixed :=
  ⟨fixed_vol .., rfl, by simp [Pi.le_def], .inr (by simp)⟩

theorem fixed_cut {ω : ι → ℝ≥0} {l : ι} (hl : ω l ≠ 0) (hd : 0 < dep l) (γ : ℝ) :
    Fixed (Scale.cut dep s ω γ : Atom dep A) := by
  exact ⟨rfl, by simp [Scale.cut, Pi.le_def], .inr fun e => hl (congrFun e ⟨(l, 0), hd⟩ :)⟩

theorem fixed_M (β₀ : Blk dep) : (Scale.M dep s : LatticeWord (Atom dep A)).All Fixed := by
  have hm := Finset.mem_toList.2 (Finset.mem_univ β₀)
  unfold AbcNumberFields.G.Scale.M
  split
  · rename_i h
    rw [h] at hm
    simp at hm
  · exact (LatticeWord.all_infs ..).2 ⟨fixed_mβ .., List.forall_mem_map.2 fun _ _ => fixed_mβ ..⟩

theorem fixed_O (β₀ : Blk dep) : (Scale.O dep s : LatticeWord (Atom dep A)).All Fixed :=
  ⟨fixed_M s β₀, (LatticeWord.all_sups ..).2 ⟨fixed_cut s (l := Blk.l β₀) (by simp) (Nat.lt_of_le_of_lt (Nat.zero_le _) β₀.2) 1,
    List.forall_mem_map.2 fun _ _ => fixed_vol ..⟩⟩
end Fix

theorem disj_symm {R : Regime} {u v : ℕ → ℕ} (h : (LimitPlaceIndex.fin u).Disj R (.fin v)) : (LimitPlaceIndex.fin v).Disj R (.fin u) := by
  show ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (v i) (u i)
  exact (show ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (u i) (v i) from h).mono fun _ hc => hc.symm

theorem sum_fin_list {α : Type} (F : α → ℝ) : ∀ l : List α, ∑ i : Fin l.length, F l[i] = (l.map F).sum
  | [] => by simp
  | a :: l => by
    show ∑ i : Fin (l.length + 1), F (a :: l)[(i : ℕ)] = _
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← sum_fin_list F l]; simp

section World
variable {X : ExactnessPredicate} {R : Regime} {τ : ι → ℝ≥0} (W : TowerLimitStructure dep X R τ) (s : Scale)

theorem ev_eq {V : Type} (Y : V → ι → IntegerSeq) (x : LatticeWord (Letter ι V)) :
    W.eval s Y x = x.eval fun a => W.eval s Y (.atom a) := LatticeWord.eval_bind _ _ _

theorem ev_t {V : Type} (Y : V → ι → IntegerSeq) (z : V) (T : Finset ι) (θ : ℝ) :
    W.eval s Y (.atom (.t z T θ)) = (Scale.M dep s (V := ι → IntegerSeq)).eval W.val ⊓
      W.val (Scale.near dep s (Y z) T θ) ⊔ (Scale.O dep s (V := ι → IntegerSeq)).eval W.val := rfl

theorem ev_le_M {V : Type} (Y : V → ι → IntegerSeq) (x : LatticeWord (Letter ι V)) :
    W.eval s Y x ≤ (Scale.M dep s (V := ι → IntegerSeq)).eval W.val := by
  induction x with
  | atom a => cases a <;> exact sup_le inf_le_left inf_le_left
  | sup x y ih ih' => exact sup_le ih ih'
  | inf x y ih _ => exact inf_le_left.trans ih

theorem M_le_vol (β : Blk dep) :
    (Scale.M dep s (V := ι → IntegerSeq)).eval W.val ≤ W.val ⟨0, 0, Pi.single β 1, 0⟩ := by
  have hm := Finset.mem_toList.2 (Finset.mem_univ β)
  unfold AbcNumberFields.G.Scale.M
  split
  · rename_i h
    rw [h] at hm
    simp at hm
  · rename_i β' l h
    rw [h] at hm
    have key := (LatticeWord.le_eval_infs W.val).1
      (le_refl ((LatticeWord.infs (Scale.mβ dep s β') (l.map (Scale.mβ dep s))).eval W.val))
    rcases List.mem_cons.1 hm with rfl | hl
    · exact key.1.trans inf_le_right
    · exact (key.2 _ (List.mem_map_of_mem hl)).trans inf_le_right

theorem M_le_corner (t : Blk dep → ℝ≥0) : (Scale.M dep s (V := ι → IntegerSeq)).eval W.val ≤ W.val ⟨0, 0, t, 0⟩ :=
  W.corner t _ fun β => M_le_vol W s β

theorem tight_fixed {z} (hz : Admissible R τ z) {x : LatticeWord (Atom dep (ι → IntegerSeq))} (hx : x.All Fixed) :
    x.eval W.val ∈ W.Tight z := by
  refine LatticeWord.All.eval_mem _ (W.tight_sup z hz) (W.tight_inf z hz) (hx.mono ?_)
  rintro ⟨y, σ, t, β⟩ ⟨rfl, hst, hp⟩
  rw [← W.val_inv z σ t β hz hst]
  exact W.tight_val ⟨z, σ, t, β⟩ hz hp

theorem near_pos {z : ι → IntegerSeq} {T : Finset ι} {l : ι} (hl : l ∈ T) (hd : 0 < dep l) (θ : ℝ) :
    (Scale.near dep s z T θ).Pos :=
  .inl fun e => by
    have h1 : (if l ∈ T then (1 : ℝ≥0) else 0) = 0 := congrFun e ⟨(l, 0), hd⟩
    rw [if_pos hl] at h1
    exact one_ne_zero h1

theorem tight_near {z : ι → IntegerSeq} (hz : Admissible R τ z) {T : Finset ι} {l : ι} (hl : l ∈ T) (hd : 0 < dep l) (θ : ℝ) :
    W.val (Scale.near dep s z T θ) ∈ W.Tight z :=
  W.tight_val _ hz (near_pos s hl hd θ)

section Ix
variable {W} {u : ℕ → ℕ} {g : ℝ} (hu : (LimitPlaceIndex.fin u).IsAdmissiblePlace R) (hg : 0 ≤ g)
include hu hg

theorem ix_nonpos_of_le₂ {S S' : W.𝔏} (h : S ≤ S') : W.ix u g S S' ≤ 0 := by
  simpa only [ValLat.rel_of_le h, mul_zero] using W.indexLeDepthMulRel u g S S' hu hg

theorem ix_le_ix_of_le_left {S₁ S₂ : W.𝔏} (h : S₁ ≤ S₂) (S' : W.𝔏) : W.ix u g S₁ S' ≤ W.ix u g S₂ S' := by
  linarith [W.indexTriangle₂ u g S₁ S₂ S' hu hg, ix_nonpos_of_le₂ hu hg h]

theorem ix_le_ix_of_le_right (S : W.𝔏) {S₁ S₂ : W.𝔏} (h : S₁ ≤ S₂) : W.ix u g S S₂ ≤ W.ix u g S S₁ := by
  linarith [W.indexTriangle₂ u g S S₁ S₂ hu hg, ix_nonpos_of_le₂ hu hg h]
end Ix

theorem con_t {V : Type} (Y : V → ι → IntegerSeq) (z o : V) {ϖ : ι} (hdep : dep ϖ = 1) (β₀ : Blk dep)
    (h0 : Admissible R τ 0) (ho : Y o = 0) {u : ℕ → ℕ} {g : ℝ} (θ : ℝ) (hu : (LimitPlaceIndex.fin u).IsAdmissiblePlace R)
    (hd : 0 < (LimitPlaceIndex.fin u).depth R) (h2 : 2 * (LimitPlaceIndex.fin u).depth R < τ ϖ) (hg : 0 ≤ g) (hz : Admissible R τ (Y z))
    (e : Y z ϖ = cst u) :
    W.ix u (g * s.N) (W.eval s Y (.atom (.t z {ϖ} θ))) (W.eval s Y (.atom (.t o {ϖ} (g + θ)))) ≤ 0 := by
  have hG : 0 ≤ g * s.N := mul_nonneg hg s.N_pos.le
  have hϖ : 0 < dep ϖ := by omega
  have mϖ : ϖ ∈ ({ϖ} : Finset ι) := Finset.mem_singleton_self ϖ
  have steps : W.ix u (g * s.N) (W.val (Scale.near dep s (Y z) {ϖ} θ))
      (W.val (Scale.near dep s 0 {ϖ} (g + θ))) ≤ 0 := by
    have := W.con u (g * s.N) (Y z) (fun β => if Blk.l β ∈ ({ϖ} : Finset ι) then 1 else 0)
      ((nb dep {ϖ} : ℝ) * s.A - θ * s.N) ϖ hdep hu hd h2 hG hz e fun β => by simp only [Finset.mem_singleton]
    rwa [show (nb dep {ϖ} : ℝ) * s.A - θ * s.N - g * s.N = nb dep {ϖ} * s.A - (g + θ) * s.N by ring] at this
  rw [ev_t W s, ev_t W s, ho]
  have tM : ∀ {w}, Admissible R τ w → (Scale.M dep s (V := ι → IntegerSeq)).eval W.val ∈ W.Tight w :=
    fun hw => tight_fixed W hw (fixed_M s β₀)
  have tO : ∀ {w}, Admissible R τ w → (Scale.O dep s (V := ι → IntegerSeq)).eval W.val ∈ W.Tight w :=
    fun hw => tight_fixed W hw (fixed_O s β₀)
  set M := (Scale.M dep s (V := ι → IntegerSeq)).eval W.val
  set O := (Scale.O dep s (V := ι → IntegerSeq)).eval W.val
  set Yz := W.val (Scale.near dep s (Y z) {ϖ} θ)
  set Y' := W.val (Scale.near dep s 0 {ϖ} (g + θ))
  have split := W.indexSup₂ u _ (Y z) (M ⊓ Y' ⊔ O) hu hG hz (M ⊓ Yz)
    (W.tight_inf _ hz _ (tM hz) _ (tight_near W s hz mϖ hϖ θ)) O (tO hz)
  have meet := W.indexInf₂ u _ 0 (M ⊓ Yz) hu hG h0 M (tM h0) Y' (tight_near W s h0 mϖ hϖ _)
  linarith [ix_nonpos_of_le₂ hu hG (le_sup_right : O ≤ M ⊓ Y' ⊔ O), ix_nonpos_of_le₂ hu hG (inf_le_left : M ⊓ Yz ≤ M),
    ix_le_ix_of_le_right hu hG (M ⊓ Yz) (le_sup_left : M ⊓ Y' ≤ M ⊓ Y' ⊔ O),
    ix_le_ix_of_le_left hu hG (inf_le_right : M ⊓ Yz ≤ Yz) Y']

theorem place {V : Type} (Y : V → ι → IntegerSeq) (z o : V) {ϖ : ι} (hdep : dep ϖ = 1) (β₀ : Blk dep)
    (h0 : Admissible R τ 0) (ho : Y o = 0) {u : ℕ → ℕ} {g : ℝ} (θ : ℝ) (hu : (LimitPlaceIndex.fin u).IsAdmissiblePlace R)
    (hd : 0 < (LimitPlaceIndex.fin u).depth R) (h2 : 2 * (LimitPlaceIndex.fin u).depth R < τ ϖ) (hg : 0 ≤ g) (hz : Admissible R τ (Y z))
    (e : Y z ϖ = cst u) {S P K : W.𝔏} (tP : P ∈ W.Tight 0)
    (tO : W.eval s Y (.atom (.t o {ϖ} (g + θ))) ∈ W.Tight 0)
    (PK : P ⊓ W.eval s Y (.atom (.t o {ϖ} (g + θ))) ≤ K) :
    W.ix u (g * s.N) S K ≤
      (LimitPlaceIndex.fin u).depth R * (g * s.N) * (ValLat.rel S P + ValLat.rel S (W.eval s Y (.atom (.t z {ϖ} θ)))) := by
  have hG : 0 ≤ g * s.N := mul_nonneg hg s.N_pos.le
  have con := con_t W s Y z o hdep β₀ h0 ho θ hu hd h2 hg hz e
  linarith [ix_le_ix_of_le_right hu hG S PK, W.indexInf₂ u _ 0 S hu hG h0 P tP _ tO, W.indexLeDepthMulRel u _ S P hu hG,
    W.indexTriangle₂ u _ S (W.eval s Y (.atom (.t z {ϖ} θ))) (W.eval s Y (.atom (.t o {ϖ} (g + θ)))) hu hG,
    W.indexLeDepthMulRel u _ S (W.eval s Y (.atom (.t z {ϖ} θ))) hu hG]
end World
end RuleProof

theorem liouvilleRule_holds (X : ExactnessPredicate) : LiouvilleRule X := by
  intro R ι _ _ dep τ W s k V Y o small r hne hdep hτ hadm hY0 hsmall hS hK hω hpl hpw
  have hdep' : ∀ l, 0 < dep l := fun l => (hdep l).1
  obtain ⟨l₀⟩ := hne
  have β₀ : Blk dep := ⟨(l₀, 0), hdep' l₀⟩
  have h0 : Admissible R τ 0 := by rw [← hY0]; exact hadm o
  have hN := s.N_pos
  have tL : ∀ a : Letter ι V, a.IsBoundedAdmissibleLetter k → a.IsCutOrAtPointIn small → W.eval s Y (.atom a) ∈ W.Tight 0 := by
    rintro (⟨v, T, θ⟩ | ⟨ω, γ⟩) ok hin
    · obtain ⟨⟨l, hl⟩, -, -⟩ := ok
      rw [RuleProof.ev_t W s]
      exact W.tight_sup 0 h0 _ (W.tight_inf 0 h0 _ (RuleProof.tight_fixed W h0 (RuleProof.fixed_M s β₀)) _
        (W.tight_small (Scale.near dep s (Y v) T θ) (hsmall v hin) (RuleProof.near_pos s hl (hdep' l) θ))) _
        (RuleProof.tight_fixed W h0 (RuleProof.fixed_O s β₀))
    · obtain ⟨-, ⟨l, hl⟩, -, -⟩ := ok
      have hl0 : ω l ≠ 0 := fun e => by rw [e] at hl; norm_num at hl
      exact RuleProof.tight_fixed W h0 (x := Scale.S dep s (mapPt Y (.c ω γ)))
        ⟨⟨RuleProof.fixed_M s β₀, RuleProof.fixed_cut s hl0 (hdep' l) γ⟩, RuleProof.fixed_O s β₀⟩
  have tW : ∀ x : LatticeWord (Letter ι V), x.All (fun a => a.IsBoundedAdmissibleLetter k ∧ a.IsCutOrAtPointIn small) → W.eval s Y x ∈ W.Tight 0 :=
    fun x hx => by
      rw [RuleProof.ev_eq W s Y x]
      exact LatticeWord.All.eval_mem _ (W.tight_sup 0 h0) (W.tight_inf 0 h0) (hx.mono fun a ha => tL a ha.1 ha.2)
  obtain ⟨hKc, hKl⟩ := (LatticeWord.all_sups _ _ _).1 hK
  obtain ⟨-, ⟨lω, hlω⟩, hγ0, -⟩ := hKc.1
  have ω0 : r.ω ≠ 0 := fun e => by rw [e] at hlω; norm_num at hlω
  obtain ⟨⟨lT, hlT⟩, -, -⟩ := hS
  have hz := hadm r.z
  have tS : W.eval s Y r.S ∈ W.Tight (Y r.z) := by
    show W.eval s Y (.atom (.t r.z r.T r.θ)) ∈ _
    rw [RuleProof.ev_t W s]
    exact W.tight_sup _ hz _ (W.tight_inf _ hz _ (RuleProof.tight_fixed W hz (RuleProof.fixed_M s β₀)) _
      (RuleProof.tight_near W s hz hlT (hdep' lT) _)) _ (RuleProof.tight_fixed W hz (RuleProof.fixed_O s β₀))
  have hsup := (LatticeWord.eval_sups_le (fun a => W.eval s Y (.atom a)) (x₀ := LatticeWord.atom (Letter.c r.ω r.γ))
    (l := r.pl.map fun f => f.P ⊓ LatticeWord.atom (Letter.t o {f.ϖ} (f.g + r.θ)))
    (b := (r.K o).eval fun a => W.eval s Y (.atom a))).1 le_rfl
  have hc : W.eval s Y (.atom (.c r.ω r.γ)) ≤ W.eval s Y (r.K o) := by
    rw [RuleProof.ev_eq W s Y (r.K o)]
    exact hsup.1
  have cutH : (W.eval s Y r.S ⊔ W.eval s Y (r.K o)) ⊓ W.val ⟨0, 0, fun β => r.ω (Blk.l β), r.γ * s.N⟩ ≤
      W.eval s Y (r.K o) :=
    ((inf_le_inf_right _ (sup_le (RuleProof.ev_le_M W s Y _) (RuleProof.ev_le_M W s Y _))).trans
      (le_sup_left : _ ≤ W.eval s Y (.atom (.c r.ω r.γ)))).trans hc
  have disj : Pairwise fun f f' : Fin r.pl.length =>
      (LimitPlaceIndex.fin (placeSeq Y r.z r.pl[f].ϖ)).Disj R (.fin (placeSeq Y r.z r.pl[f'].ϖ)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact List.pairwise_iff_getElem.1 hpw i j i.2 j.2 h
    · exact RuleProof.disj_symm (List.pairwise_iff_getElem.1 hpw j i j.2 i.2 h)
  have L := W.depth_mul_rel_le (κ := Fin r.pl.length) (fun f => placeSeq Y r.z r.pl[f].ϖ)
    (fun f => r.pl[f].g * s.N) (Y r.z) r.ω (r.γ * s.N) (W.eval s Y r.S) (W.eval s Y (r.K o))
    (fun f => ⟨(hpl _ (List.getElem_mem f.2)).2.2.2.1, mul_nonneg (hpl _ (List.getElem_mem f.2)).2.1 hN.le⟩)
    disj hz hω ω0 (mul_nonneg hγ0 hN.le) tS (tW _ hK)
    ((RuleProof.ev_le_M W s Y _).trans (RuleProof.M_le_corner W s _)) cutH
  have places : ∀ f : Fin r.pl.length, W.ix (placeSeq Y r.z r.pl[f].ϖ) (r.pl[f].g * s.N) (W.eval s Y r.S) (W.eval s Y (r.K o)) ≤
      (LimitPlaceIndex.fin (placeSeq Y r.z r.pl[f].ϖ)).depth R * (r.pl[f].g * s.N) *
        (ValLat.rel (W.eval s Y r.S) (W.eval s Y r.pl[f].P) +
          ValLat.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {r.pl[f].ϖ} r.θ)))) := by
    intro f
    have mem : r.pl[f] ∈ r.pl := List.getElem_mem f.2
    obtain ⟨hd1, hg, hpos, hok, hdpt, h2⟩ := hpl _ mem
    have hPO := hKl _ (List.mem_map_of_mem mem)
    have e : Y r.z r.pl[f].ϖ = cst (placeSeq Y r.z r.pl[f].ϖ) :=
      funext fun i => (Int.toNat_of_nonneg (hpos i).le).symm
    have PK : W.eval s Y r.pl[f].P ⊓ W.eval s Y (.atom (.t o {r.pl[f].ϖ} (r.pl[f].g + r.θ))) ≤ W.eval s Y (r.K o) := by
      rw [RuleProof.ev_eq W s Y r.pl[f].P, RuleProof.ev_eq W s Y (r.K o)]
      exact hsup.2 _ (List.mem_map_of_mem mem)
    exact RuleProof.place W s Y r.z o hd1 β₀ h0 hY0 r.θ hok hdpt h2 hg hz e (tW _ hPO.1) (tW _ hPO.2) PK
  have L2 := L.trans (Finset.sum_le_sum fun f _ => places f)
  have e1 : ∑ f : Fin r.pl.length, (LimitPlaceIndex.fin (placeSeq Y r.z r.pl[f].ϖ)).depth R * (r.pl[f].g * s.N) =
      (r.pl.map fun f => (LimitPlaceIndex.fin (placeSeq Y r.z f.ϖ)).depth R * f.g).sum * s.N := by
    rw [← RuleProof.sum_fin_list (fun f => (LimitPlaceIndex.fin (placeSeq Y r.z f.ϖ)).depth R * f.g) r.pl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by ring
  have e2 : ∑ f : Fin r.pl.length, (LimitPlaceIndex.fin (placeSeq Y r.z r.pl[f].ϖ)).depth R * (r.pl[f].g * s.N) *
        (ValLat.rel (W.eval s Y r.S) (W.eval s Y r.pl[f].P) +
          ValLat.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {r.pl[f].ϖ} r.θ)))) =
      (r.pl.map fun f => (LimitPlaceIndex.fin (placeSeq Y r.z f.ϖ)).depth R * f.g *
        (ValLat.rel (W.eval s Y r.S) (W.eval s Y f.P) +
          ValLat.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {f.ϖ} r.θ))))).sum * s.N := by
    rw [← RuleProof.sum_fin_list (fun f => (LimitPlaceIndex.fin (placeSeq Y r.z f.ϖ)).depth R * f.g *
        (ValLat.rel (W.eval s Y r.S) (W.eval s Y f.P) +
          ValLat.rel (W.eval s Y r.S) (W.eval s Y (.atom (.t r.z {f.ϖ} r.θ))))) r.pl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by ring
  rw [e1, e2] at L2
  refine le_of_mul_le_mul_right ?_ hN
  linarith

end AbcNumberFields.G
