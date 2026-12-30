import ZilberPink.SiegelEffective.UniformBounds.FibrePowerStatements
import ZilberPink.SiegelEffective.Monotonicity

set_option autoImplicit false
namespace SiegelEffective.U
open SiegelZilberPink

theorem ack_step (m : ℕ) {a y : ℕ} (h : a ≤ ack (m + 1) y) : ack m a ≤ ack (m + 1) (y + 1) := by
  rw [ack_succ_succ]; exact ack_le_ack le_rfl h
theorem E_le (k R : ℕ) : E k R ≤ ack 5 (R + 2 * k) := E_le_ack (lt_ack_right 5 R).le k
def A (m x k a : ℕ) : Prop := a ≤ ack (m + 6) (x + k)
namespace A
variable {m x k a : ℕ}
theorem mono {k' : ℕ} (h : A m x k a) (hk : k ≤ k' := by norm_num) : A m x k' a :=
  h.trans (ack_le_ack le_rfl (Nat.add_le_add_left hk x))
theorem atom (h : a ≤ x) : A m x k a := h.trans ((Nat.le_add_right x k).trans (lt_ack_right _ _).le)
theorem ack {r : ℕ} (h : A m x k a) (hr : r ≤ m + 5 := by norm_num) : A m x (k + 1) (ack r a) :=
  (ack_le_ack hr le_rfl).trans (ack_step (m + 5) h)
theorem e1 (bx : Big x) (h : a ≤ E 1 (_root_.ack (m + 6) (x + k))) : A m x (k + 2) a := by
  have h1 : A m x (k + 1) (_root_.ack (m + 6) (x + k) + 2 * 1) := by
    refine le_trans ?_ (ack (r := 2) (show A m x k _ from le_rfl) (by omega))
    rw [ack_two]; omega
  exact (h.trans (E_le 1 _)).trans (h1.ack (by omega))
theorem big (bx : Big x) : Big (_root_.ack (m + 6) (x + k)) := bx.mono (atom le_rfl)
theorem el (bx : Big x) (h : Le 99 (_root_.ack (m + 6) (x + k)) a) : A m x (k + 2) a := e1 bx (step0 (big bx) h)
theorem tw {n : ℕ} (bx : Big x) (hn : A m x k n) (h : A m x k a) : A m x (k + 2) (powerTower n a) :=
  e1 bx ((tw_mono_left hn _).trans (tw_mono _ h))
theorem E1 (bx : Big x) (h : A m x k a) : A m x (k + 2) (E 1 a) := e1 bx (E_mono 1 h)
end A

theorem lev_dvd {g g' : ℕ} (h : g ≤ g') : lev g ∣ lev g' :=
  Nat.factorial_dvd_factorial (ack_le_ack le_rfl (Nat.add_le_add_right h 99))
theorem lev_big {g M : ℕ} (hM : 0 < M) (hd : lev g ∣ M) : Big M ∧ g ≤ M := by
  have h := (Nat.self_le_factorial _).trans (Nat.le_of_dvd hM hd)
  refine ⟨le_trans ?_ h, (Nat.le_add_right g 99).trans ((lt_ack_right 5 _).le.trans h)⟩
  refine le_trans ?_ (ack_le_ack (show 3 ≤ 5 by norm_num) (show 14 ≤ g + 99 by omega))
  rw [ack_three]; norm_num

theorem PinkSmallerDefectVanishing.mono {g M D D' : ℕ} {V : Set (Pt g)} (h : PinkSmallerDefectVanishing M D V) (hD : D ≤ D') : PinkSmallerDefectVanishing M D' V :=
  let ⟨Θ, ⟨⟨k, h1, h2⟩, h3⟩, h4⟩ := h; ⟨Θ, ⟨⟨k, h1.trans hD, h2⟩, h3⟩, h4⟩

theorem pink (key : KEY) (lv : LevelChangeOfLocus) (par : GenericTupleParameters) (down : FibrePowerRelationDescent) (fth : FrameAndPassageToGroup) {g M : ℕ} (hM : 0 < M) (hd : lev g ∣ M) (e : ℕ)
    (V : Set (Pt g)) (hV : Sub M V) (he : DegSt Set.univ M (dm M V) (e : ℕ) V) : PinkSmallerDefectVanishing M (ack 6 (e + M + 40)) V := by
  obtain ⟨bM, gM⟩ := lev_big hM hd
  have bx : Big (e + M) := bM.mono (Nat.le_add_left _ _)
  have xe : ∀ {k}, A 0 (e + M) k e := A.atom (Nat.le_add_right _ _)
  have xM : ∀ {k}, A 0 (e + M) k M := A.atom (Nat.le_add_left _ _)
  have xg : ∀ {k}, A 0 (e + M) k g := A.atom (gM.trans (Nat.le_add_left _ _))
  have xμ : A 0 (e + M) 2 (mu g M e) := A.el bx (Le.mul (Le.pow (Le.atom xM) (Le.mul Le.num (Le.atom xg)))
    (Le.pow (Le.add (Le.atom xe) Le.num) (Le.add (Le.pow (Le.atom xM) (Le.mul Le.num (Le.atom xg))) Le.num)))
  generalize hμ : mu g M e = μ at xμ
  obtain ⟨j, hj⟩ : ∃ j, j = μ + 4 * g ^ 2 + 1 := ⟨_, rfl⟩
  have xj : A 0 (e + M) 4 j := hj ▸ A.el bx (Le.add (Le.add (Le.atom xμ) (Le.mul Le.num (Le.pow (Le.atom xg) Le.num))) Le.num)
  have xG : A 0 (e + M) 6 (j * g) := A.el bx (Le.mul (Le.atom xj) (Le.atom xg))
  have x1 : A 0 (e + M) 9 (ack 5 (j * g + 99)) := (A.el bx (Le.add (Le.atom xG) Le.num)).ack
  have xN : A 0 (e + M) 11 (M * lev (j * g)) := A.el bx (Le.mul (Le.atom xM) (Le.fact (Le.atom x1)))
  have hN : 0 < M * lev (j * g) := Nat.mul_pos hM (Nat.factorial_pos _)
  have d1 : M ∣ M * lev (j * g) := dvd_mul_right _ _
  have d2 : lev (j * g) ∣ M * lev (j * g) := dvd_mul_left _ _
  generalize M * lev (j * g) = N at xN hN d1 d2
  have x2 : A 0 (e + M) 13 (N ^ (2 * g)) := A.el bx (Le.pow (Le.atom xN) (Le.mul Le.num (Le.atom xg)))
  have x3 : A 0 (e + M) 13 (N ^ (2 * (j * g))) := A.el bx (Le.pow (Le.atom xN) (Le.mul Le.num (Le.atom xG.mono)))
  have l0 := (fth.1 g M 0 hM hd).1
  have l1 := (fth.1 g N 0 hN (hd.trans d1)).1
  obtain ⟨V', s1, s2, s3, s4⟩ := lv g M N V l0 l1 d1 hV
  obtain ⟨l2, -, few⟩ := fth.1 (j * g) N (E 1 (ack (0 + 6) (e + M + 13))) hN d2
  have p := par g j M N e _ V V' l0 l1 l2 d1 (A.big bx) (xj.mono (k' := 13)) xN.mono x2 (hμ ▸ xμ.mono) hV s1 s2 he
  have xδ : A 0 (e + M) 15 (E 1 (ack (0 + 6) (e + M + 13))) := A.e1 bx le_rfl
  generalize E 1 (ack (0 + 6) (e + M + 13)) = δ at few p xδ
  have xκ : A 0 (e + M) 14 (kap N) := (A.el bx (Le.add (Le.atom xN) Le.num)).ack
  have xω : A 0 (e + M) 19 (SiegelTowerBound (j * g) N δ 1) :=
    A.tw bx (A.el bx (Le.add (Le.mul Le.num (Le.pow (Le.atom xG.mono) Le.num)) Le.num))
      (A.el bx (Le.add (Le.add (Le.atom xδ) Le.num) (Le.atom xκ.mono)))
  rw [hμ, ← s3] at p
  have k := key g j N μ δ _ _ V' l1 l2 (A.big bx) (x3.mono (k' := 19)) xω (by omega) s1 few p
  have xk : A 0 (e + M) 23 (E 2 (ack (0 + 6) (e + M + 19))) := by
    rw [← E_E 1 1]; exact A.E1 bx (A.e1 bx le_rfl)
  exact (down g M N e _ V V' l0 l1 d1 (A.big bx) (xN.mono (k' := 23)) x2.mono xe hV s1 s2 s4 he (k.mono xk)).mono
    (A.e1 bx le_rfl).mono

theorem top : FibrePowerConclusion := by
  intro key lv par down tre fth g M hM hd
  obtain ⟨bM, gM⟩ := lev_big hM hd
  obtain ⟨l0, eq, -⟩ := fth.1 g M 0 hM hd
  have b1 : E 1 M ≤ kap M := (E_le 1 M).trans (ack_le_ack le_rfl (by omega))
  have t := tre g M _ (fun e => ack 6 (e + M + 40)) l0 eq ((bM.E 1).mono b1)
    ((step0 bM (Le.pow (Le.atom le_rfl) (Le.mul Le.num (Le.atom gM)))).trans b1)
    (fun a b h => ack_le_ack le_rfl (by omega)) (fun x => le_trans (by omega) (lt_ack_right 6 _).le)
    (pink key lv par down fth hM hd)
  intro Γ hΓ V hV δ hc
  obtain ⟨a, b, c⟩ := fth.2 g M _ l0 t Γ hΓ V hV δ hc
  have n : ((fun e => E 1 (ack 6 (e + M + 40)))^[kap M + 2] (δ + kap M + 1)) ^ 2 ≤ ack 8 (δ + M) := by
    have mk : M ≤ kap M := (le_E 1 M).trans b1
    have it : ∀ y, Big y → M ≤ y → ∀ n, A 1 y (5 * n) ((fun e => E 1 (ack 6 (e + M + 40)))^[n] y) := fun y by' my n => by
      induction n with
      | zero => exact A.atom le_rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact A.E1 by' (A.el by' (Le.add (Le.add (Le.atom ih) (Le.atom (A.atom my))) Le.num)).ack
    have my : M ≤ δ + kap M + 1 := mk.trans ((Nat.le_add_left _ δ).trans (Nat.le_succ _))
    have h1 := A.el (bM.mono my) (Le.pow (Le.atom (it _ (bM.mono my) my (kap M + 2))) (Le.num (a := 2)))
    refine h1.trans ?_
    have bx : Big (δ + M) := bM.mono (Nat.le_add_left _ _)
    have xκ : A 0 (δ + M) 3 (kap M) := (A.el bx (Le.add (Le.atom (A.atom (Nat.le_add_left M δ))) Le.num)).ack
    have h2 : A 0 (δ + M) 5 (δ + kap M + 1 + (5 * (kap M + 2) + 2)) :=
      A.el bx (Le.add (Le.add (Le.add (Le.atom (A.atom (Nat.le_add_right δ M))) (Le.atom xκ)) Le.num)
        (Le.add (Le.mul Le.num (Le.add (Le.atom xκ) Le.num)) Le.num))
    generalize δ + kap M + 1 + (5 * (kap M + 2) + 2) = z at h2 ⊢
    obtain ⟨w, hw⟩ : ∃ w, δ + M = w + 1 + 1 := ⟨δ + M - 2, by have : 65536 ≤ δ + M := bx; omega⟩
    rw [hw] at h2 ⊢
    refine ack_step 7 (h2.trans ((ack_le_ack (show 0 + 6 ≤ 7 by norm_num) le_rfl).trans (ack_step 7 ?_)))
    exact le_trans (by omega) (add_lt_ack (7 + 1) w).le
  refine ⟨a, b.trans n, fun W hW x => ?_⟩
  obtain ⟨e', P, p1, p2⟩ := c W hW x
  exact ⟨e', P, p1.trans (Nat.cast_le.2 n), p2⟩

end SiegelEffective.U
