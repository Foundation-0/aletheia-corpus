import UniversalDet.CompanionDecoded
import UniversalDet.CompanionClub

/-! # Wadge comparison outside the inner model

The maps are entire graphs in W, with domain all W-plays on the old
alphabet. The reverse direction uses a no-pass script. The n-th letter
therefore depends only on the first n inputs, numbering from zero.
-/
namespace UniversalDet.Companion
noncomputable section
open ZFSet Search.Code Search.Code.Small
variable {D W X Y H A B : Z} {N : Z → Expanded} {L : Language}

def IIWins (W X Y H A B : Z) :=
  (worldGames W (prod X H)).Can .second (Matches W Y A B)

def IWins (W X Y H A B : Z) :=
  (worldGames W (prod X H)).Can .first (fun z => ¬ Matches W Y A B z)

theorem ii_forward (m : ModelsZF W) (d : ModelsZF D) (sub : D ⊆ W) (hx : X ∈ D)
    (hy : Y ∈ D) (w : IIWins W X Y (packets D Y) A B) : Wadge W X Y A B := by
  obtain ⟨t,ht,win⟩ := w
  have hh := sub (packets_in d hy)
  have h := m.product (sub hx) hh
  let s := feed d X Y
  have hs := feed_mem m (sub hx) hh d
  let r := extractOut X Y (packets D Y)
  let f := extracted W Y .second t s r
  have fn : MapsIn W X Y f := by
    refine ⟨extractOut_mem m (sub hx) (sub hx) (sub hy) hh hs .second ht,
      extracted_fn m (sub hx) h hs .second ht r ?_ ?_⟩
    · intro z hz p
      obtain ⟨y,hy',q,_⟩ := win z hz p
      exact ⟨y,hy',(writes_iff z y).mpr q⟩
    intro z y y' a b
    exact ((writes_iff z y).mp a).unique ((writes_iff z y').mp b)
  have graph := extracted_at m h .second t s r (Y := Y)
  refine ⟨f,fn,?_,?_⟩
  · intro x y e n
    obtain ⟨_,_,z,_,g,b⟩ := (graph x y).mp e
    have hp := pair_mem_prod.mpr ⟨natZ_in_omega n,(y n).property⟩
    obtain ⟨j,hj⟩ := ((writes_iff z y).mp b _ hp).mp ((at_nat _ _).mpr rfl)
    refine ⟨j+1,?_⟩
    intro x' y' e' same
    obtain ⟨_,_,z',_,g',b'⟩ := (graph x' y').mp e'
    have a : z (playerIndex .second j) = z' (playerIndex .second j) := by
      apply g.prefix g' (2*j+2) _ _ (Nat.lt_succ_self _)
      intro k hk
      apply same
      change 2*k < 2*j+2 at hk
      omega
    have p : message z j = message z' j := congrArg (fun u => (unpack u).2.val) a
    have u := ((writes_iff z' y').mp b' _ hp).mpr ⟨j,p ▸ hj⟩
    exact Subtype.ext ((at_nat y' n).mp u).symm
  intro x y e
  obtain ⟨_,_,z,hz,g,b⟩ := (graph x y).mp e
  obtain ⟨u,_,k,q⟩ := win z hz g.1
  rw [feed_reads g,k.unique ((writes_iff _ _).mp b)] at q
  exact q

theorem i_reverse (m : ModelsZF W) (d : ModelsZF D) (sub : D ⊆ W)
    (hx : X ∈ D) (ne : X.Nonempty) (hy : Y ∈ D)
    (w : IWins W X Y (packets D Y) A B) :
    Delayed W Y X (sequences W Y \ B) A := by
  obtain ⟨x0,h0⟩ := ne
  obtain ⟨t,ht,win⟩ := w
  have hh := sub (packets_in d hy)
  have h := m.product (sub hx) hh
  let a : Letter X := ⟨x0,h0⟩
  let s := reply d hy a
  have hs := reply_mem m (sub hx) hh sub d hy a
  let r := extractIn X (packets D Y)
  let f := extracted W X .first t s r
  have fn : MapsIn W Y X f := by
    refine ⟨extractIn_mem m (sub hy) (sub hx) hh hs .first ht,
      extracted_fn m (sub hy) h hs .first ht r ?_ ?_⟩
    · intro z hz _
      exact ⟨input z,input_mem m (sub hx) hh hz,(reads_iff z _).mpr rfl⟩
    intro z x x' p q
    exact ((reads_iff _ _).mp p).symm.trans ((reads_iff _ _).mp q)
  have graph := extracted_at m h .first t s r (Y := X)
  refine ⟨f,fn,?_,?_⟩
  · intro y x e n y' x' e' same
    obtain ⟨_,_,z,_,g,b⟩ := (graph y x).mp e
    obtain ⟨_,_,z',_,g',b'⟩ := (graph y' x').mp e'
    have eq : z (playerIndex .first n) = z' (playerIndex .first n) := by
      apply g.prefix g' (2*n+1) _ _ (Nat.lt_succ_self _)
      intro k hk
      apply same
      change 2*k+1 < 2*n+1 at hk
      omega
    rw [← (reads_iff z x).mp b,← (reads_iff z' x').mp b']
    exact congrArg (fun u => (unpack u).1) eq
  intro y x e
  obtain ⟨hy',_,z,hz,g,b⟩ := (graph y x).mp e
  have n : ¬ (playZ (input z) ∈ A ↔ playZ y ∈ B) :=
    fun k => win z hz g.1 ⟨y,hy',reply_sends g,k⟩
  rw [(reads_iff _ _).mp b] at n
  rw [mem_sdiff,and_iff_right ((play_mem y).mpr hy')]
  tauto

def ComparableIn (W X Y A B : Z) :=
  Wadge W X Y A B ∨ Delayed W Y X (sequences W Y \ B) A

theorem comparison (m : ModelsZF W) (d : ModelsZF D) (sub : D ⊆ W) (old : OldPlays D W)
    (games : AllGroundGames D W) (hx : X ∈ D) (ne : X.Nonempty) (hy : Y ∈ D)
    (ha : A ∈ D) (hb : B ∈ D) : ComparableIn W X Y A B := by
  rcases compare_game d sub old games hx ne hy ha hb with k|k
  · exact .inr (i_reverse m d sub hx ne hy k)
  exact .inl (ii_forward m d sub hx hy (Scope.mono k fun _ _ => not_not.mp))

theorem inner_old (b : Inner W N L) : OldPlays (N W).carrier W :=
  fun _ hx x h => b.closed (fun i => (x i).val) h
    (fun i => b.zf.trans _ hx (x i).property)

theorem external_comparison (m : ModelsZFC W) (cnt : (W : Set Z).Countable)
    (large : UnboundedExtendibles W) (s : Source W D) (neeman : NeemanAtExtendibles)
    (hx : X ∈ D) (ne : X.Nonempty) (hy : Y ∈ D) (ha : A ∈ D) (hb : B ∈ D) :
    ComparableIn W X Y A B := by
  have g := external_games m cnt large s neeman
  obtain ⟨⟨_,_,rfl,b⟩,_⟩ := s
  exact comparison m.1 b.canonical.zf b.canonical.describes.sub (inner_old b.canonical.toInner)
    g hx ne hy ha hb

theorem comparison_high (m : ModelsZFC W) (cnt : (W : Set Z).Countable)
    (b : Canonical W N L) (p : PaperHigh W N L) (neeman : Disjunctions W)
    (hx : X ∈ (N W).carrier) (ne : X.Nonempty) (hy : Y ∈ (N W).carrier)
    (ha : A ∈ (N W).carrier) (hb : B ∈ (N W).carrier) : ComparableIn W X Y A B :=
  comparison m.1 b.zf b.describes.sub (inner_old b.toInner) (external_high m cnt b p neeman)
    hx ne hy ha hb

end
end UniversalDet.Companion
