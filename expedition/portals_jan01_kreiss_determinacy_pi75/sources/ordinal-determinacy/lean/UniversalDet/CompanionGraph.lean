import UniversalDet.CompanionComparison

/-! The graph of the reduction lives in the outer model. Its continuity
criterion uses finite prefixes at a point, coordinate by coordinate.
This is the product topology for discrete alphabets. -/
namespace UniversalDet.Companion
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration
variable {D W X Y T B F : Z}

def Depends (X Y F : Z) (x : Play (Letter X)) (y : Play (Letter Y)) (n k : ℕ) :=
  ∀ x' : Play (Letter X), ∀ y' : Play (Letter Y), pair (playZ x') (playZ y') ∈ F →
    (∀ j < k, x j = x' j) → y n = y' n

def ContinuousOnPlays (X Y F : Z) :=
  ∀ x : Play (Letter X), ∀ y : Play (Letter Y), pair (playZ x) (playZ y) ∈ F →
    ∀ n, ∃ k, Depends X Y F x y n k

def StrictDelay (X Y F : Z) :=
  ∀ x : Play (Letter X), ∀ y : Play (Letter Y), pair (playZ x) (playZ y) ∈ F →
    ∀ n, Depends X Y F x y n n

theorem StrictDelay.continuous (h : StrictDelay X Y F) : ContinuousOnPlays X Y F :=
  fun x y e n => ⟨n,h x y e n⟩

def MapsIn (W X Y F : Z) := F ∈ W ∧ IsFunc (sequences W X) (sequences W Y) F

def Pulls (X Y A B F : Z) :=
  ∀ x : Play (Letter X), ∀ y : Play (Letter Y), pair (playZ x) (playZ y) ∈ F →
    (playZ x ∈ A ↔ playZ y ∈ B)

def Wadge (W X Y A B : Z) :=
  ∃ F, MapsIn W X Y F ∧ ContinuousOnPlays X Y F ∧ Pulls X Y A B F

def Delayed (W X Y A B : Z) :=
  ∃ F, MapsIn W X Y F ∧ StrictDelay X Y F ∧ Pulls X Y A B F

theorem Delayed.wadge {A : Z} (h : Delayed W X Y A B) : Wadge W X Y A B := by
  obtain ⟨f,g,k,b⟩ := h
  exact ⟨f,g,k.continuous,b⟩

theorem MapsIn.image (h : MapsIn W X Y F) {x : Play (Letter X)} (hx : playZ x ∈ W) :
    ∃ y : Play (Letter Y), playZ y ∈ W ∧ pair (playZ x) (playZ y) ∈ F := by
  obtain ⟨y,hy,_⟩ := h.2.2 _ ((play_mem x).mpr hx)
  obtain ⟨z,hz,rfl⟩ := as_play (pair_mem_prod.mp (h.2.1 hy)).2
  exact ⟨z,hz,hy⟩

theorem MapsIn.dom (h : MapsIn W X Y F) {x : Play (Letter X)} {y : Play (Letter Y)}
    (e : pair (playZ x) (playZ y) ∈ F) : playZ x ∈ W ∧ playZ y ∈ W :=
  ⟨(play_mem x).mp (pair_mem_prod.mp (h.2.1 e)).1,
    (play_mem y).mp (pair_mem_prod.mp (h.2.1 e)).2⟩

def extracted (W Y : Z) (i : Seat) (t : Strategy (Letter T)) (s : Script B T)
    (decode : Z → Z → Prop) :=
  pairSep (fun x y => ∃ z ∈ sequences W T, pair x z ∈ runGraph W i t s ∧ decode z y)
    (sequences W B) (sequences W Y)

theorem extracted_at (m : ModelsZF W) (ht : T ∈ W) (i : Seat) (t : Strategy (Letter T))
    (s : Script B T) (decode : Z → Z → Prop) (x : Play (Letter B)) (y : Play (Letter Y)) :
    pair (playZ x) (playZ y) ∈ extracted W Y i t s decode ↔
      playZ x ∈ W ∧ playZ y ∈ W ∧ ∃ z, playZ z ∈ W ∧ Runs i t s x z ∧
        decode (playZ z) (playZ y) := by
  rw [extracted,pair_mem_sep,play_mem,play_mem]
  constructor
  · rintro ⟨hx,hy,z,hz,e,k⟩
    obtain ⟨a,ha,rfl⟩ := as_play hz
    exact ⟨hx,hy,a,ha,(runs_at m ht hx ha).mp e,k⟩
  rintro ⟨hx,hy,z,hz,e,k⟩
  exact ⟨hx,hy,_,all_sequences _ hz,(runs_at m ht hx hz).mpr e,k⟩

theorem extracted_fn (m : ModelsZF W) (hb : B ∈ W) (ht : T ∈ W)
    {s : Script B T} (hs : scriptZ s ∈ W) (i : Seat)
    {t : Strategy (Letter T)} (ht' : strategyZ t ∈ W) (decode : Z → Z → Prop)
    (total : ∀ z, playZ z ∈ W → Follows i t z → ∃ y : Play (Letter Y),
      playZ y ∈ W ∧ decode (playZ z) (playZ y))
    (uniq : ∀ z : Play (Letter T), ∀ y y' : Play (Letter Y),
      decode (playZ z) (playZ y) → decode (playZ z) (playZ y') → y = y') :
    IsFunc (sequences W B) (sequences W Y) (extracted W Y i t s decode) := by
  have sub : extracted W Y i t s decode ⊆ prod (sequences W B) (sequences W Y) := by
    intro e h
    obtain ⟨x,hx,y,hy,rfl,_⟩ := mem_pairSep.mp h
    exact pair_mem_prod.mpr ⟨hx,hy⟩
  refine ⟨sub,?_⟩
  intro x hx
  obtain ⟨a,ha,rfl⟩ := as_play hx
  obtain ⟨z,hz,r⟩ := run_exists m hb ht hs i ht' ha
  obtain ⟨y,hy,dy⟩ := total z hz r.1
  refine ⟨_,(extracted_at m ht i t s decode a y).mpr ⟨ha,hy,z,hz,r,dy⟩,?_⟩
  intro u hu
  obtain ⟨b,_,rfl⟩ := as_play (pair_mem_prod.mp (sub hu)).2
  obtain ⟨_,_,z',_,r',db⟩ := (extracted_at m ht i t s decode a b).mp hu
  have e : z' = z := funext fun n =>
    r'.prefix r (n+1) (fun _ _ => rfl) n (Nat.lt_succ_self _)
  subst z'
  exact congrArg playZ (uniq z b y db dy)

end
end UniversalDet.Companion
