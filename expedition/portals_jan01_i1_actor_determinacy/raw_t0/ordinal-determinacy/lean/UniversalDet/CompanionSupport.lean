import UniversalDet.CompanionInverse

/-!
# Supports for the comparison game

The club is on X ∪ Y. An auxiliary set g consists of full game moves.
It is closed under the strategy and under formation of finite messages
on the trace. A message may be an infinite set. For each address with
a unique letter, that letter must lie on the trace.
-/
namespace UniversalDet.Companion
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor
variable {D W X Y a b g i y u σ : Z}

def Added (i y b u : Z) :=
  pair i y ∈ u ∧ (∀ q ∈ b, q ∈ u) ∧ (∀ q ∈ u, q ∈ b ∨ q = pair i y)

theorem added_iff : Added i y b u ↔ insert (pair i y) b = u := by
  constructor
  · rintro ⟨h,r,s⟩
    ext q
    rw [mem_insert_iff]
    exact ⟨fun k => k.elim (fun e => e.symm ▸ h) (r _),fun k => (s q k).symm⟩
  rintro rfl
  exact ⟨mem_insert _ _,fun _ k => mem_insert_of_mem _ k,
    fun _ k => (mem_insert_iff.mp k).symm⟩

def Marks (w X Y H a g : Z) :=
  ∀ x ∈ X, ∀ b ∈ H, pair x b ∈ g → x ∈ a ∧
    ∀ i ∈ w, ∀ y ∈ Y, pair i y ∈ b → (∀ q ∈ Y, pair i q ∈ b → q = y) → y ∈ a

def Builds (w o X Y H a g : Z) :=
  ∀ x ∈ X, x ∈ a → pair x o ∈ g ∧
    ∀ b ∈ H, pair x b ∈ g → ∀ i ∈ w, ∀ y ∈ Y, y ∈ a →
      ∃ u ∈ H, Added i y b u ∧ pair x u ∈ g

def Supported (M w o X Y H T σ a : Z) :=
  (∃ x ∈ X, x ∈ a) ∧ (∃ y ∈ Y, y ∈ a) ∧ ∃ g ∈ M,
    Closes M w T σ g ∧ Marks w X Y H a g ∧ Builds w o X Y H a g

set_option maxHeartbeats 1200000 in
theorem supported_code {α : Type} (w o X Y H T σ a : α) :
    Expressible (fun M v => Supported M (v w) (v o) (v X) (v Y) (v H) (v T) (v σ) (v a)) := by
  unfold Supported Closes Marks Builds Added
  firstOrder

theorem added_image (m : ModelsZF W) (j : Image W) (hi : i ∈ W) (hy : y ∈ W)
    (hb : b ∈ W) : Added (j.map i) (j.map y) (j.map b) (j.map (insert (pair i y) b)) := by
  have code : Expressible (fun _ (v : Fin 4 → Z) => Added (v 0) (v 1) (v 2) (v 3)) :=
    by unfold Added; firstOrder
  have hv : InModel W ![i,y,b,insert (pair i y) b] := by
    intro k;fin_cases k
    · exact hi
    · exact hy
    · exact hb
    · exact m.adjoin (m.ordered hi hy) hb
  exact (code.transfer j.elem m.trans j.trans _ hv).mp (added_iff.mpr rfl)

theorem adjoin_packet (d : ModelsZF D) (hy : Y ∈ D) (hb : b ∈ packets D Y)
    (hi : i ∈ omegaZ) (h : y ∈ Y) : insert (pair i y) b ∈ packets D Y := by
  obtain ⟨s,t⟩ := mem_inter.mp hb
  refine mem_inter.mpr ⟨mem_powerset.mpr ?_,
    d.adjoin (d.ordered (d.trans _ d.omega_mem hi) (d.trans _ hy h)) t⟩
  intro q hq
  rcases mem_insert_iff.mp hq with rfl|k
  · exact pair_mem_prod.mpr ⟨hi,h⟩
  exact mem_powerset.mp s k

theorem seed_meet (m : ModelsZF W) (j : Image W) (hx : X ∈ W) (ne : X.Nonempty)
    (sub : X ⊆ a) : ∃ x ∈ j.map X, x ∈ imageSupport j.map a := by
  obtain ⟨z,hz⟩ := ne
  exact ⟨_,(j.elem.mem (m.trans _ hx hz) hx).mp hz,mem_range.mpr ⟨⟨z,sub hz⟩,rfl⟩⟩

theorem seed_to_old (m : ModelsZF W) (j : Image W) (hx : X ∈ W) (ha : a ∈ W)
    (hu : u ∈ j.map X) (hp : u ∈ imageSupport j.map a) : ∃ x ∈ X, j.map x = u := by
  obtain ⟨z,rfl⟩ := mem_range.mp hp
  exact ⟨_,(j.elem.mem (m.trans _ ha z.property) hx).mpr hu,rfl⟩

theorem seed_pair (m : ModelsZF W) (j : Image W) {H x : Z} (hx : X ∈ W) (hh : H ∈ W)
    (h : pair x b ∈ imageSupport j.map (prod X H)) :
    (∃ a ∈ X, j.map a = x) ∧ ∃ c ∈ H, j.map c = b := by
  obtain ⟨z,e⟩ := mem_range.mp h
  obtain ⟨a,ha,c,hc,k⟩ := mem_prod.mp z.property
  rw [k,j.elem.ordered m.trans j.trans (m.trans _ hx ha) (m.trans _ hh hc)
    (m.ordered (m.trans _ hx ha) (m.trans _ hh hc))] at e
  exact ⟨⟨a,ha,(pair_inj.mp e).1⟩,⟨c,hc,(pair_inj.mp e).2⟩⟩

theorem seed_pair_mem (m : ModelsZF W) (j : Image W) {H x : Z} (hx : X ∈ W) (hh : H ∈ W)
    (a : x ∈ X) (k : b ∈ H) :
    pair (j.map x) (j.map b) ∈ imageSupport j.map (prod X H) := by
  exact mem_range.mpr ⟨⟨_,pair_mem_prod.mpr ⟨a,k⟩⟩,
    j.elem.ordered m.trans j.trans (m.trans _ hx a) (m.trans _ hh k)
      (m.ordered (m.trans _ hx a) (m.trans _ hh k))⟩

end
end UniversalDet.Companion
