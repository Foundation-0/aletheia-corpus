import LibPart
import TrackAData

/-!
# Kernel certificates for the [[192,12,14]] weight-6 CSS code over SmallGroup(96,17)

All computational facts about the data in `TrackAData` are checked here by
`decide +kernel` (pure `Init`, no `native_decide`, no `sorry`, no new axioms).
The semantic lemmas are proved from the GF(2) bit-vector algebra in `LibPart`.

Certified here:
- CSS orthogonality of the rebuilt check matrices, (3,6)-regularity.
- GF(2) echelon certificates: `echX`/`echZ` are linearly independent
  (`indep_of_goodEch`) and lie in the respective row spaces, so
  `rank HX ≥ 90` and `rank HZ ≥ 90`; every check row lies in the span of the
  echelon rows, so the row spaces and the kernels coincide as sets
  (`kerHX_imp_kerEchX` and converse, `kerHZ_imp_kerEchZ` and converse).
- `k ≥ 12`: twelve X-logicals in `ker HZ` independent modulo `rowspace HX`
  (`logX12_independent`), and twelve Z-logicals in `ker HX` independent modulo
  `rowspace HZ` (`logZ12_independent`), each witnessed by a dual vector in the
  opposite kernel.
- `d ≤ 14`: explicit weight-14 X and Z logicals, in the opposite kernel and
  outside the own row space (`not_in_rowspace` with explicit witnesses).

The matching upper bounds (`rank ≤ 90`, hence `k ≤ 12`, and `d ≥ 14` by
exhaustive cluster enumeration) are certified by the accompanying zero-float
Python verifier, which recomputes the GF(2) ranks exactly and proves the
distance lower bound independently.
-/

set_option maxHeartbeats 0

namespace TrackA

/-! ### Small helper lemmas (GF(2) dot product against an XOR combination) -/

theorem dot_xor_right (N a b c : Nat) :
    dot N a (b ^^^ c) = Bool.xor (dot N a b) (dot N a c) := by
  unfold dot
  rw [Nat.and_comm a (b ^^^ c), and_xor_distrib, parF_xor, Nat.and_comm b a, Nat.and_comm c a]

theorem dot_xorMask_false_right (N z : Nat) :
    ∀ (rows : List Nat), (∀ r ∈ rows, dot N z r = false) → ∀ m, dot N z (xorMask rows m) = false
  | [], _, _ => by
    simp only [xorMask, dot, Nat.and_zero]
    exact parF_zero N
  | r :: rs, h, m => by
    simp only [xorMask]
    rw [dot_xor_right]
    have h1 : dot N z (if m % 2 = 1 then r else 0) = false := by
      split
      · exact h r (List.mem_cons_self ..)
      · simp only [dot, Nat.and_zero]; exact parF_zero N
    rw [h1, dot_xorMask_false_right N z rs (fun r' hr' => h r' (List.mem_cons_of_mem _ hr')) (m / 2)]
    rfl

/-! ### CSS orthogonality and regularity (kernel-checked) -/

theorem css_orthogonal :
    (hxRows.all (fun x => hzRows.all (fun z => dot 192 x z == false))) = true := by
  decide +kernel

theorem row_weight_six :
    (hxRows.all (fun r => popc 192 r == 6)) && (hzRows.all (fun r => popc 192 r == 6)) = true := by
  decide +kernel

def colCount (rows : List Nat) (q : Nat) : Nat := (rows.filter (fun r => r.testBit q)).length

theorem col_weight_three :
    (List.range 192).all (fun q => (colCount hxRows q == 3) && (colCount hzRows q == 3)) = true := by
  decide +kernel

/-! ### Echelon certificates (kernel-checked data + semantic lemmas) -/

theorem echX_good : goodEch echX pivX = true := by decide +kernel
theorem echZ_good : goodEch echZ pivZ = true := by decide +kernel

theorem echXPairs_spec : echXPairs.all (fun p => xorMask hxRows p.2 == p.1) = true := by
  decide +kernel

theorem echZPairs_spec : echZPairs.all (fun p => xorMask hzRows p.2 == p.1) = true := by
  decide +kernel

theorem hxBackPairs_spec : hxBackPairs.all (fun p => xorMask echX p.2 == p.1) = true := by
  decide +kernel

theorem hzBackPairs_spec : hzBackPairs.all (fun p => xorMask echZ p.2 == p.1) = true := by
  decide +kernel

theorem echX_len : echX.length = 90 := by decide +kernel
theorem echZ_len : echZ.length = 90 := by decide +kernel

/-- every echelon row lies in the X check row space. -/
theorem echX_mem_rowspace (e : Nat) (he : e ∈ echX) : ∃ m, xorMask hxRows m = e := by
  rcases List.mem_map.mp he with ⟨p, hp, rfl⟩
  exact ⟨p.2, beq_iff_eq.mp (List.all_eq_true.mp echXPairs_spec p hp)⟩

/-- every echelon row lies in the Z check row space. -/
theorem echZ_mem_rowspace (e : Nat) (he : e ∈ echZ) : ∃ m, xorMask hzRows m = e := by
  rcases List.mem_map.mp he with ⟨p, hp, rfl⟩
  exact ⟨p.2, beq_iff_eq.mp (List.all_eq_true.mp echZPairs_spec p hp)⟩

/-- every X check row lies in the span of the echelon rows. -/
theorem hxRow_mem_span_echX (r : Nat) (hr : r ∈ hxRows) : ∃ m, xorMask echX m = r := by
  rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
  exact ⟨p.2, beq_iff_eq.mp (List.all_eq_true.mp hxBackPairs_spec p hp)⟩

/-- every Z check row lies in the span of the echelon rows. -/
theorem hzRow_mem_span_echZ (r : Nat) (hr : r ∈ hzRows) : ∃ m, xorMask echZ m = r := by
  rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
  exact ⟨p.2, beq_iff_eq.mp (List.all_eq_true.mp hzBackPairs_spec p hp)⟩

/-- the echelon rows are linearly independent over GF(2). -/
theorem echX_independent : ∀ (S : List Bool), S.length = echX.length → S.any id = true →
    xorSel echX S ≠ 0 :=
  fun S hl ha => indep_of_goodEch echX pivX S echX_good hl ha

theorem echZ_independent : ∀ (S : List Bool), S.length = echZ.length → S.any id = true →
    xorSel echZ S ≠ 0 :=
  fun S hl ha => indep_of_goodEch echZ pivZ S echZ_good hl ha

/-- `rank HX ≥ 90`: ninety independent vectors in the X check row space. -/
theorem rankHX_ge_90 : ∃ (E : List Nat), E.length = 90 ∧
    (∀ e ∈ E, ∃ m, xorMask hxRows m = e) ∧
    ∀ (S : List Bool), S.length = E.length → S.any id = true → xorSel E S ≠ 0 :=
  ⟨echX, echX_len, echX_mem_rowspace, echX_independent⟩

/-- `rank HZ ≥ 90`: ninety independent vectors in the Z check row space. -/
theorem rankHZ_ge_90 : ∃ (E : List Nat), E.length = 90 ∧
    (∀ e ∈ E, ∃ m, xorMask hzRows m = e) ∧
    ∀ (S : List Bool), S.length = E.length → S.any id = true → xorSel E S ≠ 0 :=
  ⟨echZ, echZ_len, echZ_mem_rowspace, echZ_independent⟩

/-- the X check kernel equals the echelon kernel (both directions). -/
theorem kerHX_imp_kerEchX (z : Nat) (h : ∀ r ∈ hxRows, dot 192 r z = false) :
    ∀ e ∈ echX, dot 192 e z = false := by
  intro e he
  rcases echX_mem_rowspace e he with ⟨m, hm⟩
  rw [← hm]
  exact dot_xorMask_false 192 z hxRows h m

theorem kerEchX_imp_kerHX (z : Nat) (h : ∀ e ∈ echX, dot 192 e z = false) :
    ∀ r ∈ hxRows, dot 192 r z = false := by
  intro r hr
  rcases hxRow_mem_span_echX r hr with ⟨m, hm⟩
  rw [← hm]
  exact dot_xorMask_false 192 z echX h m

theorem kerHZ_imp_kerEchZ (z : Nat) (h : ∀ r ∈ hzRows, dot 192 r z = false) :
    ∀ e ∈ echZ, dot 192 e z = false := by
  intro e he
  rcases echZ_mem_rowspace e he with ⟨m, hm⟩
  rw [← hm]
  exact dot_xorMask_false 192 z hzRows h m

theorem kerEchZ_imp_kerHZ (z : Nat) (h : ∀ e ∈ echZ, dot 192 e z = false) :
    ∀ r ∈ hzRows, dot 192 r z = false := by
  intro r hr
  rcases hzRow_mem_span_echZ r hr with ⟨m, hm⟩
  rw [← hm]
  exact dot_xorMask_false 192 z echZ h m

/-! ### k ≥ 12: twelve independent logicals on each side (kernel-checked witnesses) -/

/-- lowest set bit of `m` (0 when `m = 0`). -/
def lowBit (m : Nat) : Nat := m &&& (m ^^^ (m - 1))

/-- dual witness for the X-logical combination selected by `m`. -/
def witX (m : Nat) : Nat := xorMask dualZ12 (lowBit m)

/-- dual witness for the Z-logical combination selected by `m`. -/
def witZ (m : Nat) : Nat := xorMask dualX12 (lowBit m)

theorem logX12_in_kerHZ : logX12.all (fun v => hzRows.all (fun r => dot 192 r v == false)) = true := by
  decide +kernel

theorem logZ12_in_kerHX : logZ12.all (fun v => hxRows.all (fun r => dot 192 r v == false)) = true := by
  decide +kernel

theorem dualZ12_in_kerHX : dualZ12.all (fun z => hxRows.all (fun r => dot 192 r z == false)) = true := by
  decide +kernel

theorem dualX12_in_kerHZ : dualX12.all (fun z => hzRows.all (fun r => dot 192 r z == false)) = true := by
  decide +kernel

/-- for every nonempty combination `m < 2^12` of the twelve X-logicals, the dual
witness `witX m` pairs to `1` with the combination. -/
theorem witX_spec : (List.range 4096).all (fun m =>
    if m == 0 then true else dot 192 (xorMask logX12 m) (witX m) == true) = true := by
  decide +kernel

theorem witZ_spec : (List.range 4096).all (fun m =>
    if m == 0 then true else dot 192 (xorMask logZ12 m) (witZ m) == true) = true := by
  decide +kernel

/-- the twelve X-logicals are independent modulo the X check row space:
no nonempty combination lies in `rowspace HX`. -/
theorem logX12_independent (m m' : Nat) (hm : m < 4096) (hm0 : m ≠ 0)
    (h : xorMask hxRows m' = xorMask logX12 m) : False := by
  have hmem : m ∈ List.range 4096 := List.mem_range.mpr hm
  have hall := List.all_eq_true.mp witX_spec m hmem
  have hne : (m == 0) = false := by
    rw [Bool.eq_false_iff]
    intro ht
    apply hm0
    exact beq_iff_eq.mp ht
  simp only [hne] at hall
  have hker' : ∀ r ∈ hxRows, dot 192 r (witX m) = false := by
    intro r hr
    refine dot_xorMask_false_right 192 r dualZ12 ?_ (lowBit m)
    intro z hz
    exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp dualZ12_in_kerHX z hz) r hr)
  have hfalse : dot 192 (xorMask hxRows m') (witX m) = false :=
    dot_xorMask_false 192 (witX m) hxRows hker' m'
  rw [h] at hfalse
  rw [hfalse] at hall
  exact Bool.noConfusion hall

/-- the twelve Z-logicals are independent modulo the Z check row space. -/
theorem logZ12_independent (m m' : Nat) (hm : m < 4096) (hm0 : m ≠ 0)
    (h : xorMask hzRows m' = xorMask logZ12 m) : False := by
  have hmem : m ∈ List.range 4096 := List.mem_range.mpr hm
  have hall := List.all_eq_true.mp witZ_spec m hmem
  have hne : (m == 0) = false := by
    rw [Bool.eq_false_iff]
    intro ht
    apply hm0
    exact beq_iff_eq.mp ht
  simp only [hne] at hall
  have hker' : ∀ r ∈ hzRows, dot 192 r (witZ m) = false := by
    intro r hr
    refine dot_xorMask_false_right 192 r dualX12 ?_ (lowBit m)
    intro z hz
    exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp dualX12_in_kerHZ z hz) r hr)
  have hfalse : dot 192 (xorMask hzRows m') (witZ m) = false :=
    dot_xorMask_false 192 (witZ m) hzRows hker' m'
  rw [h] at hfalse
  rw [hfalse] at hall
  exact Bool.noConfusion hall

/-! ### d ≤ 14: explicit weight-14 logicals (kernel-checked) -/

theorem witX14_in_kerHZ : hzRows.all (fun r => dot 192 r witX14 == false) = true := by
  decide +kernel

theorem witZ14_in_kerHX : hxRows.all (fun r => dot 192 r witZ14 == false) = true := by
  decide +kernel

theorem witX14z_in_kerHX : hxRows.all (fun r => dot 192 r witX14z == false) = true := by
  decide +kernel

theorem witZ14z_in_kerHZ : hzRows.all (fun r => dot 192 r witZ14z == false) = true := by
  decide +kernel

theorem witX14_dot : dot 192 witX14 witX14z = true := by decide +kernel
theorem witZ14_dot : dot 192 witZ14 witZ14z = true := by decide +kernel

theorem witX14_weight : popc 192 witX14 = 14 := by decide +kernel
theorem witZ14_weight : popc 192 witZ14 = 14 := by decide +kernel

/-- the weight-14 X logical is outside the X check row space. -/
theorem witX14_notIn_rowspaceHX : ∀ m, xorMask hxRows m ≠ witX14 :=
  not_in_rowspace 192 witX14z witX14 hxRows
    (fun r hr => beq_iff_eq.mp (List.all_eq_true.mp witX14z_in_kerHX r hr)) witX14_dot

/-- the weight-14 Z logical is outside the Z check row space. -/
theorem witZ14_notIn_rowspaceHZ : ∀ m, xorMask hzRows m ≠ witZ14 :=
  not_in_rowspace 192 witZ14z witZ14 hzRows
    (fun r hr => beq_iff_eq.mp (List.all_eq_true.mp witZ14z_in_kerHZ r hr)) witZ14_dot

end TrackA
