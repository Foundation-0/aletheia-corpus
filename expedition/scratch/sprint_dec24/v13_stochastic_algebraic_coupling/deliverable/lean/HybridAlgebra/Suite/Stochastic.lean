import HybridAlgebra.Checker
/- Written by verify_hybrid_algebra.py. The kernel recomputes every verdict. -/
namespace HybridAlgebra.Suite

/-! ### Genuine certificates -/

def chain_parity : ChainCert 2 :=
  ⟨#v[#v[9/10, 1/10], #v[1/10, 9/10]],
   [],
   [0, 0, 0, 0, 0, 0],
   #v[1, 0],
   #v[0, 1],
   [#v[9/10, 1/10], #v[41/50, 9/50], #v[189/250, 61/250], #v[881/1250, 369/1250], #v[4149/6250, 2101/6250], #v[19721/31250, 11529/31250]],
   [#v[1/10, 9/10], #v[9/50, 41/50], #v[61/250, 189/250], #v[369/1250, 881/1250], #v[2101/6250, 4149/6250], #v[11529/31250, 19721/31250]],
   4/5,
   4096/15625,
   4096/15625⟩
theorem chain_parity_verdict : chain_parity.faults = [] := by decide +kernel
theorem chain_parity_claim : chain_parity.Claim :=
  chain_parity.sound chain_parity_verdict
theorem chain_parity_power : tv (run chain_parity.channel.fn chain_parity.mu.get 6) (run chain_parity.channel.fn chain_parity.nu.get 6) = 4096/15625 := by
  have h := chain_parity_claim.separation
  rw [chain_parity.homogeneous rfl, chain_parity.homogeneous rfl] at h; exact h

def chain_ring3 : ChainCert 3 :=
  ⟨#v[#v[4/5, 1/10, 1/10], #v[1/10, 4/5, 1/10], #v[1/10, 1/10, 4/5]],
   [#v[1, 2, 0], #v[2, 0, 1]],
   [0, 1, 1, 0, 1],
   #v[1, 0, 0],
   #v[0, 0, 1],
   [#v[1/10, 4/5, 1/10], #v[33/50, 17/100, 17/100], #v[219/1000, 219/1000, 281/500], #v[2467/5000, 2533/10000, 2533/10000], #v[27731/100000, 27731/100000, 22269/50000]],
   [#v[4/5, 1/10, 1/10], #v[17/100, 17/100, 33/50], #v[219/1000, 281/500, 219/1000], #v[2533/10000, 2533/10000, 2467/5000], #v[27731/100000, 22269/50000, 27731/100000]],
   7/10,
   16807/100000,
   16807/100000⟩
theorem chain_ring3_verdict : chain_ring3.faults = [] := by decide +kernel
theorem chain_ring3_claim : chain_ring3.Claim :=
  chain_ring3.sound chain_ring3_verdict

def chain_perm6 : ChainCert 6 :=
  ⟨#v[#v[3/4, 1/20, 1/20, 1/20, 1/20, 1/20], #v[1/20, 3/4, 1/20, 1/20, 1/20, 1/20], #v[1/20, 1/20, 3/4, 1/20, 1/20, 1/20], #v[1/20, 1/20, 1/20, 3/4, 1/20, 1/20], #v[1/20, 1/20, 1/20, 1/20, 3/4, 1/20], #v[1/20, 1/20, 1/20, 1/20, 1/20, 3/4]],
   [#v[2, 3, 0, 1, 5, 4], #v[1, 0, 4, 5, 2, 3]],
   [0, 1, 0, 1],
   #v[1, 0, 0, 0, 0, 0],
   #v[0, 0, 0, 0, 0, 1],
   [#v[1/20, 1/20, 3/4, 1/20, 1/20, 1/20], #v[17/200, 17/200, 17/200, 17/200, 23/40, 17/200], #v[219/2000, 219/2000, 219/2000, 219/2000, 219/2000, 181/400], #v[2533/20000, 2533/20000, 2533/20000, 1467/4000, 2533/20000, 2533/20000]],
   [#v[1/20, 1/20, 1/20, 1/20, 3/4, 1/20], #v[17/200, 17/200, 23/40, 17/200, 17/200, 17/200], #v[181/400, 219/2000, 219/2000, 219/2000, 219/2000, 219/2000], #v[2533/20000, 1467/4000, 2533/20000, 2533/20000, 2533/20000, 2533/20000]],
   7/10,
   2401/10000,
   2401/10000⟩
theorem chain_perm6_verdict : chain_perm6.faults = [] := by decide +kernel
theorem chain_perm6_claim : chain_perm6.Claim :=
  chain_perm6.sound chain_perm6_verdict

def chain_skew : ChainCert 3 :=
  ⟨#v[#v[1/2, 1/4, 1/4], #v[1/3, 1/3, 1/3], #v[0, 1/5, 4/5]],
   [],
   [0, 0, 0, 0],
   #v[2/3, 1/3, 0],
   #v[0, 1/7, 6/7],
   [#v[4/9, 5/18, 5/18], #v[17/54, 7/27, 23/54], #v[79/324, 811/3240, 1639/3240], #v[499/2430, 23869/97200, 53371/97200]],
   [#v[1/21, 23/105, 11/15], #v[61/630, 1459/6300, 4231/6300], #v[1187/9450, 44551/189000, 120709/189000], #v[80161/567000, 673907/2835000, 220036/354375]],
   11/20,
   1221803/17010000,
   43923/560000⟩
theorem chain_skew_verdict : chain_skew.faults = [] := by decide +kernel
theorem chain_skew_claim : chain_skew.Claim :=
  chain_skew.sound chain_skew_verdict
theorem chain_skew_power : tv (run chain_skew.channel.fn chain_skew.mu.get 4) (run chain_skew.channel.fn chain_skew.nu.get 4) = 1221803/17010000 := by
  have h := chain_skew_claim.separation
  rw [chain_skew.homogeneous rfl, chain_skew.homogeneous rfl] at h; exact h

def chain_reset : ChainCert 2 :=
  ⟨#v[#v[1/4, 3/4], #v[1/4, 3/4]],
   [],
   [0],
   #v[1, 0],
   #v[0, 1],
   [#v[1/4, 3/4]],
   [#v[1/4, 3/4]],
   0,
   0,
   0⟩
theorem chain_reset_verdict : chain_reset.faults = [] := by decide +kernel
theorem chain_reset_claim : chain_reset.Claim :=
  chain_reset.sound chain_reset_verdict
theorem chain_reset_power : tv (run chain_reset.channel.fn chain_reset.mu.get 1) (run chain_reset.channel.fn chain_reset.nu.get 1) = 0 := by
  have h := chain_reset_claim.separation
  rw [chain_reset.homogeneous rfl, chain_reset.homogeneous rfl] at h; exact h

def shield_cycle : ShieldCert 3 :=
  ⟨#v[#v[0, 1, 0], #v[0, 0, 1], #v[1, 0, 0]],
   [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)],
   (0, 1)⟩
theorem shield_cycle_verdict : shield_cycle.faults = [] := by decide +kernel
theorem shield_cycle_claim : shield_cycle.Claim :=
  shield_cycle.sound shield_cycle_verdict

def shield_blocks : ShieldCert 4 :=
  ⟨#v[#v[1/2, 1/2, 0, 0], #v[1/3, 2/3, 0, 0], #v[0, 0, 1/5, 4/5], #v[0, 0, 1/2, 1/2]],
   [(0, 2), (0, 3), (1, 2), (1, 3), (2, 0), (2, 1), (3, 0), (3, 1)],
   (1, 2)⟩
theorem shield_blocks_verdict : shield_blocks.faults = [] := by decide +kernel
theorem shield_blocks_claim : shield_blocks.Claim :=
  shield_blocks.sound shield_blocks_verdict

def shield_swap : ShieldCert 4 :=
  ⟨#v[#v[0, 0, 1/2, 1/2], #v[0, 0, 1/9, 8/9], #v[1/4, 3/4, 0, 0], #v[1, 0, 0, 0]],
   [(0, 2), (0, 3), (1, 2), (1, 3), (2, 0), (2, 1), (3, 0), (3, 1)],
   (0, 3)⟩
theorem shield_swap_verdict : shield_swap.faults = [] := by decide +kernel
theorem shield_swap_claim : shield_swap.Claim :=
  shield_swap.sound shield_swap_verdict

def power_late : PowerCert 3 :=
  ⟨#v[#v[0, 1, 0], #v[0, 0, 1], #v[1/2, 1/2, 0]],
   [#v[#v[0, 0, 1], #v[1/2, 1/2, 0], #v[0, 1/2, 1/2]], #v[#v[1/2, 1/2, 0], #v[0, 1/2, 1/2], #v[1/4, 1/4, 1/2]]],
   1,
   1/2⟩
theorem power_late_verdict : power_late.faults = [] := by decide +kernel
theorem power_late_claim : power_late.Claim :=
  power_late.sound power_late_verdict

def power_funnel : PowerCert 3 :=
  ⟨#v[#v[1, 0, 0], #v[1, 0, 0], #v[0, 1, 0]],
   [#v[#v[1, 0, 0], #v[1, 0, 0], #v[1, 0, 0]]],
   1,
   0⟩
theorem power_funnel_verdict : power_funnel.faults = [] := by decide +kernel
theorem power_funnel_claim : power_funnel.Claim :=
  power_funnel.sound power_funnel_verdict

def split_free : SplitCert 2 3 2 :=
  ⟨#v[#v[4/5, 1/5], #v[3/10, 7/10]],
   [],
   #v[none, none, none],
   [#v[1, 2, 0], #v[2, 0, 1]],
   [0, 0, 1, 0, 1, 1],
   0,
   #v[1, 0],
   [1, 2, 1, 2, 1, 0],
   [#v[4/5, 1/5], #v[7/10, 3/10], #v[13/20, 7/20], #v[5/8, 3/8], #v[49/80, 31/80], #v[97/160, 63/160]],
   true,
   #v[none, none, none],
   #v[0, 1],
   #v[97/160, 63/160]⟩
theorem split_free_verdict : split_free.faults = [] := by decide +kernel
theorem split_free_claim : split_free.Claim :=
  split_free.sound split_free_verdict

def split_answer : SplitCert 2 3 3 :=
  ⟨#v[#v[4/5, 1/5], #v[3/10, 7/10]],
   [],
   #v[none, none, none],
   [#v[1, 2, 0], #v[2, 0, 1]],
   [0, 1, 0, 0, 0],
   1,
   #v[1/3, 2/3],
   [2, 1, 2, 0, 1],
   [#v[7/15, 8/15], #v[8/15, 7/15], #v[17/30, 13/30], #v[7/12, 5/12], #v[71/120, 49/120]],
   true,
   #v[some 2, some 0, some 1],
   #v[0, 2],
   #v[1, 0, 0]⟩
theorem split_answer_verdict : split_answer.faults = [] := by decide +kernel
theorem split_answer_claim : split_answer.Claim :=
  split_answer.sound split_answer_verdict

def split_perm6 : SplitCert 3 6 2 :=
  ⟨#v[#v[1/2, 1/2, 0], #v[1/4, 1/2, 1/4], #v[0, 1/2, 1/2]],
   [],
   #v[none, none, none, none, none, none],
   [#v[3, 2, 5, 4, 0, 1], #v[2, 3, 0, 1, 5, 4]],
   [0, 1, 1, 0],
   0,
   #v[0, 1, 0],
   [3, 1, 3, 4],
   [#v[1/4, 1/2, 1/4], #v[1/4, 1/2, 1/4], #v[1/4, 1/2, 1/4], #v[1/4, 1/2, 1/4]],
   true,
   #v[some 0, some 1, some 1, some 0, some 0, some 1],
   #v[0, 1, 1],
   #v[1, 0]⟩
theorem split_perm6_verdict : split_perm6.faults = [] := by decide +kernel
theorem split_perm6_claim : split_perm6.Claim :=
  split_perm6.sound split_perm6_verdict

def split_guard_sleeps : SplitCert 2 3 2 :=
  ⟨#v[#v[4/5, 1/5], #v[3/10, 7/10]],
   [#v[#v[1, 0], #v[1, 0]]],
   #v[none, none, some 0],
   [#v[1, 2, 0], #v[0, 1, 2]],
   [1, 0, 1],
   0,
   #v[0, 1],
   [0, 1, 1],
   [#v[3/10, 7/10], #v[9/20, 11/20], #v[21/40, 19/40]],
   true,
   #v[none, none, some 1],
   #v[0, 1],
   #v[21/40, 19/40]⟩
theorem split_guard_sleeps_verdict : split_guard_sleeps.faults = [] := by decide +kernel
theorem split_guard_sleeps_claim : split_guard_sleeps.Claim :=
  split_guard_sleeps.sound split_guard_sleeps_verdict

def split_guard_fires : SplitCert 2 3 2 :=
  ⟨#v[#v[4/5, 1/5], #v[3/10, 7/10]],
   [#v[#v[1, 0], #v[1, 0]]],
   #v[none, some 0, none],
   [#v[1, 2, 0], #v[2, 0, 1]],
   [0, 0, 0, 0],
   0,
   #v[0, 1],
   [1, 2, 0, 1],
   [#v[3/10, 7/10], #v[1, 0], #v[4/5, 1/5], #v[7/10, 3/10]],
   false,
   #v[none, none, none],
   #v[0, 1],
   #v[7/10, 3/10]⟩
theorem split_guard_fires_verdict : split_guard_fires.faults = [] := by decide +kernel
theorem split_guard_fires_claim : split_guard_fires.Claim :=
  split_guard_fires.sound split_guard_fires_verdict

/-! ### Tampered certificates -/

def chain_parity__alpha_low : ChainCert 2 :=
  ⟨#v[#v[9/10, 1/10], #v[1/10, 9/10]],
   [],
   [0, 0, 0, 0, 0, 0],
   #v[1, 0],
   #v[0, 1],
   [#v[9/10, 1/10], #v[41/50, 9/50], #v[189/250, 61/250], #v[881/1250, 369/1250], #v[4149/6250, 2101/6250], #v[19721/31250, 11529/31250]],
   [#v[1/10, 9/10], #v[9/50, 41/50], #v[61/250, 189/250], #v[369/1250, 881/1250], #v[2101/6250, 4149/6250], #v[11529/31250, 19721/31250]],
   7/10,
   4096/15625,
   4096/15625⟩
theorem chain_parity__alpha_low_verdict : chain_parity__alpha_low.faults = [.alphaMismatch, .boundMismatch] := by decide +kernel

def chain_parity__alpha_one : ChainCert 2 :=
  ⟨#v[#v[9/10, 1/10], #v[1/10, 9/10]],
   [],
   [0, 0, 0, 0, 0, 0],
   #v[1, 0],
   #v[0, 1],
   [#v[9/10, 1/10], #v[41/50, 9/50], #v[189/250, 61/250], #v[881/1250, 369/1250], #v[4149/6250, 2101/6250], #v[19721/31250, 11529/31250]],
   [#v[1/10, 9/10], #v[9/50, 41/50], #v[61/250, 189/250], #v[369/1250, 881/1250], #v[2101/6250, 4149/6250], #v[11529/31250, 19721/31250]],
   1,
   4096/15625,
   4096/15625⟩
theorem chain_parity__alpha_one_verdict : chain_parity__alpha_one.faults = [.alphaMismatch, .notContractive, .boundMismatch] := by decide +kernel

def chain_parity__claims_no_decay : ChainCert 2 :=
  ⟨#v[#v[9/10, 1/10], #v[1/10, 9/10]],
   [],
   [0, 0, 0, 0, 0, 0],
   #v[1, 0],
   #v[0, 1],
   [#v[9/10, 1/10], #v[41/50, 9/50], #v[189/250, 61/250], #v[881/1250, 369/1250], #v[4149/6250, 2101/6250], #v[19721/31250, 11529/31250]],
   [#v[1/10, 9/10], #v[9/50, 41/50], #v[61/250, 189/250], #v[369/1250, 881/1250], #v[2101/6250, 4149/6250], #v[11529/31250, 19721/31250]],
   4/5,
   1,
   4096/15625⟩
theorem chain_parity__claims_no_decay_verdict : chain_parity__claims_no_decay.faults = [.separationMismatch] := by decide +kernel

def chain_parity__bound_low : ChainCert 2 :=
  ⟨#v[#v[9/10, 1/10], #v[1/10, 9/10]],
   [],
   [0, 0, 0, 0, 0, 0],
   #v[1, 0],
   #v[0, 1],
   [#v[9/10, 1/10], #v[41/50, 9/50], #v[189/250, 61/250], #v[881/1250, 369/1250], #v[4149/6250, 2101/6250], #v[19721/31250, 11529/31250]],
   [#v[1/10, 9/10], #v[9/50, 41/50], #v[61/250, 189/250], #v[369/1250, 881/1250], #v[2101/6250, 4149/6250], #v[11529/31250, 19721/31250]],
   4/5,
   4096/15625,
   1/5⟩
theorem chain_parity__bound_low_verdict : chain_parity__bound_low.faults = [.boundMismatch] := by decide +kernel

def chain_parity__leaky_row : ChainCert 2 :=
  ⟨#v[#v[4/5, 1/10], #v[1/10, 9/10]],
   [],
   [0, 0, 0, 0, 0, 0],
   #v[1, 0],
   #v[0, 1],
   [#v[9/10, 1/10], #v[41/50, 9/50], #v[189/250, 61/250], #v[881/1250, 369/1250], #v[4149/6250, 2101/6250], #v[19721/31250, 11529/31250]],
   [#v[1/10, 9/10], #v[9/50, 41/50], #v[61/250, 189/250], #v[369/1250, 881/1250], #v[2101/6250, 4149/6250], #v[11529/31250, 19721/31250]],
   4/5,
   4096/15625,
   4096/15625⟩
theorem chain_parity__leaky_row_verdict : chain_parity__leaky_row.faults = [.notStochastic, .alphaMismatch, .traceStep] := by decide +kernel

def chain_parity__trace_nudged : ChainCert 2 :=
  ⟨#v[#v[9/10, 1/10], #v[1/10, 9/10]],
   [],
   [0, 0, 0, 0, 0, 0],
   #v[1, 0],
   #v[0, 1],
   [#v[9/10, 1/10], #v[41/50, 9/50], #v[3/4, 61/250], #v[881/1250, 369/1250], #v[4149/6250, 2101/6250], #v[19721/31250, 11529/31250]],
   [#v[1/10, 9/10], #v[9/50, 41/50], #v[61/250, 189/250], #v[369/1250, 881/1250], #v[2101/6250, 4149/6250], #v[11529/31250, 19721/31250]],
   4/5,
   4096/15625,
   4096/15625⟩
theorem chain_parity__trace_nudged_verdict : chain_parity__trace_nudged.faults = [.traceStep] := by decide +kernel

def chain_parity__trace_short : ChainCert 2 :=
  ⟨#v[#v[9/10, 1/10], #v[1/10, 9/10]],
   [],
   [0, 0, 0, 0, 0, 0],
   #v[1, 0],
   #v[0, 1],
   [#v[9/10, 1/10], #v[41/50, 9/50], #v[189/250, 61/250], #v[881/1250, 369/1250], #v[4149/6250, 2101/6250], #v[19721/31250, 11529/31250]],
   [#v[1/10, 9/10], #v[9/50, 41/50], #v[61/250, 189/250], #v[369/1250, 881/1250], #v[2101/6250, 4149/6250]],
   4/5,
   4096/15625,
   4096/15625⟩
theorem chain_parity__trace_short_verdict : chain_parity__trace_short.faults = [.traceStep, .separationMismatch] := by decide +kernel

def chain_ring3__start_not_law : ChainCert 3 :=
  ⟨#v[#v[4/5, 1/10, 1/10], #v[1/10, 4/5, 1/10], #v[1/10, 1/10, 4/5]],
   [#v[1, 2, 0], #v[2, 0, 1]],
   [0, 1, 1, 0, 1],
   #v[2, 0, 0],
   #v[0, 0, 1],
   [#v[1/10, 4/5, 1/10], #v[33/50, 17/100, 17/100], #v[219/1000, 219/1000, 281/500], #v[2467/5000, 2533/10000, 2533/10000], #v[27731/100000, 27731/100000, 22269/50000]],
   [#v[4/5, 1/10, 1/10], #v[17/100, 17/100, 33/50], #v[219/1000, 281/500, 219/1000], #v[2533/10000, 2533/10000, 2467/5000], #v[27731/100000, 22269/50000, 27731/100000]],
   7/10,
   16807/100000,
   16807/100000⟩
theorem chain_ring3__start_not_law_verdict : chain_ring3__start_not_law.faults = [.notDistribution, .traceStep, .boundMismatch] := by decide +kernel

def chain_ring3__letter_swapped : ChainCert 3 :=
  ⟨#v[#v[4/5, 1/10, 1/10], #v[1/10, 4/5, 1/10], #v[1/10, 1/10, 4/5]],
   [#v[1, 2, 0], #v[2, 0, 1]],
   [0, 1, 0, 0, 1],
   #v[1, 0, 0],
   #v[0, 0, 1],
   [#v[1/10, 4/5, 1/10], #v[33/50, 17/100, 17/100], #v[219/1000, 219/1000, 281/500], #v[2467/5000, 2533/10000, 2533/10000], #v[27731/100000, 27731/100000, 22269/50000]],
   [#v[4/5, 1/10, 1/10], #v[17/100, 17/100, 33/50], #v[219/1000, 281/500, 219/1000], #v[2533/10000, 2533/10000, 2467/5000], #v[27731/100000, 22269/50000, 27731/100000]],
   7/10,
   16807/100000,
   16807/100000⟩
theorem chain_ring3__letter_swapped_verdict : chain_ring3__letter_swapped.faults = [.traceStep] := by decide +kernel

def chain_perm6__negative_entry : ChainCert 6 :=
  ⟨#v[#v[3/4, 1/20, 1/20, 1/20, 1/20, 1/20], #v[-(1/20), 3/4, 3/20, 1/20, 1/20, 1/20], #v[1/20, 1/20, 3/4, 1/20, 1/20, 1/20], #v[1/20, 1/20, 1/20, 3/4, 1/20, 1/20], #v[1/20, 1/20, 1/20, 1/20, 3/4, 1/20], #v[1/20, 1/20, 1/20, 1/20, 1/20, 3/4]],
   [#v[2, 3, 0, 1, 5, 4], #v[1, 0, 4, 5, 2, 3]],
   [0, 1, 0, 1],
   #v[1, 0, 0, 0, 0, 0],
   #v[0, 0, 0, 0, 0, 1],
   [#v[1/20, 1/20, 3/4, 1/20, 1/20, 1/20], #v[17/200, 17/200, 17/200, 17/200, 23/40, 17/200], #v[219/2000, 219/2000, 219/2000, 219/2000, 219/2000, 181/400], #v[2533/20000, 2533/20000, 2533/20000, 1467/4000, 2533/20000, 2533/20000]],
   [#v[1/20, 1/20, 1/20, 1/20, 3/4, 1/20], #v[17/200, 17/200, 23/40, 17/200, 17/200, 17/200], #v[181/400, 219/2000, 219/2000, 219/2000, 219/2000, 219/2000], #v[2533/20000, 1467/4000, 2533/20000, 2533/20000, 2533/20000, 2533/20000]],
   7/10,
   2401/10000,
   2401/10000⟩
theorem chain_perm6__negative_entry_verdict : chain_perm6__negative_entry.faults = [.notStochastic, .alphaMismatch, .traceStep] := by decide +kernel

def chain_reset__claims_memory : ChainCert 2 :=
  ⟨#v[#v[1/4, 3/4], #v[1/4, 3/4]],
   [],
   [0],
   #v[1, 0],
   #v[0, 1],
   [#v[1/4, 3/4]],
   [#v[1/4, 3/4]],
   0,
   1/2,
   0⟩
theorem chain_reset__claims_memory_verdict : chain_reset__claims_memory.faults = [.separationMismatch] := by decide +kernel

def chain_identity__claims_contraction : ChainCert 2 :=
  ⟨#v[#v[1, 0], #v[0, 1]],
   [],
   [0, 0],
   #v[1, 0],
   #v[0, 1],
   [#v[1, 0], #v[1, 0]],
   [#v[0, 1], #v[0, 1]],
   1/2,
   1,
   1/4⟩
theorem chain_identity__claims_contraction_verdict : chain_identity__claims_contraction.faults = [.alphaMismatch] := by decide +kernel

def shield_cycle__contains_diagonal : ShieldCert 3 :=
  ⟨#v[#v[0, 1, 0], #v[0, 0, 1], #v[1, 0, 0]],
   [(0, 1), (0, 0), (1, 0), (1, 2), (2, 0), (2, 1)],
   (0, 1)⟩
theorem shield_cycle__contains_diagonal_verdict : shield_cycle__contains_diagonal.faults = [.shieldDiagonal, .shieldOpen] := by decide +kernel

def shield_cycle__pair_dropped : ShieldCert 3 :=
  ⟨#v[#v[0, 1, 0], #v[0, 0, 1], #v[1, 0, 0]],
   [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0)],
   (0, 1)⟩
theorem shield_cycle__pair_dropped_verdict : shield_cycle__pair_dropped.faults = [.shieldOpen] := by decide +kernel

def shield_blocks__leak_between_blocks : ShieldCert 4 :=
  ⟨#v[#v[1/2, 1/4, 1/4, 0], #v[1/3, 2/3, 0, 0], #v[0, 0, 1/5, 4/5], #v[0, 0, 1/2, 1/2]],
   [(0, 2), (0, 3), (1, 2), (1, 3), (2, 0), (2, 1), (3, 0), (3, 1)],
   (1, 2)⟩
theorem shield_blocks__leak_between_blocks_verdict : shield_blocks__leak_between_blocks.faults = [.shieldOpen] := by decide +kernel

def shield_blocks__start_same_block : ShieldCert 4 :=
  ⟨#v[#v[1/2, 1/2, 0, 0], #v[1/3, 2/3, 0, 0], #v[0, 0, 1/5, 4/5], #v[0, 0, 1/2, 1/2]],
   [(0, 2), (0, 3), (1, 2), (1, 3), (2, 0), (2, 1), (3, 0), (3, 1)],
   (0, 1)⟩
theorem shield_blocks__start_same_block_verdict : shield_blocks__start_same_block.faults = [.startOutsideShield] := by decide +kernel

def shield_swap__row_too_heavy : ShieldCert 4 :=
  ⟨#v[#v[0, 0, 1/2, 1/2], #v[0, 0, 1/9, 8/9], #v[1/4, 3/4, 0, 0], #v[2, 0, 0, 0]],
   [(0, 2), (0, 3), (1, 2), (1, 3), (2, 0), (2, 1), (3, 0), (3, 1)],
   (0, 3)⟩
theorem shield_swap__row_too_heavy_verdict : shield_swap__row_too_heavy.faults = [.notStochastic] := by decide +kernel

def power_late__wrong_square : PowerCert 3 :=
  ⟨#v[#v[0, 1, 0], #v[0, 0, 1], #v[1/2, 1/2, 0]],
   [#v[#v[0, 0, 1], #v[1/2, 1/4, 1/4], #v[0, 1/2, 1/2]], #v[#v[1/2, 1/2, 0], #v[0, 1/2, 1/2], #v[1/4, 1/4, 1/2]]],
   1,
   1/2⟩
theorem power_late__wrong_square_verdict : power_late__wrong_square.faults = [.traceStep] := by decide +kernel

def power_late__too_few_steps : PowerCert 3 :=
  ⟨#v[#v[0, 1, 0], #v[0, 0, 1], #v[1/2, 1/2, 0]],
   [#v[#v[0, 0, 1], #v[1/2, 1/2, 0], #v[0, 1/2, 1/2]]],
   1,
   1/2⟩
theorem power_late__too_few_steps_verdict : power_late__too_few_steps.faults = [.alphaMismatch] := by decide +kernel

def power_late__stops_at_two : PowerCert 3 :=
  ⟨#v[#v[0, 1, 0], #v[0, 0, 1], #v[1/2, 1/2, 0]],
   [#v[#v[0, 0, 1], #v[1/2, 1/2, 0], #v[0, 1/2, 1/2]]],
   1,
   1⟩
theorem power_late__stops_at_two_verdict : power_late__stops_at_two.faults = [.notContractive] := by decide +kernel

def power_funnel__first_misread : PowerCert 3 :=
  ⟨#v[#v[1, 0, 0], #v[1, 0, 0], #v[0, 1, 0]],
   [#v[#v[1, 0, 0], #v[1, 0, 0], #v[1, 0, 0]]],
   1/2,
   0⟩
theorem power_funnel__first_misread_verdict : power_funnel__first_misread.faults = [.alphaMismatch] := by decide +kernel

def power_funnel__rows_not_laws : PowerCert 3 :=
  ⟨#v[#v[1, 0, 0], #v[1, 0, 0], #v[0, 0, 0]],
   [#v[#v[1, 0, 0], #v[1, 0, 0], #v[1, 0, 0]]],
   1,
   0⟩
theorem power_funnel__rows_not_laws_verdict : power_funnel__rows_not_laws.faults = [.notStochastic, .traceStep, .alphaMismatch] := by decide +kernel

def split_free__fiber_drift : SplitCert 2 3 2 :=
  ⟨#v[#v[4/5, 1/5], #v[3/10, 7/10]],
   [],
   #v[none, none, none],
   [#v[1, 2, 0], #v[2, 0, 1]],
   [0, 0, 1, 0, 1, 1],
   0,
   #v[1, 0],
   [1, 2, 1, 1, 1, 0],
   [#v[4/5, 1/5], #v[7/10, 3/10], #v[13/20, 7/20], #v[5/8, 3/8], #v[49/80, 31/80], #v[97/160, 63/160]],
   true,
   #v[none, none, none],
   #v[0, 1],
   #v[97/160, 63/160]⟩
theorem split_free__fiber_drift_verdict : split_free__fiber_drift.faults = [.fiberStep] := by decide +kernel

def split_free__law_bent : SplitCert 2 3 2 :=
  ⟨#v[#v[4/5, 1/5], #v[3/10, 7/10]],
   [],
   #v[none, none, none],
   [#v[1, 2, 0], #v[2, 0, 1]],
   [0, 0, 1, 0, 1, 1],
   0,
   #v[1, 0],
   [1, 2, 1, 2, 1, 0],
   [#v[4/5, 1/5], #v[1/2, 1/2], #v[13/20, 7/20], #v[5/8, 3/8], #v[49/80, 31/80], #v[97/160, 63/160]],
   true,
   #v[none, none, none],
   #v[0, 1],
   #v[97/160, 63/160]⟩
theorem split_free__law_bent_verdict : split_free__law_bent.faults = [.lawStep] := by decide +kernel

def split_free__output_invented : SplitCert 2 3 2 :=
  ⟨#v[#v[4/5, 1/5], #v[3/10, 7/10]],
   [],
   #v[none, none, none],
   [#v[1, 2, 0], #v[2, 0, 1]],
   [0, 0, 1, 0, 1, 1],
   0,
   #v[1, 0],
   [1, 2, 1, 2, 1, 0],
   [#v[4/5, 1/5], #v[7/10, 3/10], #v[13/20, 7/20], #v[5/8, 3/8], #v[49/80, 31/80], #v[97/160, 63/160]],
   true,
   #v[none, none, none],
   #v[0, 1],
   #v[1, 0]⟩
theorem split_free__output_invented_verdict : split_free__output_invented.faults = [.outputMismatch] := by decide +kernel

def split_free__bad_start_law : SplitCert 2 3 2 :=
  ⟨#v[#v[4/5, 1/5], #v[3/10, 7/10]],
   [],
   #v[none, none, none],
   [#v[1, 2, 0], #v[2, 0, 1]],
   [0, 0, 1, 0, 1, 1],
   0,
   #v[1, 1],
   [1, 2, 1, 2, 1, 0],
   [#v[4/5, 1/5], #v[7/10, 3/10], #v[13/20, 7/20], #v[5/8, 3/8], #v[49/80, 31/80], #v[97/160, 63/160]],
   true,
   #v[none, none, none],
   #v[0, 1],
   #v[97/160, 63/160]⟩
theorem split_free__bad_start_law_verdict : split_free__bad_start_law.faults = [.notDistribution, .lawStep] := by decide +kernel

def split_answer__answer_blurred : SplitCert 2 3 3 :=
  ⟨#v[#v[4/5, 1/5], #v[3/10, 7/10]],
   [],
   #v[none, none, none],
   [#v[1, 2, 0], #v[2, 0, 1]],
   [0, 1, 0, 0, 0],
   1,
   #v[1/3, 2/3],
   [2, 1, 2, 0, 1],
   [#v[7/15, 8/15], #v[8/15, 7/15], #v[17/30, 13/30], #v[7/12, 5/12], #v[71/120, 49/120]],
   true,
   #v[some 2, some 0, some 1],
   #v[0, 2],
   #v[9/10, 1/10, 0]⟩
theorem split_answer__answer_blurred_verdict : split_answer__answer_blurred.faults = [.outputMismatch] := by decide +kernel

def split_answer__table_rewired : SplitCert 2 3 3 :=
  ⟨#v[#v[4/5, 1/5], #v[3/10, 7/10]],
   [],
   #v[none, none, none],
   [#v[1, 2, 0], #v[2, 0, 1]],
   [0, 1, 0, 0, 0],
   1,
   #v[1/3, 2/3],
   [2, 1, 2, 0, 1],
   [#v[7/15, 8/15], #v[8/15, 7/15], #v[17/30, 13/30], #v[7/12, 5/12], #v[71/120, 49/120]],
   true,
   #v[some 2, some 1, some 1],
   #v[0, 2],
   #v[1, 0, 0]⟩
theorem split_answer__table_rewired_verdict : split_answer__table_rewired.faults = [.outputMismatch] := by decide +kernel

def split_perm6__order_swapped : SplitCert 3 6 2 :=
  ⟨#v[#v[1/2, 1/2, 0], #v[1/4, 1/2, 1/4], #v[0, 1/2, 1/2]],
   [],
   #v[none, none, none, none, none, none],
   [#v[3, 2, 5, 4, 0, 1], #v[2, 3, 0, 1, 5, 4]],
   [1, 0, 1, 1],
   0,
   #v[0, 1, 0],
   [3, 1, 3, 4],
   [#v[1/4, 1/2, 1/4], #v[1/4, 1/2, 1/4], #v[1/4, 1/2, 1/4], #v[1/4, 1/2, 1/4]],
   true,
   #v[some 0, some 1, some 1, some 0, some 0, some 1],
   #v[0, 1, 1],
   #v[1, 0]⟩
theorem split_perm6__order_swapped_verdict : split_perm6__order_swapped.faults = [.fiberStep, .outputMismatch] := by decide +kernel

def split_guard_sleeps__guard_wakes : SplitCert 2 3 2 :=
  ⟨#v[#v[4/5, 1/5], #v[3/10, 7/10]],
   [#v[#v[1, 0], #v[1, 0]]],
   #v[none, some 0, none],
   [#v[1, 2, 0], #v[0, 1, 2]],
   [1, 0, 1],
   0,
   #v[0, 1],
   [0, 1, 1],
   [#v[3/10, 7/10], #v[9/20, 11/20], #v[21/40, 19/40]],
   true,
   #v[none, none, some 1],
   #v[0, 1],
   #v[21/40, 19/40]⟩
theorem split_guard_sleeps__guard_wakes_verdict : split_guard_sleeps__guard_wakes.faults = [.lawStep, .guardFired] := by decide +kernel

def split_guard_fires__claims_quiet : SplitCert 2 3 2 :=
  ⟨#v[#v[4/5, 1/5], #v[3/10, 7/10]],
   [#v[#v[1, 0], #v[1, 0]]],
   #v[none, some 0, none],
   [#v[1, 2, 0], #v[2, 0, 1]],
   [0, 0, 0, 0],
   0,
   #v[0, 1],
   [1, 2, 0, 1],
   [#v[3/10, 7/10], #v[1, 0], #v[4/5, 1/5], #v[7/10, 3/10]],
   true,
   #v[none, none, none],
   #v[0, 1],
   #v[7/10, 3/10]⟩
theorem split_guard_fires__claims_quiet_verdict : split_guard_fires__claims_quiet.faults = [.guardFired] := by decide +kernel

def split_guard_fires__override_leaks : SplitCert 2 3 2 :=
  ⟨#v[#v[4/5, 1/5], #v[3/10, 7/10]],
   [#v[#v[1, 0], #v[0, 0]]],
   #v[none, some 0, none],
   [#v[1, 2, 0], #v[2, 0, 1]],
   [0, 0, 0, 0],
   0,
   #v[0, 1],
   [1, 2, 0, 1],
   [#v[3/10, 7/10], #v[1, 0], #v[4/5, 1/5], #v[7/10, 3/10]],
   false,
   #v[none, none, none],
   #v[0, 1],
   #v[7/10, 3/10]⟩
theorem split_guard_fires__override_leaks_verdict : split_guard_fires__override_leaks.faults = [.notStochastic, .lawStep] := by decide +kernel

def split_guard_fires__hides_interference : SplitCert 2 3 2 :=
  ⟨#v[#v[4/5, 1/5], #v[3/10, 7/10]],
   [#v[#v[1, 0], #v[1, 0]]],
   #v[none, some 0, none],
   [#v[1, 2, 0], #v[2, 0, 1]],
   [0, 0, 0, 0],
   0,
   #v[0, 1],
   [1, 2, 0, 1],
   [#v[3/10, 7/10], #v[9/20, 11/20], #v[21/40, 19/40], #v[9/16, 7/16]],
   true,
   #v[none, none, none],
   #v[0, 1],
   #v[9/16, 7/16]⟩
theorem split_guard_fires__hides_interference_verdict : split_guard_fires__hides_interference.faults = [.lawStep, .guardFired] := by decide +kernel

end HybridAlgebra.Suite
