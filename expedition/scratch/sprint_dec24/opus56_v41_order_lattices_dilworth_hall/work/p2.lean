import OrderLatticeCombinatorics.Soundness
namespace OrderLatticeCombinatorics
set_option profiler true
def T : List Nat := (List.range 64).map (· % 2)
theorem a : ((List.range 512).all fun i => entry 8 T (i%8) (i/64) < 2) = true := by decide +kernel
theorem b : ((List.range 512).all fun i => Nat.testBit 123456789012345678901234567890 (i%8*8+ (i/64)) || true) = true := by decide +kernel
end OrderLatticeCombinatorics
