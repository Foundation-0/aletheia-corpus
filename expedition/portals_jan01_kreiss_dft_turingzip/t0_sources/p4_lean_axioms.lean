import TuringZip.Examples
import TuringZip.Counter
import TuringZip.Goldbach
import TuringZip.General
import TuringZip.Growing
import TuringZip.Theorem4
import TuringZip.Raw.Theorem5
import TuringZip.Transfer
import TuringZip.Zip.Examples
import TuringZip.Zip.Theorem7
import TuringZip.Zip.Length
/-
Which axioms the results use. All of them use only the three standard axioms of Lean.
-/
open TuringZip

-- Theorem 1
#print axioms theorem1_part1
#print axioms theorem1_part2
#print axioms theorem1_part3
#print axioms theorem1_part4
#print axioms theorem1_part4_exact
#print axioms chain_ends_iff_halts
-- the machines
#print axioms Parity.checked
#print axioms Collatz.checked
#print axioms Prime.checked
#print axioms Universal.checked
#print axioms Goldbach.checked
#print axioms Counter.checked
#print axioms Parity.correct
#print axioms parity_10110
#print axioms is_4_prime
#print axioms is_7_prime
#print axioms collatz_7
#print axioms universal
#print axioms Counter.halts
#print axioms Counter.counter_61
#print axioms Goldbach.lemma9
#print axioms Goldbach.chain_ends_iff
#print axioms Goldbach.from_9
-- Theorem 2
#print axioms Universal.lemma5
#print axioms Universal.lemma5_space
#print axioms TagSystem.lemma7
#print axioms TwoSymbolMachine.lemma6
#print axioms TwoSymbolMachine.cyclic_halts
#print axioms TwoSymbolMachine.theorem2
#print axioms TwoSymbolMachine.theorem2_result
#print axioms Machine.toTwoSymbol_halts
#print axioms Machine.theorem2
#print axioms Machine.gzFile_valid
#print axioms Machine.theorem2_first_byte
#print axioms Machine.theorem2_result
-- Theorem 3, part 2
#print axioms Machine.theorem3_part2
#print axioms Machine.countingFile_ends_iff
-- Theorem 4
#print axioms BoundedMachine.lemma8
#print axioms BoundedMachine.toCyclic_halts
#print axioms BoundedMachine.toCyclic_bound
#print axioms BoundedMachine.theorem4_reduction
#print axioms BoundedMachine.maxBytes_le
-- Theorem 5
#print axioms Universal.rawGood
#print axioms Machine.theorem5
#print axioms Machine.theorem5_reserved
#print axioms Machine.rawStream_valid
-- Theorem 6
#print axioms Zip.theorem6
#print axioms Zip.cases_of
#print axioms Parity.accepted
#print axioms Counter.accepted
#print axioms Collatz.accepted
#print axioms SmallPrime.accepted
#print axioms SmallUniversal.accepted
#print axioms Zip.parity_10110
#print axioms Zip.is_7_prime
#print axioms Zip.counter
#print axioms Zip.collatz
#print axioms Zip.collatz_small
#print axioms Zip.table
#print axioms Zip.universal
#print axioms Zip.universal_sizes
-- Theorem 7
#print axioms SmallUniversal.lemma10_empty
#print axioms SmallUniversal.lemma10_step
#print axioms SmallUniversal.next_cells
#print axioms SmallUniversal.lemma10
#print axioms SmallUniversal.lemma10_space
#print axioms TwoSymbolMachine.lemma11
#print axioms Zip.theorem7
#print axioms Zip.busyBeaver_zip
#print axioms Zip.too_long
-- other extractors
#print axioms same_chain
#print axioms Machine.theorem2_read
