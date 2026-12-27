# Clockless silicon audit

The release checks pass. The claim of a simultaneous gain in area, switching and unrestricted delay tolerance fails. The decisive counterexample is a checker that accepts 128 for a true zero when individual receiving pins have independent delays. The verdict at the end applies to the hardware claim.

## Baseline and repairs

The inherited runner rebuilt six designs, loaded a saved bundled netlist and reached the comparison after 98.0 seconds. It failed opening the missing results file. The inherited dual-rail SAT checks passed in that run. The five standalone scripts failed isolated imports of local modules. The original logs and source snapshot are under `work/r2` outside the release.

The local Yosys executable was outside PATH. I installed the cached YoWASP Yosys 0.72.0.0.post1310 package as a user tool with uv. The release reads the plain bundled RTL, the local rail core and the receiver mapping from its own baselines directory. The reference workspaces remain unchanged. The clock-gated and shared arithmetic sources match the reference byte for byte.

All nine mappings rebuild to the shipped Verilog and JSON. The 40 Yosys SAT proofs each have a witness. Ten changed gate expressions fail. The receiver proof composes the local arithmetic, a result comparison, structural completion equality and 141 validity groups. The rail polarity test checks monotone departures from the spacer. No whole-system sequential equivalence or timing theorem follows.

The previous hazard controls shared input lists. Independent mutations exposed all ten slice faults. The revised graph also checks output phase, input arrival and acyclicity between launches. The 10351-state result assumes simultaneous local fanout. Eight timed changes to the verifier or its completion tree failed. A separate byte comparison rejected a changed capture cell.

The old simulator merged acknowledgement pins, dropped narrow datapath pulses, disabled timing checks during skew and approximated a logarithmic distribution with a capped recurrence. Each receiver now has its own route except at the declared local forks. The transport simulation checks sampling windows under skew. A reference heap matched the optimised queue on timing, counts and verdicts for 60 traces.

The inherited batch check accepted the all-ones word for zero. It also accepted claims 11 and 9 for rows 10 and 10 when both weights were 15. Both modes now reject the noncanonical word. The new exact mode rejects the cancelling pair. The batch collision remains a required counterexample. The checker driver and result retention remain external.

## Evidence against the hardware claim

The exact grouped test delivered 3109 correct batches. It required 648 retries and flagged 1246 setup or hold violations. The producer stalled in six separate stuck-gate tests. Recovery relies on a trusted supervisor, intact operand storage, binary capture, a working verifier and the ability to isolate a producer. Physical startup and metastability remain unverified.

The split-pin test supplied a wrong proposal at the checker boundary. It produced eight false accepts and 94 missing verdicts among 115 logarithmic assignments. At 128× it produced two false accepts and eleven missing verdicts among 115 assignments. The grouped controls rejected all 230. The scoreboard never vetoes a release. Seeds and counts appear in the results file.

At 100× on one pin, the receiver-complete dual-rail design passed 400 trials. Its unprotected counterpart failed silently in 170. The eight-lane bundled design failed in 218. The clocked tile failed in 216 outside its timing contract. The earlier 362 failures belong to a tagged design. Comparing that figure with a raw operand baseline would mix interfaces.

The mapped tile occupies 5854 cell units against 3762 for gated logic, before support circuits. Exact verification consumed about 7.38 times clocked switching at half empty tokens and 25% distribution load. The favourable 0.941521 ratio requires the projected large batch, probabilistic checking, free input preparation and no retries. No supply-voltage or silicon energy advantage was demonstrated.

The bounds now use integer square roots and exact fractions. Lean checks the counting implication, concrete capacities, row limit, local arithmetic, digit uniqueness, exact row test and cancelling pair. It uses only Init modules and standard Lean foundations. The general counting argument and the circuit model remain outside the kernel proof.

## Release checks

On this CPU host, with CUDA disabled, Python 3.12.16 in isolated mode and GCC 16.2.1, the sealed runner passed in 32.9 seconds. The repeat with Lean 4.37.1 and fresh replay passed in 43.0 seconds. In a separate temporary copy I replaced a capture cell in the mapped Verilog. The runner exited 1 on the byte mismatch.

I recalculated 210 switching costs from the raw data and sink counts. All matched their stored fractions. The 32-line findings and README passed the strict prose and duplicate checks with zero warnings. The sorted manifest verifies 42 files, excluding itself. Its SHA-256 is `3494d9b683340e4a5024c46c7ce51644365c3b70fc4e614818aa5cba9e637d0b`.

The sealed package reproduces a conditional design and its counterexamples. It does not support an unrestricted delay-insensitive, energy-competitive tile.

VERDICT: FAIL
