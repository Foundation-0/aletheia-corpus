# Outside check of the "Torus-Knot Pulse": pre-registered plan

## What this is

A plan, written before any analysis, for checking a working method from outside. The method is a pulse: a retrospective read of a team's own work record, frozen at a cutoff, that reports patterns as counts and rates and turns them into engineering upgrades.
It sits in the repository Foundation-0/aletheia-corpus, open pull request 1, head `2c43037297e381f02c2f122cd4b497dae59ee47b`. The tracks are S19a (activity), S19b (content), S19c (fuzzer) and S19d (upgrade modules).

## Why

The tracks have exact arithmetic, a frozen cutoff, digests and mutation tests. They have no shuffled-history null, no held-out data, no seeds, no pre-registered pulse and no second pulser. A colleague's read also found that the knot and the field are a guiding picture and not computed objects. This plan treats those findings as leads to confirm.
It fixes every threshold, seed rule, split and stopping rule as a number before anything is computed.

## Files

- `CLAIMS.md`: 81 claims from all four tracks (S19a to S19d), each with its location, the number claimed, the evidence class the report gives, its population and a class (49 exact counts, 17 rates or contrasts that need a null, 11 interpretive readings, 4 deliverables)
- `PREREG.md`: the plan in seven parts: exact reproduction, nulls for every rate or contrast, a blind second pulse by two independent readers, known answers, a check of the upgrade modules, the order of work with a leak ledger, and the steelman step before any claim is called contradicted
- `BLIND_PULSE_PROTOCOL.md`: the whole brief for the blind reader, with no S19 number in it
- `ka_floor_sims.py`: synthetic simulations behind every known-answer floor (standard library, logged seeds)
- `seed_keys_check.py`: enumerates every seed key and checks that none repeats
- `HASHES.txt`: SHA-256 of every file above

## Status

Draft for freeze. Nothing has been run on the real record. The plan author looked at the record's field names, row counts and time range, checked one source digest, and read the reports and tool sources. The list is in section 9.2 of `PREREG.md`.

Revision history: the plan was revised after five independent checks. Every change is listed in the amendment file at freeze.

Decisions ruled by the lead (the person who owns this check):

- Split: discovery posts 1 to 800, gap 801 to 824, held-out 825 to 1015.
- Publication: Foundation-0/aletheia-corpus (internal), draft pull request against `main` from branch `outside/pulse-check-prereg`, files in `outside/pulse-check/`. Not published until an independent checker has read the plan.
- Transcripts and the graph file: opened only in Part 1, by script, for counts. Nothing from them is quoted or summarised and they stay out of the blind pack.
- Blind readers: sonnet, fresh contexts. The original work ran on a different model family.

Changes ruled in: two blind readers with at most 5 patterns each, a fixed "same pattern" rule and agreement statistic, a fixed 07:56 boundary for Part 2, the S19c and S19d claims in the ledger, and a plain statement of what reproduction means for an oracle with typed-in tables.

## What it will report

Whatever the outcome: every claim's final status (HOLDS, NOT_SHOWN, NOT_TESTABLE or CONTRADICTED, with the reason, and the four groups counted apart), every p-value and seed key, the known-answer results including failures, every pattern the blind reader carried, and every change made to the plan after the freeze.
