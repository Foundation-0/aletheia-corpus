# Five exact CSS capacity improvements

The [study](deliverable/README.md) compares 8,910 CSS listings on the [QEC Challenge](https://qecchallenge.com/) on 27 December 2026, 121 earlier codes and unrestricted direct sums. Each gain survives adding the other four codes. The extended limit is 1,000 physical qubits for w ≤ 8 and d ≤ 40.

| Code | w | Earlier k | Gain | kd²/n |
|:--|--:|--:|--:|--:|
| [[768,64,13]] | 5 | 60 | +4 | 14.0833 |
| [[792,88,19]] | 6 | 40 | +48 | 40.1111 |
| [[810,162,17]] | 7 | 136 | +26 | 57.8 |
| [[800,204,20]] | 8 | 202 | +2 | 102 |
| [[952,242,20]] | 8 | 238 | +4 | 101.6807 |

These gains measure k at fixed budgets. The board already has an exact weight-eight score of 124.18. The [family bounds](deliverable/LIMITS.md) explain why the selected weight-five and weight-seven pairings cannot cross 16 and 65.

C++17 at -O3 and independent standard-library Python searches proved dX = dZ = d in all five cases. Each file includes both minimum witnesses. The three Python modes agreed. Both engines rejected 111 corruptions per mode. The slowest Python verification took 626 seconds.

Lean 4.37.1 with Init alone checked the algebra, witnesses, exact comparisons and search rules. The executables established the numerical lower bounds. Of 132 theorems, 20 use no axioms. The others use subsets of propext, Classical.choice and Quot.sound.

Both `lake build --wfail` and `lake env "$HOME/.local/bin/leanchecker" --fresh -v CyclicChecks` returned 0. Peak sampled resident memory was 2,328,660 KiB. The strict apros gate with duplicate checks gave zero failures and zero warnings.

All 49 files passed SHA-256 checks in place and after byte-identical extraction. The challenge ZIP holds five schema-valid anonymous entries. No submission was made.

* [SHA256SUMS](deliverable/SHA256SUMS) has digest `8ce3691b6e53811c81cd0dbb46543ab14767f5d79aee52d2f698fcc3215a7c94`.

* [Study archive](deliverable.tar.gz) has digest `65c3ee4aaa7813598153456299a078afba970d01a89144791eda5c6fc0f520eb`.

* [Challenge archive](challenge-codes.zip) has digest `5f97dfd99706e176c8987cc7d8d5ac2cc649a564ce08072e017a8a215fe9937d`.
