# Butson bordered group-core bundle receipt

- The two engines excluded all bordered group cores at orders 15 and 17, covering both order-14 groups and all 14 order-16 groups.
- The order-seven control had four hits. Both engines verified all 49 entries of its Gram matrix.
- Nine bundle files, eight matching manifest entries, and zero bytecode files.
- Both prose gates reported zero failures and zero warnings.

- Each replay counted 32 mathematical rejections, 32 certificate refusals and 28 injected crashes. The crash-as-kill count was 0.
- The seal run took 18.659 seconds.

| Replay | Wall time | Exit | Stderr bytes |
| --- | ---: | ---: | ---: |
| Standard | 20.481 s | 0 | 0 |
| Optimised | 18.992 s | 0 | 0 |
| Warnings as errors | 26.212 s | 0 | 0 |
| Read-only copy | 19.572 s | 0 | 0 |

All four stdout streams matched byte for byte. Their SHA-256 is `c13bc07d4dbc5a33d128adebe6566923f06e90cdcbbbc9f7147cb9f0f33f2ae6`.
The manifest SHA-256 is `6aecf57a846f41eb562d835254d58d111dc0f6d4c06cb3994da3f6f286254825`.
The read-only copy used file mode `0444` and directory mode `0555`. It was removed after replay.
