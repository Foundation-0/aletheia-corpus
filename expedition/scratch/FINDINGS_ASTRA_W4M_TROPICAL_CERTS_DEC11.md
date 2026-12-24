# Exact tropical certificates · local verification passed

- Repository `[REDACTED_SECRET:unix_home_path]/Projects/astra-w4m-tropical-certs` on `main`, clean. Intended public name `Foundation-0/tropical-certs`.
- Commit `13b84ea697242aa45b0dc879d2cc8545e82e069d`
- Manifest SHA-256 `1fd0b35974bdf94f57b6057ee51e68cbd3b9264a890e8b0f29ef75b33489253e`. All 40 entries passed `sha256sum -c SHA256SUMS`.
- Three isolated rebuilds matched all 379,438 replay bytes. SHA-256 `c9ccf210cb13298497f3370b7c399da7f9eadab88f0361dcea4bd5ea873a763c`.
- Max-plus mean 0, five critical arcs, component periods 2 and 3, cyclicity 6, star entry (0,5) = 23/14.
- Min-plus mean 1/6, distance (2,1) = 61/42. Cycle (0,1,2) refutes finite stars at max mean 19/18 and min mean −19/18.
- Assignment (1,0,2) scores 83/12. The identity scores 27/4, gap 1/6. Lowering entry (0,1) from 8/3 to 5/2 yields a tie at 27/4.
- Newton grid has eight unimodular cells and eight bounded dual edges. Cayley masks 15, 30, 60 give mixed planar areas 1/2, 1, 1/2.
- Eight ReLU units with bias −1 and alternating outputs 2, −1 have squared parameter norm 36 in each network.
- Normals ((1−t²)/(1+t²), 2t/(1+t²)) for t=0…7 give 37 strict regions versus 2 for t=0 throughout. Opposite hinge cancellation gives 1.
- 26 tests, zero skips, 16 regenerated examples identical in four isolated Python modes. C11 -O3 and ASan/UBSan agreed on 571/571 parity cases.
- Each configuration killed 397/397 common data mutations (130 instance, 267 evidence) and 120/120 curated source mutations (18 paired, 102 language-specific).
- Median of five end-to-end batches of 192 proofs, including startup and I/O, was 433,437,254 ns Python and 15,528,319 ns C -O3 (27.91×).
- Linux peak per-process RSS was 103,636 KiB during replays including compilation. Highest earlier measured build was 117,048 KiB, below 250 MiB.
- C rejects out-of-range intermediates. Parity covers the measured corpus. Network regions are planar, and Newton supports have dimension 2 or 3.
- N0 covers classical theorems. N1 covers the unified exact certificate format, rational producer and independent checked C11 engine.
- CPU only, one thread, WEIGHTS=0. No network calls, pushes, pull requests or Lean builds.
