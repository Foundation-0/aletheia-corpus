# Quadratic beta-map and conductor bundle receipt

- Public bundle contains 9 files and 0 bytecode entries. All eight manifest digests match.
- Exact checks agree on 2,880 fixed-point cases and 1,089 conductor cases.

- Both engines rejected 14 paired mathematical faults and 17 certificate alterations.
- All 28 injected exceptions were observed. The crash-as-kill count was 0, and the deliberate miscount failed validation.

- Live controls rejected 54 unsafe source snippets, 44 linked paths, and 5 damaged manifests.
- All 12 temporary-directory controls refused to write inside the bundle. The timeout control killed and reaped its child.

- Both public documents passed the strict prose and duplicate-reference gate with zero failures and zero warnings.
- After sealing, ordinary, optimised, and warnings-as-errors runs exited 0 in 8.089 s, 8.438 s, and 8.565 s.

- The read-only copy used file mode 0444 and directory mode 0555. It exited 0 in 8.384 s and was removed.
- All four runs produced byte-identical stdout and empty stderr.

- Stdout SHA-256 `45fced23c582b2475c13f3beed474b1f8b28f1c3aa7f85415e074f3abc10be8f`
- Manifest SHA-256 `92bf8f06ffff9474847e1edc38b954aa12dcc70848f7abb917246562849abd5a`
