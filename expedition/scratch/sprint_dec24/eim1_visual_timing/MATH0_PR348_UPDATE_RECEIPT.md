# Foundation-0/math0 PR 348 update

- Commit `a15c0f5ca3087a1d8dafba7349b3e15fb6a77ae4`
- [Posted update](https://github.com/Foundation-0/math0/pull/348#issuecomment-8090902716)
- README and posted comment each passed apros with `--dupes` at 0 failures and 0 warnings.
- R4 modes `-I -B`, `-I -O -B`, and `-I -B -W error` exited 0 with empty stderr and byte-identical stdout in each fixture configuration.
- Clean checkout, 57 checks passed and 4 optional register checks skipped. Stdout SHA-256 `e20e92bcb3b43da91c2b52ce72c4f83feed09c08841f0e14f00976ee01b9690f`.
- With the supplied register, 61 checks passed. Stdout SHA-256 `e3ce59ca6a61201c3dca7eb59f58c6aca12be56b53f81d500e11d6defa9122a8`.
- Linearization matched on 6,048/6,048 machines. The planner certified optimality on 4,032/4,032 separate-port and 1,849/2,016 shared-port machines.
- Zero bare assert statements. The existing verifier and checksum manifest passed.
- CPU-only validation. No GPU or Lean build was used.
- The temporary worktree was removed after push.
