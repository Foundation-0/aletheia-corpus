# 19×19 Go · public author interface

This adapts the experiment's private job interface to the released C++ host.
Start in an empty directory containing only the prompt, skill, this file and
`api.h`, `board.h`, `main.cc`, `fit.cc` and `Makefile` from `go/`.
The operator keeps the rest of the repository, opponents and match logs out
of the author's workspace. Use C++17 and standard headers.

## Write a player

Create `candidate/solution.h`. Include `api.h` and define these types in
`namespace learner`. The declarations below describe what the host calls.
Choose the implementation, state and helper functions yourself.

```cpp
struct Model {
    Model() = default;
    void load(std::istream&);
    void save(std::ostream&) const;
    void fit(const std::vector<task::Game>& games, std::uint64_t seed);
    void ablate(unsigned) {}  // optional diagnostics, unused in a normal game
};

struct Player {
    Player(const Model&, std::uint64_t seed);
    void clear();
    void advance(int point);
    int search(const go19::Board&, const go19::History&,
               int cap, task::Counts& counts);
};
```

`clear` starts a game. `advance` runs after **either** side plays.
`search` fills the zero-initialized counts with nonnegative integers.
Give at least one legal move a positive count. Use the padded coordinates
in `board.h` (pass is 0). Return the number of new simulations, including
rollouts, between 0 and the supplied cap. A single positive count chooses
a move directly. External matches use a maximal count.

Use one CPU thread, at most 3,072 new simulations per move and a target of
200 CPU ms per move. Up to 256 KiB of source and 64 MiB of saved state.
The player may use 1 GiB of memory and the fitter 24 GiB. Be deterministic
for a fixed seed. No clock, system calls, extra I/O or seed-specific play.
The public host checks legal moves and reported counts. The operator must
provide isolation and enforce the other limits.

## Self-play and fitting

From the author directory, try the following commands.

```sh
make candidate/player candidate/fit
candidate/player --selfplay 1 --seed 17 --visits 3072 > games.txt
candidate/fit 42 < games.txt > state.bin
candidate/player --policy state.bin --selfplay 1 --seed 18 --visits 3072 > more.txt
candidate/fit 43 state.bin < more.txt > next.bin
```

These seeds and batch sizes illustrate the interface. Choose how to improve
your program, which of your games to use and when to fit. Omit the state
argument to start fresh. The fitter calls `load` if given a state, then
`fit` and `save`. Keep diagnostics on stderr.

In self-play the host samples in proportion to the counts for the first
30 plies, then to counts raised to 2.5. Each game starts with
`game ID 7.5`. A move line gives the action followed by positive
`action:count` entries. The text format uses A19 = 0 through T1 = 360,
pass = 361. `score D` is Black area minus White area before komi.
The host drops unfinished games marked `unresolved` and passes complete
games to `fit` with komi already subtracted. Use `task::each` to replay them.

## Submit a version

Submit your source and optional state to the operator at round 0, then
for rounds 1 through 300. Each round plays 16 paired seeds per opponent,
once as each color. The only external feedback is an object such as
`{"pachi": 0.25, "gnu": 0.125, "kata": 0.0}`. Each fraction is wins
divided by 32. You may inspect your own self-play records. You may not
inspect opponent games, seeds, moves or individual results.

Choose one version before the independent final evaluation. The operator
tests it on 256 new paired seeds per opponent and counts unresolved games
in the denominator. No further changes after seeing those results.
