#pragma once
#include "board.h"
#include <iosfwd>
#include <utility>
#include <vector>
namespace task {
// All points, including the pass (p=0), use go19's padded coordinates.
using Counts = std::array<int,go19::extent>;
struct Move {
    int played;
    std::vector<std::pair<int,int>> visits; // positive (p,root_count) only
};
struct Game {
    std::vector<Move> moves;
    float margin_black; // actual Black area minus White area minus 7.5
};
// Calls fn(game_id, board, history, move, margin_black) just BEFORE each move.
// Each reference is valid only during this callback.
template<class F> void each(const std::vector<Game>& games,F fn) {
    for (int i=0; i<int(games.size()); ++i) {
        go19::Board b; go19::History h{};
        for (const Move& m : games[i].moves) {
            fn(i, std::as_const(b), std::as_const(h), m, games[i].margin_black);
            b.play(m.played, h);
        }
    }
}
}
