CXXFLAGS ?= -O3 -DNDEBUG -std=c++17 -ffp-contract=off
versions = 6.2/start 6.2/selected 6.3/start 6.3/selected
.PHONY: all players fit
all: players fit
players: $(addsuffix /player,$(versions))
fit: 6.2/selected/fit 6.3/selected/fit
%/player: main.cc %/solution.h api.h board.h
	$(CXX) $(CXXFLAGS) -I. -I$* $< -o $@
%/fit: fit.cc %/solution.h api.h board.h
	$(CXX) $(CXXFLAGS) -I. -I$* $< -o $@
