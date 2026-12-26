export TMPDIR := $(CURDIR)
PY := $(HOME)/.venvs/aletheia-gpu/bin/python3 -I -B
FLAGS := -std=c++20 -arch=compute_86 -code=sm_86 -I. -O3
OBJS := $(patsubst generated/%.cu,obj/%.o,$(wildcard generated/k*.cu))
all: benchmark verify_predictions
obj/k%.o: generated/k%.cu warp.cuh
	@mkdir -p obj
	nvcc $(FLAGS) -Xptxas=-v -c $< -o $@ > $(@:.o=.log) 2>&1 || { tail -30 $(@:.o=.log); exit 1; }
benchmark: benchmark.cu warp.cuh registry.inc $(OBJS)
	nvcc $(FLAGS) benchmark.cu $(OBJS) -o $@
verify_predictions: verify_predictions.cpp ../dial_compiler_suite/dial_verifier.hpp
	g++ -std=c++20 -O3 -Wall -Wextra -Werror $< -o $@
.PHONY: all objects
objects: $(OBJS)
