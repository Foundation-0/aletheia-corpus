export CUDA_VISIBLE_DEVICES :=
export TMPDIR := $(CURDIR)
CXX ?= g++
CXXFLAGS = -O3 -std=c++20 -mavx512f -mavx512dq -mavx512bw -mavx512vl -mavx512ifma -mavx2 -mprefer-vector-width=512 -Wall -Wextra -Wno-maybe-uninitialized -Wno-uninitialized
CPU ?= 3
SOURCES = inline_policy.hpp counters.hpp driver.cpp bear.hpp wide.hpp ntt.hpp pqc.hpp
door36: $(SOURCES)
	$(CXX) $(CXXFLAGS) driver.cpp -o $@
door36-control: $(SOURCES)
	$(CXX) $(CXXFLAGS) -DDOOR36_CONTROL driver.cpp -o $@
bench: door36
	taskset -c $(CPU) ./door36 --bench > raw.csv 2> bench.log
verify: door36
	taskset -c $(CPU) python3 -I -B verify_door36_exact.py > verify.txt
	taskset -c $(CPU) python3 -I -O -B verify_door36_exact.py > verify-opt.txt
	taskset -c $(CPU) python3 -I -B -W error verify_door36_exact.py > verify-werror.txt
	cmp verify.txt verify-opt.txt
	cmp verify.txt verify-werror.txt
.PHONY: bench verify
