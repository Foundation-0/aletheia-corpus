CC = gcc
CFLAGS = -O3 -std=c11 -march=native -Wall -Wextra -Werror -Wpedantic
export CUDA_VISIBLE_DEVICES :=
PY = python3 -I -B
.PHONY: all clean check bench
all: libdoor52.so door52

pose_generated.inc: generate_pose.py params.json
	$(PY) generate_pose.py > $@.tmp && mv $@.tmp $@

poseidon.o: poseidon.h pose_generated.inc
poly.o: poly.h
round.o: round.h
bench.o: poseidon.h poly.h round.h
%.o: %.c
	$(CC) $(CFLAGS) -fPIC -c $< -o $@
libdoor52.so: poseidon.o poly.o round.o
	$(CC) -shared -o $@ $^
door52: bench.o libdoor52.so
	$(CC) $(CFLAGS) -o $@ bench.o -L. -ldoor52 -Wl,-rpath,'$$ORIGIN'
check: all
	$(PY) verify_door52_exact.py
bench: all
	mkdir -p benchmarks
	$(PY) time_native.py
clean:
	for file in door52 libdoor52.so poseidon.o bench.o round.o poly.o pose_generated.inc pose_generated.inc.tmp; do if test -f "$$file"; then unlink "$$file"; fi; done
