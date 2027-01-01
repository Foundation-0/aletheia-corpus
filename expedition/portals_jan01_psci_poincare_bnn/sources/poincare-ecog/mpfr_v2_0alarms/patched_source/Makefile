CC       ?= gcc
ARCH     ?= -march=native
OPT      ?= -O3
CFLAGS   := $(OPT) -Wall -Wextra -std=c99 $(ARCH) -fopenmp -fPIC
LDFLAGS  := -fopenmp -lmpfr -lgmp -lm

TN_LIB   := libtridiag_newton.so
ARIP_LIB := libarip_ball_solver.so

.PHONY: all clean

all: $(TN_LIB) $(ARIP_LIB)

$(TN_LIB): tridiag_newton.c tridiag_newton.h
	$(CC) $(CFLAGS) -shared -o $@ tridiag_newton.c -lmpfr -lgmp -lm

$(ARIP_LIB): arip_ball_solver.c arip_ball_solver.h mpfr_ball.h tridiag_newton.h $(TN_LIB)
	$(CC) $(CFLAGS) -shared -Wl,-rpath,'$$ORIGIN' -o $@ arip_ball_solver.c -L. -ltridiag_newton $(LDFLAGS)

clean:
	rm -f $(TN_LIB) $(ARIP_LIB)
