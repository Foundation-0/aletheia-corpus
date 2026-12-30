#!/usr/bin/env python3
"""WalkSAT-style focused local search for an n=8 cyclic single-deletion cover.

Finds a cyclic binary word w of period p whose length-8 cyclic windows have
deletion-sets unioning to all 128 targets in {0,1}^7.

Focused move: pick a random UNCOVERED target y, pick a random supersequence x
of y (from its insertion ball of size 9), pick a random window start a, and
force w[a..a+7] = x.  Coverage is maintained incrementally.

Stdlib only.  Prints the word and re-verifies exactly before declaring FOUND.
"""
import random
import sys

N = 8
T = 1 << (N - 1)          # 128
FULL = (1 << T) - 1

# deletion bitmask per 8-bit window value
DELMASK = [0] * (1 << N)
for x in range(1 << N):
    b = [(x >> (N - 1 - i)) & 1 for i in range(N)]
    m = 0
    for d in range(N):
        y = 0
        for i in range(N):
            if i != d:
                y = (y << 1) | b[i]
        m |= 1 << y
    DELMASK[x] = m

# insertion ball (supersequences) per target y: list of 8-bit ints
SUP = [[] for _ in range(T)]
for y in range(T):
    b = [(y >> (N - 2 - i)) & 1 for i in range(N - 1)]
    s = set()
    for pos in range(N + 1):
        for v in (0, 1):
            seq = b[:pos] + [v] + b[pos:]
            x = 0
            for t in seq:
                x = (x << 1) | t
            s.add(x)
    SUP[y] = sorted(s)


class State:
    def __init__(self, p, rng):
        self.p = p
        self.rng = rng
        self.w = [rng.randint(0, 1) for _ in range(p)]
        self.wval = [0] * p          # window integer value at each start
        self.ccount = [0] * T        # how many windows cover each target
        self._recompute_all()

    def _window_at(self, a):
        x = 0
        w = self.w
        p = self.p
        for t in range(N):
            x = (x << 1) | w[(a + t) % p]
        return x

    def _recompute_all(self):
        p = self.p
        for a in range(p):
            self.wval[a] = self._window_at(a)
        self.ccount = [0] * T
        for a in range(p):
            m = DELMASK[self.wval[a]]
            mm = m
            while mm:
                lsb = mm & (-mm)
                y = lsb.bit_length() - 1
                self.ccount[y] += 1
                mm ^= lsb

    def uncovered(self):
        return [y for y in range(T) if self.ccount[y] == 0]

    def n_covered(self):
        return sum(1 for y in range(T) if self.ccount[y] > 0)

    def set_window(self, a, x):
        """Force window starting at a to equal 8-bit value x; update incrementally."""
        p = self.p
        w = self.w
        xb = [(x >> (N - 1 - i)) & 1 for i in range(N)]
        # positions affected: a..a+N-1 (mod p). Windows overlapping these change.
        # Collect affected window starts: any start a' whose window [a',a'+N-1]
        # intersects [a, a+N-1] (mod p).
        affected = set()
        for t in range(N):
            pos = (a + t) % p
            for s in range(N):
                affected.add((pos - s) % p)
        # remove old contributions
        for a2 in affected:
            m = DELMASK[self.wval[a2]]
            mm = m
            while mm:
                lsb = mm & (-mm)
                y = lsb.bit_length() - 1
                self.ccount[y] -= 1
                mm ^= lsb
        # apply bit changes
        for t in range(N):
            w[(a + t) % p] = xb[t]
        # recompute affected window values and add new contributions
        for a2 in affected:
            self.wval[a2] = self._window_at(a2)
        for a2 in affected:
            m = DELMASK[self.wval[a2]]
            mm = m
            while mm:
                lsb = mm & (-mm)
                y = lsb.bit_length() - 1
                self.ccount[y] += 1
                mm ^= lsb

    def random_flip(self):
        i = self.rng.randrange(self.p)
        # flip bit i: affected windows are starts a with i in [a,a+N-1] mod p
        affected = set()
        for s in range(N):
            affected.add((i - s) % self.p)
        for a2 in affected:
            m = DELMASK[self.wval[a2]]
            mm = m
            while mm:
                lsb = mm & (-mm)
                y = lsb.bit_length() - 1
                self.ccount[y] -= 1
                mm ^= lsb
        self.w[i] ^= 1
        for a2 in affected:
            self.wval[a2] = self._window_at(a2)
        for a2 in affected:
            m = DELMASK[self.wval[a2]]
            mm = m
            while mm:
                lsb = mm & (-mm)
                y = lsb.bit_length() - 1
                self.ccount[y] += 1
                mm ^= lsb


def walksat(p, seed, max_steps=300000):
    rng = random.Random(seed)
    st = State(p, rng)
    best = st.n_covered()
    for step in range(max_steps):
        unc = st.uncovered()
        if not unc:
            return st, step, True
        if step % 40000 == 39999:
            # random restart perturbation
            for _ in range(p // 3):
                st.random_flip()
        y = unc[rng.randrange(len(unc))]
        x = SUP[y][rng.randrange(len(SUP[y]))]
        a = rng.randrange(p)
        if rng.random() < 0.85:
            st.set_window(a, x)       # focused: directly cover y
        else:
            st.random_flip()          # noise move
        c = st.n_covered()
        if c > best:
            best = c
    return st, max_steps, st.n_covered() == T


def main():
    p = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    seed0 = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    tries = int(sys.argv[3]) if len(sys.argv) > 3 else 20
    for t in range(tries):
        seed = seed0 + t
        st, steps, ok = walksat(p, seed)
        cov = st.n_covered()
        if ok:
            word = "".join(str(b) for b in st.w)
            # exact independent re-verification
            mask = 0
            for a in range(p):
                mask |= DELMASK[st._window_at(a)]
            assert mask == FULL, "re-verification failed!"
            print(f"FOUND p={p} seed={seed} steps={steps} word={word}", flush=True)
            return 0
        print(f"p={p} seed={seed} best_cov={cov}/{T}", flush=True)
    print(f"NOT_FOUND p={p}", flush=True)
    return 1


if __name__ == "__main__":
    sys.exit(main())
