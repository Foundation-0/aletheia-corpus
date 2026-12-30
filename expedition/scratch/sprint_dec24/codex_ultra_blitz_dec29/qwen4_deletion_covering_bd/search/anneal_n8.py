#!/usr/bin/env python3
"""Simulated-annealing local search (incremental) for an n=8 cyclic cover.

Single-bit-flip moves with Metropolis acceptance; incremental coverage
maintenance for speed; periodic targeted repair aimed at uncovered targets;
random restarts.  Re-verifies exactly before declaring FOUND.
"""
import random
import sys

N = 8
T = 1 << (N - 1)
FULL = (1 << T) - 1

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

# bit index (0=MSB) contributed by window-start offset t
def bits_of(x):
    return [(x >> (N - 1 - i)) & 1 for i in range(N)]


class State:
    def __init__(self, p, rng):
        self.p = p
        self.rng = rng
        self.w = [rng.randint(0, 1) for _ in range(p)]
        self.wval = [0] * p
        self.ccount = [0] * T
        self.cov = 0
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
        self.cov = 0
        for a in range(p):
            self._add_window(a, +1)

    def _add_window(self, a, delta):
        mm = DELMASK[self.wval[a]]
        cc = self.ccount
        while mm:
            lsb = mm & (-mm)
            y = lsb.bit_length() - 1
            old = cc[y]
            new = old + delta
            cc[y] = new
            if old == 0 and new > 0:
                self.cov += 1
            elif old > 0 and new == 0:
                self.cov -= 1
            mm ^= lsb

    def uncovered(self):
        return [y for y in range(T) if self.ccount[y] == 0]

    def n_covered(self):
        return self.cov

    def flip_bit(self, i):
        """Flip bit i; return delta in covered-count."""
        p = self.p
        affected = [(i - s) % p for s in range(N)]
        before = self.cov
        for a in affected:
            self._add_window(a, -1)
        self.w[i] ^= 1
        for a in affected:
            self.wval[a] = self._window_at(a)
        for a in affected:
            self._add_window(a, +1)
        return self.cov - before

    def force_window(self, a, x):
        """Set window at a to value x (may flip several bits)."""
        p = self.p
        xb = bits_of(x)
        pos_set = [(a + t) % p for t in range(N)]
        affected = set()
        for pos in pos_set:
            for s in range(N):
                affected.add((pos - s) % p)
        affected = list(affected)
        for a2 in affected:
            self._add_window(a2, -1)
        for t in range(N):
            self.w[(a + t) % p] = xb[t]
        for a2 in affected:
            self.wval[a2] = self._window_at(a2)
        for a2 in affected:
            self._add_window(a2, +1)


def anneal(p, seed, max_steps=400000):
    rng = random.Random(seed)
    st = State(p, rng)
    cur = st.n_covered()
    best = cur
    best_w = list(st.w)
    for step in range(max_steps):
        if cur == T:
            return st, step, True, best
        frac = step / max_steps
        temp = 2.5 * (1.0 - frac) + 0.03
        r = rng.random()
        if r < 0.80:
            i = rng.randrange(p)
            old = st.w[i]
            d = st.flip_bit(i)
            new = cur + d
            if new >= cur or rng.random() < pow(2.718281828, (new - cur) / temp):
                cur = new
            else:
                st.flip_bit(i)  # revert
        else:
            # targeted repair: cover a random uncovered target
            unc = st.uncovered()
            if unc:
                y = unc[rng.randrange(len(unc))]
                x = SUP[y][rng.randrange(len(SUP[y]))]
                a = rng.randrange(p)
                snapshot = list(st.w)
                old_cur = cur
                st.force_window(a, x)
                new = st.n_covered()
                if new >= cur or rng.random() < pow(2.718281828, (new - cur) / temp):
                    cur = new
                else:
                    # revert
                    st.w = snapshot
                    st._recompute_all()
                    cur = old_cur
        if cur > best:
            best = cur
            best_w = list(st.w)
        if step % 60000 == 59999 and best < T:
            # restart from best with perturbation
            st.w = list(best_w)
            for _ in range(max(1, p // 4)):
                st.flip_bit(rng.randrange(p))
            st._recompute_all()
            cur = st.n_covered()
    # final: return best found
    st.w = list(best_w)
    st._recompute_all()
    return st, max_steps, st.n_covered() == T, best


def main():
    p = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    seed0 = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    tries = int(sys.argv[3]) if len(sys.argv) > 3 else 10
    for t in range(tries):
        seed = seed0 + t
        st, steps, ok, best = anneal(p, seed)
        cov = st.n_covered()
        if ok and cov == T:
            word = "".join(str(b) for b in st.w)
            mask = 0
            for a in range(p):
                mask |= DELMASK[st._window_at(a)]
            assert mask == FULL, "re-verification failed!"
            print(f"FOUND p={p} seed={seed} steps={steps} word={word}", flush=True)
            return 0
        print(f"p={p} seed={seed} best={best} final={cov}/{T}", flush=True)
    print(f"NOT_FOUND p={p}", flush=True)
    return 1


if __name__ == "__main__":
    sys.exit(main())
