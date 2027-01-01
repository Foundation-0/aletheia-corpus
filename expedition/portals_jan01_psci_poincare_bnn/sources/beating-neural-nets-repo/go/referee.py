"""Independent 361-bit positional superko, capture and area referee."""

COLS = "ABCDEFGHJKLMNOPQRST"
ALL = (1 << 361) - 1
LEFT = sum(1 << (19 * y) for y in range(19))
RIGHT = LEFT << 18
KOMI, LIMIT = 7.5, 1536


def vertex(a):
    return "pass" if a == 361 else f"{COLS[a % 19]}{19 - a // 19}"


def action(v):
    if v.lower() == "pass":
        return 361
    y = int(v[1:])
    if not 1 <= y <= 19:
        raise ValueError(v)
    return 19 * (19 - y) + COLS.index(v[0].upper())


def adjacent(m):
    return ALL & (m << 19 | m >> 19 | (m & ~RIGHT) << 1 | (m & ~LEFT) >> 1)


def flood(seed, allowed):
    while True:
        next_set = seed | (adjacent(seed) & allowed)
        if next_set == seed:
            return seed
        seed = next_set


class Board:
    def __init__(self):
        self.stones = (0, 0)
        self.history = {self.stones}
        self.passes = self.ply = 0

    def play(self, a):
        if (
            self.passes == 2
            or self.ply >= LIMIT
            or type(a) is not int
            or not 0 <= a <= 361
        ):
            raise ValueError(f"invalid move {a} at ply {self.ply}")
        if a == 361:
            self.passes += 1
        else:
            s, p = self.ply % 2, 1 << a
            us, them = self.stones[s], self.stones[1 - s]
            if p & (us | them):
                raise ValueError("occupied")
            us |= p
            hits = adjacent(p) & them
            while hits:
                group = flood(hits & -hits, them)
                if not adjacent(group) & ~(us | them):
                    them ^= group
                hits &= ~group
            if not adjacent(flood(p, us)) & ~(us | them):
                raise ValueError("suicide")
            after = (them, us) if s else (us, them)
            if after in self.history:
                raise ValueError("superko")
            self.stones = after
            self.history.add(after)
            self.passes = 0
        self.ply += 1

    def area(self):
        b, w = self.stones
        empty = ALL ^ b ^ w
        black, white = flood(b, empty), flood(w, empty)
        return (black & ~white).bit_count(), (white & ~black).bit_count()


def replay(moves):
    b = Board()
    for a in moves:
        b.play(a)
    if b.passes != 2:
        raise ValueError("game did not end by two passes")
    return b.area()
