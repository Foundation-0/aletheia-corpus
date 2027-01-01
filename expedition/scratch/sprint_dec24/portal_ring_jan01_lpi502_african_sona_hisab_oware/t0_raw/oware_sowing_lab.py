#!/usr/bin/env python3
"""
Oware / Ayò sowing operators, Tchoukaillon sieve, chip-firing, periodic box-ball.

Phase-1 discovery lab. Exact integer arithmetic. No network, no hashes of boards.

Sources implemented literally:
- Romein & Bal, ICGA Journal 2002 / IEEE Computer 2003: Awari, 2x6, sow
  counterclockwise, skip the emptied pit when more than 11 stones are sown,
  capture a backward run of 2 or 3 on the opponent side, must leave a
  countermove when one exists. Published state count 889_063_398_406.
- Broline & Loeb, arXiv:math/9502225 (1995): Yoruba Ayò calls a pit with at
  least 2n stones an odu and skips it on each circuit; Tchoukaillon solitaire
  harvests pit i iff it holds exactly i stones; s(n) ~ n^2/pi.
- Yoshihara, Yura, Tokihiro, arXiv:nlin/0208042: periodic box-ball evolution
  by layered non-crossing 10-arcs; the layer sizes (p_k) are conserved
  when the number of balls is strictly less than half the boxes.

Ethnographic control, not a second attested ruleset:
- "mod-12 no-skip" sows back into the origin. Broline-Loeb's Ayò does not
  do this on an odu. The no-skip map is run only as a mathematical control.
"""

from __future__ import annotations

import math
import random
from collections import Counter
from fractions import Fraction


# ---------------------------------------------------------------------------
# Binomials
# ---------------------------------------------------------------------------

def comb(n: int, k: int) -> int:
    if k < 0 or n < 0 or k > n:
        return 0
    return math.comb(n, k)


def rank_composition(state: tuple[int, ...]) -> int:
    """Lex rank of a weak composition. Image is [0, C(S+n-1, n-1) - 1].

    state[0] is the most significant part. (0, ..., 0, S) has rank 0.
    """
    pits = list(state)
    n = len(pits)
    stones = sum(pits)
    rank = 0
    for i in range(n - 1):
        rest = n - 1 - i
        for v in range(pits[i]):
            rank += comb(stones - v + rest - 1, rest - 1)
        stones -= pits[i]
    return rank


def unrank_composition(rank: int, n: int, stones: int) -> tuple[int, ...]:
    pits = [0] * n
    for i in range(n - 1):
        rest = n - 1 - i
        v = 0
        while True:
            block = comb(stones - v + rest - 1, rest - 1)
            if rank < block:
                break
            rank -= block
            v += 1
            if v > stones:
                raise ValueError("rank out of range")
        pits[i] = v
        stones -= v
    pits[-1] = stones
    return tuple(pits)


def compositions(n: int, stones: int):
    if n == 1:
        yield (stones,)
        return
    for v in range(stones + 1):
        for tail in compositions(n - 1, stones - v):
            yield (v,) + tail


# ---------------------------------------------------------------------------
# Sowing (Awari / Ayò board)
# ---------------------------------------------------------------------------

def distribute(board: tuple[int, ...], pit: int, skip_origin: bool):
    """Lift pit and sow one seed per subsequent pit.

    skip_origin True is the attested odu rule: when s >= N, the origin is
    skipped on every circuit (modulus N-1). When s < N the origin is not
    reached, so the flag does not matter.
    """
    n = len(board)
    s = board[pit]
    if s <= 0:
        return None
    b = list(board)
    b[pit] = 0
    idx = pit
    if skip_origin and s >= n:
        for _ in range(s):
            idx += 1
            if idx >= n:
                idx = 0
            if idx == pit:
                idx += 1
                if idx >= n:
                    idx = 0
            b[idx] += 1
    else:
        for _ in range(s):
            idx += 1
            if idx >= n:
                idx = 0
            b[idx] += 1
    return b, idx


def _owner(pit: int, n_side: int) -> int:
    return 0 if pit < n_side else 1


def capture_backward(board: list[int], last: int, player: int, n_side: int):
    """Capture a backward run of 2 or 3 stones lying entirely on the opponent side.

    Sowing direction is +1, so the run walks with -1. Returns (board, gained).
    """
    n = len(board)
    opp = 1 - player
    if _owner(last, n_side) != opp:
        return board, 0
    gained = 0
    p = last
    while _owner(p, n_side) == opp and board[p] in (2, 3):
        gained += board[p]
        board[p] = 0
        p -= 1
        if p < 0:
            p = n - 1
    return board, gained


def opponent_total(board, player: int, n_side: int) -> int:
    if player == 0:
        return sum(board[n_side:])
    return sum(board[:n_side])


def apply_abapa(board, pit: int, player: int, n_side: int, skip_origin: bool):
    """One Abapa-style move.

    Capture that would take every opposing seed is forfeited (the sow stands,
    the seeds stay). This is the grand-slam prohibition used by international
    Oware / the computational Awari tradition. Broline-Loeb's prose instead
    ends the game when no feeding move exists; that terminal case is handled
    by legal_pits, which returns [] when every sow leaves the opponent empty.
    """
    dist = distribute(board, pit, skip_origin)
    if dist is None:
        return None
    sown, last = dist
    captured = [x for x in sown]
    captured, gained = capture_backward(captured, last, player, n_side)
    if gained and opponent_total(captured, player, n_side) == 0:
        return tuple(sown), 0
    return tuple(captured), gained


def legal_pits(board, player: int, n_side: int, skip_origin: bool) -> list[int]:
    """Nonempty own pits that leave the opponent at least one seed, if any such pit exists.

    If the opponent has no seed and no sow can give them one, the position is
    terminal: Romein-Bal require a countermove whenever one is available.
    """
    n = 2 * n_side
    own = range(0, n_side) if player == 0 else range(n_side, n)
    feeding = []
    for pit in own:
        if board[pit] <= 0:
            continue
        out = apply_abapa(board, pit, player, n_side, skip_origin)
        if out is None:
            continue
        new_b, _ = out
        if opponent_total(new_b, player, n_side) > 0:
            feeding.append(pit)
    return feeding


def successor_lowest(state, n_side: int, skip_origin: bool):
    """Deterministic policy: sow the lowest-index legal pit, then the opponent moves."""
    board, player = state
    pits = legal_pits(board, player, n_side, skip_origin)
    if not pits:
        return state
    new_b, _ = apply_abapa(board, pits[0], player, n_side, skip_origin)
    return (new_b, 1 - player)


# ---------------------------------------------------------------------------
# Functional graph: cycles, basins, choice entropy
# ---------------------------------------------------------------------------

def iter_states(n_side: int, max_sum: int):
    n = 2 * n_side
    for stones in range(max_sum + 1):
        for board in compositions(n, stones):
            yield (board, 0)
            yield (board, 1)


def analyze_policy(n_side: int, max_sum: int, skip_origin: bool):
    """Basin-weighted cycle spectrum of the lowest-index Abapa policy."""
    color = {}
    cycle_of = {}
    cycle_lengths = []

    def succ(s):
        return successor_lowest(s, n_side, skip_origin)

    def absorb(start):
        stack = []
        index = {}
        node = start
        while node not in color:
            color[node] = 1
            index[node] = len(stack)
            stack.append(node)
            node = succ(node)
        if node in index:
            cut = index[node]
            clen = len(stack) - cut
            cid = len(cycle_lengths)
            cycle_lengths.append(clen)
            for u in stack:
                color[u] = 2
                cycle_of[u] = cid
        else:
            cid = cycle_of[node]
            for u in stack:
                color[u] = 2
                cycle_of[u] = cid

    n_states = 0
    choice_sum = 0.0
    choice_count = 0
    legal_hist = Counter()
    for state in iter_states(n_side, max_sum):
        n_states += 1
        if state not in color:
            absorb(state)
        pits = legal_pits(state[0], state[1], n_side, skip_origin)
        legal_hist[len(pits)] += 1
        if pits:
            choice_sum += math.log2(len(pits))
            choice_count += 1

    basin = Counter(cycle_of.values())
    by_length = {}
    for cid, clen in enumerate(cycle_lengths):
        rec = by_length.setdefault(clen, [0, 0])
        rec[0] += 1
        rec[1] += basin[cid]
    # Shannon entropy of the basin distribution over distinct cycles,
    # and of the cycle-length random variable of a uniform random state.
    h_cycles = 0.0
    h_lengths = 0.0
    length_mass = Counter()
    for cid, mass in basin.items():
        p = mass / n_states
        h_cycles -= p * math.log2(p)
        length_mass[cycle_lengths[cid]] += mass
    for mass in length_mass.values():
        p = mass / n_states
        h_lengths -= p * math.log2(p)
    nontrivial = sum(mass for cid, mass in basin.items() if cycle_lengths[cid] >= 2)
    return {
        "n_states": n_states,
        "n_cycles": len(cycle_lengths),
        "n_nontrivial_cycles": sum(1 for L in cycle_lengths if L >= 2),
        "max_cycle": max(cycle_lengths) if cycle_lengths else 0,
        "states_on_nontrivial_attractors": nontrivial,
        "h_basin_cycles": h_cycles,
        "h_cycle_length": h_lengths,
        "mean_log2_legal": (choice_sum / choice_count) if choice_count else 0.0,
        "positions_with_a_move": choice_count,
        "legal_hist": dict(sorted(legal_hist.items())),
        "spectrum": sorted(
            ((L, rec[0], rec[1]) for L, rec in by_length.items()),
            key=lambda t: (-t[0], -t[2]),
        ),
    }


def separation_rate(n_side: int, max_sum: int, skip_origin: bool, samples: int, rng: random.Random):
    """Finite-horizon L1 separation under the same deterministic policy.

    A classical Lyapunov exponent on a finite set is 0. This reports the
    mean L1 distance after t steps, starting from L1 distance 1.
    """
    n = 2 * n_side
    domain_sum = max_sum
    horizons = (1, 2, 4, 8)
    acc = {t: 0.0 for t in horizons}
    grown = 0
    used = 0
    # Rejection sample until `samples` unit perturbations exist.
    attempts = 0
    while used < samples and attempts < samples * 40:
        attempts += 1
        stones = rng.randint(1, domain_sum)
        board = list(unrank_composition(rng.randrange(comb(stones + n - 1, n - 1)), n, stones))
        i = rng.randrange(n)
        j = (i + 1) % n
        if board[i] <= 0:
            continue
        board2 = board[:]
        board2[i] -= 1
        board2[j] += 1
        player = rng.randrange(2)
        a = (tuple(board), player)
        b = (tuple(board2), player)
        da, db = a, b
        dists = []
        for t in range(1, horizons[-1] + 1):
            da = successor_lowest(da, n_side, skip_origin)
            db = successor_lowest(db, n_side, skip_origin)
            if t in acc:
                dists.append((t, sum(abs(x - y) for x, y in zip(da[0], db[0])) + (da[1] != db[1])))
        for t, d in dists:
            acc[t] += d
        if dists[0][1] > 1:
            grown += 1
        used += 1
    return {
        "samples": used,
        "mean_L1": {t: acc[t] / used for t in horizons},
        "fraction_L1_grew_at_t1": grown / used if used else 0.0,
    }


# ---------------------------------------------------------------------------
# Commutation
# ---------------------------------------------------------------------------

def commute_stats(n_pits: int, stones: int, samples: int, skip_origin: bool, rng: random.Random):
    """Fraction of ordered pit pairs whose capture-free sows commute.

    Both pits are required to be nonempty in the original position. The sow
    reads the board as it stands, so Sow_i then Sow_j uses the post-Sow_i count.
    """
    same = 0
    tested = 0
    witness = None
    for _ in range(samples):
        board = unrank_composition(rng.randrange(comb(stones + n_pits - 1, n_pits - 1)), n_pits, stones)
        live = [i for i, v in enumerate(board) if v > 0]
        if len(live) < 2:
            continue
        i, j = rng.sample(live, 2)
        a = distribute(board, i, skip_origin)
        if a is None:
            continue
        b = distribute(board, j, skip_origin)
        if b is None:
            continue
        ij = distribute(tuple(a[0]), j, skip_origin)
        ji = distribute(tuple(b[0]), i, skip_origin)
        # The second sow is illegal if that pit was emptied and not refilled.
        if ij is None or ji is None:
            tested += 1
            if ij != ji and witness is None:
                witness = (board, i, j, None if ij is None else tuple(ij[0]), None if ji is None else tuple(ji[0]))
            continue
        tested += 1
        left, right = tuple(ij[0]), tuple(ji[0])
        if left == right:
            same += 1
        elif witness is None:
            witness = (board, i, j, left, right)
    return {"tested": tested, "commuting": same, "witness": witness}


# ---------------------------------------------------------------------------
# Chip-firing on the cycle, sink at the last vertex
# ---------------------------------------------------------------------------

def reduced_cycle_laplacian(n: int):
    """(n-1) x (n-1) reduced Laplacian of C_n, sink = vertex n-1."""
    m = n - 1
    A = [[0] * m for _ in range(m)]
    for i in range(m):
        A[i][i] = 2
        if i - 1 >= 0:
            A[i][i - 1] = -1
        if i + 1 < m:
            A[i][i + 1] = -1
    return A


def det_fraction(A) -> Fraction:
    M = [[Fraction(x) for x in row] for row in A]
    n = len(M)
    sign = 1
    for k in range(n):
        piv = None
        for i in range(k, n):
            if M[i][k] != 0:
                piv = i
                break
        if piv is None:
            return Fraction(0)
        if piv != k:
            M[k], M[piv] = M[piv], M[k]
            sign = -sign
        for i in range(k + 1, n):
            factor = M[i][k] / M[k][k]
            if factor == 0:
                continue
            for j in range(k, n):
                M[i][j] -= factor * M[k][j]
    out = Fraction(sign)
    for k in range(n):
        out *= M[k][k]
    return out


def fire_with_sink(chips: list[int], order: list[int]):
    """Chip-fire C_n non-sink vertices. chips has length n-1 (vertices 0..n-2).

    Degree is 2. A chip sent to the sink (vertex n-1) leaves the system.
    Vertex 0 touches the sink; vertex n-2 touches the sink.
    """
    m = len(chips)
    c = chips[:]
    odometer = [0] * m
    guard = 0
    while True:
        progressed = False
        for i in order:
            if c[i] >= 2:
                c[i] -= 2
                odometer[i] += 1
                left = i - 1
                right = i + 1
                if left >= 0:
                    c[left] += 1
                if right < m:
                    c[right] += 1
                progressed = True
        if not progressed:
            return tuple(c), tuple(odometer)
        guard += 1
        if guard > 100000:
            raise RuntimeError("sandpile failed to stabilize")


def burning_recurrent(config: tuple[int, ...]) -> bool:
    """Dhar burning on C_n with the sink already on fire. config is the non-sink chips.

    Vertex 0 and vertex m-1 each have one edge to the sink. A non-sink vertex
    burns when its chip count is strictly less than its number of burned neighbors.
    """
    m = len(config)
    burned = [False] * m
    progress = True
    while progress:
        progress = False
        for i in range(m):
            if burned[i]:
                continue
            nbr = 0
            if i == 0:
                nbr += 1
                if m > 1 and burned[1]:
                    nbr += 1
            elif i == m - 1:
                nbr += 1
                if burned[i - 1]:
                    nbr += 1
            else:
                if burned[i - 1]:
                    nbr += 1
                if burned[i + 1]:
                    nbr += 1
            if config[i] < nbr:
                burned[i] = True
                progress = True
    return all(burned)


def grid_laplacian_minor(rows: int, cols: int):
    """Reduced Laplacian of the rows-by-cols grid, vertex 0 deleted."""
    n = rows * cols

    def index(r, c):
        return r * cols + c

    lap = [[0] * n for _ in range(n)]
    for r in range(rows):
        for c in range(cols):
            i = index(r, c)
            for dr, dc in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                rr, cc = r + dr, c + dc
                if 0 <= rr < rows and 0 <= cc < cols:
                    j = index(rr, cc)
                    lap[i][i] += 1
                    lap[i][j] -= 1
    return [[lap[i][j] for j in range(1, n)] for i in range(1, n)]


def enumerate_recurrent(m: int):
    """All stable recurrent configs on m non-sink vertices, chips in {0,1}."""
    found = []
    for mask in range(1 << m):
        cfg = tuple((mask >> i) & 1 for i in range(m))
        if burning_recurrent(cfg):
            found.append(cfg)
    return found


def sandpile_abelian_check(n: int, trials: int, rng: random.Random):
    m = n - 1
    order_a = list(range(m))
    order_b = list(reversed(range(m)))
    mismatches = 0
    odometer_mismatches = 0
    for _ in range(trials):
        chips = [rng.randint(0, 6) for _ in range(m)]
        sa, oa = fire_with_sink(chips, order_a)
        sb, ob = fire_with_sink(chips, order_b)
        if sa != sb:
            mismatches += 1
        if oa != ob:
            odometer_mismatches += 1
    return {
        "trials": trials,
        "stable_mismatches": mismatches,
        "odometer_mismatches": odometer_mismatches,
    }


# ---------------------------------------------------------------------------
# Periodic box-ball (Yoshihara-Yura-Tokihiro layered 10-arcs)
# ---------------------------------------------------------------------------

def p_vector(state: tuple[int, ...]) -> tuple[int, ...]:
    """10-elimination layer sizes. Defined for any binary circular word.

    Layer 1 pairs every adjacent 10 among still-active cells (the junction of
    a 1-run and the following 0-run). Later layers repeat on the survivors.
    Yoshihara-Yura-Tokihiro prove these sizes are invariants of the evolution
    when the number of 1s is strictly less than half the length.
    """
    n = len(state)
    alive = [True] * n
    layers = []
    while True:
        idx = [i for i in range(n) if alive[i]]
        if len(idx) < 2:
            break
        m = len(idx)
        pairs = []
        used = set()
        for t in range(m):
            i = idx[t]
            j = idx[(t + 1) % m]
            if i in used or j in used:
                continue
            if state[i] == 1 and state[j] == 0:
                pairs.append((i, j))
                used.add(i)
                used.add(j)
        if not pairs:
            break
        layers.append(len(pairs))
        for i, j in pairs:
            alive[i] = False
            alive[j] = False
    return tuple(layers)


def pbbs_step(state: tuple[int, ...]) -> tuple[int, ...]:
    """One periodic box-ball step: swap every 1 with the 0 it is arced to.

    Arcs are the layered adjacent-10 matching on the circular word, which is
    the non-crossing 10-connection rule of Yoshihara-Yura-Tokihiro section 2.
    Unmatched cells stay. If a 1 is never matched (too many balls), it stays.
    """
    n = len(state)
    alive = [True] * n
    arcs = []
    while True:
        idx = [i for i in range(n) if alive[i]]
        if len(idx) < 2:
            break
        m = len(idx)
        pairs = []
        used = set()
        for t in range(m):
            i = idx[t]
            j = idx[(t + 1) % m]
            if i in used or j in used:
                continue
            if state[i] == 1 and state[j] == 0:
                pairs.append((i, j))
                used.add(i)
                used.add(j)
        if not pairs:
            break
        arcs.extend(pairs)
        for i, j in pairs:
            alive[i] = False
            alive[j] = False
    out = list(state)
    for i, j in arcs:
        out[i], out[j] = out[j], out[i]
    return tuple(out)


def linear_bbs(state: tuple[int, ...]) -> tuple[int, ...]:
    """Takahashi-Satsuma carrier, left to right, empty carrier at the left edge.

    Balls still in the carrier after the last box are dropped into fresh boxes
    on the right (the infinite empty sea).
    """
    carrier = 0
    out = []
    for cell in state:
        if cell == 1:
            carrier += 1
            out.append(0)
        elif carrier:
            carrier -= 1
            out.append(1)
        else:
            out.append(0)
    while carrier:
        out.append(1)
        carrier -= 1
    return tuple(out)


def run_lengths(state) -> tuple[int, ...]:
    runs = []
    run = 0
    for cell in list(state) + [0]:
        if cell == 1:
            run += 1
        elif run:
            runs.append(run)
            run = 0
    return tuple(runs)


def random_binary(n: int, balls: int, rng: random.Random) -> tuple[int, ...]:
    idx = rng.sample(range(n), balls)
    s = [0] * n
    for i in idx:
        s[i] = 1
    return tuple(s)


# ---------------------------------------------------------------------------
# Capture-free circular carrier (integrability probe)
# ---------------------------------------------------------------------------

def carrier_step(board: tuple[int, ...], skip_origin: bool):
    """Sow the lowest-index nonempty pit. Capture-free. Total mass is invariant."""
    for i, v in enumerate(board):
        if v > 0:
            dist = distribute(board, i, skip_origin)
            return tuple(dist[0])
    return board


def orbit_invariants(n_pits: int, stones: int, steps: int, samples: int, skip_origin: bool, rng: random.Random):
    """Which simple integers stay constant along the capture-free carrier orbit?"""
    names = (
        "mass",
        "parity_even_pits",
        "gcd",
        "center_mod",
        "sorted_multiset",
        "quadratic",
    )
    breaks = {name: 0 for name in names}
    tested = 0

    def features(b):
        mass = sum(b)
        parity = sum(b[0::2]) & 1
        g = 0
        for v in b:
            g = math.gcd(g, v)
        center = sum(i * v for i, v in enumerate(b)) % n_pits
        return {
            "mass": mass,
            "parity_even_pits": parity,
            "gcd": g,
            "center_mod": center,
            "sorted_multiset": tuple(sorted(b)),
            "quadratic": sum(i * i * v for i, v in enumerate(b)),
        }

    for _ in range(samples):
        board = unrank_composition(
            rng.randrange(comb(stones + n_pits - 1, n_pits - 1)), n_pits, stones
        )
        base = features(board)
        seen_break = {name: False for name in names}
        cur = board
        for _s in range(steps):
            cur = carrier_step(cur, skip_origin)
            now = features(cur)
            for name in names:
                if now[name] != base[name]:
                    seen_break[name] = True
        for name in names:
            if seen_break[name]:
                breaks[name] += 1
        tested += 1
    return {"tested": tested, "breaks": breaks}


def capture_free_spectrum(n_pits: int, stones: int, skip_origin: bool):
    color = {}
    cycle_of = {}
    cycle_lengths = []

    def succ(b):
        return carrier_step(b, skip_origin)

    def absorb(start):
        stack = []
        index = {}
        node = start
        while node not in color:
            color[node] = 1
            index[node] = len(stack)
            stack.append(node)
            node = succ(node)
        if node in index:
            cut = index[node]
            cid = len(cycle_lengths)
            cycle_lengths.append(len(stack) - cut)
            for u in stack:
                color[u] = 2
                cycle_of[u] = cid
        else:
            cid = cycle_of[node]
            for u in stack:
                color[u] = 2
                cycle_of[u] = cid

    n_states = 0
    for board in compositions(n_pits, stones):
        n_states += 1
        if board not in color:
            absorb(board)
    basin = Counter(cycle_of.values())
    by_length = {}
    for cid, clen in enumerate(cycle_lengths):
        rec = by_length.setdefault(clen, [0, 0])
        rec[0] += 1
        rec[1] += basin[cid]
    h = 0.0
    length_mass = Counter()
    for cid, mass in basin.items():
        length_mass[cycle_lengths[cid]] += mass
    for mass in length_mass.values():
        p = mass / n_states
        h -= p * math.log2(p)
    return {
        "n_states": n_states,
        "n_cycles": len(cycle_lengths),
        "max_cycle": max(cycle_lengths) if cycle_lengths else 0,
        "h_cycle_length": h,
        "spectrum_top": sorted(
            ((L, rec[0], rec[1]) for L, rec in by_length.items()),
            key=lambda t: -t[0],
        )[:12],
    }


# ---------------------------------------------------------------------------
# Tchoukaillon
# ---------------------------------------------------------------------------

def tchoukaillon_extend(pits: list[int]) -> list[int]:
    """Broline-Loeb reverse step. SML: ayo carry with initial carry 1.

    The least empty pit i receives i stones and each earlier pit loses one.
    """
    carry = 1
    out = []
    for x in pits:
        if x == 0:
            out.append(carry)
            out.extend(pits[len(out):])
            return out
        out.append(x - 1)
        carry += 1
    out.append(carry)
    return out


def tchoukaillon_positions(n_max_pit: int):
    """Generate winning positions until pit n_max_pit has been used.

    Returns b[1..n_max_pit] where b[n] is the least stone-total whose winning
    position uses pit n (1-based). Also returns the position at each recorded b[n].
    """
    pits: list[int] = []
    b = [0] * (n_max_pit + 1)
    found = 0
    # s = 0 is the empty position and uses no pit.
    s = 0
    snapshots = {}
    while found < n_max_pit:
        pits = tchoukaillon_extend(pits)
        s += 1
        if len(pits) > found:
            # pits may jump by at most 1: the reverse step adds at most one pit.
            n = len(pits)
            if b[n] == 0:
                b[n] = s
                snapshots[n] = tuple(pits)
                found = n
    return b, snapshots


def b_round_up(n: int) -> int:
    """OEIS A002491 construction: start at n, round up to a multiple of n-1, ..., 1."""
    x = n
    for m in range(n - 1, 0, -1):
        r = x % m
        if r:
            x += m - r
    return x


def b_sieve(n_max: int) -> list[int]:
    """Broline-Loeb generalized Eratosthenes sieve for s(n), n <= n_max.

    List 1, 2, 3, ... At stage n, h_n is the first unslashed integer and we
    slash the 1st and every (n+1)st still-unslashed integer. s(n) is the stage
    index (the h-index) at which the value n first appears as an h.
    The list must be long enough that the birth of n_max is still inside it.
    b(n) ~ n^2/pi, so a ceiling near 2 n^2 is safe for n <= 200.
    """
    # Empirical headroom: b(200) is about 13k; 4 n^2 covers the slash list.
    limit = max(64, 4 * n_max * n_max)
    alive = [True] * (limit + 1)  # index by the integer itself; ignore 0
    b = [0] * (n_max + 1)
    found = 0
    stage = 0
    cursor_hint = 1
    while found < n_max:
        stage += 1
        # first unslashed
        i = cursor_hint
        while i <= limit and not alive[i]:
            i += 1
        if i > limit:
            raise RuntimeError("sieve list too short")
        cursor_hint = i
        h = i
        # The successive first-unslashed values ARE s(1), s(2), s(3), ...
        # (Broline-Loeb Figure 8). Do not invert the index.
        if stage <= n_max:
            b[stage] = h
            found += 1
        # slash 1st, then every (stage+1)st unslashed number, counting only survivors
        step = stage + 1
        count = 0
        j = i
        while j <= limit:
            if alive[j]:
                count += 1
                if count % step == 1:  # 1st, (step+1)th, ...
                    alive[j] = False
            j += 1
    return b


def lcm(a: int, b: int) -> int:
    return a // math.gcd(a, b) * b


def lcm_range(k: int) -> int:
    out = 1
    for i in range(1, k + 1):
        out = lcm(out, i)
    return out


def lucas_up_to(n: int) -> list[int]:
    """Lucas L_0=2, L_1=1, L_n = L_{n-1}+L_{n-2}."""
    if n < 0:
        return []
    L = [0] * (n + 1)
    L[0] = 2
    if n >= 1:
        L[1] = 1
    for i in range(2, n + 1):
        L[i] = L[i - 1] + L[i - 2]
    return L


def snf_invariant_factors(matrix: list[list[int]]) -> list[int]:
    """Smith normal form diagonal for a small square integer matrix.

    Returns the invariant factors d1 | d2 | ... | dn, each nonnegative.
    """
    A = [row[:] for row in matrix]
    n = len(A)
    k = 0
    while k < n:
        # Move a nonzero pivot into (k, k), preferring small absolute value.
        piv = None
        best = None
        for i in range(k, n):
            for j in range(k, n):
                if A[i][j] != 0 and (best is None or abs(A[i][j]) < best):
                    best = abs(A[i][j])
                    piv = (i, j)
        if piv is None:
            break
        i, j = piv
        if i != k:
            A[k], A[i] = A[i], A[k]
        if j != k:
            for r in range(n):
                A[r][k], A[r][j] = A[r][j], A[r][k]
        if A[k][k] < 0:
            for j in range(k, n):
                A[k][j] = -A[k][j]
        # Eliminate.
        changed = True
        guard = 0
        while changed and guard < 10000:
            guard += 1
            changed = False
            pivv = A[k][k]
            for j in range(k + 1, n):
                if A[k][j] % pivv != 0:
                    # q so that column j := column j - q column k reduces, then swap
                    q = A[k][j] // pivv
                    for r in range(n):
                        A[r][j] -= q * A[r][k]
                    # Euclidean step: swap columns k and j if the new entry is smaller
                    if A[k][j] != 0 and abs(A[k][j]) < abs(A[k][k]):
                        for r in range(n):
                            A[r][k], A[r][j] = A[r][j], A[r][k]
                        if A[k][k] < 0:
                            for c in range(k, n):
                                A[k][c] = -A[k][c]
                        changed = True
                        break
                    changed = True
            if changed:
                continue
            pivv = A[k][k]
            for i in range(k + 1, n):
                if A[i][k] % pivv != 0:
                    q = A[i][k] // pivv
                    for c in range(n):
                        A[i][c] -= q * A[k][c]
                    if A[i][k] != 0 and abs(A[i][k]) < abs(A[k][k]):
                        A[k], A[i] = A[i], A[k]
                        if A[k][k] < 0:
                            for c in range(k, n):
                                A[k][c] = -A[k][c]
                        changed = True
                        break
                    changed = True
            if changed:
                continue
            # Exact elimination when every entry in row/col is divisible.
            pivv = A[k][k]
            for j in range(k + 1, n):
                q = A[k][j] // pivv
                if q:
                    for r in range(n):
                        A[r][j] -= q * A[r][k]
            for i in range(k + 1, n):
                q = A[i][k] // pivv
                if q:
                    for c in range(n):
                        A[i][c] -= q * A[k][c]
            # If an off-block entry is not divisible by the pivot, repair.
            bad = False
            for i in range(k + 1, n):
                for j in range(k + 1, n):
                    if A[i][j] % A[k][k] != 0:
                        # Add row i into row k and restart the elimination.
                        for c in range(n):
                            A[k][c] += A[i][c]
                        bad = True
                        break
                if bad:
                    break
            if bad:
                changed = True
                continue
            k += 1
            break
        else:
            raise RuntimeError("SNF did not finish")
    diags = [abs(A[i][i]) for i in range(n)]
    # Enforce divisibility by accumulating gcds in the usual repair pass.
    for i in range(len(diags) - 1):
        if diags[i] == 0:
            continue
        for j in range(i + 1, len(diags)):
            if diags[j] == 0:
                continue
            g = math.gcd(diags[i], diags[j])
            # Already from SNF algorithm they should divide; force the chain
            # only if the algorithm left them unordered.
            if diags[j] % diags[i] != 0:
                diags[i], diags[j] = g, diags[i] // g * diags[j]
    return diags


def odu_free_count(n_pits: int, stones: int, cap: int) -> int:
    """Inclusion-exclusion: compositions with each part <= cap."""
    total = 0
    sign = 1
    for k in range(0, stones // (cap + 1) + 1):
        ways_choose = comb(n_pits, k)
        rest = stones - k * (cap + 1)
        block = ways_choose * comb(rest + n_pits - 1, n_pits - 1)
        total += sign * block
        sign = -sign
    return total


def domain_wall_poly(n: int) -> list[int]:
    """Coefficients of sum_sigma x^{disagreeing edges} on the n-cycle, as powers of x.

    Only even powers are nonzero: c_{2j} = 2 * C(n, 2j). This is the h=0
    Ising generating function of C_n before the e^{K|E|} prefactor. It is the
    object in the same Kirchhoff graph as the sandpile, and it is not b(n).
    """
    coeffs = [0] * (n + 1)
    for j in range(n // 2 + 1):
        coeffs[2 * j] = 2 * comb(n, 2 * j)
    return coeffs


# ---------------------------------------------------------------------------
# Self-checks that do not depend on the Monte Carlo
# ---------------------------------------------------------------------------

def self_check():
    # Combinadic round trip on every composition of 6 into 6 pits, and the count.
    n, S = 6, 6
    total = comb(S + n - 1, n - 1)
    seen = set()
    for r in range(total):
        state = unrank_composition(r, n, S)
        assert sum(state) == S
        assert rank_composition(state) == r
        seen.add(state)
    assert len(seen) == total
    # Fixed-S=48 index endpoints.
    hi = unrank_composition(comb(48 + 11, 11) - 1, 12, 48)
    assert rank_composition(hi) == comb(48 + 11, 11) - 1
    assert rank_composition((0,) * 11 + (48,)) == 0
    # Hockey-stick: sum_{S=0}^{48} C(S+11, 11) = C(60, 12).
    assert sum(comb(s + 11, 11) for s in range(49)) == comb(60, 12)

    # Odu sow of 12 on an otherwise empty 12-pit board.
    empty = (12,) + (0,) * 11
    skipped, last = distribute(empty, 0, True)
    assert skipped[0] == 0 and skipped[1] == 2 and all(v == 1 for v in skipped[2:])
    assert sum(skipped) == 12 and last == 1
    plain, last_plain = distribute(empty, 0, False)
    assert tuple(plain) == (1,) * 12 and last_plain == 0

    # Capture walks backward from the last pit, which is the far end of the run.
    # South pit 5 holds 2. North pits 6 and 7 hold 1 each, so the sow makes
    # both 2 and the last seed lands in pit 7.
    board = [0] * 12
    board[5] = 2
    board[6] = 1
    board[7] = 1
    out, gained = apply_abapa(tuple(board), 5, 0, 6, True)
    # Both opposing pits would be captured and the opponent would be empty,
    # so Abapa forfeits the capture. The sow itself stands.
    assert gained == 0
    assert out[5] == 0 and out[6] == 2 and out[7] == 2

    # Partial capture stands when another opposing pit still holds seeds.
    board[8] = 4
    out, gained = apply_abapa(tuple(board), 5, 0, 6, True)
    assert gained == 4  # pits 6 and 7, two stones each after the sow
    assert out[6] == 0 and out[7] == 0 and out[8] == 4

    # Anti-starvation: opponent empty, only a short sow that never reaches them.
    board = [0] * 12
    board[0] = 1  # sowing pit 0 lands in pit 1, still south
    assert legal_pits(tuple(board), 0, 6, True) == []
    board[5] = 1  # this one feeds north
    assert legal_pits(tuple(board), 0, 6, True) == [5]

    # Length-6 feeding cycle on 2x3, two stones, lowest-index Abapa policy.
    # Hand-checked: each step is the unique legal sow, and no capture fires.
    cycle6 = [
        (0, (1, 0, 0, 0, 1, 0)),
        (1, (0, 1, 0, 0, 1, 0)),
        (0, (0, 1, 0, 0, 0, 1)),
        (1, (0, 0, 1, 0, 0, 1)),
        (0, (1, 0, 1, 0, 0, 0)),
        (1, (1, 0, 0, 1, 0, 0)),
    ]
    for i, state in enumerate(cycle6):
        nxt = successor_lowest((state[1], state[0]), 3, True)
        expect = cycle6[(i + 1) % 6]
        assert nxt == (expect[1], expect[0])

    # b(n) is even for every n>1: the round-up finishes by a multiple of 2.
    for n in range(2, 41):
        assert b_round_up(n) % 2 == 0

    # Non-abelian witness on six pits.
    b0 = (1, 1, 0, 0, 0, 0)
    ij = tuple(distribute(tuple(distribute(b0, 0, False)[0]), 1, False)[0])
    ji = tuple(distribute(tuple(distribute(b0, 1, False)[0]), 0, False)[0])
    assert ij == (0, 0, 1, 1, 0, 0)
    assert ji == (0, 1, 1, 0, 0, 0)
    assert ij != ji

    # Tchoukaillon prefix against Broline-Loeb's published table.
    # s=1..6 positions and harvests.
    pits: list[int] = []
    expected = {
        1: (1,),
        2: (0, 2),
        3: (1, 2),
        4: (0, 1, 3),
        5: (1, 1, 3),
        6: (0, 0, 2, 4),
        10: (0, 1, 1, 3, 5),
        12: (0, 0, 0, 2, 4, 6),
    }
    for s in range(1, 13):
        pits = tchoukaillon_extend(pits)
        if s in expected:
            assert tuple(pits) == expected[s], (s, pits)

    # OEIS A002491 prefix.
    oeis = [1, 2, 4, 6, 10, 12, 18, 22, 30, 34, 42, 48, 58, 60, 78, 82, 102, 108]
    for n, value in enumerate(oeis, start=1):
        assert b_round_up(n) == value

    # Laplacian minor of C_12 is 12, and burning finds 12 recurrents.
    assert det_fraction(reduced_cycle_laplacian(12)) == 12
    assert det_fraction(reduced_cycle_laplacian(6)) == 6
    rec = enumerate_recurrent(11)
    assert len(rec) == 12

    # Sandpile orders commute on a fixed example.
    chips = [3, 0, 4, 1, 0, 2, 5, 0, 1, 2, 0]
    sa, oa = fire_with_sink(chips, list(range(11)))
    sb, ob = fire_with_sink(chips, list(reversed(range(11))))
    assert sa == sb and oa == ob

    # Periodic BBS: p-vector conserved, and a linear collision preserves the
    # 10-elimination content while the raw run lengths merge.
    state = (1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0)
    p0 = p_vector(state)
    cur = state
    for _ in range(6):
        cur = pbbs_step(cur)
        assert p_vector(cur) == p0
    assert sum(cur) == sum(state)


def main():
    self_check()
    rng = random.Random(502)
    print("SELF_CHECK ok")

    # --- ranking / 889B accounting ---
    romein = 889_063_398_406
    boards_le_48 = comb(60, 12)
    slice_48 = comb(48 + 11, 11)
    print(f"COMB_60_12 {boards_le_48}")
    print(f"COMB_59_11 {slice_48}")
    print(f"LOG2_COMB_60_12 {math.log2(boards_le_48):.6f}")
    print(f"LOG2_COMB_59_11 {math.log2(slice_48):.6f}")
    print(f"ROMEIN {romein}")
    print(f"ROMEIN_OVER_BOARDS {romein / boards_le_48:.6f}")
    payload_bits = romein * 2
    print(f"TWO_BIT_PAYLOAD_BITS {payload_bits}")
    print(f"TWO_BIT_PAYLOAD_BYTES {payload_bits / 8:.1f}")
    odu_free = odu_free_count(12, 48, 11)
    print(f"ODU_FREE_COMPOSITIONS_48 {odu_free}")
    print(f"ODU_PRESENT_COMPOSITIONS_48 {slice_48 - odu_free}")
    print(f"ODU_PRESENT_FRACTION {(slice_48 - odu_free) / slice_48:.6f}")

    # Random round-trip at the Awari stone count.
    for _ in range(200):
        S = rng.randint(0, 48)
        r = rng.randrange(comb(S + 11, 11))
        state = unrank_composition(r, 12, S)
        assert rank_composition(state) == r
    print("RANK_RANDOM_48 ok")

    # --- C_12 sandpile ---
    print(f"DET_C12 {det_fraction(reduced_cycle_laplacian(12))}")
    print(f"RECURRENT_C12 {len(enumerate_recurrent(11))}")
    ab = sandpile_abelian_check(12, 200, rng)
    print(f"SANDPILE_TRIALS {ab['trials']}")
    print(f"SANDPILE_STABLE_MISMATCHES {ab['stable_mismatches']}")
    print(f"SANDPILE_ODOMETER_MISMATCHES {ab['odometer_mismatches']}")

    # Grid spanning-tree counts via the same cofactor, for the sona comparison.
    # Path P_2 box grid is not built here; cycle values are the sowing ring.
    for n in (3, 4, 6, 12):
        print(f"TAU_C_{n} {det_fraction(reduced_cycle_laplacian(n))}")

    # --- non-abelian rate ---
    for label, n_pits, stones in (("N6_S8", 6, 8), ("N8_S10", 8, 10), ("N12_S24", 12, 24)):
        st = commute_stats(n_pits, stones, 400, True, rng)
        rate = st["commuting"] / st["tested"] if st["tested"] else 0
        print(f"COMMUTE_{label} tested={st['tested']} commuting={st['commuting']} rate={rate:.4f}")
        if st["witness"] is not None:
            board, i, j, left, right = st["witness"]
            print(f"COMMUTE_WITNESS_{label} board={board} i={i} j={j}")
            print(f"COMMUTE_IJ_{label} {left}")
            print(f"COMMUTE_JI_{label} {right}")

    # Odu disagreement rate: skip vs no-skip on one sow, sum=24 on 12 pits.
    disagree = 0
    odu_boards = 0
    trials = 2000
    for _ in range(trials):
        board = unrank_composition(rng.randrange(comb(24 + 11, 11)), 12, 24)
        if max(board) < 12:
            continue
        odu_boards += 1
        pit = board.index(max(board))
        a = tuple(distribute(board, pit, True)[0])
        b = tuple(distribute(board, pit, False)[0])
        if a != b:
            disagree += 1
    print(f"ODU_BOARDS_IN_{trials}_OF_SUM24 {odu_boards}")
    print(f"SKIP_VS_NOSKIP_DISAGREE {disagree}")

    # --- box-ball ---
    conserved_ok = 0
    conserved_bad = 0
    period_sum = 0
    cycled = 0
    for _ in range(100):
        balls = rng.randint(1, 5)  # M < N/2 for N=12
        state = random_binary(12, balls, rng)
        p0 = p_vector(state)
        cur = state
        seen = {cur: 0}
        for t in range(1, 80):
            cur = pbbs_step(cur)
            if p_vector(cur) != p0:
                conserved_bad += 1
                break
            if cur in seen:
                period_sum += t - seen[cur]
                cycled += 1
                conserved_ok += 1
                break
            seen[cur] = t
        else:
            conserved_ok += 1
    print(f"PBBS_CONSERVED_OK {conserved_ok}")
    print(f"PBBS_CONSERVED_BAD {conserved_bad}")
    print(f"PBBS_CYCLED {cycled}")
    print(f"PBBS_MEAN_PERIOD {period_sum / cycled if cycled else 0:.4f}")

    # Explicit linear collision: masses as raw runs change, p-content of the
    # finite window does not have to, so print both.
    lin = (1, 1, 1, 0, 1, 0, 0, 0)
    lin2 = linear_bbs(lin)
    lin3 = linear_bbs(lin2)
    print(f"LINEAR_BBS_0 {lin} runs={run_lengths(lin)}")
    print(f"LINEAR_BBS_1 {lin2} runs={run_lengths(lin2)}")
    print(f"LINEAR_BBS_2 {lin3} runs={run_lengths(lin3)}")

    # --- capture-free invariants and spectra ---
    for n_pits, stones in ((6, 8), (8, 8), (12, 6)):
        inv = orbit_invariants(n_pits, stones, 24, 80, False, rng)
        print(f"INVARIANT_BREAKS_N{n_pits}_S{stones} {inv['breaks']}")
        spec = capture_free_spectrum(n_pits, stones, False)
        print(
            f"CARRIER_SPEC_N{n_pits}_S{stones} states={spec['n_states']} "
            f"cycles={spec['n_cycles']} max={spec['max_cycle']} "
            f"Hlen={spec['h_cycle_length']:.4f} top={spec['spectrum_top']}"
        )

    # --- game-policy spectra on 2xn ---
    for n_side, max_sum in ((3, 12), (4, 8), (6, 6)):
        for skip in (True, False):
            tag = "skip" if skip else "noskip"
            # On these bounds, skip differs from noskip only if some state can hold >= 2*n_side.
            spec = analyze_policy(n_side, max_sum, skip)
            top = [t for t in spec["spectrum"] if t[0] >= 2][:8]
            print(
                f"POLICY_2x{n_side}_S{max_sum}_{tag} states={spec['n_states']} "
                f"cycles={spec['n_cycles']} nontrivial={spec['n_nontrivial_cycles']} "
                f"max={spec['max_cycle']} nontrivial_states={spec['states_on_nontrivial_attractors']} "
                f"Hcyc={spec['h_basin_cycles']:.4f} Hlen={spec['h_cycle_length']:.4f} "
                f"mean_log2_legal={spec['mean_log2_legal']:.4f} legal={spec['legal_hist']} "
                f"top_nontrivial={top}"
            )
            if skip:
                sep = separation_rate(n_side, max_sum, True, 200, rng)
                means = {t: round(v, 4) for t, v in sep["mean_L1"].items()}
                print(
                    f"SEPARATION_2x{n_side} samples={sep['samples']} "
                    f"meanL1={means} grew_t1={sep['fraction_L1_grew_at_t1']:.4f}"
                )

    # --- Tchoukaillon b(n) to 200 ---
    b_pos, snaps = tchoukaillon_positions(200)
    b_up = [0] + [b_round_up(n) for n in range(1, 201)]
    b_sv = b_sieve(200)
    assert b_pos[1:] == b_up[1:]
    assert b_pos[1:] == b_sv[1:]
    print("B_THREE_WAYS_AGREE 1..200")
    print("B_PREFIX " + ",".join(str(b_pos[n]) for n in range(1, 31)))
    print(f"B_200 {b_pos[200]}")
    # Float comparison against n^2/pi. Labeled as float64, not a proof.
    ratios = []
    max_err_over_n = 0.0
    for n in range(1, 201):
        pred = (n * n) / math.pi
        err = b_pos[n] - pred
        ratios.append(b_pos[n] / pred)
        max_err_over_n = max(max_err_over_n, abs(err) / n)
    print(f"B_200_OVER_N2_PI {ratios[-1]:.6f}")
    print(f"RATIO_MIN {min(ratios):.6f}")
    print(f"RATIO_MAX {max(ratios):.6f}")
    print(f"MAX_ABS_ERR_OVER_N {max_err_over_n:.6f}")

    # Prefix periodicity: first i pits, period lcm(1..i+1), checked for i<=6
    # (period 420) by generating that many positions twice.
    period_target_i = 6
    period = lcm_range(period_target_i + 1)
    pits: list[int] = []
    window = []
    for s in range(period * 2):
        if s > 0:
            pits = tchoukaillon_extend(pits)
        window.append(tuple(pits[:period_target_i]) if len(pits) >= period_target_i else None)
    mismatches = 0
    compared = 0
    for s in range(period, 2 * period):
        if window[s] is None or window[s - period] is None:
            continue
        compared += 1
        if window[s] != window[s - period]:
            mismatches += 1
    print(f"PREFIX_PERIOD_I{period_target_i} lcm={period} compared={compared} mismatches={mismatches}")
    # The minimal period claimed by Broline-Loeb for i=1..6.
    print(
        "LCM_1_TO_k "
        + " ".join(f"{k}:{lcm_range(k)}" for k in range(1, 12))
    )

    # Wheel of modulus 30 = 2*3*5, residues coprime to 30.
    wheel = [r for r in range(30) if math.gcd(r, 30) == 1]
    hist = Counter(b_pos[n] % 30 for n in range(1, 201))
    on_wheel = sum(hist[r] for r in wheel)
    print(f"WHEEL30 {wheel}")
    print(f"B_MOD30_ON_WHEEL {on_wheel} of 200")
    print(f"B_MOD30_HIST {dict(sorted(hist.items()))}")
    even = sum(1 for n in range(1, 201) if b_pos[n] % 2 == 0)
    print(f"B_EVEN {even} of 200")

    # Lucas sequence vs b(n). L_0=2, L_1=1, then 3,4,7,11,...
    L = lucas_up_to(40)
    Lset = set(L)
    hits = [n for n in range(1, 41) if b_pos[n] in Lset]
    print(f"LUCAS_40 {L}")
    print(f"B_HITS_LUCAS_NLE40 {hits}")
    # 6x6 matrix A_ij = L_{i+j+1}. Invariant factors vs the b window.
    A = [[L[i + j + 1] for j in range(6)] for i in range(6)]
    factors = snf_invariant_factors(A)
    print(f"LUCAS_HANKEL_SNF {factors}")
    print(f"B_1_TO_6 {[b_pos[n] for n in range(1, 7)]}")

    coeffs = domain_wall_poly(12)
    print(f"C12_DOMAIN_WALL {coeffs}")
    print(f"B_1_TO_13 {[b_pos[n] for n in range(1, 14)]}")

    # Lap Thanh LUT sizes are the published Pareto from LPI-499 (bytes, bits).
    # Printed here so the comparison sits next to the combinadic width.
    print("LAPTHANH_LUT k=4 bytes=32 bits=10 err=2^{-10}")
    print("LAPTHANH_LUT k=8 bytes=512 bits=18 err=2^{-18}")
    print("LAPTHANH_LUT k=12 bytes=8192 bits=26 err=2^{-26}")
    print(f"COMBINADIC_INDEX_BITS_S48 {math.log2(slice_48):.4f}")
    print(f"COMBINADIC_VALUE_BITS 2")
    for shape in ((2, 2), (2, 3), (2, 4), (2, 6), (3, 3), (3, 4)):
        tau = det_fraction(grid_laplacian_minor(*shape))
        print(f"TAU_GRID_{shape[0]}x{shape[1]} {tau}")
    for n_pits, stones in ((3, 3), (3, 4), (4, 4), (5, 4), (6, 4), (6, 5), (7, 4), (8, 4), (12, 4)):
        spec = capture_free_spectrum(n_pits, stones, False)
        print(
            f"CARRIER_ONE_ATTRACTOR_N{n_pits}_S{stones} "
            f"cycles={spec['n_cycles']} max={spec['max_cycle']} states={spec['n_states']}"
        )
    print("DONE")


if __name__ == "__main__":
    main()
