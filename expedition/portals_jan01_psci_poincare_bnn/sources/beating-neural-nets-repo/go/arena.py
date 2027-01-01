"""Only public 19×19 GTP. Independent full positional superko and final area."""

from contextlib import ExitStack
import json
import math
import time

from gtp import Gtp
from referee import Board, LIMIT, KOMI, action, vertex

SIZE = 19
PEERS = ("pachi", "kata", "gnu")
NET = "kata1-b6c96-s65341184-d9428755.txt.gz"
IDS = dict(
    pachi=["Pachi", "12.90 (no dcnn)"],
    kata=["KataGo", "1.18.1+b6c96-s65M"],
    gnu=["GNU Go", "3.8"],
    lz43=["Leela Zero", "0.17"],
    lz57=["Leela Zero", "0.17"],
    own=["Skill19", "1"],
)
RULES = dict(
    ko="POSITIONAL",
    scoring="AREA",
    suicide=False,
    hasButton=False,
    friendlyPassOk=False,
    tax="NONE",
    whiteHandicapBonus="0",
)
PARAMS = dict(
    maxVisits="1",
    numSearchThreads="1",
    conservativePass="true",
    genmoveAntiMirror="true",
)


def setup(stack, name, cmd):
    proc = Gtp(cmd)
    stack.callback(proc.close)
    for req in ("boardsize 19", "clear_board", "komi 7.5"):
        proc.ask(req)
    seen = [proc.ask("name"), proc.ask("version")]
    if name == "kata":
        assert seen[0] == "KataGo" and seen[1].split("+")[0] == "1.18.1", seen
    else:
        assert seen == IDS[name], (name, seen)
    if name == "kata":
        assert json.loads(proc.ask("kata-get-rules")) == RULES
        for param, expect in PARAMS.items():
            assert proc.ask("kata-get-param " + param) == expect
    proc.identity = seen
    return proc


def corners(name, cmd):
    assert vertex(0) == "A19" and vertex(360) == "T1" and action("pass") == 361
    b = Board()
    moves = ["T19", "A1", "A19", "T1"]
    with ExitStack() as stack:
        e = setup(stack, name, cmd)
        for i, v in enumerate(moves):
            b.play(action(v))
            e.ask(f"play {'BW'[i % 2]} {v}")
        last = e.ask("genmove B")
        b.play(action(last))
    return dict(id=IDS[name], size=19, accepted=moves, reply=last)


def score(text):
    assert text[:2] in ("B+", "W+")
    n = float(text[2:])
    assert math.isfinite(n) and n > 0
    return n if text[0] == "B" else -n


def judge(row, b):
    assert b.passes == 2
    black, white = b.area()
    diff = black - white - KOMI
    own, peer = map(score, row["scores"])
    assert own == diff
    agree = "exact" if peer == diff else "margin" if peer * diff > 0 else "winner"
    side = 1 if row["side"] == "B" else -1
    return dict(
        area=[black, white],
        diff=diff,
        peer_diff=peer,
        agreement=agree,
        result="unresolved"
        if agree == "winner"
        else "win"
        if diff * side > 0
        else "loss",
    )


def clean(b, vertices):
    stones = list(b.stones)
    for v in vertices:
        bit = 1 << action(v)
        assert bit & (stones[0] | stones[1])
        stones[0] &= ~bit
        stones[1] &= ~bit
    tmp = Board()
    tmp.stones = tuple(stones)
    a, w = tmp.area()
    return a - w - KOMI


def play(peer, seed, side, slot, cmds, cap):
    row = dict(
        size=SIZE,
        rival=peer,
        seed=seed,
        side=side,
        slot=slot,
        seconds=[0.0, 0.0],
        moves=[],
        agreement="unfinished",
        result="unresolved",
    )
    stage = "start"
    try:
        with ExitStack() as stack:
            es = [setup(stack, n, cmd) for n, cmd in zip(("own", peer), cmds)]
            row["identity"] = [e.identity for e in es]
            b = Board()
            while b.ply < LIMIT and b.passes < 2:
                color = "BW"[b.ply % 2]
                i = int(color != side)
                stage = peer if i else "own"
                tick = time.perf_counter()
                v = es[i].ask("genmove " + color)
                row["seconds"][i] += time.perf_counter() - tick
                if i and peer in ("lz43", "lz57") and v.lower() == "resign":
                    row.update(agreement="resign", result="win")
                    break
                a = action(v)
                b.play(a)
                row["moves"].append(a)
                stage = "own" if i else peer
                es[1 - i].ask(f"play {color} {v}")
            if b.passes < 2 and row["agreement"] != "resign":
                raise ValueError("move limit")
            stage = "score"
            n, t, c, m = es[0].ask("stats").split()
            assert (
                int(n) == (b.ply + (side == "B")) // 2 and 0 <= int(t) <= int(n) * cap
            )
            row.update(trials=int(t), cpu=float(c), max_cpu=float(m))
            if row["agreement"] == "resign":
                return row
            row["scores"] = [e.ask("final_score") for e in es]
            row.update(judge(row, b))
            if row["agreement"] != "exact":
                try:
                    row["dead"] = es[1].ask("final_status_list dead").split()
                    row["after_dead"] = clean(b, row["dead"])
                except (
                    OSError,
                    RuntimeError,
                    ValueError,
                    AssertionError,
                    IndexError,
                ) as exc:
                    row["dead_error"] = str(exc)
    except (OSError, RuntimeError, ValueError, IndexError) as exc:
        row.update(error=f"{stage}: {type(exc).__name__}: {exc}", error_at=stage)
    return row
