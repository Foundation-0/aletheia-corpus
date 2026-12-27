#!/usr/bin/env python3
"""Stage-3 anti-shortcut variable-lag synthetic tasks + byte LM batching (tasks_v3.py).

Fixes the Stage-2 SOP-25 constant-lag RoPE shortcut (where gen_copy fixed m=L//4,
gap=L-2m -> identical lag dt=192 on EVERY L=256 sample so RoPE baselines hit 1.000
at L=256 and collapsed to 0.005 at L=1024).

In tasks_v3.py:
  - gen_copy_v3() samples lag dt uniformly from [L//8, 7*L//8] AND randomizes span m
    inside [min(16, max_m), max_m] with gap = dt - m >= 4, giving:
      * std(dt) ~ 0.216 * L >= 0.15 * L on BOTH L=256 and L=1024
      * unique(dt) >= 32 across 64 samples
      * disjoint source/noise alphabets so content-based 2-hop induction is uniquely
        solvable at ANY length L while any fixed-lag shortcut scores ~0.5%!
  - Also provides gen_semantic_recall, gen_state_tracking (parity & S4 non-abelian),
    gen_arithmetic (binary carry & decimal ASCII), sample_lm_window, make_mixed_batch,
    and empirical lag recovery (measure_copy_lags) that inspects ONLY (inp, tgt)
    without trusting generator internals!
  - Zero bare asserts (R4-safe under python -O).
"""

from __future__ import annotations

import hashlib
import math
import pathlib
import random
from typing import Any

IGNORE_INDEX = -100
WIKITEXT_DIR = (
    pathlib.Path.home()
    / ".cache/huggingface/hub/datasets--Salesforce--wikitext"
    / "snapshots/b08601e04326c79dfdd32d625aee71d232d685c3/wikitext-2-raw-v1"
)
WIKITEXT_TRAIN_SHA = "e83889baabc497075506f91975be5fac0d45c5290b6b20582c8cd1e853d0c9f7"
WIKITEXT_VAL_SHA = "204929b7ff9d6184953f867dedb860e40aa69c078fc1e54b3baaa8fb28511c4c"

TASKS_V3_NAMES = (
    "recall_exact",
    "recall_fuzzy",
    "copy_uniform",
    "copy_struct",
    "state_parity",
    "state_nonabelian",
    "arith_binary",
    "arith_decimal",
)


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def load_wikitext_bytes(split: str = "train", verify_hash: bool = True) -> bytes:
    fname = f"{split}-00000-of-00001.parquet"
    path = WIKITEXT_DIR / fname
    require(path.exists(), f"Missing offline WikiText-2 parquet: {path}")
    if verify_hash:
        expected = WIKITEXT_TRAIN_SHA if split == "train" else WIKITEXT_VAL_SHA
        got = sha256_file(path)
        require(got == expected, f"WikiText-2 {split} SHA mismatch: {got} != {expected}")
    import pyarrow.parquet as pq

    table = pq.read_table(path, columns=["text"])
    return "\n".join(table["text"].to_pylist()).encode("utf-8")


def _pad_and_mask(seq: list[int], mask_pos: set[int], length: int) -> tuple[list[int], list[int]]:
    require(len(seq) <= length + 1, f"seq too long: {len(seq)} > {length + 1}")
    padded = seq + [255] * (length + 1 - len(seq))
    inp = padded[:length]
    tgt = [padded[t + 1] if (t in mask_pos and t + 1 < len(seq)) else IGNORE_INDEX for t in range(length)]
    return inp, tgt


def gen_copy_v3(
    rng: random.Random,
    length: int,
    structured: bool = False,
) -> tuple[list[int], list[int]]:
    """Variable-lag anti-shortcut copy task: randomizes BOTH lag dt and span m!

    Sequence layout:
      [task_id] + [pre_pad (noise)] + src[0:m] + [gap_noise] + src[0:cue_len] + src[cue_len:m]
    Total active length = 1 + pre_pad + m + gap + m = 1 + pre_pad + m + dt <= length + 1.
    Every predicted byte src[j] (j >= cue_len) sits at exact source->target lag dt = m + gap,
    sampled uniformly across [L//8, 7*L//8] so fixed-lag RoPE shortcuts fail completely!
    """
    require(length >= 64, f"gen_copy_v3 requires length >= 64, got {length}")
    cue_len = 6
    dt_lo = max(20, length // 8)
    dt_hi = length - max(20, length // 8)
    require(dt_hi > dt_lo, f"Invalid lag interval [{dt_lo}, {dt_hi}] for length={length}")
    dt = rng.randint(dt_lo, dt_hi)

    # Ensure m >= 12 (so >= 6 supervised target tokens after cue_len=6), gap = dt - m >= 4,
    # and m + dt <= length (leaving room for optional random pre_pad >= 0).
    max_m = min(dt - 4, length - dt, max(16, length // 3))
    min_m = min(16, max_m)
    require(max_m >= 12, f"Insufficient span room max_m={max_m} at length={length}, dt={dt}")
    m = rng.randint(min_m, max_m)
    gap = dt - m
    require(gap >= 4 and (m + dt) <= length, f"Invalid copy geometry m={m}, gap={gap}, dt={dt}, L={length}")

    max_pre = max(0, length - (m + dt))
    pre_pad = rng.randint(0, min(max_pre, max(0, length // 8)))

    if structured:
        alphabet = [10, 32, 32, 32, 9, 58] + list(range(97, 115))
        src = [rng.choice(alphabet) for _ in range(m)]
    else:
        # Uniform random bytes in 1..199 (disjoint from noise 200..234 and task ids >= 240)
        src = [rng.randrange(1, 200) for _ in range(m)]

    task_id = 243 if structured else 242
    seq = (
        [task_id]
        + [rng.randrange(200, 235) for _ in range(pre_pad)]
        + src
        + [rng.randrange(200, 235) for _ in range(gap)]
        + src[:cue_len]
    )
    mask_pos: set[int] = set()
    for b in src[cue_len:]:
        mask_pos.add(len(seq) - 1)
        seq.append(b)
    return _pad_and_mask(seq[: length + 1], mask_pos, length)


def gen_copy_v2_fixed_legacy(
    rng: random.Random,
    length: int,
    structured: bool = False,
) -> tuple[list[int], list[int]]:
    """Legacy Stage-2 fixed-lag copy generator kept ONLY as negative G1 regression fixture!"""
    m = max(16, length // 4)
    if structured:
        alphabet = [10, 32, 32, 32, 9, 58] + list(range(97, 115))
        src = [rng.choice(alphabet) for _ in range(m)]
    else:
        src = [rng.randrange(1, 200) for _ in range(m)]
    cue_len = 6
    gap = max(4, length + 1 - 1 - 2 * m)
    seq = [242 + (1 if structured else 0)] + src + [rng.randrange(200, 235) for _ in range(gap)] + src[:cue_len]
    mask_pos: set[int] = set()
    for b in src[cue_len:]:
        mask_pos.add(len(seq) - 1)
        seq.append(b)
    return _pad_and_mask(seq[: length + 1], mask_pos, length)


def gen_semantic_recall(rng: random.Random, length: int, fuzzy: bool = False) -> tuple[list[int], list[int]]:
    n_rec = max(2, min(16, length // 32))
    seq = [240 + (1 if fuzzy else 0)]
    mask_pos: set[int] = set()
    keys: list[list[int]] = []
    while len(keys) < n_rec:
        cand = [rng.randrange(1, 200) for _ in range(8)]
        if all(sum(a != b for a, b in zip(cand, k)) >= 4 for k in keys):
            keys.append(cand)
    vals = [rng.randrange(1, 200) for _ in range(n_rec)]
    for k, v in zip(keys, vals):
        seq.extend(k)
        seq.append(v)
        seq.append(238)
    query_budget = n_rec * 10
    gap = max(4, length + 1 - len(seq) - query_budget)
    seq.extend(rng.randrange(200, 235) for _ in range(gap))
    order = list(range(n_rec))
    rng.shuffle(order)
    for idx in order:
        q = list(keys[idx])
        if fuzzy:
            mut_pos = rng.randrange(8)
            q[mut_pos] = (q[mut_pos] + rng.randrange(1, 199)) % 200
        seq.extend(q)
        mask_pos.add(len(seq) - 1)
        seq.append(vals[idx])
        seq.append(239)
    return _pad_and_mask(seq[: length + 1], mask_pos, length)


def gen_state_tracking(rng: random.Random, length: int, non_abelian: bool = False) -> tuple[list[int], list[int]]:
    seq = [244 + (1 if non_abelian else 0)]
    state = 0
    n_bits = max(16, length - 2)
    for _ in range(n_bits):
        bit = rng.randrange(2)
        seq.append(bit)
        if non_abelian:
            if bit == 0:
                state = (state + 1) % 4
            else:
                state = 1 if state == 0 else (0 if state == 1 else state)
        else:
            state ^= bit
    mask_pos = {len(seq) - 1}
    seq.append(16 + state)
    return _pad_and_mask(seq[: length + 1], mask_pos, length)


def gen_arithmetic(rng: random.Random, length: int, decimal_ascii: bool = False) -> tuple[list[int], list[int]]:
    seq = [246 + (1 if decimal_ascii else 0)]
    mask_pos: set[int] = set()
    if not decimal_ascii:
        width = max(8, (length - 4) // 2)
        a = (1 << width) - 1 if rng.randrange(8) == 0 else rng.getrandbits(width)
        b = 1 if a == (1 << width) - 1 else rng.getrandbits(width)
        s = a + b
        for j in range(width + 1):
            sym = (((a >> j) & 1) << 1) + ((b >> j) & 1)
            seq.append(sym)
            mask_pos.add(len(seq) - 1)
            seq.append(4 + ((s >> j) & 1))
    else:
        w = max(4, (length - 6) // 3)
        a = rng.randrange(10 ** w)
        b = rng.randrange(10 ** w)
        prompt = f"{a:0{w}d}+{b:0{w}d}=".encode("ascii")
        ans = f"{a + b:0{w + 1}d}".encode("ascii")
        seq.extend(prompt)
        for ch in ans:
            mask_pos.add(len(seq) - 1)
            seq.append(ch)
    return _pad_and_mask(seq[: length + 1], mask_pos, length)


def sample_lm_window(raw: bytes, rng: random.Random, length: int) -> tuple[list[int], list[int]]:
    start = rng.randrange(0, len(raw) - length - 1)
    chunk = list(raw[start : start + length + 1])
    return chunk[:-1], chunk[1:]


def get_task_generators() -> dict[str, Any]:
    return {
        "recall_exact": lambda r, l: gen_semantic_recall(r, l, False),
        "recall_fuzzy": lambda r, l: gen_semantic_recall(r, l, True),
        "copy_uniform": lambda r, l: gen_copy_v3(r, l, False),
        "copy_struct": lambda r, l: gen_copy_v3(r, l, True),
        "state_parity": lambda r, l: gen_state_tracking(r, l, False),
        "state_nonabelian": lambda r, l: gen_state_tracking(r, l, True),
        "arith_binary": lambda r, l: gen_arithmetic(r, l, False),
        "arith_decimal": lambda r, l: gen_arithmetic(r, l, True),
    }


def make_mixed_batch(
    raw_train: bytes,
    rng: random.Random,
    batch_size: int,
    length: int,
    device: Any,
    stratified_tasks: bool = True,
):
    import torch

    require(batch_size >= 1, f"batch_size must be >= 1, got {batch_size}")
    inps, tgts = [], []
    n_lm = max(1, batch_size // 2) if batch_size > 1 else 1
    for _ in range(n_lm):
        x, y = sample_lm_window(raw_train, rng, length)
        inps.append(x)
        tgts.append(y)
    gens = list(get_task_generators().values())
    n_syn = batch_size - n_lm
    if stratified_tasks and n_syn > 0:
        order = list(gens)
        rng.shuffle(order)
        for i in range(n_syn):
            if i > 0 and (i % len(order)) == 0:
                rng.shuffle(order)
            x, y = order[i % len(order)](rng, length)
            inps.append(x)
            tgts.append(y)
    else:
        for _ in range(n_syn):
            x, y = rng.choice(gens)(rng, length)
            inps.append(x)
            tgts.append(y)
    return (
        torch.tensor(inps, dtype=torch.long, device=device),
        torch.tensor(tgts, dtype=torch.long, device=device),
    )


def measure_empirical_copy_lag(inp: list[int], tgt: list[int], cue_len: int = 6) -> int:
    """Recover exact source->target lag dt empirically from (inp, tgt) ONLY (zero generator trust!).

    Finds the contiguous supervised copy suffix [first_t .. last_t] where tgt != IGNORE_INDEX,
    extracts the preceding cue `inp[first_t - cue_len + 1 : first_t + 1]` plus predicted targets,
    and searches the prefix `inp[:first_t - cue_len + 1]` for the exact matching source span.
    """
    sup = [t for t, y in enumerate(tgt) if y != IGNORE_INDEX]
    require(len(sup) >= 2, f"Expected >=2 supervised copy positions, got {len(sup)}")
    first_t = sup[0]
    require(first_t >= cue_len, f"First supervised pos {first_t} < cue_len={cue_len}")
    # Full copied sequence starting at cue:
    # inp[first_t - cue_len + 1 .. first_t] are cue[0..cue_len-1], followed by tgt[first_t], tgt[first_t+1], ...
    cue_start = first_t - cue_len + 1
    query_span = inp[cue_start : first_t + 1] + [tgt[t] for t in sup]
    span_len = len(query_span)
    matches = []
    for src_start in range(1, cue_start - span_len + 1):
        if inp[src_start : src_start + span_len] == query_span:
            matches.append(cue_start - src_start)
    require(len(matches) == 1, f"Expected unique empirical copy lag match, got {matches}")
    return matches[0]


def lag_distribution_stats(
    gen_fn: Any,
    length: int,
    n_samples: int = 64,
    seed: int = 370,
) -> dict[str, Any]:
    """Compute empirical lag distribution statistics over n_samples draws."""
    rng = random.Random(seed)
    lags = []
    for _ in range(n_samples):
        inp, tgt = gen_fn(rng, length)
        lags.append(measure_empirical_copy_lag(inp, tgt))
    mean_dt = sum(lags) / float(len(lags))
    var_dt = sum((x - mean_dt) ** 2 for x in lags) / float(len(lags))
    std_dt = math.sqrt(var_dt)
    return {
        "length": length,
        "n_samples": n_samples,
        "min_dt": min(lags),
        "max_dt": max(lags),
        "mean_dt": mean_dt,
        "std_dt": std_dt,
        "std_over_L": std_dt / float(length),
        "unique_dt": len(set(lags)),
    }


def curriculum_task(index: int) -> str:
    """Absolute indexing preserves the same sample stream across fractional EqW batches."""
    block, lane = divmod(index, 16)
    copies, lm = (8, 5) if block < 1500 else (3, 8)
    if lane < copies:
        return "copy_uniform"
    if lane < copies + lm:
        return "lm"
    if lane == copies + lm:
        return "arith_binary"
    rotation = ("recall_exact", "recall_fuzzy", "copy_struct", "state_parity", "state_nonabelian", "arith_decimal")
    offset = block * (15 - copies - lm) + lane - copies - lm - 1
    return rotation[offset % len(rotation)]


def curriculum_batch(raw: bytes, rng: random.Random, start: int, size: int, length: int, device: Any):
    import torch

    require(start >= 0 and size > 0, "Invalid example range")
    generators = get_task_generators()
    names = [curriculum_task(i) for i in range(start, start + size)]
    rows = [sample_lm_window(raw, rng, length) if n == "lm" else generators[n](rng, length) for n in names]
    inputs, targets = torch.tensor(list(zip(*rows)), dtype=torch.long, device=device).unbind()
    return inputs, targets, names.count("copy_uniform")
