"""Frozen experimental ledger. No device selection or model imports."""

import hashlib
import json
import math
import random

SEEDS = (370, 371)
ARMS = ("llama_rope", "alibi", "qwen4_hd", "cdqi")
CONTROLS = ("no_csot", "no_delay")
ALL = ARMS + CONTROLS
PARAMS = dict(zip(ALL, (963072, 963072, 963616, 963230, 963210, 962990), strict=True))
TASKS = ("recall", "state", "induction", "overwrite")
COUNTS = dict(zip(TASKS, (4, 8, 6, 4), strict=True))
LENGTHS = (128, 512, 1024, 2048)
DECODE = (1024, 2048, 4096)
PTQ = ("W4-H64", "IH-4", "W4A4")
STEPS, BATCH, SAMPLES = 1536, 16, 64
D, H, DH, L, VOCAB, CLASSES = 128, 4, 32, 5, 76, 32
IGNORE = -100


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def canonical(obj):
    return json.dumps(obj, sort_keys=True, allow_nan=False, separators=(",", ":"))


def digest(data):
    return hashlib.sha256(data).hexdigest()


def lr(step):
    require(0 <= step < STEPS, "schedule index")
    phase = max(0, step + 1 - 64) / (STEPS - 64)
    return 0.0025 * min(1, (step + 1) / 64) * (0.55 + 0.45 * math.cos(math.pi * phase))


def sample(task, length, rng):
    """Only a token stream enters the model. No labels, masks or explicit key IDs."""
    require(task in TASKS and length >= 128, "task or length")
    n = COUNTS[task]
    x = rng.choices(range(72, 76), k=length)
    y = [IGNORE] * length
    x[0] = 64 + TASKS.index(task)
    if task == "state":
        # Uniform initial state, ordered noncommuting updates (cycle and swap).
        s = rng.randrange(4)
        x[1] = 32 + s
        for i in range(2, length):
            op = rng.randrange(4)
            x[i] = 68 + op
            if op == 0:
                s = (s + 1) % 4
            elif op == 1 and s < 2:
                s = 1 - s
            elif op == 2:
                s = (s - 1) % 4
            if (i + 1) % (length // n) == 0:
                y[i] = s
        return x, y
    keys = rng.sample(range(32), 16)
    stride = 3 if task == "recall" else 2
    # Distinct writes except in overwrite stress, which repeats the same
    # keys in three shuffled rounds. Preserve the number of writes OOD.
    rounds = 3 if task == "overwrite" else 1
    slots = sorted(rng.sample(range(1, (length - n) // stride), 16 * rounds))
    last = {}
    for j, pos in enumerate(slots):
        if j % 16 == 0:
            rng.shuffle(keys)
        key = keys[j % 16]
        value = rng.randrange(32)
        if last.get(key) == value:
            value = (value + rng.randrange(1, 32)) % 32
        last[key] = value
        p = pos * stride
        x[p : p + stride] = [key] + ([68] if stride == 3 else []) + [32 + value]
    for i, key in enumerate(rng.sample(keys, n), length - n):
        x[i] = key
        y[i] = last[key]
    return x, y


def rows(seed, length, split, index=0):
    # Disjoint RNG namespaces. Every optimizer step uses all four tasks.
    rng = random.Random(f"cdqi-v1/{seed}/{split}/{length}/{index}")
    if split == "train":
        require(length == 128, "OOD training")
        names = list(TASKS) * (BATCH // 4)
        rng.shuffle(names)
    else:
        names = [split] * SAMPLES
    return [sample(t, length, rng) for t in names]


def training_digest(seed):
    h = hashlib.sha256()
    for step in range(STEPS):
        h.update(canonical(rows(seed, 128, "train", step)).encode())
    return h.hexdigest()
