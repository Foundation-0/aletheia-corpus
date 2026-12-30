"""Insert the reported physical faults into a noiseless circuit and read the logical flips."""

from pathlib import Path
import json
import stim

root = Path(__file__).resolve().parent.parent


def replay(c, faults, seed):
    noisy = stim.Circuit()
    by_location = {(i, q): choice for i, q, choice in faults}
    if len(by_location) != len(faults):
        raise ValueError("repeated physical location")
    for i, inst in enumerate(c):
        name = inst.name
        targets = inst.targets_copy()
        if name in ("DEPOLARIZE1", "DEPOLARIZE2"):
            width = int(name[-1])
            for start in range(0, len(targets), width):
                pattern = by_location.pop((i, targets[start].value), 0)
                for q in targets[start : start + width]:
                    letter = "IXZY"[pattern & 3]
                    if letter != "I":
                        noisy.append(letter, [q.value])
                    pattern >>= 2
                if pattern:
                    raise ValueError("unknown fault choice")
        elif name in ("M", "MX", "X_ERROR", "Z_ERROR"):
            pauli = "X" if name in ("M", "X_ERROR") else "Z"
            for q in targets:
                choice = by_location.pop((i, q.value), 0)
                if choice == 1:
                    noisy.append(pauli, [q.value])
                elif choice:
                    raise ValueError("invalid flip")
            if name in ("M", "MX"):
                noisy.append(name, targets)
        else:
            noisy.append(inst)
    if by_location:
        raise ValueError("unknown fault location")
    bits = noisy.compile_sampler(seed=seed).sample(shots=16)
    signals = (
        c.without_noise()
        .compile_m2d_converter()
        .convert(measurements=bits, append_observables=True)
    )
    if signals[:, : c.num_detectors].any():
        raise ValueError("detected fault")
    obs = signals[:, c.num_detectors :]
    if not obs[0].any() or (obs != obs[0]).any():
        raise ValueError("logical action")
    return [int(j) for j in obs[0].nonzero()[0]]


for line in (root / "receipts/isolated.log").read_text().splitlines()[1:-1]:
    r = json.loads(line)
    for s in "XZ":
        circ = stim.Circuit.from_file(
            root / "pr_staging/circuits" / r["slug"] / f"memory_{s.lower()}.stim"
        )
        faults = r[s]["memory"]["physical_witness"]
        print(
            json.dumps(
                dict(
                    slug=r["slug"],
                    memory=s,
                    faults=faults,
                    shots=16,
                    seed=173,
                    logical_flips=replay(circ, faults, 173),
                    detection_events=0,
                )
            )
        )
