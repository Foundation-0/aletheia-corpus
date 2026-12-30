"""Independent checker for repeated-round distance. No imports from the search."""



def require(ok, why):
    if not ok:
        raise ValueError(why)


def exclude_history(support, choices, spare):
    """Exclude arbitrary-length histories using the projected support.
    The remaining budget can pay for at most one readout-only flip.
    Work backwards from the ideal close, stripping a last nonempty round.
    """
    if spare < 0:
        return
    require(spare <= 1, 'memory gap')
    # Any final round containing only m=0-capable events can be
    # absorbed into its predecessor by moving all its events there
    # with m=0. An all-flexible prefix itself fits one silent round.
    labels = sorted(support, key=lambda s: (0 not in choices[s], len(choices[s]), s))
    n = len(labels)
    flexible = sum(0 in choices[s] for s in labels)
    anchors = ((1 << n) - 1) ^ ((1 << flexible) - 1)
    # An event with m=s can be moved to the predecessor with m=0
    # when that option exists. Thus omitting its zero delayed word
    # loses no candidate, including when a clean round is prepended.
    variants = [tuple(sorted({s ^ m for m in choices[s] if m != s or 0 not in choices[s]}))
                for s in labels]
    masks = []
    for words in variants:
        mask = 0
        for word in words:
            mask |= word
        masks.append(mask)
    visited = set()

    def reachable(remaining, credit):
        if not remaining & anchors:
            return True
        key = (remaining, credit)
        if key in visited:
            return False
        visited.add(key)
        goal = rows = 0
        seq = []
        for i in range(n):
            bit = 1 << i
            if remaining & bit:
                goal ^= labels[i]
                seq.append((bit, rows, variants[i]))
                rows |= masks[i]
        if (goal & ~rows).bit_count() > credit:
            return False

        def choose(index, earlier, residual):
            bit, unseen, words = seq[index]
            if not bit & anchors and earlier & anchors == remaining & anchors:
                return False
            for w in words:
                r = residual ^ w
                if (r & ~unseen).bit_count() <= credit:
                    if index:
                        if choose(index - 1, earlier, r):
                            return True
                    elif reachable(earlier, credit - r.bit_count()):
                        return True
            if (residual & ~unseen).bit_count() <= credit:
                if index:
                    return choose(index - 1, earlier | bit, residual)
                if earlier | bit != remaining:
                    return reachable(earlier | bit, credit - residual.bit_count())
            return False
        return choose(len(seq) - 1, 0, goal)
    require(not reachable((1 << n) - 1, spare), 'shorter memory history')


def memory_witness(record, row, actions, channel, nontrivial):
    """Check a physical upper witness. Return the repeated-round minimum
    claimed for this sector. The caller runs exclude_history for every
    projected support strictly below this claim.
    """
    require(set(record) == {'rounds', 'distance'}, 'memory schema')
    rounds = record['rounds']
    d = record['distance']
    w = len(row['faults'])
    require(type(d) is int and row['projected_min'] <= d <= w, 'memory distance')
    require(type(rounds) is list and len(rounds) in (1, 2), 'memory horizon')
    require((d == w) == (len(rounds) == 1), 'memory threshold')
    count = 0
    data_flip = 0
    previous = [0, 0]
    for cycle in rounds:
        occupied = set()
        require(type(cycle) is list and cycle, 'empty memory round')
        first = previous
        previous = [0, 0]
        for t, wires, pauli in cycle:
            require(type(t) is int and type(wires) is list and all(type(i) is int for i in wires),
                    'memory coordinates')
            key = t, tuple(wires), pauli
            require(key in actions and key[:2] not in occupied, 'memory location')
            occupied.add(key[:2])
            count += 1
            event = actions[key]
            data_flip ^= event[channel]
            for j in (0, 1):
                first[j] ^= event[2 + 2 * j]
                previous[j] ^= event[3 + 2 * j]
        require(not any(first), 'memory detector')
    require(not any(previous), 'memory close')
    require(nontrivial(data_flip), 'memory logical')
    require(count == d, 'memory cost')
    return d
