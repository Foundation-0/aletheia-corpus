"""Reproduce the original tile-based identifier counts, holding occurrences fixed."""

import re
from collections import Counter
from corpus import corpus


def audit_horizon():
    counts = Counter()
    for doc in corpus()["test"][0]:
        seen = {}
        for offset in range(0, len(doc), 2048):
            for m in re.finditer(rb"[A-Za-z_]\w{2,}", doc[offset : offset + 2048]):
                i = offset + m.start()
                previous = seen.get(m[0])
                seen[m[0]] = i
                if m.start() < 512:
                    continue
                counts["eligible"] += 1
                if previous is None:
                    counts["new"] += 1
                elif i - previous < 512:
                    counts["local"] += 1
                elif i // 2048 == previous // 2048:
                    counts["within_2048"] += 1
                elif i // 4096 == previous // 4096:
                    counts["recovered_at_4096"] += 1
                else:
                    counts["still_across_reset"] += 1
    counts["across_2048"] = counts["recovered_at_4096"] + counts["still_across_reset"]
    assert [counts[k] for k in ("eligible", "local", "within_2048", "across_2048")] == [
        25998,
        12180,
        2744,
        5280,
    ]
    return dict(counts)


if __name__ == "__main__":
    print(audit_horizon())
