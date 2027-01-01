#!/usr/bin/env python3
"""Fixture, not a corpus.

Dimension d=8. Coordinates are the bayt#43 / LPI-494 minimal-pair battery
plus sort and a surface residual:

  0 polarity  1 role  2 scope  3 tense  4 evidential
  5 topic     6 sort  7 residual

Languages: ar en tr ja sw (protocol set) + vi (isolating control) + sa
(inflectional control). Swahili strings are a hand fixture, not training data.

A coordinate is 1 iff the two surface strings stay unequal after that
language's declared coarsener. Distance is Hamming on {0,1}^8.
"""
from __future__ import annotations

import re
import unicodedata

COORDS = [
    "polarity",
    "role",
    "scope",
    "tense",
    "evidential",
    "topic",
    "sort",
    "residual",
]


def squash(s: str) -> str:
    return re.sub(r"\s+", " ", s).strip()


def ar_root(s: str) -> str:
    """Drop pattern vowels and hamza. Consonants and word order stay."""
    return squash("".join(ch for ch in s if ch not in set("aiuAIU'")))


def en_stem(s: str) -> str:
    irreg = {"wrote": "write", "was": "be", "were": "be", "taught": "teach"}
    s = s.replace('"', "")
    out = []
    for w in s.split():
        w = irreg.get(w, w)
        w = re.sub(r"(ed|ing|s)$", "", w)
        out.append(w)
    return squash(" ".join(out))


def drop_plus(s: str) -> str:
    """Delete bound chunks marked +xxx. Free words and stems stay."""
    s = re.sub(r"\+[A-Za-z]+", "", s)
    return squash(s)


def ja_stem(s: str) -> str:
    particles = {"wa", "ga", "wo", "ni", "de", "mo"}
    s = re.sub(r"#[A-Za-z]+", "", s)
    s = drop_plus(s)
    return squash(" ".join(t for t in s.split() if t not in particles))


def sw_stem(s: str) -> str:
    """Delete bracketed class/tense/negation/voice affixes."""
    return squash(re.sub(r"\[[^\]]+\]", "", s))


def vi_coarsen(s: str) -> str:
    nfd = unicodedata.normalize("NFD", s)
    bare = "".join(ch for ch in nfd if unicodedata.category(ch) != "Mn")
    drop = {"con", "cai", "chiec", "qua", "cay", "hot", "tam"}
    return squash(" ".join(t for t in bare.split() if t not in drop))


def sa_stem(s: str) -> str:
    """Keep only *stem* interiors. Vibhakti and tense affixes sit outside the stars."""
    toks = []
    for tok in s.split():
        stems = re.findall(r"\*([^*]+)\*", tok)
        if stems:
            toks.append("".join(stems))
        elif "+" not in tok:
            toks.append(tok)
    return squash(" ".join(toks))


# (left, right) surface pairs. ASCII romanization, declared in the notes.
PAIRS: dict[str, list[tuple[str, str]]] = {
    "ar": [
        ("lam yaktub", "yaktub"),
        ("kataba", "'aktaba"),
        ("lam yaktub kull", "kull lam yaktub"),
        ("kataba", "sayaktub"),
        ("qila kataba", "shahidtu kataba"),
        ("alwaladu kataba", "kataba alwaladu"),
        ("kataba", "katabat"),
        ("kataba", "kutiba"),
    ],
    "en": [
        ("he did not write", "he did write"),
        ("Ali taught Maya", "Maya taught Ali"),
        ("not every child wrote", "every child did not write"),
        ("he wrote", "he will write"),
        ("he reportedly wrote", "he wrote"),
        ("the book he wrote", "he wrote the book"),
        ("two sheets of paper", "two rolls of paper"),
        ('said "no"', "said no"),
    ],
    "tr": [
        ("gel+me+di", "gel+di"),
        ("Ali+yi Maya gor+du", "Ali Maya+yi gor+du"),
        ("her cocuk gel+me+di", "cocuk gel+me+di"),
        ("gel+di", "gel+ecek"),
        ("gel+di", "gel+mis"),
        ("kitap ise gel+di", "gel+di"),
        ("cocuk+lar", "cocuk"),
        ("yaz+il+di", "yaz+di"),
    ],
    "ja": [
        ("tabe+nai", "tabe+ru"),
        ("Ali ga Maya wo mi+ta", "Maya ga Ali wo mi+ta"),
        ("minna wo mi+nai", "minna wa mi+nai"),
        ("tabe+ta", "tabe+ru"),
        ("kuru+souda", "kuru"),
        ("hon wa tabe+ta", "hon ga tabe+ta"),
        ("san+hiki", "san+mai"),
        ("hashi#bridge", "hashi#chopstick"),
    ],
    "sw": [
        ("[ha]kula", "kula"),
        ("Ali [a]ona Maya", "Maya [a]ona Ali"),
        ("kila mtoto [ha]kuli", "mtoto [ha]kuli"),
        ("[li]kula", "[ta]kula"),
        ("eti [a]lima", "[a]lima"),
        ("kitabu [a]kisoma", "[a]kisoma kitabu"),
        ("[m]toto", "[wa]toto"),
        ("[li]kula[wa]", "[li]kula"),
    ],
    "vi": [
        ("không ăn", "ăn"),
        ("Lan dạy Mai", "Mai dạy Lan"),
        ("không phải mọi đứa ăn", "mọi đứa không ăn"),
        ("đã ăn", "sẽ ăn"),
        ("nghe nói ăn", "ăn"),
        ("cơm thì ăn", "ăn cơm"),
        ("một cây xoài", "một quả xoài"),
        ("ma", "má"),
    ],
    "sa": [
        ("na *gacchati*", "*gacchati*"),
        ("*rama*+h *sita*+m *pasyati*", "*rama*+m *sita*+h *pasyati*"),
        ("na sarve *gacchanti*", "sarve na *gacchanti*"),
        ("a+*gacch*+at", "*gacch*+isyati"),
        ("iti shrutam *gacchati*", "*gacchati*"),
        ("*pustaka*+m tu *path*+ati", "*path*+ati"),
        ("*phala*+m", "*phala*+h"),
        ("*pac*+yate", "*pac*+ati"),
    ],
}

COARSEN = {
    "ar": ar_root,
    "en": en_stem,
    "tr": drop_plus,
    "ja": ja_stem,
    "sw": sw_stem,
    "vi": vi_coarsen,
    "sa": sa_stem,
}

ORDER = ["ar", "en", "tr", "ja", "sw", "vi", "sa"]


def survival(lang: str) -> tuple[tuple[int, ...], tuple[int, ...], list[tuple[str, str, str, int]]]:
    fn = COARSEN[lang]
    bits = []
    pre = []
    detail = []
    for (a, b), name in zip(PAIRS[lang], COORDS):
        ca, cb = fn(a), fn(b)
        bit = int(ca != cb)
        pre_bit = int(squash(a) != squash(b))
        bits.append(bit)
        pre.append(pre_bit)
        detail.append((name, ca, cb, pre_bit))
    return tuple(bits), tuple(pre), detail


def hamming(u: tuple[int, ...], v: tuple[int, ...]) -> int:
    return sum(x != y for x, y in zip(u, v))


def hamming_on(u: tuple[int, ...], v: tuple[int, ...], mask: tuple[int, ...]) -> tuple[int, int]:
    """Hamming on coordinates where mask is 1. Returns (distance, support)."""
    diffs = 0
    support = 0
    for x, y, m in zip(u, v, mask):
        if m:
            support += 1
            diffs += int(x != y)
    return diffs, support


def main() -> None:
    vecs = {}
    pres = {}
    print(f"dimension d={len(COORDS)} coords={COORDS}")
    for lang in ORDER:
        bits, pre, detail = survival(lang)
        vecs[lang] = bits
        pres[lang] = pre
        destroyed = [COORDS[i] for i, b in enumerate(bits) if b == 0]
        induced = [COORDS[i] for i, (b, p) in enumerate(zip(bits, pre)) if p == 1 and b == 0]
        print(f"{lang} v={''.join(map(str, bits))} pre={''.join(map(str, pre))} "
              f"weight={sum(bits)} d_H(v,1)={len(COORDS) - sum(bits)} "
              f"induced={induced} zero_bits={destroyed}")
        for name, ca, cb, pre_bit in detail:
            flag = "KEEP" if ca != cb else "MERGE"
            print(f"    {flag:5} pre={pre_bit} {name:12} |{ca}| vs |{cb}|")
    print("pairwise Hamming on all 8 coordinates")
    header = "     " + " ".join(f"{lang:>4}" for lang in ORDER)
    print(header)
    for a in ORDER:
        row = [f"{hamming(vecs[a], vecs[b]):4d}" for b in ORDER]
        print(f"{a:>4} " + " ".join(row))
    print("distance from vi, full d=8, and on coordinates pre-distinct in both")
    for lang in ORDER:
        both = tuple(x & y for x, y in zip(pres["vi"], pres[lang]))
        d_full = hamming(vecs["vi"], vecs[lang])
        d_ind, support = hamming_on(vecs["vi"], vecs[lang], both)
        print(f"  d_H(vi,{lang})={d_full}/8  d_pre={d_ind}/{support}")


if __name__ == "__main__":
    main()
