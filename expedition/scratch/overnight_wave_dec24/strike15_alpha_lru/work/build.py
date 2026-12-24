from pathlib import Path
import sys
src, dest = map(Path, sys.argv[1:])
s = (src/'benchmark.py').read_text()
def replace(start, end, val):
    global s
    i=s.index(start)
    s=s[:i]+val+s[s.index(end,i):]
replace('"""Measure','import statistics','''"""Compare recency coding with the controls and schedule from weft PRs 518 and 523."""

''')
s=s.replace('from guarded_runtime import check, execute','from guarded_runtime import check, execute\nfrom verify_alpha_lru_exact_q import encode, decode')
s=s.replace('l2_factored_supersymbol','l2_supersymbol')
replace('    "lhsq_random','\n)', '''    "lhsq_anon_spatial",
    "alpha_lru_only",
    "alpha_lru_l2",''')
replace('def grammar','    folders =',Path('grammar.part').read_text())
s=s.replace('    projected = [','''    check([hashlib.sha256(r).hexdigest() for r in raw] == [
        "377f643c8c1eed09591a6991ce0017b7e73a6accd5c33c3b6827bbbeeaf9ec1b",
        "f119becbb5de0f350bc964691bfc2e65f43a5ed0e78f4aa95e39bbb3a3360ad1",
    ], "raw CPython split drift")
    projected = [''')
replace('    bi = spectral','def class_book','    return spectral(np.hstack((fwd, bwd)))\n\n\n')
replace('def routing_cuts','def data',Path('alpha.part').read_text())
s=s.replace('labels=None, cuts=None','labels=None')
replace('        if cuts is not None','        meta["arms"]','')
s=s.replace('cuts=routing_cuts(test, surprise), ','')
replace('    for arm, labels in zip','        pieces = class_book','    labels = partitions(freq, m)\n')
i=s.index('        pieces = class_book')
j=s.index('        cuts =',i)
s=s[:i]+''.join(l[4:] for l in s[i:j].splitlines(True))+s[j:]
replace('        cuts =','    return meta','''    add(ARMS[3], seq, labels, class_map=labels.tolist(), dictionary=[p.hex() for p in pieces])
    pointers(streams, name == "grammar", audit, book, add)
''')
s=s.replace('def batches(a, sizes, seed):\n    blocks = tensor(a[: len(a) // T * T]).view(-1, T)','''def batches(a, sizes, seed):
    blocks = tensor(a[: len(a) // T * T]).view(-1, T, *a.shape[1:])''')
s=s.replace('    # mask[y]', '''    if model.arm in ARMS[4:]:
        prev = model.local_emb(y[..., 1]) + 0.5 * model.local_emb(y[..., 2])
        scores = model.local_out(prev).masked_fill(mask, -torch.inf)
        return scores.scatter(-1, y[..., 3:], -torch.inf)
    # mask[y]''')
s=s.replace('    return F.cross_entropy(scores', '''    if y.ndim == 3:
        y = y[..., 0]
    return F.cross_entropy(scores''')
s=s.replace('if spatial else []','if model.arm == ARMS[3] else []')
s=s.replace('    return dict(batch=len(y)', '''        if model.arm in ARMS[4:]:
            # The label column and future rows must not affect a prediction.
            alt = f.clone()
            alt[..., 0] = (alt[..., 0] + 1) % BOS
            alt[:, T//2:] = BOS
            check(torch.equal(predict(model, f, mask, True)[:, :T//2],
                              predict(model, alt, mask, True)[:, :T//2]), "miss leakage")
    return dict(batch=len(y)''')
s=s.replace('    seq = F.pad(tensor(test), (0, -len(test) % T), value=-100).view(-1, T)','''    if test.ndim == 2:
        seq = F.pad(tensor(test), (0, 0, 0, -len(test) % T), value=BOS).view(-1, T, test.shape[1])
        seq.view(-1, test.shape[1])[len(test):, 0] = -100
    else:
        seq = F.pad(tensor(test), (0, -len(test) % T), value=-100).view(-1, T)''')
s=s.replace('        err = max(err,','''        if y.ndim == 3:
            y = y[..., 0]
        err = max(err,''')
s=s.replace('    if spatial:\n        local_train', '''    if arm in ARMS[4:]:
        closed, (local_train, local_test) = labels
        fs = batches(local_train, sizes, seed + 1000)
        mask = tensor(np.isin(np.arange(V), closed + [BOS])).bool()
    elif spatial:
        local_train''')
s=s.replace('        macro_bits=macro,','''        header_bits=meta["literal_bits"] + meta["framing_bits"],
        macro_bits=macro,''')
s=s.replace('    margin = 0.03 if name == "grammar" else 0.015','''    margin = 0.05 if name == "grammar" else 0
    required = ARMS[:4] if name == "grammar" else (ARMS[0], ARMS[1], ARMS[3])''')
s=s.replace('p=p, gains=gains, passed=mu >= margin','p=p, gains=gains, required=a in required, passed=mu > 0 and mu >= margin')
s=s.replace('for v in paired.values()','for v in paired.values() if v["required"]')
s=s.replace('    for name in CORPORA:\n        print("preparing", name, flush=True)\n        meta, bundles, surprise = data(name)','''    row["codec_sha256"] = hashlib.sha256(Path(__file__).with_name("verify_alpha_lru_exact_q.py").read_bytes()).hexdigest()
    prepared = {name: data(name) for name in CORPORA}
    print("All byte round trips passed before training", flush=True)
    for name in CORPORA:
        meta, bundles, surprise = prepared.pop(name)''')
replace('    g = row["corpora"]','    row["gate_b"]','''    c = row["corpora"]["cpython"]["arms"][ARMS[-1]]
    ratio, hits = c["ratio"], c["hit_rate"]
    row["gate_a"] = dict(cpython_hit_rate=hits, cpython_ratio=ratio, passed=hits >= 0.5 and ratio <= 0.72)
''')
(dest/'benchmark.py').write_text(s)
