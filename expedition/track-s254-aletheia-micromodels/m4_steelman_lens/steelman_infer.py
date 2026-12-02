"""aletheia-steelman-lens: shared featurizer, dual-stream model, INT8 codec, fail-closed CLI.

CPU-only. All vocab/TF-IDF/scaler state is fit on TRAIN ONLY and serialized with the
checkpoint. Weights live under $HOME/hf-releases/aletheia-micromodels/m4-steelman-lens/.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import re
import sys
from collections import Counter
from pathlib import Path

import numpy as np
import torch
import torch.nn as nn

LABELS_L2 = ["L2_VERIFIED_SOUND", "L2_PROTOTYPE_FRICTION", "L2_REAL_OBSTRUCTION"]
LABELS_L5 = ["L5_SCOPE_HONEST", "L5_SCOPE_INFLATION", "L5_VOCAB_SMUGGLING"]
TOKEN_RE = re.compile(r"[a-z0-9]+")
NUM_RE = re.compile(r"\d")
CAVEAT_CUES = frozenset(
    "however but although caveat limitation partial preliminary only restricted scope unless "
    "except not no cannot fails limited narrow modest bounded specific within".split()
)
FORMAT = "m4-steelman-int8-v1"


def release_dir() -> Path:
    return Path.home() / "hf-releases" / "aletheia-micromodels" / "m4-steelman-lens"


def corpus_path() -> Path:
    return release_dir() / "data" / "steelman_corpus.jsonl"


def tokenize(text: str) -> list[str]:
    return TOKEN_RE.findall((text or "").lower())


def _softmax(x: np.ndarray) -> np.ndarray:
    e = np.exp(x - np.max(x, axis=-1, keepdims=True))
    return e / e.sum(axis=-1, keepdims=True)


# --- B0 deterministic keyword baseline -------------------------------------
_L2_CUES = (
    frozenset("verified verify proof proved proven theorem closed pass passed certificate "
              "certified identical sound complete exact rigorous validated confirmed qed lean "
              "checked success unlocked bit".split()),
    frozenset("prototype partial partially workaround todo pending friction fragile heuristic "
              "approximate stub scaffold draft incomplete limited caveat however brittle hack "
              "temporary naive preliminary repairable falsified repair fix bug defect survivor "
              "delta revision retry".split()),
    frozenset("blocked block fails failed fail failure error cannot unable missing broken crash "
              "timeout denied refused invalid undefined exception unsolved sorry admit axiom "
              "postulate unproven gap obstruction stuck abort impossible impossibility license "
              "wall contradiction regime rejected quarantine".split()),
)
_L5_CUES = (
    frozenset("limited limit scope scoped partial preliminary caveat specific bounded narrow "
              "modest small local restricted only within honest note".split()),
    frozenset("revolutionary groundbreaking novel unprecedented world first ultimate complete "
              "universal definitive optimal superior remarkable extraordinary massive huge "
              "significant breakthrough guaranteed proves solves best state art sota advance "
              "paradigm powerful robust seamless comprehensive".split()),
    frozenset("sorry admit axiom postulate assume assumed conjecture unproven believe trust "
              "opaque magic placeholder stub simulated mock fake pretend hardcoded synthetic toy "
              "analog analogous mirrors equivalent transfer cross domain shared vocabulary "
              "operator map smuggling quarantine".split()),
)


def keyword_baseline(claim: str, evidence: str):
    toks = tokenize(claim) + tokenize(evidence)
    s2 = np.array([sum(t in c for t in toks) for c in _L2_CUES], dtype=np.float64)
    s5 = np.array([sum(t in c for t in toks) for c in _L5_CUES], dtype=np.float64)
    return int(s2.argmax()), int(s5.argmax()), _softmax(s2), _softmax(s5)


# --- Featurizer (fit on TRAIN ONLY) ----------------------------------------
class Featurizer:
    def __init__(self, vocab_size: int = 2048):
        self.vocab_size = vocab_size
        self.vocab: list[str] = []
        self.word2idx: dict[str, int] = {}
        self.idf = np.zeros(0, dtype=np.float32)
        self.mean = np.zeros(3, dtype=np.float32)
        self.std = np.ones(3, dtype=np.float32)

    @staticmethod
    def _scalars(ct: list[str], et: list[str]) -> np.ndarray:
        cs, es = set(ct), set(et)
        union = cs | es
        jac = len(cs & es) / len(union) if union else 0.0
        alltok = ct + et
        num = sum(bool(NUM_RE.search(t)) for t in alltok) / len(alltok) if alltok else 0.0
        cc = sum(t in CAVEAT_CUES for t in ct) / len(ct) if ct else 0.0
        ec = sum(t in CAVEAT_CUES for t in et) / len(et) if et else 0.0
        return np.array([jac, num, cc - ec], dtype=np.float32)

    def fit(self, rows: list[dict]):
        df: Counter = Counter()
        raw = []
        for r in rows:
            ct, et = tokenize(r["claim_text"]), tokenize(r["evidence_excerpt"])
            df.update(set(ct) | set(et))
            raw.append(self._scalars(ct, et))
        n = len(rows)
        self.vocab = sorted(df, key=lambda w: (-df[w], w))[: self.vocab_size]
        self.word2idx = {w: i for i, w in enumerate(self.vocab)}
        self.idf = np.array(
            [math.log((1 + n) / (1 + df[w])) + 1 for w in self.vocab], dtype=np.float32
        )
        raw = np.stack(raw) if raw else np.zeros((0, 3), dtype=np.float32)
        self.mean = raw.mean(axis=0)
        self.std = np.maximum(raw.std(axis=0), 1e-6)
        return self

    def transform(self, rows: list[dict]) -> dict[str, torch.Tensor]:
        n, v = len(rows), len(self.vocab)
        claim = np.zeros((n, v), dtype=np.float32)
        evid = np.zeros((n, v), dtype=np.float32)
        scal = np.zeros((n, 3), dtype=np.float32)
        for i, r in enumerate(rows):
            ct, et = tokenize(r["claim_text"]), tokenize(r["evidence_excerpt"])
            for toks, mat in ((ct, claim), (et, evid)):
                for w, c in Counter(toks).items():
                    j = self.word2idx.get(w)
                    if j is not None:
                        mat[i, j] = 1.0 + math.log(c)
            scal[i] = self._scalars(ct, et)
        claim *= self.idf
        evid *= self.idf
        claim /= np.maximum(np.linalg.norm(claim, axis=1, keepdims=True), 1e-12)
        evid /= np.maximum(np.linalg.norm(evid, axis=1, keepdims=True), 1e-12)
        scal = (scal - self.mean) / self.std
        return {
            "claim": torch.from_numpy(claim),
            "evidence": torch.from_numpy(evid),
            "absdiff": torch.from_numpy(np.abs(claim - evid)),
            "prod": torch.from_numpy(claim * evid),
            "scalars": torch.from_numpy(scal),
        }

    def state(self) -> dict:
        return {"vocab_size": self.vocab_size, "vocab": self.vocab,
                "idf": self.idf.tolist(), "mean": self.mean.tolist(), "std": self.std.tolist()}

    @classmethod
    def from_state(cls, s: dict) -> "Featurizer":
        f = cls(s["vocab_size"])
        f.vocab = list(s["vocab"])
        f.word2idx = {w: i for i, w in enumerate(f.vocab)}
        f.idf = np.array(s["idf"], dtype=np.float32)
        f.mean = np.array(s["mean"], dtype=np.float32)
        f.std = np.array(s["std"], dtype=np.float32)
        return f


# --- Models ----------------------------------------------------------------
class DualStreamLens(nn.Module):
    """Shared claim/evidence trunk + explicit cross-interaction feeding two heads + abstain."""

    def __init__(self, vocab: int, hidden: int = 128, inter: int = 64):
        super().__init__()
        self.config = {"vocab": vocab, "hidden": hidden, "inter": inter}
        self.trunk = nn.Sequential(nn.Linear(vocab, hidden), nn.ReLU())
        self.inter = nn.Sequential(nn.Linear(2 * vocab + 3, inter), nn.ReLU())
        self.fusion = nn.Sequential(nn.Linear(4 * hidden + inter, hidden), nn.ReLU())
        self.head_l2 = nn.Linear(hidden, 3)
        self.head_l5 = nn.Linear(hidden, 3)
        self.head_abstain = nn.Linear(hidden, 2)

    def forward(self, claim, evidence, absdiff, prod, scalars):
        hc, he = self.trunk(claim), self.trunk(evidence)
        hx = self.inter(torch.cat([absdiff, prod, scalars], dim=1))
        z = self.fusion(torch.cat([hc, he, (hc - he).abs(), hc * he, hx], dim=1))
        return self.head_l2(z), self.head_l5(z), self.head_abstain(z)


class ConcatMLP(nn.Module):
    """B2: single-stream concat MLP, no cross-interaction, no dual-head sharing."""

    def __init__(self, vocab: int, hidden: int = 48):
        super().__init__()
        self.trunk = nn.Sequential(nn.Linear(2 * vocab, hidden), nn.ReLU())
        self.head_l2 = nn.Linear(hidden, 3)
        self.head_l5 = nn.Linear(hidden, 3)

    def forward(self, claim, evidence):
        z = self.trunk(torch.cat([claim, evidence], dim=1))
        return self.head_l2(z), self.head_l5(z)


class TfidfLinear(nn.Module):
    """B1: linear multi-class heads on concatenated claim+evidence TF-IDF."""

    def __init__(self, vocab: int):
        super().__init__()
        self.head_l2 = nn.Linear(2 * vocab, 3)
        self.head_l5 = nn.Linear(2 * vocab, 3)

    def forward(self, claim, evidence):
        x = torch.cat([claim, evidence], dim=1)
        return self.head_l2(x), self.head_l5(x)


def _fwd(model, kind, T, idx):
    if kind == "M4":
        return model(T["claim"][idx], T["evidence"][idx], T["absdiff"][idx],
                     T["prod"][idx], T["scalars"][idx])
    return model(T["claim"][idx], T["evidence"][idx])


# --- Metrics ---------------------------------------------------------------
def macro_f1(y_true: np.ndarray, y_pred: np.ndarray, n: int = 3) -> float:
    f1s = []
    for c in range(n):
        tp = int(np.sum((y_true == c) & (y_pred == c)))
        fp = int(np.sum((y_true != c) & (y_pred == c)))
        fn = int(np.sum((y_true == c) & (y_pred != c)))
        p = tp / (tp + fp) if tp + fp else 0.0
        r = tp / (tp + fn) if tp + fn else 0.0
        f1s.append(2 * p * r / (p + r) if p + r else 0.0)
    return float(sum(f1s) / n)


def macro_auroc(y_true: np.ndarray, probs: np.ndarray, n: int = 3) -> float:
    aucs = []
    for c in range(n):
        pos = probs[y_true == c, c]
        neg = probs[y_true != c, c]
        if len(pos) == 0 or len(neg) == 0:
            continue
        gt = float(np.sum(pos[:, None] > neg[None, :]))
        eq = float(np.sum(pos[:, None] == neg[None, :]))
        aucs.append((gt + 0.5 * eq) / (len(pos) * len(neg)))
    return float(sum(aucs) / len(aucs)) if aucs else 0.0


# --- Training / evaluation -------------------------------------------------
def fit_classifier(model, kind, T, y2, y5, tr, va, seed, epochs=18, bs=64, lr=1e-3, abstain_w=0.3):
    torch.manual_seed(seed)
    np.random.seed(seed)
    opt = torch.optim.Adam(model.parameters(), lr=lr, weight_decay=1e-5)

    def cw(y):
        cnt = np.bincount(y[tr].numpy(), minlength=3).astype(np.float64)
        w = np.sqrt(len(tr) / (3.0 * np.maximum(cnt, 1)))
        return torch.tensor(w / w.mean(), dtype=torch.float32)

    w2, w5 = cw(y2), cw(y5)
    best_val, best_state = -1.0, None
    for _ in range(epochs):
        model.train()
        perm = tr[torch.randperm(len(tr))]
        for s in range(0, len(perm), bs):
            idx = perm[s:s + bs]
            out = _fwd(model, kind, T, idx)
            loss = nn.functional.cross_entropy(out[0], y2[idx], weight=w2)
            loss = loss + nn.functional.cross_entropy(out[1], y5[idx], weight=w5)
            if kind == "M4":
                tgt = ((out[0].argmax(1) == y2[idx]) & (out[1].argmax(1) == y5[idx])).long()
                loss = loss + abstain_w * nn.functional.cross_entropy(out[2], tgt)
            opt.zero_grad()
            loss.backward()
            opt.step()
        model.eval()
        with torch.no_grad():
            o = _fwd(model, kind, T, va)
            vf = 0.5 * (macro_f1(y2[va].numpy(), o[0].argmax(1).numpy())
                        + macro_f1(y5[va].numpy(), o[1].argmax(1).numpy()))
        if vf > best_val:
            best_val = vf
            best_state = {k: v.detach().clone() for k, v in model.state_dict().items()}
    if best_state is not None:
        model.load_state_dict(best_state)
    return model, float(best_val)


@torch.no_grad()
def evaluate(model, kind, T, idx):
    model.eval()
    out = _fwd(model, kind, T, idx)
    p2 = torch.softmax(out[0], dim=1).numpy()
    p5 = torch.softmax(out[1], dim=1).numpy()
    ab = torch.softmax(out[2], dim=1).numpy() if kind == "M4" else None
    return p2.argmax(1), p5.argmax(1), p2, p5, ab


# --- INT8 codec + fail-closed loading --------------------------------------
def quantize_state(sd: dict) -> dict:
    q, scales, fp = {}, {}, {}
    for k, v in sd.items():
        if k.endswith(".weight") and v.ndim == 2:
            s = v.abs().amax(dim=1).clamp(min=1e-8) / 127.0
            q[k] = torch.round(v / s[:, None]).clamp(-127, 127).to(torch.int8)
            scales[k] = s
        else:
            fp[k] = v.detach().clone()
    return {"q": q, "scales": scales, "fp": fp}


def dequantize_state(qd: dict) -> dict:
    sd = {k: t.float() * qd["scales"][k][:, None] for k, t in qd["q"].items()}
    sd.update({k: v.clone() for k, v in qd["fp"].items()})
    return sd


def save_int8(path: Path, model: DualStreamLens, feat: Featurizer, meta: dict):
    blob = {"format": FORMAT, "config": model.config, "quant": quantize_state(model.state_dict()),
            "feat": feat.state(), "meta": meta}
    torch.save(blob, path)


def sha256_file(path: Path) -> str:
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def load_sums(path: Path) -> dict[str, str]:
    out = {}
    for line in Path(path).read_text().splitlines():
        if not line.strip():
            continue
        h, name = line.split(None, 1)
        out[name.strip().lstrip("*")] = h
    return out


def load_int8(path: Path):
    # Fail-closed: O_NOFOLLOW rejects symlink swaps; weights_only=True forbids arbitrary pickle.
    import os
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    with os.fdopen(fd, "rb") as fh:
        blob = torch.load(fh, map_location="cpu", weights_only=True)
    if blob.get("format") != FORMAT:
        raise ValueError("bad checkpoint format")
    model = DualStreamLens(**blob["config"])
    model.load_state_dict(dequantize_state(blob["quant"]))
    model.eval()
    return model, Featurizer.from_state(blob["feat"]), blob["meta"]


def predict_pair(model, feat, claim, evidence, tau=0.5):
    T = feat.transform([{"claim_text": claim, "evidence_excerpt": evidence}])
    with torch.no_grad():
        o2, o5, oa = model(T["claim"], T["evidence"], T["absdiff"], T["prod"], T["scalars"])
        p2 = torch.softmax(o2, 1)[0].numpy()
        p5 = torch.softmax(o5, 1)[0].numpy()
        pa = torch.softmax(oa, 1)[0].numpy()
    conf = float(pa[1])
    return {"l2": LABELS_L2[int(p2.argmax())], "l5": LABELS_L5[int(p5.argmax())],
            "l2_probs": p2.tolist(), "l5_probs": p5.tolist(),
            "abstain": "CONFIDENT" if conf >= tau else "UNCERTAIN", "prob_confident": conf}


def main(argv=None):
    ap = argparse.ArgumentParser(description="aletheia-steelman-lens INT8 inference (CPU, fail-closed)")
    ap.add_argument("--claim", required=True)
    ap.add_argument("--evidence", required=True)
    ap.add_argument("--checkpoint", default=str(release_dir() / "m4_steelman_lens_int8.pt"))
    ap.add_argument("--sums", default=str(release_dir() / "SHA256SUMS"))
    ap.add_argument("--tau", type=float, default=0.5)
    a = ap.parse_args(argv)
    ck, sums = Path(a.checkpoint), Path(a.sums)
    if not ck.is_file() or not sums.is_file():
        print("ERROR: checkpoint or SHA256SUMS missing (fail-closed)", file=sys.stderr)
        return 2
    expected = load_sums(sums).get(ck.name)
    actual = sha256_file(ck)
    if expected is None or expected != actual:
        print("ERROR: SHA256 mismatch (fail-closed)", file=sys.stderr)
        return 2
    model, feat, meta = load_int8(ck)
    tau = float(meta.get("abstain_tau", a.tau))
    print(json.dumps(predict_pair(model, feat, a.claim, a.evidence, tau), indent=2))
    return 0


if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    raise SystemExit(main())
