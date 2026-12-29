import math
import torch
import torch.nn.functional as F
from tokenizers import Tokenizer
from data import check, digest, wiki, hub


def tokens(root, report, part, offset, n, width):
    if part == "arc":
        import pyarrow.parquet as pq

        path = (
            hub
            / "datasets--allenai--ai2_arc/snapshots/210d026faf9955653af8916fad021475a3f00453/ARC-Challenge/test-00000-of-00001.parquet"
        )
        text = "\n\n".join(
            row["question"] + "\n" + "\n".join(row["choices"]["text"])
            for row in pq.read_table(path).to_pylist()
        )
        sha = digest(path.read_bytes())
    elif part == "math":
        import pyarrow.parquet as pq

        path = (
            hub
            / "datasets--openai--gsm8k/snapshots/740312add88f781978c0658806c59bc2815b9866/main/test-00000-of-00001.parquet"
        )
        text = "\n\n".join(
            row["question"] + "\n" + row["answer"]
            for row in pq.read_table(path).to_pylist()
        )
        sha = digest(path.read_bytes())
    else:
        text, sha = wiki(part)
    tokenizer = Tokenizer.from_file(str(root / "tokenizer.json"))
    ids = torch.tensor(
        tokenizer.encode(text, add_special_tokens=False).ids[
            offset : offset + n * width
        ]
    )
    check(ids.numel() == n * width, "source too short")
    report.setdefault("sources", []).append(
        dict(
            part=part,
            offset=offset,
            rows=n,
            width=width,
            file_sha256=sha,
            ids_sha256=digest(ids.numpy().tobytes()),
        )
    )
    return ids.view(n, width)


def measure(z, ref, targets, temp):
    rows = []
    for pred, teacher, ids in zip(
        z.split(64), ref.split(64), targets.flatten().split(64), strict=True
    ):
        out = pred.cuda().float()
        p, q = teacher.cuda().float().log_softmax(1), out.log_softmax(1)
        y = ids.cuda()
        rows.append(
            torch.stack(
                (
                    -q.gather(1, y[:, None]).flatten(),
                    F.cross_entropy(out / temp, y, reduction="none"),
                    (p.exp() * (p - q)).sum(1, dtype=torch.double),
                    p.argmax(1) == q.argmax(1),
                ),
                1,
            ).cpu()
        )
    obs = torch.cat(rows).view(*targets.shape, 4)
    nll, fitted, kl, agreement = obs.mean((0, 1)).tolist()
    return dict(
        windows=obs.mean(1).tolist(),
        temperature=temp,
        nll=nll,
        ppl=math.exp(nll),
        fitted_ppl=math.exp(fitted),
        kl=kl,
        top1=100 * agreement,
    )
