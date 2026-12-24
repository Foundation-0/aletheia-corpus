import hashlib
from pathlib import Path


def corpus(base=Path("/usr/lib/python3.14")):
    out = {}
    for name, path, count, ref in [
        (
            "train",
            base,
            154,
            "377f643c8c1eed09591a6991ce0017b7e73a6accd5c33c3b6827bbbeeaf9ec1b",
        ),
        (
            "test",
            base / "email",
            20,
            "f119becbb5de0f350bc964691bfc2e65f43a5ed0e78f4aa95e39bbb3a3360ad1",
        ),
    ]:
        docs = [f.read_bytes() for f in sorted(path.glob("*.py"))]
        digest = hashlib.sha256(b"\n".join(docs)).hexdigest()
        if len(docs) != count or digest != ref:
            raise ValueError((path, len(docs), digest))
        out[name] = (
            docs,
            dict(
                path=str(path / "*.py"),
                files=count,
                sha256=digest,
                bytes=sum(map(len, docs)),
            ),
        )
    return out


if __name__ == "__main__":
    for _, meta in corpus().values():
        print(meta)
