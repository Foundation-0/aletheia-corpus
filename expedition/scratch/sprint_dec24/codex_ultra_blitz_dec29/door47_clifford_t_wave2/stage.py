"""Make a deterministic archive of the public study and its own hash manifest."""

from hashlib import sha256
from pathlib import Path
import re
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

ROOT = Path(__file__).resolve().parent
PREFIX = "studies/clifford-t-wave2/"
REPORT = "DOOR47_CLIFFORD_T_WAVE2_REPORT.md"
CHECKER = "verify_door47_clifford_t_wave2.py"
ARCHIVE = "clifford-t-wave2.zip"
ALLOW = [
    ".gitignore",
    REPORT,
    CHECKER,
    "run_r4.sh",
    "rebuild.sh",
    "fetch.py",
    "metrics.tsv",
    "scorecard.tsv",
    "scorecard.py",
    "frontier.tsv",
    "check_multipliers.py",
    "circuits/*.qc",
    "splits/*.tsv",
    "engine/*.py",
    "engine/*.c",
    "extras/*.py",
    "special/*.py",
    "special/*.md",
    "prior/*.py",
    "prior/*.tsv",
    "prior/*.md",
    "seeds/*.json",
    "seeds/*.license",
    "seeds/*.md",
    "seeds/previous/*.txt",
    "reference/PINNED",
    "reference/LICENSE.md",
    "receipts/*.txt",
    "receipts/*.tsv",
]


def listing(data):
    return "".join(
        f"{sha256(data[name]).hexdigest()}  {name}\n" for name in sorted(data)
    ).encode()


def public(name, data):
    if name in (REPORT, "special/README.md", "run_r4.sh"):
        s = data.decode().replace(CHECKER, "verify.py")
        s = s.replace("Door 47 · ", "").replace("Door 32, PR", "Previous study, PR")
        s = s.replace("Door 32", "Previous").replace("Door 47", "Wave 2")
        s = s.replace("SOP-27 Why-Peel · The algebra", "The algebra")
        s = s.split("\nThe [PR staging manifest]")[0].rstrip() + "\n"
        data = s.encode()
    name = {REPORT: "README.md", CHECKER: "verify.py"}.get(name, name)
    if re.search(rb"(?i)door[ _]?(?:47|32)\b|sop-27", data):
        raise ValueError(name)
    return name, data


def main():
    local, shipped = {}, {}
    for pattern in ALLOW:
        paths = sorted(ROOT.glob(pattern))
        if not paths:
            raise ValueError(pattern)
        for path in paths:
            name = path.relative_to(ROOT).as_posix()
            if path.is_symlink() or name in local:
                raise ValueError(name)
            local[name] = path.read_bytes()
            dest, data = public(name, local[name])
            shipped[dest] = data
    if (
        sum(x.endswith(".qc") for x in shipped) != 45
        or sum(x.startswith("splits/") for x in shipped) != 5
    ):
        raise ValueError("circuit coverage")
    shipped["SHA256SUMS"] = listing(shipped)
    with ZipFile(ROOT / ARCHIVE, "w") as z:
        for name, data in sorted(shipped.items()):
            info = ZipInfo(PREFIX + name, date_time=(2026, 12, 29, 0, 0, 0))
            info.create_system = 3
            info.external_attr = (0o100755 if name.endswith(".sh") else 0o100644) << 16
            z.writestr(info, data, compress_type=ZIP_DEFLATED, compresslevel=6)
    for name in [ARCHIVE, "PR_STAGING_MANIFEST.md", "stage.py"]:
        local[name] = (ROOT / name).read_bytes()
    for row in (ROOT / "reference/PINNED").read_text().splitlines():
        digest, path = row.split()
        name = "reference/" + path
        local[name] = (ROOT / name).read_bytes()
        if sha256(local[name]).hexdigest() != digest:
            raise ValueError(name)
    (ROOT / "SHA256SUMS").write_bytes(listing(local))
    print(f"{len(shipped)} files in {ARCHIVE}, {len(local)} local digests")


if __name__ == "__main__":
    main()
