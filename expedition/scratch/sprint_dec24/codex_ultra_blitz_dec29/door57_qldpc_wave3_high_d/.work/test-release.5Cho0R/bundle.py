"""Build two local archives. Only public submission inputs enter the smaller one."""

from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED
from hashlib import sha256
import subprocess


def paths():
    excluded = {"astra_ultra_door57.log", "SHA256SUMS", "ARCHIVES_SHA256SUMS"}
    for p in sorted(Path(".").iterdir()):
        if (
            p.name.startswith(".")
            or p.name == "__pycache__"
            or p.name in excluded
            or p.suffix == ".zip"
        ):
            continue
        if p.is_file():
            yield p
        elif p.name in ("candidates", "cpm", "lp", "patches", "recipes", "results"):
            for item in sorted(p.rglob("*")):
                if item.is_file() and not any(
                    x.startswith(".") or x == "__pycache__" for x in item.parts
                ):
                    yield item


def sums(items):
    return "".join(f"{sha256(p.read_bytes()).hexdigest()}  {p}\n" for p in items)


def archive(dest, files):
    with ZipFile(dest, "w", compression=ZIP_DEFLATED, compresslevel=6) as out:
        for p in files:
            info = ZipInfo(str(p), date_time=(2026, 12, 29, 0, 0, 0))
            info.external_attr = (
                0o100755 if p.stat().st_mode & 0o111 else 0o100644
            ) << 16
            info.compress_type = ZIP_DEFLATED
            out.writestr(info, p.read_bytes())
    with ZipFile(dest) as src:
        if src.testzip() is not None or any(
            src.read(str(p)) != p.read_bytes() for p in files
        ):
            raise ValueError(dest)
    print(dest, len(files), "verified files")


if __name__ == "__main__":
    files = list(paths())
    manifest = Path("SHA256SUMS")
    manifest.write_text(sums(files))
    subprocess.run(["sha256sum", "--quiet", "-c", str(manifest)], check=True)
    packages = [Path("door57_evidence.zip"), Path("door57_submissions.zip")]
    archive(packages[0], files + [manifest])
    drafts = [
        p
        for p in files
        if p.parts[0] in ("patches", "candidates") and p.name != "exact.json"
    ]
    if len(drafts) != 90:
        raise ValueError("unexpected submission files")
    archive(packages[1], drafts)
    Path("ARCHIVES_SHA256SUMS").write_text(sums(packages))
