import datetime, hashlib, io, json, os, tarfile, urllib.request

EXP = "[REDACTED_SECRET:unix_home_path]/Projects/expedition"
BASE = f"{EXP}/scratch/sprint_dec24/buckmaster_ns_full_t0"
ZIM_DIR = f"{BASE}/zimmermann_glibc244"
HF_DIR = f"{BASE}/hf_cert_sample"
os.makedirs(ZIM_DIR, exist_ok=True)
os.makedirs(HF_DIR, exist_ok=True)

# 1. Log LPI-477 (SOP-12)
inbox_path = f"{EXP}/cartography/PI_INBOX.jsonl"
ledger_path = f"{EXP}/cartography/PI_IDEAS_LEDGER.md"
ts = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
with open(inbox_path, "r", encoding="utf-8") as f:
    if '"LPI-477"' not in f.read():
        rec = {
            "id": "LPI-477",
            "kind": "portal_t0_deep_harvest",
            "ts_utc": ts,
            "text": "Direct T0 harvest & verification of HF dataset tristanbuckmaster/navier-stokes-certificate (HTTP Range-stream real alpha1.tar.part00 certificate files without downloading 1.36 TB) and Paul Zimmermann's raw glibc244.pdf (full ULP accuracy tables across glibc 2.44 / CUDA / LLVM / CORE-MATH, cross-checking AuditGapClosure.lean and Moissanite-Labs/kernels).",
            "status": "ALIVE",
            "active_operators": [
                "hf_cert_tar_stream_binary_layout_audit",
                "zimmermann_glibc244_ulp_enclosure_matrix",
                "certified_transcendental_worst_case_ulp_gate"
            ],
            "pointers": [
                "https://huggingface.co/datasets/tristanbuckmaster/navier-stokes-certificate",
                "https://members.loria.fr/PZimmermann/papers/glibc244.pdf",
                "scratch/sprint_dec24/buckmaster_ns_full_t0/zimmermann_glibc244/",
                "scratch/sprint_dec24/buckmaster_ns_full_t0/hf_cert_sample/"
            ]
        }
        with open(inbox_path, "a", encoding="utf-8") as af:
            af.write(json.dumps(rec) + "\n")

with open(ledger_path, "r", encoding="utf-8") as f:
    if "LPI-477" not in f.read():
        line = (
            f"\n- **`LPI-477` (ALIVE, {ts} — Direct Raw T0 Harvest of `tristanbuckmaster/navier-stokes-certificate` Tar Payload & Paul Zimmermann `glibc244.pdf`):** "
            "Stream bounded HTTP Range prefix of `alpha1.tar.part00` (extracting actual raw certificate cell/matrix files without 1.36 TB disk blowup) AND download full raw `glibc244.pdf` to cross-verify every CUDA/glibc/LLVM worst-case ULP bound in `AuditGapClosure.lean` and transfer certified transcendental bounds to `Moissanite-Labs/kernels` & `Foundation-0/continuum`.\n"
        )
        with open(ledger_path, "a", encoding="utf-8") as af:
            af.write(line)

# 2. Download raw glibc244.pdf
pdf_url = "https://members.loria.fr/PZimmermann/papers/glibc244.pdf"
pdf_out = f"{ZIM_DIR}/glibc244.pdf"
try:
    req = urllib.request.Request(pdf_url, headers={"User-Agent": "AletheiaResearchBot/1.0"})
    with urllib.request.urlopen(req, timeout=30) as r:
        data = r.read()
    with open(pdf_out, "wb") as f:
        f.write(data)
    print(f"GLIBC244_PDF: bytes={len(data)} sha256={hashlib.sha256(data).hexdigest()[:16]}")
except Exception as e:
    print("GLIBC244_ERR:", repr(e))

# 3. Query HF dataset API tree + HTTP Range-stream first 8 MiB of alpha1.tar.part00
try:
    api_url = "https://huggingface.co/api/datasets/tristanbuckmaster/navier-stokes-certificate/tree/main"
    req = urllib.request.Request(api_url, headers={"User-Agent": "AletheiaResearchBot/1.0"})
    with urllib.request.urlopen(req, timeout=20) as r:
        tree = json.loads(r.read().decode("utf-8"))
    with open(f"{HF_DIR}/hf_tree.json", "w", encoding="utf-8") as f:
        json.dump(tree, f, indent=2)
    print(f"HF_TREE ({len(tree)} entries):")
    for item in tree[:12]:
        print("  -", item.get("path"), item.get("size"), item.get("type"))
except Exception as e:
    print("HF_TREE_ERR:", repr(e))

# Stream first 8 MiB of alpha1.tar.part00 via HTTP Range!
part0_url = "https://huggingface.co/datasets/tristanbuckmaster/navier-stokes-certificate/resolve/main/alpha1.tar.part00"
try:
    req = urllib.request.Request(
        part0_url,
        headers={"User-Agent": "AletheiaResearchBot/1.0", "Range": "bytes=0-8388607"},
    )
    with urllib.request.urlopen(req, timeout=45) as r:
        chunk = r.read()
    sample_tar = f"{HF_DIR}/alpha1_part00_head8m.tar"
    with open(sample_tar, "wb") as f:
        f.write(chunk)
    print(f"HF_RANGE_STREAM: bytes={len(chunk)} sha256={hashlib.sha256(chunk).hexdigest()[:16]}")
    # Parse complete tar members from the 8 MiB prefix cleanly
    extracted = []
    extract_dir = f"{HF_DIR}/extracted_head"
    os.makedirs(extract_dir, exist_ok=True)
    bio = io.BytesIO(chunk)
    try:
        with tarfile.open(fileobj=bio, mode="r:") as tf:
            for m in tf:
                if m.offset_data + m.size <= len(chunk):
                    extracted.append((m.name, m.size, "dir" if m.isdir() else "file"))
                    if len(extracted) <= 40 and m.isfile() and m.size <= 2_000_000:
                        safe_rel = os.path.normpath(m.name).lstrip("/")
                        if not safe_rel.startswith(".."):
                            dest = os.path.join(extract_dir, safe_rel)
                            os.makedirs(os.path.dirname(dest), exist_ok=True)
                            src = tf.extractfile(m)
                            if src is not None:
                                with open(dest, "wb") as out_f:
                                    out_f.write(src.read())
                else:
                    extracted.append((m.name, m.size, "truncated_at_8m"))
                    break
    except Exception as te:
        print("TAR_STREAM_STOP:", repr(te))
    print(f"TAR_MEMBERS_PARSED ({len(extracted)}):")
    for row in extracted[:20]:
        print("  *", row)
except Exception as e:
    print("HF_RANGE_ERR:", repr(e))
