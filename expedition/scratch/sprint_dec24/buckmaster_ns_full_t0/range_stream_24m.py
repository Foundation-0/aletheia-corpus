import hashlib, io, json, os, tarfile, urllib.request

BASE = "[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_ns_full_t0"
HF_DIR = f"{BASE}/hf_cert_sample"
EXTRACT_DIR = f"{HF_DIR}/extracted_head24m"
os.makedirs(EXTRACT_DIR, exist_ok=True)

PART0_URL = "https://huggingface.co/datasets/tristanbuckmaster/navier-stokes-certificate/resolve/main/alpha1.tar.part00"
RANGE_END = 25165823  # 24 MiB - 1

print(f"Range-streaming bytes=0-{RANGE_END} (24 MiB) from alpha1.tar.part00...")
req = urllib.request.Request(
    PART0_URL,
    headers={"User-Agent": "AletheiaResearchBot/1.0", "Range": f"bytes=0-{RANGE_END}"},
)
with urllib.request.urlopen(req, timeout=120) as r:
    chunk = r.read()
    status = r.status
    content_range = r.headers.get("Content-Range", "N/A")

print(f"HTTP status={status} Content-Range={content_range}")
print(f"Received bytes={len(chunk)} sha256={hashlib.sha256(chunk).hexdigest()}")

# Save raw prefix temporarily
raw_path = f"{HF_DIR}/alpha1_part00_head24m.tar"
with open(raw_path, "wb") as f:
    f.write(chunk)

# Parse ALL complete tar members from the 24 MiB prefix
members = []
extracted_files = []
bio = io.BytesIO(chunk)
try:
    with tarfile.open(fileobj=bio, mode="r:") as tf:
        for m in tf:
            end = m.offset_data + m.size
            complete = end <= len(chunk)
            entry = {
                "name": m.name,
                "size": m.size,
                "type": "dir" if m.isdir() else ("file" if m.isfile() else "other"),
                "offset_data": m.offset_data,
                "complete": complete,
            }
            members.append(entry)
            if complete and m.isfile():
                safe_rel = os.path.normpath(m.name).lstrip("/")
                if not safe_rel.startswith(".."):
                    dest = os.path.join(EXTRACT_DIR, safe_rel)
                    os.makedirs(os.path.dirname(dest), exist_ok=True)
                    src = tf.extractfile(m)
                    if src is not None:
                        data = src.read()
                        with open(dest, "wb") as out_f:
                            out_f.write(data)
                        extracted_files.append({
                            "name": m.name,
                            "size": m.size,
                            "sha256": hashlib.sha256(data).hexdigest(),
                            "dest": dest,
                        })
            elif not complete:
                entry["truncated"] = True
                break
except Exception as te:
    print("TAR_STREAM_STOP:", repr(te))

print(f"\nTotal tar members seen: {len(members)}")
print(f"Complete files extracted: {len(extracted_files)}")
print("\n=== ALL MEMBERS (first 60) ===")
for m in members[:60]:
    tag = "OK" if m["complete"] else "TRUNC"
    print(f"  [{tag}] {m['name']}  size={m['size']}  type={m['type']}")

print("\n=== EXTRACTED FILES ===")
for ef in extracted_files:
    print(f"  {ef['name']}  size={ef['size']}  sha256={ef['sha256'][:16]}...")

# Save manifest
manifest = {
    "range_requested": f"bytes=0-{RANGE_END}",
    "bytes_received": len(chunk),
    "sha256_of_prefix": hashlib.sha256(chunk).hexdigest(),
    "http_status": status,
    "content_range": content_range,
    "total_members_seen": len(members),
    "members": members,
    "extracted_files": extracted_files,
}
with open(f"{HF_DIR}/head24m_manifest.json", "w") as f:
    json.dump(manifest, f, indent=2)

# Clean up raw tar prefix
os.remove(raw_path)
print(f"\nCleaned up raw tar: {raw_path}")
print(f"Manifest saved: {HF_DIR}/head24m_manifest.json")
