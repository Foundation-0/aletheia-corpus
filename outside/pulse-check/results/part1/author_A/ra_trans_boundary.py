"""Author A: coordinator boundary check, counts and booleans only."""
import hashlib, json, sys, os
root = sys.argv[1]
rep = sys.argv[2]
lines = open(os.path.join(root, "transcripts", "coordinator", "transcript.jsonl"), "rb").read().split(b"\n")[:-1]
cut = "2026-11-22T19:22:59Z"
at = sum(1 for l in lines if json.loads(l)["created_at"] == cut)
lt = [l for l in lines if json.loads(l)["created_at"] < cut]
le = [l for l in lines if json.loads(l)["created_at"] <= cut]
after = sum(1 for l in lines if json.loads(l)["created_at"] > cut)
want = "c97deec68d2c8e8eaed485906198a9b320d375c29edc850ff758b5bf07fbeafc"
print("records_equal_to_cutoff_second", at, "records_after", after, "n_lt", len(lt), "n_le", len(le))
print("digest_lt_matches_report", hashlib.sha256(b"".join(l + b"\n" for l in lt)).hexdigest() == want)
print("digest_le_matches_report", hashlib.sha256(b"".join(l + b"\n" for l in le)).hexdigest() == want)
# the last kept line index vs first dropped
