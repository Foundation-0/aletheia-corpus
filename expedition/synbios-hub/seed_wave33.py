#!/usr/bin/env python3
"""Seed the live hub SQLite from the real Wave-33 receipts (idempotent).

    python3 -I -B seed_wave33.py [--db PATH] [--root EXPEDITION_ROOT]

Every number below is transcribed from an on-disk receipt (paths are relative to
the expedition root). Witness hashes are computed live from the evidence files;
a missing file yields no witness and therefore no STOP_SIGNAL (fail closed).
Honesty rule: no slice is marked as passing a blinded review unless a receipt
says so. As of seeding, every recorded peer audit returned PROMOTE: NO or
errored, so the Proven lane is truthfully empty until a real >=2-family quorum lands.
"""
from __future__ import annotations

import argparse
import hashlib
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "tools"))
import spliceware_orchestrator as so  # noqa: E402

F0 = "Foundation-0/continuum"

SLICES = [
    dict(slice_id="strike0-s243", title="STRIKE-0 Schur-Steklov-pi Galois descent (all even N)",
         vector="ContinuumCore Tier-0", state="REPAIR_QUEUE", axiom_tier="Tier-0",
         novelty=1, p_done=65, p_tot=65, c_rem=6,
         h_flags={"H1": True, "H2": True, "H3": True, "H4": False, "H5": False},
         r5_killed=22, r5_total=40, oracle_3x_i=1, author_family="neon", repo_scope=F0,
         tags="lean,pure-init,steklov,galois",
         evidence="track-s243-schur-steklov-pi-galois/STRIKE0_RECEIPT.md; scratch/MUTATE_S243.txt",
         takeaway="65/65 thms in [propext, Quot.sound]; aletheia mutate 22/40 killed (capped run) -> R5 hardening needed"),
    dict(slice_id="strike1-s244", title="STRIKE-1 Lattice isotropy V120/V600/V720 pi-defect",
         vector="STRIKE-1 V720", state="RING0_PINNED", axiom_tier="Tier-0",
         novelty=2, p_done=0, p_tot=1, c_rem=12, h_flags={}, author_family="neon",
         repo_scope=F0, tags="lean,root-shells,4-design",
         evidence="track-s244-lattice-isotropy-v120-pi-defect/ (no receipt yet)",
         takeaway="Lean sources present, receipt pending"),
    dict(slice_id="strike2-s245", title="STRIKE-2 Kahler-Schur PTKrein (Z[i])",
         vector="ContinuumCore Tier-0", state="REPAIR_QUEUE", axiom_tier="Tier-0",
         novelty=1, p_done=46, p_tot=46, c_rem=4,
         h_flags={"H1": True, "H2": True, "H3": True, "H4": True, "H5": False},
         r5_killed=125, r5_total=125, oracle_3x_i=1, author_family="neon", repo_scope=F0,
         tags="lean,hermitian,ptkrein",
         evidence="track-s245-kahler-schur-ptkrein/STRIKE2_RECEIPT.md; scratch/EXT_S245_R2_RECEIPT.md",
         takeaway="R2: 14/14 build, 46/46 axioms, 3x -I, R5 125/125; muse R2 blocks on hygiene only"),
    dict(slice_id="strike3-s246", title="STRIKE-3 Bruhat-Tits k-jet Bregman + WaterWaveJets (arXiv:2611.36584v1)",
         vector="ContinuumCore Tier-0", state="MIRAGE_CLEARED", axiom_tier="Tier-0",
         novelty=2, p_done=0, p_tot=1, c_rem=10, h_flags={}, author_family="neon",
         repo_scope=F0, tags="lean,p-adic,taylor-jets,arxiv-2611.36584",
         evidence="track-s246-bruhat-tits-kjet-bregman/; scratch/PORTAL_ARXIV_2611_36584.md",
         takeaway="Portal scouted; constructive Cauchy for rho<p vs critical pinch for rho>=p"),
    dict(slice_id="strike4-s247", title="STRIKE-4 Strassen spectrum, chi2-DPI, RatBetTree DSI",
         vector="ContinuumCore Tier-0", state="READY_FOR_BLINDED_AUDIT", axiom_tier="Tier-0",
         novelty=1, p_done=188, p_tot=188, c_rem=3,
         h_flags={"H1": True, "H2": True, "H3": True, "H4": False, "H5": False},
         r5_killed=9, r5_total=9, oracle_3x_i=1, author_family="neon", repo_scope=F0,
         tags="lean,strassen,dpi",
         evidence="track-s247-strassen-spectrum-dsi-bath/STRIKE4_RECEIPT.md",
         takeaway="188/188 thms; R5 = 9/9 must-fail controls (uncapped aletheia mutate not yet run)"),
    dict(slice_id="strike56-s248", title="STRIKE-5 Boltzmann lumpability + STRIKE-6 MetaObserverShield",
         vector="STRIKE-6 Meta-Shield", state="READY_FOR_BLINDED_AUDIT", axiom_tier="Tier-0",
         novelty=1, p_done=92, p_tot=92, c_rem=3,
         h_flags={"H1": True, "H2": True, "H3": True, "H4": False, "H5": False},
         r5_killed=18, r5_total=18, oracle_3x_i=1, author_family="neon", repo_scope=F0,
         tags="lean,markov,axiom-classifier",
         evidence="track-s248-boltzmann-lumpability-metashield/STRIKE5_6_RECEIPT.md",
         takeaway="92/92 thms; R5 = 18/18 must-fail controls; ctorIdx._impl filter live"),
    dict(slice_id="portal-xpi-s249", title="Portal x/pi packing-covering Dichotomy",
         vector="Portal x/pi Dichotomy", state="RING0_PINNED", axiom_tier="Tier-0",
         novelty=2, p_done=0, p_tot=1, c_rem=14, h_flags={}, author_family="neon",
         repo_scope=F0, tags="lean,spherical-codes,galois",
         evidence="track-s249-pi-packing-covering-dichotomy/ (no receipt yet)",
         takeaway="Class I/II/III partition of root shells; Lean scaffolding present"),
    dict(slice_id="spliceware-era6-hub", title="Spliceware Era-VI collaboration hub MVP",
         vector="Spliceware Era-VI", state="READY_FOR_MITOSIS", axiom_tier="Tier-0",
         novelty=1, p_done=1, p_tot=4, c_rem=8, h_flags={}, author_family="claude",
         repo_scope="Moissanite-Labs/spliceware", tags="python,sqlite,hub",
         evidence="synbios-hub/; tools/spliceware_orchestrator.py; tools/fluid_cell_backup.py",
         takeaway="Moissanite-Labs scope: claude fail-closed out of further assignment"),
    # --- killed mirages / obstructions
    dict(slice_id="kill-s190-cellular", title="S190 cellular partitioning (Cloud-Geometry EXP-Q88b)",
         vector="Killed Mirages", state="KILLED", axiom_tier="Tier-0", novelty=0,
         c_rem=1, h_flags={}, repo_scope="expedition", tags="signal,partition",
         evidence="scratch/COMPACTION_PORTAL_WEAVE_CHECKPOINT_20261128_1654.md",
         takeaway="KILL_FALSIFIED: +0.037 dB Gram vs Random; partition-invariant ActGram-EF survived"),
    dict(slice_id="kill-a6-license", title="Mirage A6: vendoring atlas-lean / aquariuslab / ultrametrica",
         vector="Killed Mirages", state="KILLED", axiom_tier="Tier-1", novelty=0,
         c_rem=1, h_flags={}, repo_scope=F0, tags="license,clean-room",
         evidence="scratch/NEON_SPLICEWARE_CONTINUUM_OPTION2_BLUEPRINT.md",
         takeaway="License fence: zero copied lines; theorems receive N0 citations only"),
    dict(slice_id="kill-v720-monic", title="V720 covering radius as monic algebraic integer",
         vector="Killed Mirages", state="KILLED", axiom_tier="Tier-0", novelty=0,
         c_rem=1, h_flags={}, repo_scope=F0, tags="lean,obstruction",
         evidence="track-s244-lattice-isotropy-v120-pi-defect/Strike1/ChebyshevObstruction.lean",
         takeaway="v720_covering_no_monic_root: no exact bridge, tunnel closed"),
]

# (slice_id, family, blinded, passed, verdict, evidence file)
REVIEWS = [
    ("strike0-s243", "claude", True, False, "PROMOTE_TO_F0_AND_UPSTREAM: NO",
     "scratch/AUDIT_S243_R1_PEER_A.jsonl"),
    ("strike2-s245", "claude", True, False, "R1 1H/5M/7L (closed in R2); R2 run failed",
     "scratch/AUDIT_S245_R1_PEER_A.jsonl"),
    ("strike2-s245", "muse", True, False, "R2 PROMOTE: NO (hygiene + no in-audit re-run)",
     "scratch/AUDIT_S245_R2_MUSE.jsonl"),
    ("strike4-s247", "claude", True, False, "PROMOTE_TO_F0_AND_UPSTREAM: NO",
     "scratch/AUDIT_S247_R1_PEER_A.jsonl"),
    ("strike4-s247", "glm", True, False, "ERROR: model unavailable, no verdict",
     "scratch/AUDIT_S247_R1_PEER_B.err"),
    ("strike56-s248", "claude", True, False, "PROMOTE_TO_F0_AND_UPSTREAM: NO",
     "scratch/AUDIT_S248_R1_PEER_A.jsonl"),
    ("strike56-s248", "glm", True, False, "ERROR: model unavailable, no verdict",
     "scratch/AUDIT_S248_R1_PEER_B.err"),
]

# (slice, severity, code, emitter, evidence, repro)
STOPS = [
    ("strike2-s245", "REPAIRABLE_DEFECT", "AUDIT_CHM", "muse", "scratch/AUDIT_S245_R2_MUSE.jsonl",
     "aletheia audit-check track-s245-kahler-schur-ptkrein --safety-scan --lean-audit"),
    ("strike0-s243", "REPAIRABLE_DEFECT", "R5_SURVIVOR", "aletheia", "scratch/MUTATE_S243.txt",
     "aletheia mutate verify_strike0.py --max-mutants 0"),
    ("kill-s190-cellular", "HARD_KILL", "COUNTEREXAMPLE_FOUND", "aletheia",
     "scratch/COMPACTION_PORTAL_WEAVE_CHECKPOINT_20261128_1654.md", "see S190 receipt"),
    ("kill-a6-license", "HARD_KILL", "LICENSE_WALL", "neon",
     "scratch/NEON_SPLICEWARE_CONTINUUM_OPTION2_BLUEPRINT.md", "license fence review (Mirage A6)"),
    ("kill-v720-monic", "HARD_KILL", "NO_EXACT_BRIDGE", "lean",
     "track-s244-lattice-isotropy-v120-pi-defect/Strike1/ChebyshevObstruction.lean",
     "lake env lean VerifyAxioms.lean"),
]


def file_sha(root: Path, rel: str):
    p = root / rel
    if not p.is_file():
        return None
    return "sha256:" + hashlib.sha256(p.read_bytes()).hexdigest()


def seed(store: so.Store, root: Path) -> dict:
    n_s = n_r = n_k = 0
    for s in SLICES:
        s = dict(s)
        sid = s.pop("slice_id")
        cur = store.get_slice(sid)
        if cur:
            same = all(str(cur.get(k)) == str(so.canon(v).decode() if isinstance(v, dict) else v)
                       for k, v in s.items())
            if same:
                continue
        store.upsert_slice(sid, **s)
        n_s += 1
    have_reviews = {(r["family"], r["source"]) for s in SLICES
                    for r in store.reviews(s["slice_id"])}
    for sid, fam, blind, passed, verdict, src in REVIEWS:
        if (fam, src) not in have_reviews:
            store.add_review(sid, fam, blind, passed, verdict, src)
            n_r += 1
    for sid, sev, code, emitter, ev, repro in STOPS:
        wit = file_sha(root, ev)
        if not wit:
            continue
        before = len(store.stops(sid, open_only=False))
        store.add_stop_signal({"target_slice_id": sid, "severity": sev, "defect_code": code,
                               "emitter_family": emitter, "witness_sha256": wit,
                               "repro_cmd": repro})
        n_k += len(store.stops(sid, open_only=False)) - before
    return {"slices_written": n_s, "reviews_added": n_r, "stop_signals_added": n_k,
            "total_slices": len(store.list_slices()), "last_seq": store.last_seq()}


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--db", default=None)
    ap.add_argument("--root", default=str(HERE.parent), help="expedition root (evidence files)")
    a = ap.parse_args(argv)
    st = so.Store(a.db or so.default_db_path())
    try:
        res = seed(st, Path(a.root))
    finally:
        st.close()
    print(res)
    return 0


if __name__ == "__main__":
    sys.exit(main())
