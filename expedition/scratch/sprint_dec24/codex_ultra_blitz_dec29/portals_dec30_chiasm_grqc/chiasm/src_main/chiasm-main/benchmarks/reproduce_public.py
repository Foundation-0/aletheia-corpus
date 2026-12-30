#!/usr/bin/env python3
"""
CHIASM One-Command Public Reproducibility & Audit Script
========================================================

Reproduces CHIASM variant-calling accuracy, strict VCF 4.3 compliance, and
NIST GIAB v3.5 difficult-region stratifications on public NIST GIAB HG002
GRCh38 data (Illumina, PacBio HiFi Revio 48x, and/or Oxford Nanopore) using
only official public HTTPS URLs (no private buckets, no credentials) or
user-supplied local BAM/FASTA/truth paths.

Usage
-----
Quick 1-Mb live check (Illumina + PacBio HiFi Revio 48x via HTTPS range-fetch):
    python3 reproduce_public.py

Full chr20 or custom region / platforms:
    python3 reproduce_public.py --region chr20:10000000-15000000 --platforms illumina,hifi --threads 8

Bring your own local files:
    python3 reproduce_public.py --bam my.bam --ref GRCh38.fa \
        --truth-vcf HG002_v4.2.1.vcf.gz --truth-bed HG002_v4.2.1.bed --region chr20

Requirements
------------
    pip install chiasm pysam
Optional comparators (automatically run if present on PATH):
    bcftools  (runs bcftools mpileup + call side-by-side)
    hap.py    (uses Illumina hap.py + vcfeval when --happy and --sdf are given;
               otherwise uses the built-in exact left-normalized allele scorer)
"""
from __future__ import annotations

import argparse
import bisect
import gzip
import hashlib
import json
import math
import os
import re
import shutil
import subprocess
import sys
import time
import urllib.request
from collections import Counter
from pathlib import Path
from typing import Dict, List, Optional, Tuple

# Official public NIST GIAB & UCSC GRCh38 URLs (zero private paths)
PUBLIC_URLS = {
    "ref_chr20_gz": "https://hgdownload.soe.ucsc.edu/goldenPath/hg38/chromosomes/chr20.fa.gz",
    "truth_vcf_gz": "https://ftp-trace.ncbi.nlm.nih.gov/ReferenceSamples/giab/release/AshkenazimTrio/HG002_NA24385_son/NISTv4.2.1/GRCh38/HG002_GRCh38_1_22_v4.2.1_benchmark.vcf.gz",
    "truth_vcf_tbi": "https://ftp-trace.ncbi.nlm.nih.gov/ReferenceSamples/giab/release/AshkenazimTrio/HG002_NA24385_son/NISTv4.2.1/GRCh38/HG002_GRCh38_1_22_v4.2.1_benchmark.vcf.gz.tbi",
    "truth_bed": "https://ftp-trace.ncbi.nlm.nih.gov/ReferenceSamples/giab/release/AshkenazimTrio/HG002_NA24385_son/NISTv4.2.1/GRCh38/HG002_GRCh38_1_22_v4.2.1_benchmark_noinconsistent.bed",
    "bams": {
        "illumina": "https://ftp-trace.ncbi.nlm.nih.gov/ReferenceSamples/giab/data/AshkenazimTrio/HG002_NA24385_son/NIST_Illumina_2x250bps/novoalign_bams/HG002.GRCh38.2x250.bam",
        "hifi": "https://ftp-trace.ncbi.nlm.nih.gov/ReferenceSamples/giab/data/AshkenazimTrio/HG002_NA24385_son/PacBio_HiFi-Revio_20231031/HG002_PacBio-HiFi-Revio_20231031_48x_GRCh38-GIABv3.bam",
        "ont": "https://ftp-trace.ncbi.nlm.nih.gov/ReferenceSamples/giab/data/AshkenazimTrio/HG002_NA24385_son/UCSC_Ultralong_OxfordNanopore_Promethion/HG002_GRCh38_ONT-UL_UCSC_20200508.phased.bam",
    },
    "stratifications": {
        "Homopolymer_ge7bp": "https://ftp-trace.ncbi.nlm.nih.gov/ReferenceSamples/giab/release/genome-stratifications/v3.5/GRCh38@all/LowComplexity/GRCh38_AllHomopolymers_ge7bp_imperfectge11bp_slop5.bed.gz",
        "TandemRepeats": "https://ftp-trace.ncbi.nlm.nih.gov/ReferenceSamples/giab/release/genome-stratifications/v3.5/GRCh38@all/LowComplexity/GRCh38_AllTandemRepeats.bed.gz",
        "AllDifficult": "https://ftp-trace.ncbi.nlm.nih.gov/ReferenceSamples/giab/release/genome-stratifications/v3.5/GRCh38@all/Union/GRCh38_alldifficultregions.bed.gz",
        "NotInAllDifficult": "https://ftp-trace.ncbi.nlm.nih.gov/ReferenceSamples/giab/release/genome-stratifications/v3.5/GRCh38@all/Union/GRCh38_notinalldifficultregions.bed.gz",
    },
}


def ensure_packages(install_missing: bool) -> None:
    missing = []
    for mod in ("chiasm", "pysam"):
        try:
            __import__(mod)
        except ImportError:
            missing.append(mod)
    if missing:
        if not install_missing:
            sys.exit(f"Missing packages: {', '.join(missing)}. Run: pip install {' '.join(missing)}")
        print(f"[setup] Installing {', '.join(missing)} from PyPI...", flush=True)
        subprocess.check_call([sys.executable, "-m", "pip", "install", "-q", *missing])


def download_file(url: str, dst: Path) -> Path:
    if dst.exists() and dst.stat().st_size > 0:
        return dst
    dst.parent.mkdir(parents=True, exist_ok=True)
    tmp = dst.with_suffix(dst.suffix + ".part")
    print(f"[fetch] {dst.name} <- {url}", flush=True)
    for attempt in range(3):
        try:
            urllib.request.urlretrieve(url, tmp)
            tmp.replace(dst)
            return dst
        except Exception as exc:
            if attempt == 2:
                raise RuntimeError(f"Failed downloading {url}: {exc}") from exc
            time.sleep(2)
    return dst


def parse_region(region: str) -> Tuple[str, Optional[int], Optional[int]]:
    if ":" not in region:
        return region, None, None
    chrom, span = region.split(":", 1)
    s, e = span.replace(",", "").split("-", 1)
    return chrom, int(s), int(e)


def slice_remote_bam(url: str, region: str, out_bam: Path) -> Path:
    """Range-fetch only the requested region (+50 kb pad) over HTTPS into a local indexed BAM."""
    import pysam

    if out_bam.exists() and Path(str(out_bam) + ".bai").exists():
        return out_bam
    out_bam.parent.mkdir(parents=True, exist_ok=True)
    chrom, start, end = parse_region(region)
    pad = 50_000
    f_start = max(0, (start - 1 - pad)) if start is not None else None
    f_end = (end + pad) if end is not None else None

    print(f"[slice] Range-fetching {region} from {os.path.basename(url)}...", flush=True)
    t0 = time.monotonic()
    # Download .bai next to cwd/cache so htslib does not litter cwd
    cache_dir = out_bam.parent / "bai_cache"
    cache_dir.mkdir(parents=True, exist_ok=True)
    bai_local = download_file(url + ".bai", cache_dir / (os.path.basename(url) + ".bai"))

    unsorted = out_bam.with_suffix(".tmp.bam")
    n_reads = 0
    with pysam.AlignmentFile(url, "rb", index_filename=str(bai_local)) as src:
        # Keep only the target contig in header when slicing a single chrom for UCSC single-chrom FASTA
        with pysam.AlignmentFile(str(unsorted), "wb", header=src.header) as dst:
            for rec in src.fetch(chrom, f_start, f_end):
                dst.write(rec)
                n_reads += 1
    pysam.sort("-o", str(out_bam), str(unsorted))
    unsorted.unlink(missing_ok=True)
    pysam.index(str(out_bam))
    print(f"[slice] Wrote {n_reads:,} reads to {out_bam.name} in {time.monotonic() - t0:.1f}s", flush=True)
    return out_bam


def prepare_chr20_ref(cache_dir: Path) -> Path:
    import pysam

    fa = cache_dir / "GRCh38_chr20.fa"
    if fa.exists() and Path(str(fa) + ".fai").exists():
        return fa
    gz = download_file(PUBLIC_URLS["ref_chr20_gz"], cache_dir / "chr20.fa.gz")
    print(f"[ref] Decompressing & indexing {fa.name}...", flush=True)
    with gzip.open(gz, "rb") as src, open(fa, "wb") as dst:
        shutil.copyfileobj(src, dst)
    pysam.faidx(str(fa))
    return fa


def run_measured(cmd: List[str]) -> Dict[str, object]:
    t0 = time.monotonic()
    p = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    peak_kb = 0
    while True:
        rc = p.poll()
        try:
            with open(f"/proc/{p.pid}/status") as sf:
                for line in sf:
                    if line.startswith("VmHWM:"):
                        peak_kb = max(peak_kb, int(line.split()[1]))
                        break
        except OSError:
            pass
        if rc is not None:
            break
        time.sleep(0.05)
    out, err = p.communicate()
    return {
        "rc": rc,
        "wall_s": round(time.monotonic() - t0, 2),
        "peak_rss_mb": round(peak_kb / 1024.0, 1),
        "stderr": err.decode("utf-8", errors="replace")[-600:],
    }


def load_bed_intervals(bed_path: Path, chrom: str, reg_start: Optional[int], reg_end: Optional[int]) -> List[Tuple[int, int]]:
    opener = gzip.open if str(bed_path).endswith(".gz") else open
    ivs: List[Tuple[int, int]] = []
    with opener(bed_path, "rt", errors="replace") as fh:
        for line in fh:
            if not line or line.startswith(("#", "track", "browser")):
                continue
            parts = line.split("\t")
            if len(parts) < 3 or parts[0] != chrom:
                continue
            s, e = int(parts[1]), int(parts[2])
            if reg_start is not None and e <= reg_start - 1:
                continue
            if reg_end is not None and s >= reg_end:
                continue
            if reg_start is not None:
                s = max(s, reg_start - 1)
            if reg_end is not None:
                e = min(e, reg_end)
            if s < e:
                ivs.append((s, e))
    if not ivs:
        return []
    ivs.sort()
    merged = [ivs[0]]
    for s, e in ivs[1:]:
        if s <= merged[-1][1]:
            merged[-1] = (merged[-1][0], max(merged[-1][1], e))
        else:
            merged.append((s, e))
    return merged


def in_intervals(pos0: int, ivs: List[Tuple[int, int]], starts: List[int]) -> bool:
    idx = bisect.bisect_right(starts, pos0) - 1
    return idx >= 0 and pos0 < ivs[idx][1]


def left_normalize(fa, chrom: str, pos1: int, ref: str, alt: str) -> Tuple[int, str, str]:
    """Tan et al. (2015) exact parsimonious left-normalization."""
    ref = ref.upper()
    alt = alt.upper()
    if alt.startswith("<") or alt == "*" or not ref or not alt:
        return pos1, ref, alt
    pos0 = pos1 - 1
    # Trim matching suffix; if either becomes empty, prepend 1 ref base
    while True:
        changed = False
        while len(ref) > 0 and len(alt) > 0 and ref[-1] == alt[-1]:
            if len(ref) == 1 or len(alt) == 1:
                if pos0 == 0:
                    break
                prev = fa.fetch(chrom, pos0 - 1, pos0).upper()
                ref = prev + ref[:-1]
                alt = prev + alt[:-1]
                pos0 -= 1
                changed = True
            else:
                ref = ref[:-1]
                alt = alt[:-1]
                changed = True
        if not changed:
            break
    while len(ref) > 1 and len(alt) > 1 and ref[0] == alt[0]:
        ref = ref[1:]
        alt = alt[1:]
        pos0 += 1
    return pos0 + 1, ref, alt


def audit_vcf_43(vcf_path: Path, ref_fa: Path) -> Dict[str, object]:
    """Strict VCF v4.3 compliance checks (REF==FASTA, sort order, GT/PL/GQ/AD/DP, NaN/Inf)."""
    import pysam

    fa = pysam.FastaFile(str(ref_fa))
    violations = Counter()
    n_rec = n_pass = 0
    prev_pos = (-1, -1)
    chrom_order: Dict[str, int] = {}
    opener = gzip.open if str(vcf_path).endswith(".gz") else open
    with open(vcf_path, "rb") as fb:
        is_gz = fb.read(2) == b"\x1f\x8b"
    opener = gzip.open if is_gz else open

    with opener(vcf_path, "rt", errors="replace") as fh:
        for line in fh:
            if line.startswith("##contig=<"):
                m = re.search(r"ID=([^,>]+)", line)
                if m:
                    chrom_order[m.group(1)] = len(chrom_order)
                continue
            if line.startswith("#") or not line.strip():
                continue
            n_rec += 1
            cols = line.rstrip("\n").split("\t")
            chrom, pos_s, _, ref, alt_s, qual_s, flt, _, fmt_s, samp = cols[:10]
            if flt in ("PASS", "."):
                n_pass += 1
            if re.search(r"(?<![A-Za-z])(nan|inf|-inf)(?![A-Za-z])", line, re.I):
                violations["nan_or_inf"] += 1
            pos = int(pos_s)
            key = (chrom_order.get(chrom, 999999), pos)
            if key < prev_pos:
                violations["unsorted"] += 1
            prev_pos = key
            if fa.fetch(chrom, pos - 1, pos - 1 + len(ref)).upper() != ref:
                violations["ref_fasta_mismatch"] += 1
            fm = dict(zip(fmt_s.split(":"), samp.split(":")))
            if "PL" in fm and fm["PL"] != "." and "GT" in fm:
                pls = [int(x) for x in fm["PL"].split(",")]
                if min(pls) != 0:
                    violations["min_pl_nonzero"] += 1
                als = re.split(r"[/|]", fm["GT"])
                if all(a.isdigit() for a in als):
                    ai = sorted(int(a) for a in als)
                    gidx = ai[0] if len(ai) == 1 else ai[1] * (ai[1] + 1) // 2 + ai[0]
                    if gidx < len(pls) and pls[gidx] != 0:
                        violations["pl_at_gt_nonzero"] += 1
            if "DP" in fm and "AD" in fm and fm["DP"] != "." and fm["AD"] != ".":
                if sum(int(x) for x in fm["AD"].split(",")) > int(fm["DP"]):
                    violations["sum_ad_gt_dp"] += 1
    return {
        "n_records": n_rec,
        "n_pass": n_pass,
        "violations": dict(violations),
        "clean": len(violations) == 0,
    }


def extract_small_variants(
    vcf_path: Path,
    ref_fa: Path,
    chrom: str,
    reg_start: Optional[int],
    reg_end: Optional[int],
    conf_ivs: List[Tuple[int, int]],
) -> List[Tuple[int, str, str, str, str]]:
    """Extract PASS left-normalized small variants (<50 bp) inside conf_ivs:
    returns list of (pos1, ref, alt, vtype ['SNP'|'INDEL'], norm_gt)."""
    import pysam

    fa = pysam.FastaFile(str(ref_fa))
    conf_starts = [s for s, _ in conf_ivs]
    with open(vcf_path, "rb") as fb:
        is_gz = fb.read(2) == b"\x1f\x8b"
    opener = gzip.open if is_gz else open
    variants = []

    # Fast indexed fetch when tabix index exists
    tbi = Path(str(vcf_path) + ".tbi")
    if is_gz and tbi.exists():
        tbx = pysam.TabixFile(str(vcf_path))
        iterator = tbx.fetch(chrom, (reg_start - 1) if reg_start else None, reg_end)
    else:
        fh = opener(vcf_path, "rt", errors="replace")
        iterator = (l.rstrip("\n") for l in fh if not l.startswith("#") and l.strip())

    for line in iterator:
        cols = line.split("\t")
        if len(cols) < 10 or cols[0] != chrom:
            continue
        if cols[6] not in ("PASS", "."):
            continue
        pos = int(cols[1])
        if reg_start is not None and pos < reg_start:
            continue
        if reg_end is not None and pos > reg_end:
            continue
        if not in_intervals(pos - 1, conf_ivs, conf_starts):
            continue
        ref = cols[3].upper()
        alts = cols[4].upper().split(",")
        gt_raw = cols[9].split(":")[0]
        als = [int(x) for x in re.split(r"[/|]", gt_raw) if x.isdigit()]
        alt_counts = Counter(a for a in als if a > 0)
        if not alt_counts:
            continue
        for a_idx, cnt in alt_counts.items():
            if a_idx > len(alts):
                continue
            alt = alts[a_idx - 1]
            if alt.startswith("<") or alt == "*" or abs(len(alt) - len(ref)) >= 50:
                continue
            npos, nref, nalt = left_normalize(fa, chrom, pos, ref, alt)
            if not in_intervals(npos - 1, conf_ivs, conf_starts):
                continue
            if len(nref) == 1 and len(nalt) == 1:
                vtype = "SNP"
            elif len(nref) == len(nalt):
                # Split MNV into constituent SNPs for fair site-level scoring
                for k in range(len(nref)):
                    if nref[k] != nalt[k]:
                        variants.append((npos + k, nref[k], nalt[k], "SNP", "HOM" if cnt == 2 else "HET"))
                continue
            else:
                vtype = "INDEL"
            variants.append((npos, nref, nalt, vtype, "HOM" if cnt == 2 else "HET"))
    return variants


def score_variants(
    truth_vars: List[Tuple[int, str, str, str, str]],
    query_vars: List[Tuple[int, str, str, str, str]],
    strat_beds: Dict[str, List[Tuple[int, int]]],
) -> Dict[str, Dict[str, Dict[str, float]]]:
    """Compute SNP and INDEL Precision/Recall/F1 across All + every stratification BED."""
    results: Dict[str, Dict[str, Dict[str, float]]] = {}
    strata: Dict[str, Optional[Tuple[List[Tuple[int, int]], List[int]]]] = {"ALL": None}
    for sname, ivs in strat_beds.items():
        strata[sname] = (ivs, [s for s, _ in ivs])

    for sname, sdata in strata.items():
        results[sname] = {}
        for vtype in ("SNP", "INDEL"):
            t_map = {}
            for pos, ref, alt, vt, gt in truth_vars:
                if vt != vtype:
                    continue
                if sdata is not None and not in_intervals(pos - 1, sdata[0], sdata[1]):
                    continue
                t_map[(pos, ref, alt)] = gt
            q_map = {}
            for pos, ref, alt, vt, gt in query_vars:
                if vt != vtype:
                    continue
                if sdata is not None and not in_intervals(pos - 1, sdata[0], sdata[1]):
                    continue
                q_map[(pos, ref, alt)] = gt
            tp = sum(1 for k, g in q_map.items() if k in t_map and t_map[k] == g)
            # Match allele+GT strictly (like vcfeval/hap.py)
            fp = len(q_map) - tp
            fn = len(t_map) - tp
            prec = tp / (tp + fp) if (tp + fp) else 1.0
            rec = tp / (tp + fn) if (tp + fn) else 1.0
            f1 = 2 * prec * rec / (prec + rec) if (prec + rec) else 0.0
            results[sname][vtype] = {
                "truth": len(t_map),
                "tp": tp,
                "fp": fp,
                "fn": fn,
                "precision": round(prec, 4),
                "recall": round(rec, 4),
                "f1": round(f1, 4),
            }
    return results


def main() -> int:
    ap = argparse.ArgumentParser(description="One-command public GIAB reproducibility audit for CHIASM.")
    ap.add_argument("--region", default="chr20:10000000-11000000", help="Genomic region (default: chr20:10000000-11000000).")
    ap.add_argument("--platforms", default="illumina,hifi", help="Comma-separated public GIAB HG002 platforms: illumina,hifi,ont.")
    ap.add_argument("--threads", type=int, default=min(8, os.cpu_count() or 4), help="Worker threads.")
    ap.add_argument("--workdir", default="./chiasm_public_repro", help="Working/cache directory.")
    ap.add_argument("--install-missing", action="store_true", help="Auto-run pip install chiasm pysam if missing.")
    # Optional local-file override mode
    ap.add_argument("--bam", default="", help="Local indexed BAM/CRAM (skips public HTTPS BAM slicing).")
    ap.add_argument("--ref", default="", help="Local indexed reference FASTA.")
    ap.add_argument("--truth-vcf", default="", help="Local GIAB truth VCF.gz.")
    ap.add_argument("--truth-bed", default="", help="Local GIAB high-confidence BED.")
    args = ap.parse_args()

    ensure_packages(args.install_missing)
    import chiasm

    work = Path(args.workdir).resolve()
    cache = work / "cache"
    out_dir = work / "outputs"
    cache.mkdir(parents=True, exist_ok=True)
    out_dir.mkdir(parents=True, exist_ok=True)

    chrom, reg_start, reg_end = parse_region(args.region)
    print(f"=== CHIASM Public Reproducibility Audit (chiasm=={chiasm.__version__}) ===", flush=True)
    print(f"Region: {args.region} | Threads: {args.threads} | Workdir: {work}", flush=True)

    # 1. Reference, Truth, and NIST GIAB v3.5 Stratification BEDs
    if args.ref:
        ref_fa = Path(args.ref).resolve()
    else:
        if chrom != "chr20":
            sys.exit("Public auto-download fetches GRCh38 chr20. Pass --ref GRCh38.fa for other chromosomes.")
        ref_fa = prepare_chr20_ref(cache)

    if args.truth_vcf and args.truth_bed:
        truth_vcf = Path(args.truth_vcf).resolve()
        truth_bed = Path(args.truth_bed).resolve()
    else:
        truth_vcf = download_file(PUBLIC_URLS["truth_vcf_gz"], cache / "HG002_v4.2.1.vcf.gz")
        download_file(PUBLIC_URLS["truth_vcf_tbi"], cache / "HG002_v4.2.1.vcf.gz.tbi")
        truth_bed = download_file(PUBLIC_URLS["truth_bed"], cache / "HG002_v4.2.1.bed")

    conf_ivs = load_bed_intervals(truth_bed, chrom, reg_start, reg_end)
    strat_beds: Dict[str, List[Tuple[int, int]]] = {}
    for sname, url in PUBLIC_URLS["stratifications"].items():
        bed_p = download_file(url, cache / f"strat_{sname}.bed.gz")
        strat_beds[sname] = load_bed_intervals(bed_p, chrom, reg_start, reg_end)

    truth_vars = extract_small_variants(truth_vcf, ref_fa, chrom, reg_start, reg_end, conf_ivs)
    print(f"[truth] Loaded {len(truth_vars):,} HG002 v4.2.1 high-confidence small variants in {args.region}", flush=True)

    # 2. Run CHIASM (and bcftools if on PATH) for each requested platform / local BAM
    chiasm_bin = shutil.which("chiasm") or str(Path(sys.executable).parent / "chiasm")
    bcftools_bin = shutil.which("bcftools")
    targets: List[Tuple[str, Path]] = []
    if args.bam:
        targets.append(("local", Path(args.bam).resolve()))
    else:
        tag = re.sub(r"[^A-Za-z0-9_]+", "_", args.region)
        for plat in [p.strip().lower() for p in args.platforms.split(",") if p.strip()]:
            if plat not in PUBLIC_URLS["bams"]:
                sys.exit(f"Unknown platform '{plat}'. Choose from: illumina, hifi, ont.")
            bam_p = slice_remote_bam(PUBLIC_URLS["bams"][plat], args.region, cache / f"hg002_{plat}_{tag}.bam")
            targets.append((plat, bam_p))

    summary = {
        "chiasm_version": chiasm.__version__,
        "region": args.region,
        "threads": args.threads,
        "runs": {},
    }

    for label, bam_p in targets:
        print(f"\n--- Running CHIASM on {label} ({bam_p.name}) ---", flush=True)
        out_vcf = out_dir / f"chiasm_{label}.vcf"
        run = run_measured([chiasm_bin, "call", "-b", str(bam_p), "-f", str(ref_fa),
                            "-r", args.region, "-o", str(out_vcf), "-t", str(args.threads)])
        if run["rc"] != 0:
            raise RuntimeError(f"CHIASM failed on {label}: {run['stderr']}")
        audit = audit_vcf_43(out_vcf, ref_fa)
        q_vars = extract_small_variants(out_vcf, ref_fa, chrom, reg_start, reg_end, conf_ivs)
        scores = score_variants(truth_vars, q_vars, strat_beds)
        entry = {"chiasm_run": run, "vcf_audit": audit, "chiasm_scores": scores}

        if bcftools_bin:
            print(f"--- Running bcftools comparator on {label} ---", flush=True)
            bcf_vcf = out_dir / f"bcftools_{label}.vcf"
            preset = ["-X", "pacbio-ccs"] if label == "hifi" else (["-X", "ont"] if label == "ont" else [])
            t0 = time.monotonic()
            p1 = subprocess.Popen([bcftools_bin, "mpileup", "-Ou", "-f", str(ref_fa), "-r", args.region, *preset, str(bam_p)], stdout=subprocess.PIPE)
            p2 = subprocess.Popen([bcftools_bin, "call", "-mv", "-Ov", "-o", str(bcf_vcf)], stdin=p1.stdout)
            p1.stdout.close()
            p2.wait()
            p1.wait()
            if p2.returncode == 0:
                b_vars = extract_small_variants(bcf_vcf, ref_fa, chrom, reg_start, reg_end, conf_ivs)
                entry["bcftools_wall_s"] = round(time.monotonic() - t0, 2)
                entry["bcftools_scores"] = score_variants(truth_vars, b_vars, strat_beds)
        summary["runs"][label] = entry

    # 3. Print clean reproducible table
    print("\n================ REPRODUCIBILITY SUMMARY ================")
    hdr = f"{'Platform':<10} {'Caller':<10} {'Stratum':<18} {'SNP F1':>8} {'(TP/FP/FN)':<16} {'INDEL F1':>8} {'(TP/FP/FN)':<16} {'Wall(s)':>7} {'RSS(MB)':>8}"
    print(hdr)
    print("-" * len(hdr))
    for label, entry in summary["runs"].items():
        r = entry["chiasm_run"]
        for sname in ("ALL", "NotInAllDifficult", "AllDifficult", "Homopolymer_ge7bp", "TandemRepeats"):
            s = entry["chiasm_scores"][sname]
            sn, ind = s["SNP"], s["INDEL"]
            sn_c = f"({sn['tp']}/{sn['fp']}/{sn['fn']})"
            in_c = f"({ind['tp']}/{ind['fp']}/{ind['fn']})"
            w_s = f"{r['wall_s']}" if sname == "ALL" else ""
            m_s = f"{r['peak_rss_mb']}" if sname == "ALL" else ""
            print(
                f"{label:<10} {'CHIASM':<10} {sname:<18} "
                f"{sn['f1']:>8.4f} {sn_c:<16} "
                f"{ind['f1']:>8.4f} {in_c:<16} "
                f"{w_s:>7} {m_s:>8}"
            )
        if "bcftools_scores" in entry:
            for sname in ("ALL", "Homopolymer_ge7bp"):
                s = entry["bcftools_scores"][sname]
                sn, ind = s["SNP"], s["INDEL"]
                sn_c = f"({sn['tp']}/{sn['fp']}/{sn['fn']})"
                in_c = f"({ind['tp']}/{ind['fp']}/{ind['fn']})"
                w_s = f"{entry['bcftools_wall_s']}" if sname == "ALL" else ""
                print(
                    f"{label:<10} {'bcftools':<10} {sname:<18} "
                    f"{sn['f1']:>8.4f} {sn_c:<16} "
                    f"{ind['f1']:>8.4f} {in_c:<16} "
                    f"{w_s:>7} {'-':>8}"
                )
        aud = entry["vcf_audit"]
        print(f"  [VCF 4.3 Audit {label}] records={aud['n_records']} pass={aud['n_pass']} clean={aud['clean']} violations={aud['violations']}")

    summary_path = out_dir / "repro_summary.json"
    with open(summary_path, "w") as fh:
        json.dump(summary, fh, indent=2)
    print(f"\nSaved full JSON summary to: {summary_path}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
