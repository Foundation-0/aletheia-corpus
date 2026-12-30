"""Self-contained regression tests for VCF v4.3 I/O, PL/GQ invariants, sample validation, and multi-BAM handling."""
from __future__ import annotations

import gzip
import math
import random
import subprocess
import sys
import time
from pathlib import Path

import pysam
import pytest

import chiasm


def _make_ref_and_bam(tmp_path: Path, contigs: list[tuple[str, str]], variants: dict[str, list[tuple[int, str]]], name: str, read_len: int = 150, depth: int = 24):
    rng = random.Random(42)
    fa = tmp_path / f"{name}.fa"
    with open(fa, "w") as fh:
        for cn, seq in contigs:
            fh.write(f">{cn}\n{seq}\n")
    pysam.faidx(str(fa))

    hdr = {"HD": {"VN": "1.6", "SO": "coordinate"}, "SQ": [{"SN": cn, "LN": len(seq)} for cn, seq in contigs]}
    bam_u = tmp_path / f"{name}.u.bam"
    bam = tmp_path / f"{name}.bam"
    with pysam.AlignmentFile(str(bam_u), "wb", header=hdr) as out:
        rid = 0
        for tid, (cn, seq) in enumerate(contigs):
            L = len(seq)
            vmap = dict(variants.get(cn, []))
            alt_seq = list(seq)
            for p0, ab in vmap.items():
                alt_seq[p0] = ab
            alt_s = "".join(alt_seq)
            step = max(1, read_len // max(1, depth // 2))
            for pos in range(0, L - read_len, step):
                for hap in (0, 1):
                    s = alt_s[pos : pos + read_len] if hap == 1 else seq[pos : pos + read_len]
                    a = pysam.AlignedSegment()
                    a.query_name = f"r{rid}"
                    rid += 1
                    a.query_sequence = s
                    a.flag = 16 if ((pos // step) % 2) else 0
                    a.reference_id = tid
                    a.reference_start = pos
                    a.mapping_quality = 60
                    a.cigar = [(0, read_len)]
                    a.query_qualities = pysam.qualitystring_to_array("I" * read_len)
                    out.write(a)
    pysam.sort("-o", str(bam), str(bam_u))
    pysam.index(str(bam))
    return fa, bam


def _check_vcf_pl_gq_invariants(vcf_path: Path):
    opener = gzip.open if str(vcf_path).endswith(".gz") else open
    n_rec = 0
    with opener(vcf_path, "rt", encoding="utf-8") as fh:
        for line in fh:
            if line.startswith("##INFO=<ID=VCLASS"):
                assert "MOSAIC" not in line, f"Dead MOSAIC advertised in header: {line}"
            if line.startswith("#") or not line.strip():
                continue
            n_rec += 1
            parts = line.rstrip("\n").split("\t")
            qual = float(parts[5]) if parts[5] != "." else 0.0
            fmt = parts[8].split(":")
            idx_gt = fmt.index("GT") if "GT" in fmt else -1
            idx_gq = fmt.index("GQ") if "GQ" in fmt else -1
            idx_pl = fmt.index("PL") if "PL" in fmt else -1
            for smp in parts[9:]:
                vals = smp.split(":")
                gt = vals[idx_gt] if idx_gt >= 0 else "./."
                if idx_gq >= 0 and vals[idx_gq] != "." and gt not in ("0/0", "0|0", "0", "./.", "."):
                    assert int(vals[idx_gq]) <= int(math.floor(qual)), f"GQ {vals[idx_gq]} > floor(QUAL {qual}) on {line}"
                if idx_pl >= 0 and vals[idx_pl] != "." and gt not in ("./.", "."):
                    pls = [int(x) for x in vals[idx_pl].split(",")]
                    assert min(pls) == 0, f"min(PL) != 0 on {line}"
                    alleles = [int(x) for x in gt.replace("|", "/").split("/")]
                    if len(alleles) == 1:
                        gi = alleles[0]
                    else:
                        a, b = sorted(alleles)
                        gi = b * (b + 1) // 2 + a
                    assert pls[gi] == 0, f"PL[GT={gt}] == {pls[gi]} != 0 on {line}"
    return n_rec


def test_bgzf_tbi_stdout_failfast_and_sample_validation(tmp_path: Path):
    rng = random.Random(1234)
    seq1 = "".join(rng.choices("ACGT", k=40000))
    muts = [(5000 + i * 2000, "T" if seq1[5000 + i * 2000] != "T" else "A") for i in range(12)]
    fa, bam = _make_ref_and_bam(tmp_path, [("chr1", seq1)], {"chr1": muts}, "single")

    # 1. Native BGZF .vcf.gz + .tbi for call, small, sv, and somatic!
    for mode in ("call", "small", "sv"):
        out_gz = tmp_path / f"out_{mode}.vcf.gz"
        if mode == "call":
            assert chiasm.call_variants(str(bam), str(fa), str(out_gz), threads=2) == 0
        elif mode == "small":
            assert chiasm.call_variants(str(bam), str(fa), str(out_gz), threads=2, small_only=True) == 0
        else:
            assert chiasm.call_sv(str(bam), str(fa), str(out_gz), threads=2) == 0
        assert out_gz.read_bytes()[:2] == b"\x1f\x8b", f"{mode} wrote uncompressed text to .vcf.gz!"
        assert Path(str(out_gz) + ".tbi").exists(), f"{mode} did not create .tbi!"
        n = _check_vcf_pl_gq_invariants(out_gz)
        if mode in ("call", "small"):
            assert n >= 10

    out_som_gz = tmp_path / "out_somatic.vcf.gz"
    assert chiasm.call_somatic(str(bam), str(bam), str(fa), str(out_som_gz), threads=2) == 0
    assert out_som_gz.read_bytes()[:2] == b"\x1f\x8b"
    assert Path(str(out_som_gz) + ".tbi").exists()

    # 2. Fail fast (< 1 s) on nonexistent parent directory (never runs Pass 0!)
    t0 = time.monotonic()
    with pytest.raises(RuntimeError):
        chiasm.call_variants(str(bam), str(fa), str(tmp_path / "no_such_dir" / "out.vcf"), threads=2, small_only=True)
    assert time.monotonic() - t0 < 2.0

    # 3. -o - streams VCF to stdout and NEVER creates literal './-'!
    p_dash = tmp_path / "dash_cwd"
    p_dash.mkdir()
    r_std = subprocess.run(
        [sys.executable, "-m", "chiasm.cli", "small", "-b", str(bam), "-f", str(fa), "-o", "-", "-t", "2"],
        cwd=str(p_dash), capture_output=True, text=True, check=True,
    )
    assert "##fileformat=VCFv4.3" in r_std.stdout and "#CHROM\tPOS\tID\tREF\tALT" in r_std.stdout
    assert not (p_dash / "-").exists(), "Literal './-' file was created for -o -!"

    # 4. Invalid sample name with whitespace raises clean error!
    for bad in ("", "MY\tBAD", "BAD SAMPLE", "BAD\nNAME"):
        with pytest.raises((ValueError, RuntimeError)):
            chiasm.call_variants(str(bam), str(fa), str(tmp_path / "bad.vcf"), sample_name=bad, threads=2, small_only=True)


def test_multibam_mismatched_contigs_superset_and_disjoint_warning(tmp_path: Path):
    rng = random.Random(99)
    seq1 = "".join(rng.choices("ACGT", k=30000))
    seq2 = "".join(rng.choices("ACGT", k=30000))
    m1 = [(4000 + i * 2000, "G" if seq1[4000 + i * 2000] != "G" else "C") for i in range(8)]
    m2 = [(4000 + i * 2000, "T" if seq2[4000 + i * 2000] != "T" else "A") for i in range(8)]

    fa_both, bam_both = _make_ref_and_bam(tmp_path, [("chr1", seq1), ("chr2", seq2)], {"chr1": m1, "chr2": m2}, "both")
    _, bam_c2_only = _make_ref_and_bam(tmp_path, [("chr2", seq2)], {"chr2": m2}, "c2only")
    _, bam_c1_only = _make_ref_and_bam(tmp_path, [("chr1", seq1)], {"chr1": m1}, "c1only")

    # Superset promotion: [subset_c2, full_c1_c2] must NOT silently drop chr1!
    vcf_ab = tmp_path / "ab.vcf"
    vcf_ba = tmp_path / "ba.vcf"
    assert chiasm.call_variants([str(bam_c2_only), str(bam_both)], str(fa_both), str(vcf_ab), threads=2, small_only=True) == 0
    assert chiasm.call_variants([str(bam_both), str(bam_c2_only)], str(fa_both), str(vcf_ba), threads=2, small_only=True) == 0
    c_ab = {l.split("\t")[0] for l in vcf_ab.read_text().splitlines() if not l.startswith("#") and l.strip()}
    c_ba = {l.split("\t")[0] for l in vcf_ba.read_text().splitlines() if not l.startswith("#") and l.strip()}
    assert c_ab == {"chr1", "chr2"} and c_ba == {"chr1", "chr2"}

    # Disjoint contigs: [c1_only, c2_only] must emit explicit stderr warning!
    r_disj = subprocess.run(
        [sys.executable, "-m", "chiasm.cli", "small", "-b", str(bam_c1_only), "-b", str(bam_c2_only), "-f", str(fa_both), "-o", str(tmp_path / "disj.vcf"), "-t", "2"],
        capture_output=True, text=True, check=True,
    )
    assert "Multi-BAM contig mismatch" in r_disj.stderr
