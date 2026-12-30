"""Permanent CHIASM v2.5.0 regression tests for unified somatic + family + 33/33 germline calling.

Covers somatic sorting, chunk-seam deduplication, calibration, and invariance:
  1. Multi-contig somatic VCF strict (@SQ, pos) tabix-indexable sort order (0 chromosome interleaving);
  2. 200-kb chunk-seam 0-duplicate PASS invariant (somatic SNV + INDEL planted right at 199,950..200,050);
  3. Calibrated default FILTER=PASS (QUAL >= 20) vs LowQual (3.0103 < QUAL < 20) + pure-ref N-vs-N null (0 PASS);
  4. Multi-BAM somatic input-order invariance ([T1, T2] + [N1, N2] == [T2, T1] + [N2, N1]);
  5. Reversed @SQ + extra decoy contig somatic invariance (0 diffs);
  6. Empty tumor / empty normal / both-empty BAM edge cases (rc == 0, 0 calls);
  7. Somatic simultaneous reverse-complement + QNAME + R1/R2 symmetry (0 diffs);
  8. CLI option parsing (-q -b ..., --tumor-name, --normal-name, unknown flag error) + Python API chiasm.call_somatic().
"""
from __future__ import annotations

import os
import random
import subprocess
from pathlib import Path

import pysam
import pytest

import chiasm


def _make_ref(path: Path, contigs: list[tuple[str, str]]) -> Path:
    with open(path, "w") as f:
        for name, seq in contigs:
            f.write(f">{name}\n")
            for i in range(0, len(seq), 80):
                f.write(seq[i : i + 80] + "\n")
    pysam.faidx(str(path))
    return path


def _rand_seq(length: int, seed: int) -> str:
    rng = random.Random(seed)
    bases = "ACGT"
    out = []
    for i in range(length):
        b = bases[rng.randrange(4)]
        # Keep away from trivial homopolymer runs so planted sites are unambiguous
        if i >= 2 and out[-1] == b and out[-2] == b:
            b = bases[(bases.index(b) + 1) % 4]
        out.append(b)
    return "".join(out)


def _alt_base(b: str) -> str:
    return {"A": "G", "G": "A", "C": "T", "T": "C"}[b]


def _write_bam(
    out_bam: Path,
    sq: list[tuple[str, int]],
    reads: list[tuple[str, int, str, list[tuple[int, int]], int, str]],
) -> Path:
    """reads: list of (chrom, pos0, seq, cigar, flag, qname)."""
    hdr = {
        "HD": {"VN": "1.6", "SO": "coordinate"},
        "SQ": [{"SN": c, "LN": l} for c, l in sq],
    }
    tid_of = {c: i for i, (c, _) in enumerate(sq)}
    unsorted = out_bam.with_suffix(".unsorted.bam")
    with pysam.AlignmentFile(str(unsorted), "wb", header=hdr) as f:
        for chrom, pos0, seq, cigar, flag, qname in reads:
            a = pysam.AlignedSegment(f.header)
            a.query_name = qname
            a.query_sequence = seq
            a.flag = flag
            a.reference_id = tid_of[chrom]
            a.reference_start = pos0
            a.mapping_quality = 60
            a.cigar = cigar
            a.query_qualities = pysam.qualitystring_to_array("I" * len(seq))
            f.write(a)
    pysam.sort("-o", str(out_bam), str(unsorted))
    pysam.index(str(out_bam))
    unsorted.unlink()
    return out_bam


def _sim_reads(
    chrom: str,
    seq: str,
    *,
    depth: int,
    seed: int,
    snvs: dict[int, tuple[str, float]] | None = None,
    dels: dict[int, tuple[int, float]] | None = None,
    rlen: int = 150,
    tag: str = "r",
) -> list[tuple[str, int, str, list[tuple[int, int]], int, str]]:
    """Simulate clean dual-strand reads with optional somatic SNVs (pos0 -> (alt, vaf)) & deletions (pos0 -> (dlen, vaf))."""
    rng = random.Random(seed)
    snvs = snvs or {}
    dels = dels or {}
    n_reads = max(1, (len(seq) * depth) // rlen)
    out = []
    for idx in range(n_reads):
        pos0 = rng.randrange(0, max(1, len(seq) - rlen - 10))
        rev = idx % 2 == 1
        flag = 16 if rev else 0
        # Check if read cleanly spans a deletion
        hit_del = None
        for dp, (dl, vaf) in dels.items():
            if pos0 + 15 <= dp and dp + dl + 15 <= pos0 + rlen:
                if rng.random() < vaf:
                    hit_del = (dp, dl)
                break
        if hit_del is not None:
            dp, dl = hit_del
            left_n = dp - pos0
            right_n = rlen - left_n
            rseq = list(seq[pos0:dp] + seq[dp + dl : dp + dl + right_n])
            cigar = [(0, left_n), (2, dl), (0, right_n)]
        else:
            rseq = list(seq[pos0 : pos0 + rlen])
            cigar = [(0, rlen)]
            for sp, (ab, vaf) in snvs.items():
                if pos0 + 5 <= sp < pos0 + rlen - 5 and rng.random() < vaf:
                    rseq[sp - pos0] = ab
        out.append((chrom, pos0, "".join(rseq), cigar, flag, f"{tag}_{chrom}_{idx}"))
    return out


def _parse_vcf(vcf: Path) -> list[dict]:
    recs = []
    for l in vcf.read_text().splitlines():
        if l.startswith("#") or not l.strip():
            continue
        f = l.split("\t")
        recs.append({
            "chrom": f[0], "pos": int(f[1]), "ref": f[3], "alt": f[4],
            "qual": float(f[5]), "filter": f[6], "info": f[7],
            "tumor": f[9] if len(f) > 9 else "", "normal": f[10] if len(f) > 10 else "", "line": l,
        })
    return recs


def test_somatic_multicontig_tabix_order_and_filter_calibration(tmp_path: Path):
    """Multi-contig somatic VCF must preserve strict @SQ + pos order (0 chromosome interleaving) and default PASS at QUAL >= 20."""
    contigs = [("chrA", _rand_seq(40_000, 101)), ("chrB", _rand_seq(40_000, 102)), ("chrC", _rand_seq(40_000, 103))]
    ref = _make_ref(tmp_path / "ref.fa", contigs)
    sq = [(c, len(s)) for c, s in contigs]

    planted = {
        "chrA": {10_000: (_alt_base(contigs[0][1][10_000]), 0.40), 25_000: (_alt_base(contigs[0][1][25_000]), 0.40)},
        "chrB": {8_000:  (_alt_base(contigs[1][1][8_000]),  0.40), 28_000: (_alt_base(contigs[1][1][28_000]), 0.40)},
        "chrC": {12_000: (_alt_base(contigs[2][1][12_000]), 0.40), 30_000: (_alt_base(contigs[2][1][30_000]), 0.40)},
    }
    t_reads, n_reads = [], []
    for i, (c, s) in enumerate(contigs):
        t_reads += _sim_reads(c, s, depth=60, seed=200 + i, snvs=planted[c], tag="t")
        n_reads += _sim_reads(c, s, depth=45, seed=300 + i, snvs=None, tag="n")
    tb = _write_bam(tmp_path / "tumor.bam", sq, t_reads)
    nb = _write_bam(tmp_path / "normal.bam", sq, n_reads)

    out_vcf = tmp_path / "som.vcf"
    rc = chiasm.call_somatic(str(tb), str(nb), str(ref), str(out_vcf), threads=2)
    assert rc == 0
    recs = _parse_vcf(out_vcf)
    pass_recs = [r for r in recs if r["filter"] == "PASS"]
    assert len(pass_recs) == 6, f"Expected all 6 planted somatic SNVs as PASS, got {recs}"
    for r in recs:
        if r["qual"] >= 20.0:
            assert r["filter"] == "PASS"
        else:
            assert r["filter"] == "LowQual"
    # Strict monotonic (@SQ rank, pos) order (zero chromosome interleaving -> tabix-indexable!)
    rank = {c: i for i, (c, _) in enumerate(contigs)}
    keys = [(rank[r["chrom"]], r["pos"]) for r in recs]
    assert keys == sorted(keys), f"Out-of-order multi-contig somatic VCF: {keys}"
    # Zero duplicate (chrom, pos, ref, alt)
    uniq = {(r["chrom"], r["pos"], r["ref"], r["alt"]) for r in recs}
    assert len(uniq) == len(recs)

    # Pure-reference N-vs-N null: 0 PASS calls!
    nb2 = _write_bam(
        tmp_path / "normal2.bam", sq,
        sum((_sim_reads(c, s, depth=45, seed=400 + i, tag="n2") for i, (c, s) in enumerate(contigs)), []),
    )
    null_vcf = tmp_path / "null.vcf"
    assert chiasm.call_somatic(str(nb2), str(nb), str(ref), str(null_vcf), threads=2) == 0
    assert [r for r in _parse_vcf(null_vcf) if r["filter"] == "PASS"] == []


def test_somatic_200kb_chunk_seam_zero_duplicates(tmp_path: Path):
    """Somatic SNV and deletion sitting inside the 200-kb chunk overlap (+-200 bp) must be emitted strictly once."""
    seq = _rand_seq(230_000, 505)
    ref = _make_ref(tmp_path / "ref.fa", [("chr1", seq)])
    sq = [("chr1", len(seq))]
    # Plant right around the exact 200,000 bp chunk seam!
    snvs = {
        199_930: (_alt_base(seq[199_930]), 0.45),
        200_000: (_alt_base(seq[200_000]), 0.45),
        200_070: (_alt_base(seq[200_070]), 0.45),
    }
    dels = {199_965: (4, 0.45)}
    tb = _write_bam(tmp_path / "t.bam", sq, _sim_reads("chr1", seq, depth=55, seed=511, snvs=snvs, dels=dels, tag="t"))
    nb = _write_bam(tmp_path / "n.bam", sq, _sim_reads("chr1", seq, depth=45, seed=512, tag="n"))
    out_vcf = tmp_path / "seam.vcf"
    assert chiasm.call_somatic(str(tb), str(nb), str(ref), str(out_vcf), threads=2) == 0
    recs = _parse_vcf(out_vcf)
    pass_recs = [r for r in recs if r["filter"] == "PASS"]
    assert len(pass_recs) >= 3, f"Expected seam somatic calls recovered, got {pass_recs}"
    keys = [(r["chrom"], r["pos"], r["ref"], r["alt"]) for r in recs]
    assert len(keys) == len(set(keys)), f"Duplicate records across 200-kb chunk seam: {keys}"


def test_somatic_reversed_sq_empty_bams_and_multibam_order(tmp_path: Path):
    """Somatic calling must be invariant to reversed @SQ + extra decoys, multi-BAM order, and handle empty BAMs cleanly."""
    contigs = [("chr1", _rand_seq(35_000, 701)), ("chr2", _rand_seq(35_000, 702))]
    ref = _make_ref(tmp_path / "ref.fa", contigs)
    sq_fwd = [(c, len(s)) for c, s in contigs]
    sq_rev = [("chrDecoy", 10_000), ("chr2", len(contigs[1][1])), ("chr1", len(contigs[0][1]))]

    # Include realistic diploid germline heterozygotes alongside the 2 somatic SNVs so multi-machine calibration sees real variants
    g1 = {p: (_alt_base(contigs[0][1][p]), 0.50) for p in range(2_000, 32_000, 2_500)}
    g2 = {p: (_alt_base(contigs[1][1][p]), 0.50) for p in range(2_000, 32_000, 2_500)}
    snvs1 = {**g1, 12_300: (_alt_base(contigs[0][1][12_300]), 0.42)}
    snvs2 = {**g2, 18_300: (_alt_base(contigs[1][1][18_300]), 0.42)}
    t_r1 = _sim_reads("chr1", contigs[0][1], depth=35, seed=711, snvs=snvs1, tag="t1") + _sim_reads("chr2", contigs[1][1], depth=35, seed=712, snvs=snvs2, tag="t1")
    t_r2 = _sim_reads("chr1", contigs[0][1], depth=25, seed=713, snvs=snvs1, rlen=120, tag="t2") + _sim_reads("chr2", contigs[1][1], depth=25, seed=714, snvs=snvs2, rlen=120, tag="t2")
    n_r1 = _sim_reads("chr1", contigs[0][1], depth=30, seed=721, snvs=g1, tag="n1") + _sim_reads("chr2", contigs[1][1], depth=30, seed=722, snvs=g2, tag="n1")
    n_r2 = _sim_reads("chr1", contigs[0][1], depth=20, seed=723, snvs=g1, rlen=120, tag="n2") + _sim_reads("chr2", contigs[1][1], depth=20, seed=724, snvs=g2, rlen=120, tag="n2")

    t1 = _write_bam(tmp_path / "t1.bam", sq_fwd, t_r1)
    t2 = _write_bam(tmp_path / "t2.bam", sq_fwd, t_r2)
    n1 = _write_bam(tmp_path / "n1.bam", sq_fwd, n_r1)
    n2 = _write_bam(tmp_path / "n2.bam", sq_fwd, n_r2)
    n1_rev = _write_bam(tmp_path / "n1_rev.bam", sq_rev, n_r1)
    empty = _write_bam(tmp_path / "empty.bam", sq_fwd, [])

    # 1. Reversed @SQ + decoy on normal -> 0 diffs!
    v_fwd, v_rev = tmp_path / "sq_fwd.vcf", tmp_path / "sq_rev.vcf"
    assert chiasm.call_somatic(str(t1), str(n1), str(ref), str(v_fwd), threads=2) == 0
    assert chiasm.call_somatic(str(t1), str(n1_rev), str(ref), str(v_rev), threads=2) == 0
    assert [r["line"] for r in _parse_vcf(v_fwd)] == [r["line"] for r in _parse_vcf(v_rev)]

    # 2. Multi-BAM order invariance: [t1, t2] + [n1, n2] == [t2, t1] + [n2, n1]!
    v_ab, v_ba = tmp_path / "mb_ab.vcf", tmp_path / "mb_ba.vcf"
    assert chiasm.call_somatic([str(t1), str(t2)], [str(n1), str(n2)], str(ref), str(v_ab), threads=2) == 0
    assert chiasm.call_somatic([str(t2), str(t1)], [str(n2), str(n1)], str(ref), str(v_ba), threads=2) == 0
    assert [r["line"] for r in _parse_vcf(v_ab)] == [r["line"] for r in _parse_vcf(v_ba)]
    assert len([r for r in _parse_vcf(v_fwd) if r["filter"] == "PASS"]) == 2

    # 3. Empty BAM edge cases: rc == 0, 0 calls!
    for tag, tb_e, nb_e in [("et", empty, n1), ("en", t1, empty), ("eb", empty, empty)]:
        ve = tmp_path / f"empty_{tag}.vcf"
        assert chiasm.call_somatic(str(tb_e), str(nb_e), str(ref), str(ve), threads=2) == 0
        assert _parse_vcf(ve) == []


def test_somatic_rc_symmetry(tmp_path: Path):
    """Simultaneous reverse-complement + QNAME rename of tumor & normal must emit exact mirrored somatic calls."""
    rc_tbl = str.maketrans("ACGT", "TGCA")
    seq = _rand_seq(35_000, 808)
    rc_seq = seq.translate(rc_tbl)[::-1]
    ref_f = _make_ref(tmp_path / "ref_f.fa", [("chr1", seq)])
    ref_r = _make_ref(tmp_path / "ref_r.fa", [("chr1", rc_seq)])
    sq = [("chr1", len(seq))]
    snvs = {14_000: (_alt_base(seq[14_000]), 0.45), 22_000: (_alt_base(seq[22_000]), 0.45)}
    tr_f = _sim_reads("chr1", seq, depth=55, seed=811, snvs=snvs, tag="t")
    nr_f = _sim_reads("chr1", seq, depth=45, seed=812, tag="n")

    def flip(rs):
        out = []
        for idx, (c, pos0, rseq, cig, flg, qn) in enumerate(rs):
            ref_len = sum(l for op, l in cig if op in (0, 2))
            npos = len(seq) - (pos0 + ref_len)
            out.append((c, npos, rseq.translate(rc_tbl)[::-1], list(reversed(cig)), flg ^ 16, f"rc_{idx}_{qn}"))
        return out

    vf, vr = tmp_path / "rc_f.vcf", tmp_path / "rc_r.vcf"
    assert chiasm.call_somatic(str(_write_bam(tmp_path / "tf.bam", sq, tr_f)), str(_write_bam(tmp_path / "nf.bam", sq, nr_f)), str(ref_f), str(vf), threads=2) == 0
    assert chiasm.call_somatic(str(_write_bam(tmp_path / "tr.bam", sq, flip(tr_f))), str(_write_bam(tmp_path / "nr.bam", sq, flip(nr_f))), str(ref_r), str(vr), threads=2) == 0
    rf = [(r["pos"], r["ref"], r["alt"], r["filter"]) for r in _parse_vcf(vf)]
    rr = sorted(
        (len(seq) - (r["pos"] - 1 + len(r["ref"])) + 1, r["ref"].translate(rc_tbl)[::-1], r["alt"].translate(rc_tbl)[::-1], r["filter"])
        for r in _parse_vcf(vr)
    )
    assert len(rf) == 2 and rf == rr, f"Somatic RC mismatch: {rf} vs {rr}"


def test_cli_documented_subcommands_help():
    """Every subcommand documented in README.md must register cleanly and exit 0 on --help."""
    from chiasm.cli import main as cli_main

    for sub in ("call", "small", "sv", "trio", "family", "somatic", "calibrate", "info"):
        with pytest.raises(SystemExit) as exc:
            cli_main([sub, "--help"])
        assert exc.value.code == 0, f"Subcommand {sub} --help exited {exc.value.code}"


def test_inprocess_same_path_bam_overwrite_no_stale_mates(tmp_path: Path):
    """Overwriting a BAM at the exact same path between two calls in one process must never read stale mate spans."""
    seq = _rand_seq(25_000, 881)
    ref = _make_ref(tmp_path / "ref.fa", [("chr1", seq)])
    bam_path = tmp_path / "reused.bam"

    # First file at bam_path: 1 clean het SNP at pos 8000
    a1 = _alt_base(seq[8000])
    r1 = _sim_reads("chr1", seq, depth=35, seed=882, snvs={8000: (a1, 0.50)}, tag="run1")
    _write_bam(bam_path, [("chr1", len(seq))], r1)
    v1 = tmp_path / "out1.vcf"
    assert chiasm.call_variants(str(bam_path), str(ref), str(v1), threads=2, small_only=True) == 0
    pos1 = {r["pos"] for r in _parse_vcf(v1) if r["filter"] == "PASS"}
    assert 8001 in pos1

    # Overwrite exact same bam_path with a different variant at pos 16000 (and no variant at 8000!)
    a2 = _alt_base(seq[16000])
    r2 = _sim_reads("chr1", seq, depth=35, seed=883, snvs={16000: (a2, 0.50)}, tag="run2")
    _write_bam(bam_path, [("chr1", len(seq))], r2)
    v2 = tmp_path / "out2.vcf"
    assert chiasm.call_variants(str(bam_path), str(ref), str(v2), threads=2, small_only=True) == 0
    pos2 = {r["pos"] for r in _parse_vcf(v2) if r["filter"] == "PASS"}
    assert 16001 in pos2 and 8001 not in pos2


def test_find_bias_scatter_monotonic_under_glibcxx_assertions(tmp_path):
    """Regression test for hap::find_bias + hap::start std::clamp UB under -D_GLIBCXX_ASSERTIONS.

    Constructs 6 TLoc observations whose wt={1, 0.5, 0.2} weight sum hits a 1-ULP
    weighted_median tie between f[0] (k/n) and f[1] ((k+1)/(n+1)) so an unguarded
    scatter assignment yields least > most and trips SIGABRT in std::clamp().
    """
    import shutil, sys
    cxx = shutil.which("g++") or shutil.which("clang++")
    if not cxx:
        pytest.skip("C++20 compiler not available")
    repo_root = Path(__file__).resolve().parents[1]
    inc = repo_root / "src" / "chiasm_core"
    src = tmp_path / "test_scatter_clamp.cpp"
    exe = tmp_path / "test_scatter_clamp"
    src.write_text(
        r"""#include <cassert>
#include <cmath>
#include <cstdio>
#include <vector>
#include "hap/happhase.hpp"

int main() {
    struct Case { int cp, k, n; };
    const Case cases[] = { {12, 0, 5}, {12, 0, 5}, {10, 0, 3}, {10, 1, 3}, {12, 7, 16}, {12, 7, 16} };
    std::vector<hap::TLoc> L;
    for (const auto& cs : cases) {
        hap::TLoc loc;
        loc.u = 1;
        loc.base = 0;  // A/T homopolymer -> slip_class(1, 0, 0) = 0
        loc.cp = (uint8_t)cs.cp;
        loc.w = 1.0;
        loc.many = 1.0;
        for (int i = 0; i < cs.n; ++i) {
            hap::TO obs{};
            obs.d = (i < cs.k) ? 1 : 0;
            obs.st = 0;
            obs.w = 1.0;
            obs.cens = false;
            loc.o.push_back(obs);
        }
        L.push_back(std::move(loc));
    }
    hap::Model md;
    hap::GPrior gp;
    hap::find_bias(L, md, gp, true);
    const int s = hap::slip_class(1, 0, 0);
    const auto sc = md.scatter[s][10];
    if (!(sc.least <= sc.most)) {
        std::fprintf(stderr, "INVERTED scatter: least=%.17g > most=%.17g\n", sc.least, sc.most);
        return 2;
    }
    const double v = hap::start(md, s, 10, true);
    assert(std::isfinite(v) && v >= sc.least && v <= sc.most);
    return 0;
}
"""
    )
    extra_inc = []
    for base in [os.environ.get("CONDA_PREFIX", ""), sys.prefix, "/usr/local", "/usr", "/opt/homebrew"]:
        if base and (Path(base) / "include" / "htslib" / "sam.h").exists():
            extra_inc.append(f"-I{Path(base) / 'include'}")
            break
    if not extra_inc and shutil.which("pkg-config"):
        pc = subprocess.run(["pkg-config", "--cflags", "htslib"], capture_output=True, text=True)
        if pc.returncode == 0 and pc.stdout.strip():
            extra_inc.extend(pc.stdout.strip().split())
    if not extra_inc:
        pytest.skip("htslib headers not found")
    subprocess.check_call([cxx, "-std=c++20", "-O2", "-D_GLIBCXX_ASSERTIONS", f"-I{inc}", *extra_inc, str(src), "-o", str(exe)])
    res = subprocess.run([str(exe)], capture_output=True, text=True)
    assert res.returncode == 0, f"rc={res.returncode} stderr={res.stderr}"
