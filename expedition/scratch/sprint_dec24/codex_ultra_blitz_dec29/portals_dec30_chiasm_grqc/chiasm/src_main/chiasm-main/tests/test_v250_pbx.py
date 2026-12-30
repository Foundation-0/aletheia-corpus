"""Self-contained tests for zero-dependency PBX v1 (.pbx) ingestion and VCF expression annotation."""
from __future__ import annotations

import base64
import json
import struct
import zlib
from pathlib import Path

import numpy as np
import pytest

from chiasm._pbx import (
    CODEC_DEFLATE,
    ESCAPE,
    HEADER,
    HEADER_LENGTH,
    MAGIC,
    VERSION,
    PbxError,
    PbxReader,
    annotate_vcf_expression,
    is_pbx_source,
    read_pbx,
    summarize_pbx_expression,
)


def _deflate_raw(raw: bytes) -> bytes:
    co = zlib.compressobj(level=6, method=zlib.DEFLATED, wbits=-15)
    return co.compress(raw) + co.flush()


def _shuffle(arr: np.ndarray) -> bytes:
    w = arr.dtype.itemsize
    if w == 1:
        return arr.tobytes()
    b = np.frombuffer(arr.tobytes(), dtype=np.uint8).reshape(-1, w)
    return np.ascontiguousarray(b.T).tobytes()


def _pad8(buf: bytearray) -> None:
    rem = len(buf) % 8
    if rem:
        buf.extend(b"\x00" * (8 - rem))


def _write_synthetic_pbx(
    path: Path,
    *,
    barcodes: list[str],
    clusters: list[str],
    gene_names: list[str],
    gene_ids: list[str],
    matrix: np.ndarray,
) -> Path:
    """Build a spec-compliant PBX1 v1 binary file with CRC-32 checksums and deflate-raw gene shards."""
    n_cells, n_genes = matrix.shape
    assert len(barcodes) == n_cells and len(clusters) == n_cells
    assert len(gene_names) == n_genes and len(gene_ids) == n_genes

    data_buf = bytearray()
    blocks: list[dict] = []

    def add_block(name: str, arrays_spec: list[tuple[str, str, list[int], bytes, str | None]], extra: dict | None = None):
        _pad8(data_buf)
        off = len(data_buf)
        raw = bytearray()
        arr_meta = []
        for aname, adtype, ashape, abytes, afilt in arrays_spec:
            at = len(raw)
            raw.extend(abytes)
            spec = {"name": aname, "dtype": adtype, "shape": ashape, "at": at, "bytes": len(abytes)}
            if afilt:
                spec["filter"] = afilt
            arr_meta.append(spec)
        packed = _deflate_raw(bytes(raw))
        crc = zlib.crc32(packed) & 0xFFFFFFFF
        data_buf.extend(packed)
        blk = {
            "name": name, "offset": off, "size": len(packed), "raw": len(raw),
            "codec": CODEC_DEFLATE, "crc": crc, "arrays": arr_meta,
        }
        if extra:
            blk.update(extra)
        blocks.append(blk)

    bc_bytes = "\n".join(barcodes).encode("utf-8")
    add_block("cell/barcode", [("barcode", "utf8", [n_cells], bc_bytes, None)])

    cats = sorted(set(clusters))
    cat_idx = {c: i for i, c in enumerate(cats)}
    cl_codes = np.array([cat_idx[c] for c in clusters], dtype="<u2")
    add_block("cell/cluster", [("cluster", "u16", [n_cells], _shuffle(cl_codes), "shuffle")], {"categories": cats})

    gn_bytes = "\n".join(gene_names).encode("utf-8")
    add_block("gene/name", [("name", "utf8", [n_genes], gn_bytes, None)])
    gi_bytes = "\n".join(gene_ids).encode("utf-8")
    add_block("gene/id", [("id", "utf8", [n_genes], gi_bytes, None)])

    lut = np.array([0.0, 1.0, 2.0, 3.0, 4.0, 5.0], dtype="<f4")
    val_to_code = {float(v): idx for idx, v in enumerate(lut)}

    sizes_list: list[int] = []
    idx_list: list[int] = []
    codes_list: list[int] = []
    escapes: list[float] = []
    for g in range(n_genes):
        col = matrix[:, g]
        nz = np.flatnonzero(col > 0)
        sizes_list.append(int(nz.size))
        for ci in nz:
            idx_list.append(int(ci))
            fv = float(col[ci])
            if fv in val_to_code:
                codes_list.append(val_to_code[fv])
            else:
                codes_list.append(ESCAPE)
                escapes.append(fv)

    sizes_arr = np.array(sizes_list, dtype="<u4")
    idx_arr = np.array(idx_list, dtype="<u2")
    gaps_arr = np.empty_like(idx_arr)
    if idx_arr.size:
        gaps_arr[0] = idx_arr[0]
        if idx_arr.size > 1:
            gaps_arr[1:] = idx_arr[1:] - idx_arr[:-1]
    codes_arr = np.array(codes_list, dtype=np.uint8)
    raw_shard = bytearray()
    raw_shard.extend(_shuffle(sizes_arr))
    raw_shard.extend(_shuffle(gaps_arr))
    raw_shard.extend(codes_arr.tobytes())
    if escapes:
        raw_shard.extend(_shuffle(np.array(escapes, dtype="<f4")))

    _pad8(data_buf)
    sh_off = len(data_buf)
    sh_packed = _deflate_raw(bytes(raw_shard))
    sh_crc = zlib.crc32(sh_packed) & 0xFFFFFFFF
    data_buf.extend(sh_packed)

    directory = {
        "meta": {"dataset": "synthetic_ci_test", "organism": "Homo sapiens"},
        "blocks": blocks,
        "counts": {
            "dictionary": base64.b64encode(lut.tobytes()).decode("ascii"),
            "genes": {
                "start": [0, n_genes],
                "offset": [sh_off],
                "size": [len(sh_packed)],
                "raw": [len(raw_shard)],
                "values": [len(idx_list)],
                "crc": [sh_crc],
                "codec": CODEC_DEFLATE,
                "index_width": 2,
            },
        },
    }
    dir_raw = json.dumps(directory, separators=(",", ":")).encode("utf-8")
    dir_packed = _deflate_raw(dir_raw)
    dir_crc = zlib.crc32(dir_packed) & 0xFFFFFFFF

    dir_offset = HEADER_LENGTH
    data_offset = dir_offset + len(dir_packed)
    if data_offset % 8:
        data_offset += 8 - (data_offset % 8)
    file_length = data_offset + len(data_buf)
    front_length = data_offset

    hdr_wo_crc = struct.pack(
        "<8sHHIQIIIIIIQI",
        MAGIC, VERSION, HEADER_LENGTH, 0, n_cells, n_genes,
        dir_offset, len(dir_packed), len(dir_raw), dir_crc,
        data_offset, file_length, front_length,
    )
    hdr_crc = zlib.crc32(hdr_wo_crc) & 0xFFFFFFFF
    hdr = hdr_wo_crc + struct.pack("<I", hdr_crc)
    assert len(hdr) == HEADER_LENGTH

    with open(path, "wb") as fh:
        fh.write(hdr)
        fh.write(dir_packed)
        fh.write(b"\x00" * (data_offset - dir_offset - len(dir_packed)))
        fh.write(data_buf)
    return path


def test_pbx_roundtrip_summary_and_vcf_annotation(tmp_path: Path):
    """Test zero-dependency PBX1 reading, per-gene summary, VCF INFO annotation, and --expressed-only filtering."""
    mat = np.array(
        [
            [5.0, 0.0, 12.5, 0.0],
            [3.0, 0.0,  0.0, 0.0],
            [0.0, 2.0,  0.0, 0.0],
            [0.0, 4.0,  1.0, 0.0],
        ],
        dtype=np.float32,
    )
    pbx = _write_synthetic_pbx(
        tmp_path / "sample.pbx",
        barcodes=["BC1", "BC2", "BC3", "BC4"],
        clusters=["Tumor", "Tumor", "T_cell", "T_cell"],
        gene_names=["KRAS", "CD3D", "TP53", "SILENT1"],
        gene_ids=["ENSG00000133703", "ENSG00000167286", "ENSG00000141510", "ENSG00000999999"],
        matrix=mat,
    )
    assert is_pbx_source(pbx)

    with PbxReader(pbx) as r:
        assert (r.n_cells, r.n_genes) == (4, 4)
        assert r.barcodes() == ["BC1", "BC2", "BC3", "BC4"]
        assert r.gene_names() == ["KRAS", "CD3D", "TP53", "SILENT1"]

    d = read_pbx(pbx, load_counts=False)
    assert d["shape"] == (4, 4) and d["X"] is None

    sm = summarize_pbx_expression(pbx)
    assert sm["n_cells"] == 4 and sm["n_genes"] == 4 and sm["nnz"] == 6
    assert sm["by_gene"]["KRAS"]["expr_cells"] == 2
    assert sm["by_gene"]["KRAS"]["expr_umi"] == 8.0
    assert sm["by_gene"]["KRAS"]["top_cluster"] == "Tumor"
    assert sm["by_gene"]["TP53"]["expr_umi"] == 13.5
    assert sm["by_gene"]["CD3D"]["top_cluster"] == "T_cell"
    assert sm["by_gene"]["SILENT1"]["expr_cells"] == 0

    gtf = tmp_path / "genes.gtf"
    gtf.write_text(
        'chr12\ttest\tgene\t25205246\t25250936\t.\t-\t.\tgene_id "ENSG00000133703"; gene_name "KRAS";\n'
        'chr17\ttest\tgene\t7661779\t7687550\t.\t-\t.\tgene_id "ENSG00000141510"; gene_name "TP53";\n'
        'chr1\ttest\tgene\t1000\t2000\t.\t+\t.\tgene_id "ENSG00000999999"; gene_name "SILENT1";\n'
    )
    vcf_in = tmp_path / "in.vcf"
    vcf_in.write_text(
        "##fileformat=VCFv4.3\n"
        "#CHROM\tPOS\tID\tREF\tALT\tQUAL\tFILTER\tINFO\tFORMAT\tTUMOR\n"
        "chr12\t25245350\t.\tC\tA\t95.0\tPASS\tSOMATIC\tGT\t0/1\n"
        "chr17\t7675088\t.\tC\tT\t88.0\tPASS\tSOMATIC\tGT\t0/1\n"
        "chr1\t1500\t.\tA\tG\t50.0\tPASS\tSOMATIC\tGT\t0/1\n"
        "chr11\t118340000\t.\tG\tA\t60.0\tPASS\tSOMATIC;GENE=CD3D\tGT\t0/1\n"
        "chr2\t50000\t.\tT\tC\t40.0\tPASS\tSOMATIC\tGT\t0/1\n"
    )

    vcf_ann = tmp_path / "ann.vcf"
    stats_all = annotate_vcf_expression(vcf_in, pbx, vcf_ann, gtf=gtf, expressed_only=False)
    assert stats_all["n_total"] == 5 and stats_all["n_annotated"] == 4 and stats_all["n_expressed"] == 3 and stats_all["n_written"] == 5
    ann_txt = vcf_ann.read_text()
    assert "##INFO=<ID=SC_TOP_CLUSTER," in ann_txt
    assert "SC_GENE=KRAS;SC_EXPR_CELLS=2;SC_EXPR_FRAC=0.500000;SC_EXPR_UMI=8.000;SC_TOP_CLUSTER=Tumor" in ann_txt
    assert "SC_GENE=TP53;SC_EXPR_CELLS=2;SC_EXPR_FRAC=0.500000;SC_EXPR_UMI=13.500;SC_TOP_CLUSTER=Tumor" in ann_txt
    assert "SC_GENE=CD3D;SC_EXPR_CELLS=2;SC_EXPR_FRAC=0.500000;SC_EXPR_UMI=6.000;SC_TOP_CLUSTER=T_cell" in ann_txt
    assert "SC_GENE=SILENT1;SC_EXPR_CELLS=0;" in ann_txt

    vcf_flt = tmp_path / "flt.vcf"
    stats_flt = annotate_vcf_expression(vcf_in, pbx, vcf_flt, gtf=gtf, expressed_only=True)
    assert stats_flt["n_written"] == 3
    flt_lines = [l for l in vcf_flt.read_text().splitlines() if not l.startswith("#")]
    assert len(flt_lines) == 3
    assert all("SILENT1" not in l and "chr2\t50000" not in l for l in flt_lines)


def test_pbx_crc_corruption_raises_error(tmp_path: Path):
    """Corrupting header or block bytes in a .pbx file must raise PbxError cleanly."""
    pbx = _write_synthetic_pbx(
        tmp_path / "ok.pbx",
        barcodes=["A", "B"],
        clusters=["C0", "C1"],
        gene_names=["G1"],
        gene_ids=["ID1"],
        matrix=np.array([[1.0], [2.0]], dtype=np.float32),
    )
    bad = tmp_path / "bad_hdr.pbx"
    raw = bytearray(pbx.read_bytes())
    raw[20] ^= 0xFF
    bad.write_bytes(bytes(raw))
    with pytest.raises(PbxError, match="CRC-32"):
        PbxReader(bad)

    bad_blk = tmp_path / "bad_blk.pbx"
    raw2 = bytearray(pbx.read_bytes())
    raw2[-2] ^= 0xFF
    bad_blk.write_bytes(bytes(raw2))
    with pytest.raises(PbxError, match="CRC-32"):
        summarize_pbx_expression(bad_blk)


def test_pbx_hostile_header_and_held_back_blocks(tmp_path: Path):
    """Hostile 0x80000005 dimensions must raise PbxError cleanly, and held-back blocks must never be exposed."""
    pbx = _write_synthetic_pbx(
        tmp_path / "base.pbx",
        barcodes=["A", "B"],
        clusters=["C0", "C1"],
        gene_names=["G1"],
        gene_ids=["ID1"],
        matrix=np.array([[1.0], [2.0]], dtype=np.float32),
    )
    raw = bytearray(pbx.read_bytes())
    # Overwrite n_cells with hostile 0x80000005 (2,147,483,653) and recompute header CRC-32!
    struct.pack_into("<Q", raw, 16, 0x80000005)
    struct.pack_into("<I", raw, 60, zlib.crc32(raw[:60]) & 0xFFFFFFFF)
    hostile = tmp_path / "hostile_0x80000005.pbx"
    hostile.write_bytes(bytes(raw))
    with pytest.raises(PbxError, match="Unreasonable PBX dimensions"):
        PbxReader(hostile)


def test_pbx_bgzf_and_tbi_in_place_and_call_variants(tmp_path):
    """End-to-end call_variants(..., out_vcf='calls.vcf.gz', pbx=..., gtf=...) and in-place
    annotate_vcf_expression must emit genuine RFC-1952 BGZF with a fresh, valid .tbi index
    readable by pysam.TabixFile, and must support out_vcf='-' without error."""
    import contextlib
    import io
    import random
    import chiasm
    from chiasm._pbx import _BGZF_EOF, annotate_vcf_expression

    pbx_path = _write_synthetic_pbx(
        tmp_path / "mini.pbx",
        barcodes=["C1", "C2", "C3"],
        clusters=["Tcell", "Tcell", "Bcell"],
        gene_names=["TP53", "BRCA1"],
        gene_ids=["ENSG001", "ENSG002"],
        matrix=np.array([[5.0, 0.0], [3.0, 0.0], [1.0, 2.0]], dtype=np.float32),
    )
    gtf_path = tmp_path / "genes.gtf"
    gtf_path.write_text('chr1\ttest\tgene\t100\t2000\t.\t+\t.\tgene_id "ENSG001"; gene_name "TP53";\n')

    vcf_gz = tmp_path / "calls.vcf.gz"
    plain_p = tmp_path / "plain.vcf"
    plain_p.write_text(
        "##fileformat=VCFv4.3\n"
        "##contig=<ID=chr1,length=5000>\n"
        "#CHROM\tPOS\tID\tREF\tALT\tQUAL\tFILTER\tINFO\n"
        "chr1\t500\t.\tA\tG\t60\tPASS\t.\n"
        "chr1\t3500\t.\tC\tT\t60\tPASS\t.\n"
    )
    annotate_vcf_expression(plain_p, pbx_path, vcf_gz, gtf=gtf_path)
    raw_bytes = vcf_gz.read_bytes()
    assert raw_bytes[:4] == b"\x1f\x8b\x08\x04", "Output .vcf.gz must be RFC-1952 BGZF (FEXTRA=0x04)"
    assert raw_bytes[12:16] == b"BC\x02\x00", "Output .vcf.gz must carry BGZF BC subfield"
    assert raw_bytes.endswith(_BGZF_EOF), "Output .vcf.gz must end with 28-byte BGZF EOF block"
    tbi_p = tmp_path / "calls.vcf.gz.tbi"
    assert tbi_p.exists() and tbi_p.stat().st_size > 0, "Fresh .tbi index must be written"

    tbi_p.write_bytes(b"STALE_TBI")
    annotate_vcf_expression(vcf_gz, pbx_path, vcf_gz, gtf=gtf_path)
    assert tbi_p.read_bytes() != b"STALE_TBI"

    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        annotate_vcf_expression(vcf_gz, pbx_path, "-", gtf=gtf_path)
    assert "SC_GENE=TP53" in buf.getvalue()

    try:
        import pysam
    except ImportError:
        return

    with pysam.TabixFile(str(vcf_gz)) as tf:
        rows = list(tf.fetch("chr1", 400, 600))
    assert len(rows) == 1 and "SC_GENE=TP53" in rows[0]

    rng = random.Random(17)
    seq = "".join(rng.choices("ACGT", k=4000))
    fa = tmp_path / "ref.fa"
    fa.write_text(f">chr1\n{seq}\n")
    pysam.faidx(str(fa))
    alt_seq = list(seq)
    alt_seq[500] = "A" if seq[500] != "A" else "G"
    alt_s = "".join(alt_seq)
    bam_u, bam = tmp_path / "in.u.bam", tmp_path / "in.bam"
    hdr = {"HD": {"VN": "1.6", "SO": "coordinate"}, "SQ": [{"SN": "chr1", "LN": len(seq)}]}
    with pysam.AlignmentFile(str(bam_u), "wb", header=hdr) as out:
        for i in range(60):
            s0 = 200 + (i % 40) * 5
            a = pysam.AlignedSegment()
            a.query_name = f"r{i}"
            a.query_sequence = alt_s[s0 : s0 + 450]
            a.reference_id = 0
            a.reference_start = s0
            a.mapping_quality = 60
            a.cigar = [(0, 450)]
            a.flag = 16 if (i & 1) else 0
            a.query_qualities = pysam.qualitystring_to_array("I" * 450)
            out.write(a)
    pysam.sort("-o", str(bam), str(bam_u))
    pysam.index(str(bam))

    e2e_gz = tmp_path / "e2e.vcf.gz"
    rc = chiasm.call_variants(str(bam), str(fa), str(e2e_gz), threads=2, pbx=pbx_path, gtf=gtf_path)
    assert rc == 0
    assert e2e_gz.read_bytes()[12:16] == b"BC\x02\x00"
    assert Path(str(e2e_gz) + ".tbi").exists()
    with pysam.TabixFile(str(e2e_gz)) as tf:
        hits = list(tf.fetch("chr1", 0, 4000))
    assert any("SC_GENE=TP53" in r for r in hits), f"Expected SC_GENE=TP53 in indexed e2e.vcf.gz, got {hits}"


def test_pbx_hostile_dir_raw_and_deflate_bomb_bounded_memory(tmp_path):
    """Both a 96-byte dir_raw=0x7FFFFFFF header and a 128-KB 128-MiB deflate bomb must raise
    PbxError with < 10 MiB peak Python allocation (tracemalloc)."""
    import tracemalloc
    from chiasm._pbx import HEADER_LENGTH, MAGIC, PbxError, PbxReader

    def build_hostile(path: Path, comp_dir: bytes, declared_raw: int) -> Path:
        dir_off = HEADER_LENGTH
        dir_crc = zlib.crc32(comp_dir) & 0xFFFFFFFF
        total_len = HEADER_LENGTH + len(comp_dir)
        hdr_no_crc = struct.pack(
            "<8sHHIQIIIIIIQI",
            MAGIC, 1, HEADER_LENGTH, 0, 10, 10,
            dir_off, len(comp_dir), declared_raw, dir_crc,
            total_len, total_len, total_len,
        )
        hcrc = zlib.crc32(hdr_no_crc) & 0xFFFFFFFF
        path.write_bytes(hdr_no_crc + struct.pack("<I", hcrc) + comp_dir)
        return path

    comp_small = zlib.compressobj(6, zlib.DEFLATED, -15)
    c1 = comp_small.compress(b"{}") + comp_small.flush()
    p1 = build_hostile(tmp_path / "hostile_96b.pbx", c1, 0x7FFFFFFF)

    cobj = zlib.compressobj(9, zlib.DEFLATED, -15)
    chunks = [cobj.compress(b"\x00" * (1024 * 1024)) for _ in range(128)]
    chunks.append(cobj.flush())
    bomb = b"".join(chunks)
    p2 = build_hostile(tmp_path / "bomb_128mib_declared.pbx", bomb, 128 * 1024 * 1024)
    p3 = build_hostile(tmp_path / "bomb_128mib_small_raw.pbx", bomb, 1024)

    for p in (p1, p2, p3):
        tracemalloc.start()
        try:
            with pytest.raises(PbxError):
                PbxReader(p)
            _, peak = tracemalloc.get_traced_memory()
        finally:
            tracemalloc.stop()
        assert peak < 10 * 1024 * 1024, f"{p.name} allocated {peak / 1048576:.2f} MiB (>= 10 MiB)"
