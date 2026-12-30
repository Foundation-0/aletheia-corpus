# CHIASM

CHIASM is a single, zero-tuning C++20 variant caller for germline SNPs, indels, structural variants, Mendelian families, and paired tumor-normal somatic variants across Illumina, PacBio HiFi, and Oxford Nanopore reads—without pretrained neural weights or platform flags.

https://github.com/user-attachments/assets/c9483b35-04da-4ba7-bdba-04c5ec875510

## Install

Prebuilt wheels (Linux `manylinux_2_28` and macOS 13+, Python 3.10–3.13) statically bundle `htslib`, so no compiler is required on supported platforms:

```bash
pip install chiasm
chiasm call -b sample.bam -f reference.fa -o calls.vcf.gz -t 16
```

## Quick start

```python
import chiasm

# Unified germline small-variant (<50 bp) and structural-variant (>=50 bp) calling (.vcf, .vcf.gz + .tbi, or '-' stdout)
chiasm.call_variants("wgs.bam", "reference.fa", "calls.vcf.gz", threads=16)

# Targeted exomes or capture panels (small variants only)
chiasm.call_variants("exome.bam", "reference.fa", "small.vcf.gz", threads=16, small_only=True)

# Combine multiple sequencing platforms in one shared haplotype graph (automatically selects longest reads for SVs)
chiasm.call_variants(["hifi.bam", "illumina.bam"], "reference.fa", "joint.vcf.gz", threads=16)

# Joint Mendelian family calling (CLI: `chiasm trio` or `chiasm family`)
chiasm.call_trio_joint("reference.fa", "child.bam", "trio.vcf.gz", maternal_bam="mother.bam", paternal_bam="father.bam", threads=16)

# Paired tumor-normal somatic calling with optional zero-dependency .pbx single-cell expression annotation
chiasm.call_somatic("tumor.bam", "normal.bam", "reference.fa", "somatic.vcf.gz", threads=16, pbx="atlas.pbx", gtf="genes.gtf")

# Bounded-memory streaming alignment (FASTQ / FASTA / uBAM -> sorted, indexed BAM)
chiasm.align_to_bam("reference.fa", "reads.fq.gz", "sample.bam", sample_name="PROBAND", threads=16)
```

## Why CHIASM

- **One caller across every major sequencing platform:** Replaces multi-tool pipelines (`Clair3`, `GATK HaplotypeCaller`, `bcftools`, `FreeBayes`, `Manta`, `Sniffles2`, `cuteSV`) with one native CPU engine that learns error laws, repeat slippage, allele balance, and copy number directly from each BAM or CRAM file.
- **High accuracy with lower memory:** Leads all 33 comparisons across 18 open GIAB benchmarks against the callers above while cutting germline peak memory by 10–68% (keeping 15 of 21 GIAB runs and 16 of 22 including MHC under 1 GiB).
- **Unified multi-machine, family, and somatic calling:** Calls paired tumor-normal somatic variants with zero platform flags (`chiasm somatic`), combines multiple platforms with zero input-order drift, phases trios under exact Mendelian priors, and writes native BGZF `.vcf.gz` with `.tbi` indexes and strict VCF v4.3 `PL`/`GQ` invariants.
- **Optional single-cell `.pbx` annotation:** Annotates germline or somatic VCFs with per-gene expression from local or remote `.pbx` cell files using `--pbx` and no extra mandatory dependencies.

## Benchmarks

![Accuracy of CHIASM across 18 open GIAB sets, tumor HG008 somatic calls, joint Illumina and HiFi calling, and whole-genome, ONT R9.4.1 and MHC datasets](figures/fig1_giab_unified_benchmark.png)

*Figure 1: Small variants (A) and structural variants (B) across 18 open GIAB sets against the best tested caller (`Clair3`, `GATK HaplotypeCaller`, `bcftools`, `FreeBayes`, `Manta`, `Sniffles2`, `cuteSV`): all 33 scores lead. Paired tumor-normal somatic calls on HG008-T (C), joint Illumina and HiFi calling (D), and additional whole-genome, ONT R9.4.1, and MHC scores (E).*

| Suite | CHIASM F1 | Reference / Detail |
|---|---:|---:|
| Germline SNPs (15 open GIAB sets) | **0.9859** | 0.9762 (best tested) |
| Germline indels (15 open GIAB sets) | **0.9569** | 0.9294 (best tested) |
| Structural variants (3 GIAB chr21 sets) | **0.8254** | 0.6015 (best tested) |
| Somatic Illumina SNV (HG008-T chr20–22) | **0.9719** | 0.8551 indel |
| Somatic PacBio HiFi SNV (HG008-T chr20–22) | **0.9402** | 0.6749 indel |
| Somatic Nanopore SNV (HG008-T chr20–22) | **0.8872** | 0.2165 indel |

Reproduce GIAB accuracy and homopolymer stratifications directly from public NIST URLs in one command using [`benchmarks/reproduce_public.py`](benchmarks/reproduce_public.py):

```bash
python3 benchmarks/reproduce_public.py --region chr20:10000000-11000000 --platforms illumina,hifi
```

## Negative controls and invariance

![Split-half tumor-normal nulls, reverse-complement symmetry, five classes of negative controls, simulated hard cases, trio controls, and copy-number checks](figures/fig2_paradigm_ablation_and_adversarial.png)

*Figure 2: Split-half somatic negative controls across three platforms (A), whole-chromosome reverse-complement symmetry on human chr20 (B), germline negative controls and sanitizer checks (C), simulated hard cases (D), somatic quality operating points (E), trio controls (F), and copy-number checks (G).*

CHIASM stays quiet when no true variant is present and gives zero changed SNP calls when reversing every read across all 64 Mb of human chromosome 20. Across 24 split-half somatic null runs, Illumina and Nanopore emit zero false calls while HiFi emits one false SNV and two false indels. One known germline edge case remains in a low-depth pure-reference unit control (1 false call in 500 kb at 5× depth).

## How it works

![CHIASM unified haplotype engine, germline peak memory and CPU scaling across 22 runs, wall-clock scaling, tumor and trio memory, and single-cell expression files](figures/fig3_architecture_and_scaling.png)

*Figure 3: Unified calling architecture for one sample, multiple platforms, a family, or a tumor-normal pair (A); matched 6-thread peak memory and CPU time across 22 runs (B); run-order-controlled wall-clock scaling (C); tumor and trio scaling (D); and single-cell `.pbx` summaries (E).*

For every input file, CHIASM places each contig in a canonical physical orientation, then learns context-specific base and indel error laws, repeat-slippage distributions, allele balance, and within-contig integer copy number directly from the alignments. Small variants (< 50 bp) are called by local haplotype assembly under those learned laws, while structural variants (≥ 50 bp) are assembled from continuous long-read tracts and paired-end donor bridges and merged cleanly at 50 bp into one sorted VCF 4.3 stream.

## Limitations and trade-offs

- **Benchmark comparator scope:** Figure 1 compares against `Clair3`, `GATK HaplotypeCaller`, `bcftools`, `FreeBayes`, `Manta`, `Sniffles2`, and `cuteSV`; it does not include `DeepVariant`, `pbsv`, `sawfish`, or external somatic callers. On an unseen benchmark suite against `DeepVariant`, Illumina SNP accuracy is level.
- **Runtime and memory trade-offs:** Peak germline memory drops 10–68%, while aggregate 18-set CPU time rises 2.0% (faster on most Illumina sets, slower on most long-read sets). On structural variants, CHIASM is slower and uses more RAM than `Sniffles2`, trading speed and memory for roughly +16 points of SV F1.
- **Homopolymers, somatic indels, and haploid overrides:** Nanopore homopolymers of 12 bp or longer remain the primary indel error mode (0.55–0.64 germline F1; 0.2165 somatic indel F1), somatic `FILTER=PASS` (`QUAL >= 20`) is a chosen operating point rather than a strictly calibrated 1% FDR cut, and standalone mitochondrial (`chrM`) or haploid microbial genomes do not yet have a `--ploidy` override.
- **Documentation and constants:** Multi-machine `chiasm call` uses all input BAMs for small variants and automatically selects the longest-read full-contig BAM for SVs (split-read SVs extend up to 50 Mb). An updated manuscript is in preparation; fixed constants are tracked in [`docs/constants.md`](docs/constants.md) and full version history in [`CHANGELOG.md`](CHANGELOG.md).

## Citation

```bibtex
@software{tarashansky2026chiasm,
  author  = {Tarashansky, Alexander and {OpenEvidence}},
  title   = {CHIASM: Unified Zero-Tuning Germline, Family, and Somatic Variant Calling},
  version = {2.5.0},
  year    = {2026},
  note    = {Corresponding author: OpenEvidence},
  url     = {https://github.com/openevidence/chiasm}
}
```

See also [`CITATION.cff`](CITATION.cff) and [`LICENSE`](LICENSE) (MIT License, Copyright (c) 2026 Alexander Tarashansky, OpenEvidence).
