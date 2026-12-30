#pragma once
// Changes of a tumour: the reads of the tumour and of healthy cells of the same person are judged together by the haplotype engine (see hap::Growth), and
// every change that some cells of the tumour have, but not the healthy ones, is written on a line of its own
#include <algorithm>
#include <cctype>
#include <fstream>
#include <map>
#include <numeric>
#include <sstream>
#include <tuple>
#include "hap_bridge.hpp"
namespace chiasm {

struct SomaticConfig {
    std::vector<std::string> tumour, healthy;  // files of each, one for every machine
    std::string ref, out, region, names[2] = {"TUMOR", "NORMAL"};
    int threads = 8;
    bool verbose = true;
};

inline int run_somatic_call(const SomaticConfig& c) {
    if (c.tumour.empty() || c.healthy.empty()) throw std::runtime_error("reads of a tumour and of healthy cells of the same person are needed");
    validate_sample_name(c.names[0], "tumor sample name");
    validate_sample_name(c.names[1], "normal sample name");
    hap::Options o;
    o.bam = c.tumour[0];
    o.more.assign(c.tumour.begin() + 1, c.tumour.end());
    o.relatives.push_back({c.healthy});
    o.mother = o.father = 1;
    o.ref = c.ref;
    o.region = c.region;
    o.threads = c.threads;
    o.verbose = c.verbose;
    hap::Files names;
    names.open(o.bam, o.ref);
    VcfSink sink;
    sink.open(c.out);
    std::ostringstream hdr;
    hdr << "##fileformat=VCFv4.3\n##source=chiasm\n"
           "##FILTER=<ID=PASS,Description=\"All filters passed (somatic QUAL >= 20)\">\n"
           "##FILTER=<ID=LowQual,Description=\"Somatic quality below threshold (QUAL < 20)\">\n"
           "##INFO=<ID=SOMATIC,Number=0,Type=Flag,Description=\"Some cells of the tumour have this change, but not the healthy cells\">\n"
           "##FORMAT=<ID=GT,Number=1,Type=String,Description=\"Has the sample this change?\">\n"
           "##FORMAT=<ID=DP,Number=1,Type=Integer,Description=\"Informative reads\">\n"
           "##FORMAT=<ID=AD,Number=R,Type=Integer,Description=\"Reads that support anything else, and the change\">\n"
           "##FORMAT=<ID=AF,Number=A,Type=Float,Description=\"Share of the reads that support the change\">\n";
    for (int t = 0; t < names.hdr->n_targets; ++t)
        if (const int l = names.length(t)) hdr << "##contig=<ID=" << names.hdr->target_name[t] << ",length=" << l << ">\n";
    hdr << "#CHROM\tPOS\tID\tREF\tALT\tQUAL\tFILTER\tINFO\tFORMAT\t" << c.names[0] << '\t' << c.names[1] << '\n';
    sink.write(hdr.str());
    std::vector<std::vector<hap::Call>> joint;
    std::vector<hap::Call> none;
    std::vector<std::pair<std::string, int64_t>> contigs;
    size_t n = 0;
    using Key = std::tuple<int, int, std::string, std::string>;  // (@SQ tid, pos, ref, alt)
    auto left_norm_somatic = [&](int tid, int& pos, std::string& x, std::string& y) {
        while (x.size() > 1 && y.size() > 1 && x.back() == y.back()) x.pop_back(), y.pop_back();
        size_t same = 0;
        while (same + 1 < x.size() && same + 1 < y.size() && x[same] == y[same]) ++same;
        if (same > 0) {
            x.erase(0, same);
            y.erase(0, same);
            pos += (int)same;
        }
        // Left-normalize indels (especially after splitting multi-allelic germline+somatic records) against reference FASTA
        if (x.size() != y.size() && pos > 0 && names.fai) {
            const char* cname = names.hdr->target_name[tid];
            while ((x.size() == 1 || y.size() == 1) && pos > 0 && x.back() == y.back()) {
                int len = 0;
                char* base = faidx_fetch_seq(names.fai, cname, pos - 1, pos - 1, &len);
                if (!base || len != 1) {
                    if (base) free(base);
                    break;
                }
                const char b = (char)std::toupper((unsigned char)base[0]);
                free(base);
                x.insert(x.begin(), b);
                y.insert(y.begin(), b);
                x.pop_back();
                y.pop_back();
                --pos;
            }
        }
    };
    std::map<Key, std::pair<double, std::string>> emitted;  // global per-run dedup across chunk/batch boundaries -> strict @SQ + pos order!
    hap::collect_germline(o, none, contigs, nullptr, [&](int) {
        for (auto& r : joint) {
            const hap::Call &t = r[0], &h = r[1];
            for (size_t k = 0; k < t.grown.size(); ++k) {
                const double qual = t.grown[k].none;
                if (!(qual > 3.0103)) continue;  // posterior > 0.5
                int pos = t.pos;
                std::string x = t.ref, y = t.alt[k];
                left_norm_somatic(t.tid, pos, x, y);
                const char* flt = qual >= 20.0 ? "PASS" : "LowQual";
                std::ostringstream s;
                char q[64];
                snprintf(q, sizeof q, "%.2f", qual);
                s << names.hdr->target_name[t.tid] << '\t' << pos + 1 << "\t.\t" << x << '\t' << y << '\t' << q << '\t' << flt << "\tSOMATIC\tGT:DP:AD:AF";
                for (const hap::Call* p : {&t, &h}) {
                    const int b = p->ad.size() > k + 1 ? p->ad[k + 1] : 0, all = std::accumulate(p->ad.begin(), p->ad.end(), 0);
                    snprintf(q, sizeof q, "%.4f", all ? (double)b / all : 0.0);
                    s << '\t' << (p == &t ? "0/1" : p->g0 < 0 ? "./." : "0/0") << ':' << p->dp << ':' << all - b << ',' << b << ':' << q;
                }
                Key key{t.tid, pos, x, y};
                auto it = emitted.find(key);
                if (it == emitted.end() || qual > it->second.first) emitted[std::move(key)] = {qual, s.str()};
            }
        }
        joint.clear();
    }, false, false, &joint);
    // std::map<Key, ...> is strictly ordered by (@SQ tid, pos, ref, alt) with 0 duplicates -> guaranteed tabix-indexable!
    for (const auto& [k, val] : emitted) {
        sink.write(val.second);
        sink.write("\n", 1);
        ++n;
    }
    sink.finish(/*build_tbi=*/true);
    if (c.verbose) fprintf(stderr, "chiasm: %zu changes of the tumour\n", n);
    return 0;
}
}  // namespace chiasm
