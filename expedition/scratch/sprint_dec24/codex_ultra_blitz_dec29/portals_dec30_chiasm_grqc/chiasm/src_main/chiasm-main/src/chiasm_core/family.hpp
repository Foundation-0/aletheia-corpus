#pragma once
// Small variants of a family: what the haplotype engine has called for the proband and its parents together (hap::collect_germline), as lines of the
// multi-sample VCF. Structural variants, and what only an assembly shows, are added by trio_joint.hpp
#include <functional>
#include <map>
#include <sstream>
#include <string>
#include <vector>
#include "hap/hapengine.hpp"

namespace chiasm::kin {

// The class of a genotype of the proband by its origin. from: +1 if the alleles are written as father | mother in the order (g1, g0), -1 in the order (g0,
// g1), 0 if it cannot be told
struct Heritage {
    std::string name;
    int from = 0;
};
// c, m, f: calls of the proband, its mother and its father (null: not given)
inline Heritage heritage(const hap::Call& c, const hap::Call* m, const hap::Call* f) {
    auto told = [](const hap::Call* p) { return p && p->g0 >= 0; };
    auto has = [&](int a) { return (told(m) && (m->g0 == a || m->g1 == a)) || (told(f) && (f->g0 == a || f->g1 == a)); };
    if (c.g0 < 0) return {};
    const auto& [turn, born] = c.descent;
    if (born > 0) {
        for (int x : {c.g0, c.g1})
            if (x && !has(x)) return {"DE_NOVO"};
        return {"MENDELIAN_VIOLATION"};
    }
    if (!c.g0 && !c.g1) return {"UNTRANSMITTED"};
    // the likelier way counts if it is so by ten to one
    const int from = c.g0 == c.g1 && c.ploidy == 2 ? 0 : (turn >= std::log(10.0)) - (turn <= -std::log(10.0));
    if (c.ploidy == 1) return {from > 0 ? "MATERNAL" : from < 0 ? "PATERNAL" : "BOTH"};
    return {c.g0 || !from ? "BOTH" : from > 0 ? "PATERNAL" : "MATERNAL", from};
}

struct Line {
    int64_t pos;
    size_t start;
};
// the lines of one contig, in order
struct Lines {
    std::vector<Line> at;
    std::string text;
};
struct Counts {
    int snp = 0, mnv = 0, indel = 0, both_evidence = 0, reads_only = 0;
    std::map<std::string, int> heritage;
};

// A place as a line of the VCF. r: the calls of the proband, its mother, its father (absent: null); in_assembly: does the assembly of the proband
// have allele k as well, on its first (1), second (2) or both haplotypes (3)? binned: its first haplotype is that of the father. Empty if no call
// of anybody passes
inline std::string line(const std::string& chrom, const hap::Call& c0, const hap::Call* m0, const hap::Call* f0, const std::vector<int>& in_assembly0, bool binned,
                        Counts& n) {
    std::vector<size_t> keep_idx;
    for (size_t k = 0; k < c0.alt.size(); ++k)
        if (std::abs((int)c0.alt[k].size() - (int)c0.ref.size()) < hap::Frame::structural) keep_idx.push_back(k);
    if (keep_idx.empty()) return {};
    hap::Call c_sub, m_sub, f_sub;
    std::vector<int> asm_sub;
    const bool sub = keep_idx.size() < c0.alt.size();
    auto trim_one = [&](const hap::Call& src, hap::Call& dst) {
        dst = src;
        std::vector<int> kept{0};
        for (size_t k : keep_idx) kept.push_back((int)k + 1);
        auto map_g = [&](int a) {
            if (a < 0) return -1;
            const auto it = std::find(kept.begin(), kept.end(), a);
            return it == kept.end() ? 0 : (int)(it - kept.begin());
        };
        dst.alt.clear();
        for (size_t k : keep_idx) dst.alt.push_back(src.alt[k]);
        while (dst.ref.size() > 1 && std::all_of(dst.alt.begin(), dst.alt.end(), [&](const std::string& a) { return a.size() > 1 && a.back() == dst.ref.back(); })) {
            dst.ref.pop_back();
            for (auto& a : dst.alt) a.pop_back();
        }
        size_t pfx = 0;
        while (pfx + 1 < dst.ref.size() && std::all_of(dst.alt.begin(), dst.alt.end(), [&](const std::string& a) { return pfx + 1 < a.size() && a[pfx] == dst.ref[pfx]; })) ++pfx;
        if (pfx > 0) {
            dst.ref.erase(0, pfx);
            for (auto& a : dst.alt) a.erase(0, pfx);
            dst.pos += (int)pfx;
        }
        if (!src.ad.empty()) {
            dst.ad.clear();
            for (int a : kept) dst.ad.push_back(a < (int)src.ad.size() ? src.ad[a] : 0);
        }
        if (!src.pl.empty()) {
            dst.pl.clear();
            for (size_t b = 0; b < kept.size(); ++b)
                for (size_t a = src.ploidy == 1 ? b : 0; a <= b; ++a) {
                    const size_t idx = src.ploidy == 1 ? (size_t)kept[b] : (size_t)kept[b] * (kept[b] + 1) / 2 + kept[a];
                    dst.pl.push_back(idx < src.pl.size() ? src.pl[idx] : 999);
                }
            const int mn = *std::min_element(dst.pl.begin(), dst.pl.end());
            for (int& x : dst.pl) x = std::clamp(x - mn, 0, 999);
            if (!dst.pl.empty()) {
                dst.qual = std::min(dst.qual, (double)dst.pl[0]);
                int best2 = 999, n0 = 0;
                for (int x : dst.pl) {
                    if (x == 0 && n0 == 0) { ++n0; continue; }
                    best2 = std::min(best2, x);
                }
                dst.gq = std::min(dst.gq, (double)best2);
            }
        }
        const int g0 = map_g(src.g0), g1 = map_g(src.g1);
        dst.g0 = std::min(g0, g1);
        dst.g1 = std::max(g0, g1);
    };
    if (sub) {
        trim_one(c0, c_sub);
        if (m0) trim_one(*m0, m_sub);
        if (f0) trim_one(*f0, f_sub);
        for (size_t k : keep_idx)
            if (k < in_assembly0.size()) asm_sub.push_back(in_assembly0[k]);
    }
    const hap::Call& c = sub ? c_sub : c0;
    const hap::Call* m = sub ? (m0 ? &m_sub : nullptr) : m0;
    const hap::Call* f = sub ? (f0 ? &f_sub : nullptr) : f0;
    const std::vector<int>& in_assembly = sub ? asm_sub : in_assembly0;
    std::vector<const hap::Call*> who{&c};
    if (m) who.push_back(m);
    if (f) who.push_back(f);
    double qual = 0;
    bool pass = false, any_assembly = false, doubt = false;
    for (auto* p : who)
        if (p->g0 > 0 || p->g1 > 0) {
            if (hap::call_filter(*p) == "PASS") pass = true, qual = std::max(qual, p->qual);
            else doubt = true;
        }
    if (!pass) return {};
    // Keep the genomic size partition clean: alleles >= 50 bp belong to the SV stage (VT=SV), not VT=INDEL
    if (std::all_of(c.alt.begin(), c.alt.end(), [&](const auto& a) { return std::abs(static_cast<int>(a.size()) - static_cast<int>(c.ref.size())) >= hap::Frame::structural; })) return {};
    bool single = c.ref.size() == 1, longer = false;
    for (auto& a : c.alt) {
        single &= a.size() == 1;
        longer |= a.size() != c.ref.size();
    }
    for (int k : in_assembly) any_assembly |= k > 0;
    ++(single ? n.snp : longer ? n.indel : n.mnv);
    ++(any_assembly ? n.both_evidence : n.reads_only);
    Heritage h = heritage(c, m, f);
    if (!h.name.empty()) ++n.heritage[h.name];
    if (!h.from && binned && c.g0 != c.g1) {
        auto on = [&](int g) { return g ? in_assembly[g - 1] : 0; };
        const int a = on(c.g0), b = on(c.g1);
        if (a == 1 || b == 2) h.from = -1;
        if (a == 2 || b == 1) h.from = h.from ? 0 : 1;
    }
    std::ostringstream o;
    o << std::fixed << std::setprecision(1) << chrom << '\t' << c.pos + 1 << "\t.\t" << c.ref << '\t';
    for (size_t k = 0; k < c.alt.size(); ++k) o << (k ? "," : "") << c.alt[k];
    o << '\t' << std::clamp(qual, 0.0, 999.0) << "\tPASS\tVT=" << (single ? "SNP" : longer ? "INDEL" : "MNV")
      << ";EVIDENCE=" << (any_assembly ? "ASM+READ" : "READ");
    if (!h.name.empty()) o << ";INHERITANCE=" << h.name;
    if (h.name == "DE_NOVO") o << ";DNQ=" << std::min(990.0, hap::lse(0, c.descent.born) * 10 / std::log(10.0));
    const bool phased = c.ploidy == 2 && c.g0 >= 0 && (h.from || c.g0 == c.g1), block = phased && c.g1 > 0;
    o << "\tGT:GQ:DP:AD:PL" << (doubt ? ":FT" : "") << (block ? ":PS" : "");
    for (auto* p : who) {
        o << '\t';
        if (p->g0 < 0) o << (p->ploidy == 1 ? "." : "./.");
        else if (p->ploidy == 1) o << p->g1;
        else if (p == &c && phased) o << (h.from > 0 ? c.g1 : c.g0) << '|' << (h.from > 0 ? c.g0 : c.g1);
        else o << p->g0 << '/' << p->g1;
        const int max_gq = (p->g0 >= 0 && p->g1 > 0) ? std::min(99, static_cast<int>(std::floor(std::clamp(qual, 0.0, 999.0)))) : 99;
        o << ':' << std::clamp((int)p->gq, 0, max_gq) << ':' << std::max(0, p->dp) << ':';
        if (p->ad.empty()) o << '.';
        for (size_t k = 0; k < p->ad.size(); ++k) o << (k ? "," : "") << p->ad[k];
        o << ':';
        if (p->pl.empty()) {
            o << '.';
        } else {
            std::vector<int> pl = p->pl;
            if (p->g0 >= 0) normalize_pl_for_gt(pl, p->ploidy, p->g0, p->g1);
            for (size_t k = 0; k < pl.size(); ++k) o << (k ? "," : "") << pl[k];
        }
        if (doubt) {
            std::string t = p->g1 > 0 ? hap::call_filter(*p) : "PASS";
            o << ':' << t;
        }
        if (block) o << ':' << (p == &c ? "1" : ".");
    }
    o << '\n';
    return o.str();
}
}  // namespace chiasm::kin
