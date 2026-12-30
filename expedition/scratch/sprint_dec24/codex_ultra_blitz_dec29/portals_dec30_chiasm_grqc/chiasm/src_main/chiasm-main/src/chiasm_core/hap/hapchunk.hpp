#pragma once
#include "haplay.hpp"
#include "haprank.hpp"
#include "hapwork.hpp"
#include <span>
#include "hapfit.hpp"
#include "hapkin.hpp"
#include "../aligned.hpp"
#include <bit>
#include <functional>
#include <atomic>
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
#include <immintrin.h>
#endif
namespace hap {

// Number of other places of the reference that a read fits as well as the one where it lies, from the tag XA (contig, position, CIGAR and number of
// differences of every other place), which aligners write if they are few
inline int other_places(bam1_t* b) {
    const uint8_t *xa = bam_aux_get(b, "XA"), *nm = bam_aux_get(b, "NM");
    if (!xa || *xa != 'Z' || !nm) return 0;
    int clip = 0, n = 0;
    for (uint32_t k = 0; k < b->core.n_cigar; ++k) {
        const uint32_t c = bam_get_cigar(b)[k];
        if (bam_cigar_op(c) == BAM_CSOFT_CLIP || bam_cigar_op(c) == BAM_CHARD_CLIP) clip += bam_cigar_oplen(c);
    }
    for (const char* p = bam_aux2Z(xa); *p;) {
        const char *f[3] = {}, *q = p;
        int k = 0;
        for (; *q && *q != ';'; ++q)
            if (*q == ',' && k < 3) f[k++] = q + 1;
        if (k == 3) {
            int c = 0, l = 0;
            for (const char* z = f[1]; z + 1 < f[2]; ++z) {
                if (std::isdigit((unsigned char)*z)) l = 10 * l + (*z - '0');
                else {
                    if (*z == 'S' || *z == 'H') c += l;
                    l = 0;
                }
            }
            n += std::atoi(f[2]) <= bam_aux2i(nm) && c <= clip;
        }
        p = *q ? q + 1 : q;
    }
    return std::min(n, 255);
}
// Reads that fit several places equally well are given to one of them by lot. If the sample has all these places, nobody can tell where such a read
// belongs. If it has only one of them, as where the reference shows a sequence twice by mistake, or once more on an alternative contig, they all
// belong to that one, whatever its address is. The depth tells: one place shared by m addresses leaves each of them the m-th part of the usual depth.
// Returns the stretches of such reads, each with the chance that the sample has but one of the places. depth: that of a typical place of this contig,
// in `copies` copies; spread: how much depths differ from stretch to stretch (relative)
struct Shared {
    int a, b;
    double one;
};
inline std::vector<Shared> shared_places(const ChunkData& C, double depth, double spread, int copies) {
    // bases of the reads that start in a bin: of such reads, of others, and of the former times their other places
    constexpr int B = 500;
    const int nb = (C.we - C.wb) / B + 1;
    struct Bin {
        double a = 0, u = 0, m = 0;
        bool twice() const { return a > u; }
    };
    std::vector<Bin> v;
    std::vector<Shared> out;
    if (!(depth > 0)) return out;
    for (auto& r : C.rd)
        if (r.places && r.pos >= C.wb && r.pos < C.we) {
            v.resize(nb);
            break;
        }
    if (v.empty()) return out;
    for (auto& r : C.rd)
        if (r.pos >= C.wb && r.pos < C.we) {
            Bin& x = v[(r.pos - C.wb) / B];
            const double n = r.end - r.pos;
            (r.places ? x.a : x.u) += n;
            x.m += n * r.places;
        }
    // such bins at most 10 kb apart; the first and the last are covered in part
    for (int i = 0, j; i < nb; i = j) {
        j = i + 1;
        if (!v[i].twice()) continue;
        int last = i;
        for (; j < nb && j - last <= 20; ++j)
            if (v[j].twice()) last = j;
        j = last + 1;
        const int a = last - i > 2 ? i + 1 : i, b = last - i > 2 ? last - 1 : last;
        double A = 0, U = 0, M = 0, bins = 0;
        for (int k = a; k <= b; ++k)
            if (v[k].twice()) {
                A += v[k].a;
                U += v[k].u;
                M += v[k].m;
                bins += 1;
            }
        if (!(bins > 0)) continue;
        // c: copies of the sequence in the sample, from those of one place to those of all m of them, which is so in four of five cases. Where reads
        // have one place only, the depth is the usual one
        const double full = bins * B * depth, u = std::min(1.0, U / full), var = spread * spread + 150 / (A + U);
        const int most = std::max(copies + 1, (int)std::lround(copies * (1 + M / A)));
        double one = 0, all = 0;
        for (int c = copies; c <= most; ++c) {
            const double z = std::log((A + U) / full / (u + (1 - u) * c / most)),
                         l = (c == most ? 0.8 : 0.2 / (most - copies)) *
                             (0.9 * std::exp(-0.5 * z * z / var) / std::sqrt(6.2832 * var) + 0.05 * std::exp(-std::fabs(z)));
            all += l;
            if (c == copies) one = l;
        }
        out.push_back({C.wb + i * B, C.wb + (last + 1) * B, one / all});
    }
    return out;
}

inline void order_molecules(ReadRows& reads, int count) {
    auto key = [](const Rd& r) {
        return std::tuple(r.pos, r.end, r.rev, r.nh, r.mapq, r.places, r.paired,
                          r.mc, r.fam, r.qb, r.qe, r.lclip, r.rclip, r.s.size(), r.m.size());
    };
    auto less = [&](const Rd& a, const Rd& b) {
        if (key(a) != key(b)) return key(a) < key(b);
        for (size_t i = 0; i < a.s.size(); ++i) {
            const int x = a.s[i] + 5 * a.q[i], y = b.s[i] + 5 * b.q[i];
            if (x != y) return x < y;
        }
        auto block = [](const Blk& x) { return std::tie(x.r, x.q, x.len); };
        for (size_t i = 0; i < a.m.size(); ++i)
            if (block(a.m[i]) != block(b.m[i])) return block(a.m[i]) < block(b.m[i]);
        return false;
    };
    auto& order=reads.order;
    std::sort(order.begin(),order.end(),[&](const Rd* a,const Rd* b){return less(*a,*b);});
    std::vector<int> rank(reads.size()), next(reads.size()), first(count, -1), label(count, -1);
    for (size_t i = 1; i < reads.size(); ++i)
        rank[i] = less(reads[i - 1], reads[i]) ? int(i) : rank[i - 1];
    for (size_t i = reads.size(); i--;) {
        auto& head = first[reads[i].frag];
        next[i] = head;
        head = int(i);
    }
    auto by_molecule = [&](const Rd& a, const Rd& b) {
        int i = first[a.frag], j = first[b.frag];
        while (i >= 0 && j >= 0) {
            if (rank[i] != rank[j]) return rank[i] < rank[j];
            i = next[i];
            j = next[j];
        }
        return (i < 0) != (j < 0) ? i < 0 : a.frag < b.frag;
    };
    int n = 0;
    for (size_t i = 0, j; i < reads.size(); i = j) {
        for (j = i + 1; j < reads.size() && rank[i] == rank[j]; ++j) {}
        if (j > i + 1) std::sort(order.begin()+i,order.begin()+j,[&](const Rd* a,const Rd* b){return by_molecule(*a,*b);});
        for (size_t p = i; p < j; ++p) {
            auto& f = reads[p].frag;
            if (label[f] < 0) label[f] = n++;
            f = label[f];
        }
    }
}

namespace molecules {
inline uint8_t quality(uint8_t raw) {return raw==255 ? uint8_t(25) : std::min<uint8_t>(93,raw);}
inline uint8_t base(const uint8_t* src,int i) {return NT16_4[(src[i/2]>>((~i&1)*4))&15];}
inline bool narrow(const uint8_t* seq,const uint8_t* raw,uint8_t* dst,int n,int first=0) {
    for(int i=first;i<n;++i){
        const uint8_t s=base(seq,i),q=quality(raw[i]);
        if(s>=4 || q>=64)return false;
        dst[i]=s+(q<<2);
    }
    return true;
}
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
__attribute__((target("avx2")))
inline bool narrow_avx(const uint8_t* seq,const uint8_t* raw,uint8_t* dst,int n) {
    const auto table=_mm_loadu_si128(reinterpret_cast<const __m128i*>(NT16_4));
    const auto nibble=_mm_set1_epi8(15);
    const auto missing=_mm256_set1_epi8(-1);
    const auto full=_mm256_set1_epi8(25);
    const auto invalid=_mm256_set1_epi8(4);
    const auto high=_mm256_set1_epi8(-64);
    int i=0;
    for(;i<=n-32;i+=32){
        auto v=_mm_loadu_si128(reinterpret_cast<const __m128i*>(seq+i/2));
        auto b=_mm_shuffle_epi8(table,_mm_and_si128(v,nibble));
        auto a=_mm_shuffle_epi8(table,_mm_and_si128(_mm_srli_epi16(v,4),nibble));
        auto s=_mm256_inserti128_si256(_mm256_castsi128_si256(_mm_unpacklo_epi8(a,b)),_mm_unpackhi_epi8(a,b),1);
        auto u=_mm256_loadu_si256(reinterpret_cast<const __m256i*>(raw+i));
        auto q=_mm256_blendv_epi8(u,full,_mm256_cmpeq_epi8(u,missing));
        if(!_mm256_testz_si256(s,invalid)||!_mm256_testz_si256(q,high))return false;
        _mm256_storeu_si256(reinterpret_cast<__m256i*>(dst+i),_mm256_or_si256(s,_mm256_slli_epi16(q,2)));
    }
    return narrow(seq,raw,dst,n,i);
}
#endif
inline void load(Store& memory,Rd& r,const uint8_t* seq,const uint8_t* raw,int n) {
    auto a=memory.take<uint8_t>(n);
    bool fits;
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
    if(__builtin_cpu_supports("avx2"))fits=narrow_avx(seq,raw,a.p,n);
    else
#endif
        fits=narrow(seq,raw,a.p,n);
    if(fits) {
        r.s={a.p,a.n,3};
        r.q={a.p,a.n,2};
    } else {
        auto b=memory.take<uint8_t>(n);
        for(int i=0;i<n;++i){a[i]=base(seq,i);b[i]=quality(raw[i]);}
        r.s={a.p,a.n};r.q={b.p,b.n};
    }
}
}

// adds the reads of one file, number mc, to a chunk; nf: molecules so far
inline void load_reads(Files& F, int tid, ChunkData& C, Frame frame, int mc, int& nf, bool multi = false) {
    std::vector<Blk> m;
    chiasm::ReadRange it(F.idx, tid, C.wb, C.we, frame);
    std::unique_ptr<bam1_t, decltype(&bam_destroy1)> read(bam_init1(), &bam_destroy1);
    if (!read) throw std::bad_alloc();
    auto* b = read.get();
    chiasm::storage::Names fr;
    chiasm::storage::Array<int> ordinal;
    while (it.next(F.fp, b) >= 0) {
        int fl = b->core.flag;
        if (fl & (BAM_FUNMAP | BAM_FSECONDARY | BAM_FSUPPLEMENTARY | BAM_FDUP | BAM_FQCFAIL)) continue;
        if (b->core.l_qseq <= 0) continue;
        Rd r;
        r.mc = (uint8_t)mc;
        r.pos = b->core.pos;
        r.mapq = b->core.qual;
        r.rev = bam_is_rev(b) ? 1 : 0;
        r.first = (fl & BAM_FREAD2) ? 0 : 1;
        r.paired = fl & BAM_FPAIRED;
        const int32_t mpos = (r.paired && !(fl & BAM_FMUNMAP) && b->core.mtid == tid) ? b->core.mpos : -1;
        const int32_t tlen = b->core.isize;
        const int nq = b->core.l_qseq;
        const uint8_t *sq = bam_get_seq(b), *bq = bam_get_qual(b);
        const uint32_t* cg = bam_get_cigar(b);
        int nc = b->core.n_cigar;
        int rp = r.pos, qp = 0;
        m.clear();
        for (int k = 0; k < nc; ++k) {
            int op = bam_cigar_op(cg[k]), l = bam_cigar_oplen(cg[k]);
            if (op == BAM_CHARD_CLIP || op == BAM_CPAD) continue;
            if (op == BAM_CMATCH || op == BAM_CEQUAL || op == BAM_CDIFF) {
                if (!m.empty() && m.back().r + m.back().len == rp && m.back().q + m.back().len == qp) m.back().len += l;
                else m.push_back({rp, qp, l});
                rp += l;
                qp += l;
            } else if (op == BAM_CDEL || op == BAM_CREF_SKIP) rp += l;
            else if (op == BAM_CINS) qp += l;
            else if (op == BAM_CSOFT_CLIP) {
                if (rp == r.pos && m.empty()) r.lclip = l;
                else r.rclip = l;
                qp += l;
            }
        }
        if (m.empty()) continue;
        r.m = C.store.take<Blk>(m.size());
        std::copy(m.begin(), m.end(), r.m.begin());
        molecules::load(C.store,r,sq,bq,nq);
        r.end = rp;
        r.qb = 0;
        r.qe = nq;
        if (r.paired && mpos >= 0 && tlen != 0 && std::abs(tlen) < 5 * nq + 1000) {  // drop read-through adapter bases
            if (!r.rev && tlen > 0) {
                int e = r.pos + tlen;
                if (e < r.end + r.rclip && e <= r.end) {
                    int rp2;
                    int q = q_le(r, e - 1, rp2);
                    if (q >= 0) r.qe = q + 1;
                    r.rclip = 0;
                }
            } else if (r.rev && tlen < 0) {
                int s = r.end + tlen;
                if (s > r.pos - r.lclip && s >= r.pos) {
                    int rp2;
                    int q = q_ge(r, s, rp2);
                    if (q >= 0) r.qb = q;
                    r.lclip = 0;
                }
            }
        }
        r.w = 1.0 - std::pow(10.0, -0.1 * r.mapq);
        if (!r.mapq) r.places = (uint8_t)other_places(b);
        // fingerprint of the read's bases and qualities, the same number on either strand of the genome
        uint64_t h1 = 1469598103934665603ULL, h2 = h1;
        for (int i = 0; i < nq; ++i) {
            h1 = (h1 ^ (r.s[i] + 5 * r.q[i])) * 1099511628211ULL;
            const int k = nq - 1 - i;
            h2 = (h2 ^ ((r.s[k] > 3 ? 4 : 3 - r.s[k]) + 5 * r.q[k])) * 1099511628211ULL;
        }
        r.nh = mix64(mix64(h1) + mix64(h2));
        // copies of one molecule share its ends. Of a single read only the start is an end of the molecule: where it stops depends on the insertions
        // and deletions that it carries
        r.fam = (r.paired && tlen != 0 && mpos >= 0)
                    ? mix64(((uint64_t)std::min(r.pos, mpos) << 24) ^ (uint64_t)std::abs(tlen))
                    : mix64(((uint64_t)(r.rev ? r.end + r.rclip : r.pos - r.lclip + (1 << 20)) << 1) ^ (uint64_t)r.rev);
        if (multi) r.fam = mix64(r.fam ^ mix64((uint64_t)(mc + 1)));  // and are read by one machine
        if (r.paired) {
            const auto x = fr.intern(bam_get_qname(b));
            if (x==ordinal.size()) ordinal.push_back(nf++);
            r.frag = ordinal[x];
        } else r.frag = nf++;
        C.rd.push_back(std::move(r));
    }
}
// A file with reads as one thread has it open; tid: the number that it gives to every contig, or -1; frames: its view of each
struct Reads {
    Files f;
    const std::vector<int>* tid = nullptr;
    const std::vector<Frame>* frames = nullptr;
};
// unite: makes the stretches that are looked at the same for relatives, who then see the same reference; one without reads takes part as well
inline bool load_chunk(std::vector<Reads>& G, const std::string& name, int length, int tid, int beg, int end, int pad, ChunkData& C,
                       const std::function<void(std::vector<std::array<int, 2>>&)>& unite = {}) {
    Files& F = G[0].f;
    const Frame frame = (*G[0].frames)[tid];
    C.tid = tid;
    C.chrom = name;
    const int cl = C.len = length;
    if (beg >= cl) return false;
    C.beg = beg;
    C.end = std::min(end, cl);
    C.wb = std::max(0, beg - pad);
    C.we = std::min(cl, end + pad);
    C.rd.clear();
    C.store.clear();
    int nf = 0;
    for (size_t m = 0; m < G.size(); ++m)
        if (const int t = (*G[m].tid)[tid]; t >= 0) load_reads(G[m].f, t, C, (*G[m].frames)[tid], (int)m, nf, G.size() > 1);
    const int W = C.we - C.wb;
    C.on.clear();
    C.cov.clear();
    if (C.rd.empty() && !unite) return false;
    order_molecules(C.rd, nf);
    for (auto& r : C.rd) {
        if (const int a = std::max(0, r.pos - C.wb), b = std::min(W, r.end - C.wb); b > a) {
            if (!C.cov.empty() && a <= C.cov.back()[1]) C.cov.back()[1] = std::max(C.cov.back()[1], b);
            else C.cov.push_back({a, b});
        }
        const int a = std::max(0, r.pos - 1000 - C.wb), b = std::min(W, r.end + 1000 - C.wb);
        if (b <= a) continue;
        if (!C.on.empty() && a <= C.on.back()[1]) C.on.back()[1] = std::max(C.on.back()[1], b);
        else C.on.push_back({a, b});
    }
    if (unite) unite(C.on);
    if (C.on.empty()) return false;
    static const std::array<uint8_t, 256> CODE = [] {
        std::array<uint8_t, 256> t;
        for (int i = 0; i < 256; ++i) t[i] = (uint8_t)b2i((char)i);
        return t;
    }();
    C.ref.assign(W, 'N');
    C.rb.assign(W, 4);
    for (auto& w : C.on) {
        const int a = std::max(0, w[0] - 1000), b = std::min(W, w[1] + 1000);
        int l = 0;
        const int x = frame.start(C.wb + a, C.wb + b);
        char* s = faidx_fetch_seq(F.fai, C.chrom.c_str(), x, x + (b - a) - 1, &l);
        if (!s || l != b - a) {
            std::free(s);
            throw std::runtime_error("Incomplete reference: " + C.chrom);
        }
        for (int k = 0; k < l; ++k) {
            const uint8_t c = frame.flip ? Frame::comp(CODE[(uint8_t)s[l - 1 - k]]) : CODE[(uint8_t)s[k]];
            C.rb[a + k] = c;
            C.ref[a + k] = "ACGTN"[c];
        }
        free(s);
    }
    // overlapping mates: keep one observation per molecule, from the mate that is less likely to be wrong, in the base or in its place. A base that
    // both show has the sum of their qualities, and with it an error rate of its own
    {
        std::vector<int> f1(nf, -1);
        static const std::array<double, 256> ER = [] {
            std::array<double, 256> t;
            for (int i = 0; i < 256; ++i) t[i] = std::pow(10.0, -0.1 * i);
            return t;
        }();
        for (int i = 0; i < (int)C.rd.size(); ++i) {
            Rd& r = C.rd[i];
            if (!r.paired) continue;
            int& o = f1[r.frag];
            if (o < 0) {
                o = i;
                continue;
            }
            Rd& a = C.rd[o];
            if (a.end <= r.pos) continue;
            a.expand(C.store); r.expand(C.store);
            a.mate = i;
            r.mate = o;
            a.s.mask = r.s.mask = Rd::base_mask;
            for (auto& bl : r.m)
                for (auto& al : a.m)
                    for (int p = std::max(bl.r, al.r), end = std::min(bl.r + bl.len, al.r + al.len); p < end; ++p) {
                        const int qa = al.q + (p - al.r), qr = bl.q + (p - bl.r);
                        uint8_t &x = a.q.p[qa], &y = r.q.p[qr];
                        if (qa < a.qb || qa >= a.qe || qr < r.qb || qr >= r.qe) continue;
                        const double ea = ER[x] + ER[a.mapq], er = ER[y] + ER[r.mapq];
                        if (a.s[qa] == r.s[qr]) {
                            bool ka = ea != er ? ea < er : (a.adist(qa) != r.adist(qr) ? a.adist(qa) > r.adist(qr) : a.nh >= r.nh);
                            if (std::min(x, y) >= 3 && a.rev != r.rev) {
                                a.s.p[qa] |= Rd::both;
                                r.s.p[qr] |= Rd::both;
                                (ka ? x : y) = (uint8_t)std::min(93, x + y);
                            }
                            (ka ? r.s.p[qr] : a.s.p[qa]) |= Rd::ceded;
                        } else {
                            const int d = (int)std::lround(10 * std::log10(er / ea));
                            x = d >= 20 ? std::min<int>(x, d) : 0;
                            y = d <= -20 ? std::min<int>(y, -d) : 0;
                            if (!x) a.unknown(qa);
                            if (!y) r.unknown(qr);
                        }
                    }
        }
    }
    C.tr = find_tracts(C.rb.data(), W, C.on);
    C.tr_of.assign(W, -1);
    for (int i = 0; i < (int)C.tr.size(); ++i)
        for (int p = C.tr[i].s; p < C.tr[i].e; ++p) {
            int& o = C.tr_of[p];
            if (o < 0 || C.tr[i].e - C.tr[i].s > C.tr[o].e - C.tr[o].s) o = i;
        }
    C.nfrag = nf;
    C.laid = 0;
    C.index();
    return true;
}

struct Pile {
    float A[4] = {0, 0, 0, 0}, H[4] = {0, 0, 0, 0};
    float R = 0, HR = 0;
    uint16_t c[4] = {0, 0, 0, 0};
    uint16_t n = 0;
};
inline void base_ll(double w, double e, double& lr_ref_het, double& lr_ref_hom, double& la_het, double& la_hom) {
    double rr = w * (1 - e) + (1 - w) * 0.9, ra = w * e / 3 + (1 - w) * 0.3;  // P(ref base|ref), P(alt base|ref)
    double hr = 0.5 * rr + 0.5 * (w * e / 3 + (1 - w) * 0.9), ha = 0.5 * ra + 0.5 * (w * (1 - e) + (1 - w) * 0.3);
    double mr = w * e / 3 + (1 - w) * 0.9, ma = w * (1 - e) + (1 - w) * 0.3;
    lr_ref_het = std::log(hr / rr);
    lr_ref_hom = std::log(mr / rr);
    la_het = std::log(ha / ra);
    la_hom = std::log(ma / ra);
}
struct Item {
    int a, b;
    int kind;
    int idx;
    double llr;
    uint32_t of = 1;  // the relatives whose reads show it, one bit for each
};  // kind 0 SNP 1 indel 2 clip

struct Mers;
struct Engine {
    // how ancestry age varies in this genome; marks calls with the log-odds that they belong to a foreign copy
    const Ancestry* age = nullptr;
    std::function<void(std::vector<Call>&)> judge;
    Ancestry::Track now;
    bool aged = false, wide = false;  // ages along the current chunk, once known; wide: also report calls outside the core
    // recurrent mismatches and aligned length per fragment, smoothed raw depth; places of candidates, and the bases around every place
    // The laws of the machines, by their number (Rd::mc), and md: what they have in common, which belongs to the sample. With one machine both are one
    const Model& md;
    const GPrior& gp;
    std::vector<const Model*> lab;
    Phaser ph;
    bool phasing = true;
    std::vector<float> kf, lf;
    std::vector<int> cova;
    int cova_w = 0;
    Positions rec;
    std::vector<LevelBook> books;
    Workers fitters;
    Dispatch* dispatch=nullptr;
    // Of a tumour: by the laws of the healthy cells' files. Reads of both show the same length of a repeat if they are the same, where it hangs on a
    // small difference of two costs
    Workers rulers;
    void measure_by(const std::vector<const Model*>& laws) {
        for (int m = 0; m < machines(); ++m) rulers.push_back(std::make_unique<Fitter>(*laws[std::min<size_t>(m, laws.size() - 1)], m));
    }
    Fitter& ruler(int m) { return *(rulers.empty() ? fitters : rulers)[m]; }
    std::vector<Call> calls;
    Store zstore;
    Mers* mers = nullptr;
    // where the engines of relatives meet, and which of them this one is
    Meeting* meet = nullptr;
    int self = 0;
    // what the relatives say of a place, once all have told what they know of it
    void relate(const char* name, Allele2& A) {
        meet->share(self, name, A, [&](const std::vector<Allele2*>& v) {
            if (const int t = meet->tumour(); t >= 0) grow(*v[meet->parents[t][0]], *v[t], meet->alike);
            else inherit(meet->parents, v, meet->alike);
        });
    }
    Engine(const Model& m, const GPrior& g, std::vector<const Model*> machines = {}) : md(m), gp(g), lab(std::move(machines)) {
        if (lab.empty()) lab.push_back(&m);
        for (size_t k = 0; k < lab.size(); ++k) fitters.push_back(std::make_unique<Fitter>(*lab[k], (int)k));
    }
    const Model& of(const Rd& r) const { return *lab[r.mc]; }
    int machines() const { return (int)lab.size(); }
    // chance that a read belongs here
    double here(const Rd& r) const { return std::min<double>(r.w, 1 - of(r).eps_map); }
    // chance on the Phred scale
    static double unlikely(double x) { return std::clamp(-10 / LN10 * std::log(std::max(x, 1e-99)), 0.0, 990.0); }
    // several artefacts, each of one machine: log-odds that at least one of them is there
    static double any_of(const std::vector<double>& v) {
        if (v.size() == 1) return v[0];
        double s = 0;
        for (double x : v) s += lse(0, x);
        return s > 0 ? s + std::log(-std::expm1(-s)) : NEG;
    }
    static double stay(const Model& md, int cls, int c) {
        double x = 0;
        for (int b = 0; b < NQB; ++b) x += md.shown[cls][c][b][c];
        return x / NQB;
    }

    // log prior of a heterozygous substitution to base a at offset-free position p
    // log of the local rate of one-copy and of both-copy differences at [a, b) relative to the genome's average
    std::array<double, 2> around(int a, int b) const {
        if (!aged) return {0, 0};
        const auto r = Ancestry::at(now, a, b);
        return {std::log(r[0]), std::log(r[1])};
    }
    // log-odds against an even split that na new differences on copy A and nb on copy B fall this way, if the copies have drawn s before (Polya's
    // urn)
    static double urn(const std::array<double, 2>& s, int na, int nb) {
        double l = 0;
        for (int i = 0; i < na; ++i) l += std::log(2 * (s[0] + i) / (s[0] + s[1] + i));
        for (int i = 0; i < nb; ++i) l += std::log(2 * (s[1] + i) / (s[0] + s[1] + na + i));
        return l;
    }
    void open_track(const ChunkData& C, Ancestry::Track& t, int a, int b, int ploidy) const {
        Ancestry::open(t, a, b);
        bool any = false;
        for (auto& w : C.on) {
            for (int i = std::max(0, (w[0] + C.wb - t.beg) / Ancestry::BIN); i <= (w[1] + C.wb - t.beg) / Ancestry::BIN && i < (int)t.on.size(); ++i)
                t.on[i] = 1;
        }
        for (auto& w : C.cov) {
            for (int p = std::max(w[0], a - C.wb); p < std::min(w[1], b - C.wb); ++p)
                if (const Pile& P = pl[p]; P.n && C.rb[p] < 4) {
                    const auto v = age->chance(P.n, (P.H[0] + P.H[1] + P.H[2] + P.H[3] - P.HR) / P.n);
                    any |= v[0] > 0 || v[1] > 0;
                    if (ploidy == 2) Ancestry::add(t.x[0], t, p + C.wb, v[0] / Ancestry::BIN);
                    Ancestry::add(t.x[1], t, p + C.wb, v[1] / Ancestry::BIN);
                }
        }
        if (!any) t = Ancestry::Track();
    }  // where no difference would be noticed, the average rate holds
    static void tally(Ancestry::Track& t, const Call& c, double w) {
        if (c.ref.size() == 1 && c.alt[0].size() == 1) Ancestry::add(t.n[c.g0 == c.g1 ? 1 : 0], t, c.pos, w * (1 - std::pow(10.0, -0.1 * c.qual)));
    }
    template<class Work>
    void independent(size_t n,Work run){
        auto one=[&](Workers&,size_t i){run(i);};
        if(dispatch)dispatch->windows(fitters,n,one);
        else for(size_t i=0;i<n;++i)run(i);
    }
    // Ten unordered genotypes. Their read likelihood and the mass for
    // changes in a minority of cells do not depend on the ancestry prior.
    struct BaseEvidence {
        struct Term { double like, minority; };
        std::array<Term,10> terms{};
        double ls[4]{},art=0,sp=0;
        int position=0,rb=-1,one=-1,two=-1;
        static int index(int a,int b){return b*(b+1)/2+a;}
        const Term& at(int a,int b)const{return terms[index(a,b)];}
        Term& at(int a,int b){return terms[index(a,b)];}
    };
    struct BasePosterior {
        double lp[4][4]{},few_[4]={NEG,NEG,NEG,NEG};
        double best=NEG,l00=0,part=NEG;
        int rb,b1,b2,c1,c2;
        BasePosterior(const BaseEvidence& row,int ploidy,const Model& md,const std::array<double,2>& nb)
            :rb(row.rb),b1(rb),b2(rb) {
            const auto& ls=row.ls;
            const double lrh=std::log(md.r_hom);
            for (int a=0;a<4;++a)
                for (int b=a;b<4;++b) {
                    if (ploidy==1 && a!=b) {
                        lp[a][b]=NEG;
                        continue;
                    }
                    const auto [s,few]=row.at(a,b);
                    if (const int c=a==rb?b:a; few>NEG) part=lse(part,few_[c]=few+ls[c]+nb[0]);
                    lp[a][b]=s+((a==rb && b==rb)?0
                               :(a==b?ls[a]+lrh+nb[1]
                               :((a==rb || b==rb)?ls[a==rb?b:a]+nb[0]
                               :ls[a]+ls[b]+2*std::log1p(md.r_hom)+1.0+nb[0]+lse(nb[0],nb[1])-std::log(2.0))));
                    if (a==rb && b==rb)l00=s;
                    if (lp[a][b]>best) {
                        best=lp[a][b];
                        b1=a;
                        b2=b;
                    }
                }
            // Strongest non-reference competitor for strand artefacts.
            c1=b1;c2=b2;
            if(c1==rb && c2==rb) {
                double m=NEG;
                for(int a=0;a<4;++a)if(a!=rb){
                    double v=std::max(lp[std::min(a,rb)][std::max(a,rb)],lp[a][a]);
                    if(v>m){m=v;c1=a;}
                }
            }
        }
        struct Mass { double pnr,pr0,all,post_v,post_g; };
        Mass total(double art)const{
            double pnr=NEG;
            for(int a=0;a<4;++a)
                for(int b=a;b<4;++b)
                    if(!(a==rb && b==rb))pnr=lse(pnr,lp[a][b]);
            const double pr0=lse(lse(lp[rb][rb],art),part),all=lse(pr0,pnr);
            return {pnr,pr0,all,std::exp(pnr-all),std::exp(best-all)};
        }
        int decision(const Mass& m,double art,double sp,int* altb)const{
            if(b1==rb && b2==rb){
                if(altb)*altb=c1;
                return sp>std::max(l00,part) && sp>art-0.7 ? -1 : 0;
            }
            if(m.post_v<0.5){
                if(altb)*altb=b1==rb?b2:b1;
                return art>std::max(m.pnr,part) && sp>art-0.7 ? -1 : 0;
            }
            return 1;
        }
    };
    // first look at a chunk: its substitutions under the average prior, and from them the age of the ancestry along it
    void look(const ChunkData& C, const std::vector<Item>& it, int ploidy, std::vector<BaseEvidence>& evidence) {
        open_track(C, now, C.wb, C.we, ploidy);
        std::vector<Call> keep;
        keep.swap(calls);
        wide = true;
        // Publish in site order after the last borrower has retired. No
        // thread writes a shared call or touches the inferred age track.
        evidence.resize(it.size());
        std::vector<std::vector<Call>> observed(it.size());
        independent(it.size(),[&](size_t i){
            const auto& x=it[i];
            evidence[i].position=x.a;
            if(x.kind==0)snp_site(C,C.covering(x.a,x.a+1),x.a,ploidy,true,nullptr,nullptr,nullptr,&evidence[i],&observed[i]);
        });
        for(auto& site:observed)for(auto& call:site)calls.push_back(std::move(call));
        wide = false;
        judge(calls);
        for (auto& c : calls) tally(now, c, 1 - sigm(c.origin));
        calls.swap(keep);
        age->infer(now);
        aged = true;
    }
    double snp_lp(const ChunkData& C, int p, int a) const {
        const int i = p - C.wb, W = (int)C.rb.size(), k = Model::mut_class(i > 0 ? C.rb[i - 1] : 4, C.rb[i], i + 1 < W ? C.rb[i + 1] : 4, a);
        return std::log(md.pi_snp / 3 / (1 + md.r_hom) * (k < 0 ? 1.0 : md.mut[k]));
    }
    // Insertions and deletions outside repeats, up to their rate: law of the variants, or of the machine's errors. Each kind makes up half of them;
    // the lengths of variants fall with the power 1.6, those of errors as gaps do in the reads. Which bases are inserted tells nothing: whatever put
    // them there, the first read that shows them had to show some
    // 2.286: sum of the powers
    static double gap_law(const Ev& e) { return gap_law(e.rl ? e.rl : (int)e.alt.size()); }
    static double gap_law(int L) { return std::log(0.5) - 1.6 * std::log((double)L) - std::log(2.286); }
    static double gap_err(const Model& md, const Ev& e) {
        return std::log(0.5) + std::log1p(-md.ge) + ((e.rl ? e.rl : (int)e.alt.size()) - 1) * std::log(md.ge);
    }
    double ev_lp(const ChunkData& C, const Ev& e) const {
        const double ls = std::log(md.pi_snp / 3 / (1 + md.r_hom));
        if (e.snp()) return snp_lp(C, e.pos, b2i(e.alt[0]));
        if (e.rl > 0 && !e.alt.empty()) return ls + std::log(0.05) * (std::max<int>(e.rl, e.alt.size()) - 1 > 3 ? 1.5 : 1);
        int L = e.rl > 0 ? e.rl : (int)e.alt.size();
        double best = std::log(md.pi_indel / (1 + md.r_hom)) + gap_law(e);
        int t = C.tract_of(e);
        if (t >= 0) {
            const Tract& T = C.tr[t];
            int cp = std::min(KC - 1, (T.e - T.s) / T.u), d = L / T.u;
            const int k = e.rl ? -d : d, pc = pair_class(T.u, C.rb[T.s]);
            best = std::max(best, unit_lp(pc, cp, k));
        }
        return best;
    }
    // log-odds of one change of a repeat of c copies by k copies on one copy of the genome
    double unit_lp(int pc, int c, int k) const {
        return std::abs(k) <= TG && c + k >= 0 ? std::log(gp.one(pc, c) * gp.step[pc][c][TG + k] + 1e-12) : NEG;
    }
    // log-odds that one change, on one copy of the genome, has turned the sequence x into y: a substitution, or bases that are lost or gained, as units
    // of a repeat or otherwise
    double step_lp(const std::vector<uint8_t>& x, const std::vector<uint8_t>& y) const {
        const int n = (int)x.size(), m = (int)y.size(), l = std::min(n, m);
        int i = 0, j = 0;
        while (i < l && x[i] == y[i]) ++i;
        while (j < l - i && x[n - 1 - j] == y[m - 1 - j]) ++j;
        const int lost = n - i - j, won = m - i - j, len = lost + won;
        if (lost == 1 && won == 1) {
            const int k = Model::mut_class(i > 0 ? x[i - 1] : 4, x[i], i + 1 < n ? x[i + 1] : 4, y[i]);
            return std::log(md.pi_snp / 3 / (1 + md.r_hom) * (k < 0 ? 1.0 : md.mut[k]));
        }
        if ((lost && won) || !len) return NEG;
        Tract R{0, 0, 0};
        for (auto& T : find_tracts(x.data(), n, {{std::max(0, i - 1), std::min(n, i + 1)}})) {
            if (len % T.u || i < T.s || i + lost > T.e || T.e - T.s < R.e - R.s || (T.e - T.s == R.e - R.s && T.u >= R.u)) continue;
            bool pure = true;
            for (int k = 0; k < won && pure; ++k) pure = y[i + k] == x[T.s + (i - T.s + k) % T.u];
            if (pure) R = T;
        }
        const double any = std::log(md.pi_indel / (1 + md.r_hom)) + gap_law(len);
        return R.u ? std::max(any, unit_lp(pair_class(R.u, x[R.s]), std::min(KC - 1, (R.e - R.s) / R.u), (won - lost) / R.u)) : any;
    }
    // A place of a window: changes that touch each other or the same repeat. at: what every haplotype has there, 0 for the reference; of n such
    // alleles, len: how long it is, pair: log-odds that the two copies have these two, by: that one change after the other has turned the first into the
    // second; has, seq: the changes of each, and its sequence, from the base `lo` to `hi` of the reference
    struct Locus {
        int n = 1, lo = 0, hi = 0;
        std::vector<int> at, len;
        std::vector<double> pair, by;
        std::vector<std::vector<Ev>> has;
        std::vector<std::vector<uint8_t>> seq;
    };
    // Do the alleles i and j of a place differ in nothing but the length of a repeat that has a law of its own for this?
    bool slipped(const ChunkData& C, const Locus& l, int i, int j) const {
        const bool longer = l.seq[j].size() > l.seq[i].size();
        const auto &x = l.seq[longer ? i : j], &y = l.seq[longer ? j : i];
        const int n = (int)x.size(), m = (int)y.size(), d = m - n;
        if (!d) return false;
        int a = 0, b = 0;
        while (a < n && x[a] == y[a]) ++a;
        while (b < n && x[n - 1 - b] == y[m - 1 - b]) ++b;
        if (a + b < n) return false;
        // the gap can stand anywhere in this stretch of the longer one
        const int from = n - b, to = a + d;
        for (int k : judged) {
            const Tract& T = C.tr[k];
            if (d % T.u || T.e + C.wb < l.lo || T.s + C.wb > l.hi) continue;
            for (int r = 0; r < T.u; ++r) {
                int q = from;
                while (q < to && y[q] == C.rb[T.s + (r + q - from) % T.u]) ++q;
                if (q == to) return true;
            }
        }
        return false;
    }
    // An allele can have come about in several ways: by the changes that it is written with; from the reference with one repeat changed, by one more
    // change; from other alleles of the place, by one more change each. And two copies that both have changed, but not alike, may have shared what one of them
    // has before one more change made the other. The likeliest way stands for all. `all`: the changes, in order; alp: log-odds of each on one copy; ev:
    // which of them every haplotype has; once, both: what is to be added for a change on one copy, or on both
    std::vector<Locus> loci(const ChunkData& C, int As, int Ae, const std::vector<Ev>& all, const std::vector<double>& alp, const std::vector<std::vector<int>>& ev,
                            double once, double both) const {
        std::vector<Locus> out;
        const int nh = (int)ev.size();
        auto span = [&](const Ev& e) {
            const int a = e.pos, b = e.rl > 0 && !e.alt.empty() ? e.pos + e.rl : std::max(e.pos + e.rl, right_ext(C.ref, C.wb, e));
            std::array<int, 2> x{a, b};
            C.tracts_at(a - C.wb, b - C.wb, [&](int i) { x = {std::min(x[0], C.tr[i].s + C.wb), std::max(x[1], C.tr[i].e + C.wb)}; });
            return x;
        };
        std::vector<int> next(nh, 0);  // the first change of every haplotype that is not yet dealt with
        for (int i = 0, j; i < (int)all.size(); i = j) {
            auto [from, to] = span(all[i]);
            for (j = i + 1; j < (int)all.size(); ++j) {
                const auto x = span(all[j]);
                if (x[0] > to) break;
                from = std::min(from, x[0]);
                to = std::max(to, x[1]);
            }
            Locus l;
            l.at.assign(nh, 0);
            std::map<std::vector<int>, int> known{{{}, 0}};
            std::vector<std::vector<int>> has{{}};
            for (int h = 0; h < nh; ++h) {
                std::vector<int> v;
                for (int& k = next[h]; k < (int)ev[h].size() && ev[h][k] < j; ++k) v.push_back(ev[h][k]);
                const auto [it, fresh] = known.insert({v, (int)has.size()});
                if (fresh) has.push_back(v);
                l.at[h] = it->second;
            }
            const int n = l.n = (int)has.size(), lo = std::max(As, from - 8), hi = std::min(Ae, to + 8);
            // the sequences, with a few bases on either side
            std::vector<std::vector<uint8_t>> seq(n);
            for (int x = 0; x < n; ++x) {
                int p = lo;
                for (int k : has[x]) {
                    const Ev& e = all[k];
                    for (; p < e.pos; ++p) seq[x].push_back(C.rb[p - C.wb]);
                    for (char c : e.alt) seq[x].push_back(b2i(c));
                    p += e.rl;
                }
                for (; p < hi; ++p) seq[x].push_back(C.rb[p - C.wb]);
                l.len.push_back((int)seq[x].size());
            }
            l.pair.assign(n * n, 0.0);
            l.by.assign(n * n, 0.0);
            for (int x = 1; x < n; ++x)
                for (int y = 1; y < n; ++y)
                    if (x != y) l.by[x * n + y] = step_lp(seq[x], seq[y]);
            // log-odds of every allele, and in how many changes
            std::vector<std::pair<double, int>> own(n, {0.0, 0});
            for (int x = 1; x < n; ++x) {
                for (int k : has[x]) own[x].first += alp[k];
                own[x].second = (int)has[x].size();
                if (has[x].size() == 1 && (all[has[x][0]].snp() || !all[has[x][0]].rl || all[has[x][0]].alt.empty())) continue;
                C.tracts_at(from - C.wb, to - C.wb, [&](int i) {
                    const Tract& T = C.tr[i];
                    const int s = T.s + C.wb - lo, c = std::min(KC - 1, (T.e - T.s) / T.u);
                    if (s < 0 || T.e + C.wb > hi) return;
                    for (int k = -std::min(TG, (T.e - T.s) / T.u); k <= TG; ++k) {
                        if (!k) continue;
                        auto z = seq[0];
                        if (k < 0) z.erase(z.begin() + s, z.begin() + s - k * T.u);
                        else
                            for (int q = 0; q < k; ++q) z.insert(z.begin() + s, C.rb.begin() + T.s, C.rb.begin() + T.s + T.u);
                        own[x] = std::max(own[x], {unit_lp(pair_class(T.u, C.rb[T.s]), c, k) + step_lp(z, seq[x]), 2});
                    }
                });
            }
            for (bool better = true; better;) {
                better = false;
                for (int x = 1; x < n; ++x)
                    for (int y = 1; y < n; ++y)
                        if (const double v = own[y].first + std::min(0.0, l.by[y * n + x]); x != y && v > own[x].first) {
                            own[x] = {v, own[y].second + 1};
                            better = true;
                        }
            }
            auto apart = [&](int x) { return own[x].first + own[x].second * once; };
            auto shared = [&](int x) { return own[x].first + own[x].second * both; };
            for (int x = 1; x < n; ++x) {
                l.pair[x] = l.pair[x * n] = apart(x);
                l.pair[x * n + x] = shared(x);
                l.by[x] = l.by[x * n] = own[x].first;
                for (int y = 1; y < x; ++y) {
                    double some = 0, xy = 0;
                    for (int k : has[x]) {
                        const bool c = std::binary_search(has[y].begin(), has[y].end(), k);
                        some += alp[k] + (c ? both : once);
                        if (!c) xy += alp[k];
                    }
                    for (int k : has[y])
                        if (!std::binary_search(has[x].begin(), has[x].end(), k)) {
                            some += alp[k] + once;
                            xy += alp[k];
                        }
                    l.pair[x * n + y] = l.pair[y * n + x] =
                        std::max({some, apart(x) + apart(y), shared(x) + l.by[x * n + y] + once, shared(y) + l.by[y * n + x] + once});
                    l.by[x * n + y] = std::max(l.by[x * n + y], xy);
                    l.by[y * n + x] = std::max(l.by[y * n + x], xy);
                }
            }
            if (meet && meet->tumour() >= 0) {
                l.lo = lo;
                l.hi = hi;
                for (auto& v : has) {
                    auto& e = l.has.emplace_back();
                    for (int k : v) e.push_back(all[k]);
                }
                l.seq = std::move(seq);
            }
            out.push_back(std::move(l));
        }
        return out;
    }
    bool build_hap(const ChunkData& C, int As, int Ae, const std::vector<Ev>& ev, Hap& h) const {
        h.ev = ev;
        h.b.clear();
        h.r2h.assign(Ae - As + 1, 0);
        int p = As;
        for (auto& e : ev) {
            if (e.pos < p || e.pos + e.rl > Ae) return false;
            for (; p < e.pos; ++p) {
                h.r2h[p - As] = (int)h.b.size();
                h.b.push_back(C.rb[p - C.wb]);
            }
            for (int k = 0; k < e.rl; ++k) h.r2h[p + k - As] = (int)h.b.size();
            for (char c : e.alt) h.b.push_back(b2i(c));
            p += e.rl;
        }
        for (; p < Ae; ++p) {
            h.r2h[p - As] = (int)h.b.size();
            h.b.push_back(C.rb[p - C.wb]);
        }
        h.r2h[Ae - As] = (int)h.b.size();
        h.lp = 0;
        for (auto& e : ev) h.lp += ev_lp(C, e);
        return true;
    }
    // The repeats of a haplotype and the costs of its gaps. In the bases [from, to) every gap is an error like any other
    void dress(Hap& h, int from = 0, int to = 0) const {
        const auto tr = find_tracts(h.b.data(), (int)h.b.size(), {{0, (int)h.b.size()}});
        h.by.assign(lab.size(), {});
        for (size_t m = 0; m < lab.size(); ++m) {
            const Model& md = *lab[m];
            auto& x = h.by[m];
            for (auto& T : tr) {
                if (2 * (std::min(T.e, to) - std::max(T.s, from)) > std::min(T.e - T.s, to - from)) continue;
                int c = std::min(KC - 1, (T.e - T.s) / T.u);
                const int code = unit_code(h.b.data(), T);
                if (1 - std::min(stay(md, slip_class(T.u, code), c), stay(md, slip_class(T.u, code, true), c)) > 3 * md.go_base * (T.e - T.s))
                    x.tr.push_back(T);
            }
            price(md, h.b, x.tr, x.g);
        }
    }
    // the repeat of the haplotype h that is T on the reference; without any base if nothing is left of it
    static Tract tract_on(const ChunkData& C, const Hap& h, const Tract& T, int As) {
        const int a = h.r2h[T.s + C.wb - 1 - As] + 1, b = h.r2h[T.e + C.wb - As], n = (int)h.b.size();
        auto over = [&](const Tract& t) { return std::min(t.e, b) - std::max(t.s, a); };
        Tract best{a, a, T.u};
        for (auto& t : find_tracts(h.b.data(), n, {{std::max(0, a - 1), std::min(n, b + 1)}})) {
            if (t.u != T.u || over(t) <= std::max(0, over(best))) continue;
            // it has the same unit, whichever of its bases comes first
            bool same = false;
            for (int k = 0; k < T.u && !same; ++k) {
                same = true;
                for (int i = 0; i < T.u; ++i) same &= h.b[t.s + i] == C.rb[T.s + (k + i) % T.u];
            }
            if (same) best = t;
        }
        return best;
    }
    // the haplotype h with n bases in its repeat X, by which no read is taken to slip
    Hap stretched(const Hap& h, const Tract& X, int n) const {
        Hap g;
        g.b.assign(h.b.begin(), h.b.begin() + X.s);
        for (int i = 0; i < n; ++i) g.b.push_back(h.b[X.s + i % X.u]);
        g.b.insert(g.b.end(), h.b.begin() + X.e, h.b.end());
        g.r2h = h.r2h;
        for (int& x : g.r2h) x = x <= X.s ? x : x >= X.e ? x + n - (X.e - X.s) : std::min(x, X.s + n);
        dress(g, X.s, X.s + n);
        return g;
    }

    double set_lp(const ChunkData& C, const std::vector<Ev>& v) const {
        double x = 0;
        for (auto& e : v) x += ev_lp(C, e);
        return x;
    }
    // tie-breaking key of an event set that is the same number on either strand of the genome
    uint64_t sym_key(const ChunkData& C, const std::vector<Ev>& v) const {
        uint64_t t = 0;
        auto hs = [](const std::string& x) {
            uint64_t h = 1469598103934665603ULL;
            for (char c : x) {
                h ^= (uint8_t)c;
                h *= 1099511628211ULL;
            }
            return mix64(h);
        };
        // an insertion can start at any phase of its ambiguous interval
        auto rot = [](const std::string& x) {
            std::string b = x;
            for (size_t i = 1; i < x.size() && x.size() <= 400; ++i) {
                std::string y = x.substr(i) + x.substr(0, i);
                if (y < b) b = y;
            }
            return b;
        };
        for (size_t i = 0; i < v.size(); ++i) {
            const Ev& e = v[i];
            bool sub = e.rl > 0 && !e.alt.empty();
            int hi = sub ? e.pos + e.rl : std::max(e.pos + e.rl, right_ext(C.ref, C.wb, e));
            if (!sub && i + 1 < v.size()) hi = std::max(e.pos + e.rl, std::min(hi, v[i + 1].pos));
            int a = std::max(0, e.pos - C.wb - 40), b = std::min((int)C.ref.size(), hi - C.wb + 40);
            std::string x = C.ref.substr(a, b - a), l = "|" + std::to_string(e.rl) + "|";
            t += sub ? std::min(hs(x + l + e.alt), hs(revc(x) + l + revc(e.alt)))
                     : std::min(hs(x + l + rot(e.alt)), hs(revc(x) + l + rot(revc(e.alt))));
        }
        return t;
    }
    std::vector<Ev> canon(const ChunkData& C, int As, int Ae, const std::string& seq) const {
        std::vector<Ev> f, b;
        align_events(C.ref, C.wb, As, Ae, seq, f, b);
        if (f == b) return f;
        double x = set_lp(C, f), y = set_lp(C, b);
        if (std::fabs(x - y) > 1e-9) return y > x ? b : f;
        return sym_key(C, b) < sym_key(C, f) ? b : f;
    }
    // calls are made this far outside the core of a chunk as well, for neighbours to be judged alike from both sides of its border; only those in the
    // core are kept
    static constexpr int BEYOND = 200;
    bool here(const ChunkData& C, int pos) const { return wide || (pos >= C.beg - BEYOND && pos < C.end + BEYOND); }
    void emit(const ChunkData& C, int pos, const std::string& r, const std::vector<std::string>& alts, int g0, int g1, double q, double gq, int dp,
              const Feats& ft, std::vector<int> pl, int successor = INT32_MAX, int place = -1) {
        publish(calls,C,pos,r,alts,g0,g1,q,gq,dp,ft,std::move(pl),successor,place);
    }
    void publish(std::vector<Call>& destination,const ChunkData& C, int pos, const std::string& r, const std::vector<std::string>& alts, int g0, int g1, double q, double gq, int dp,
              const Feats& ft, std::vector<int> pl, int successor, int place) {
        if (!here(C, pos)) return;
        Call c;
        c.place = place;
        c.tid = C.tid;
        c.pos = pos;
        c.successor = successor;
        c.ref = r;
        c.alt = alts;
        c.g0 = g0;
        c.g1 = g1;
        c.qual = q;
        c.gq = gq;
        c.dp = dp;
        c.ft = ft;
        c.ploidy = ploidy_now;
        c.pl = std::move(pl);
        // two different alternatives: list them in an order that does not depend on the strand of the reference (shorter first, then by content)
        if (alts.size() == 2 && g0 + g1 == 3) {
            auto key = [&](const std::string& a) {
                if (a.size() == r.size()) return std::min(a, revc(a));
                std::string b = a.substr(std::min<size_t>(1, a.size())), m = b;
                for (int z = 0; z < 2; ++z) {
                    std::string y = z ? revc(b) : b;
                    for (size_t i = 0; i < y.size() && y.size() <= 400; ++i) m = std::min(m, y.substr(i) + y.substr(0, i));
                }
                return m;
            };
            if (alts[1].size() < alts[0].size() || (alts[1].size() == alts[0].size() && key(alts[1]) < key(alts[0]))) {
                std::swap(c.alt[0], c.alt[1]);
                c.ft.swap_alts();
                if (c.pl.size() == 6) {
                    std::swap(c.pl[1], c.pl[3]);
                    std::swap(c.pl[2], c.pl[5]);
                }
            }
            c.g0 = 1;
            c.g1 = 2;
        }
        destination.push_back(std::move(c));
    }

    // Relatives write a place where some of them have changed alike, with the changes of all: `common` holds these calls of this person, who may have none of
    // the changes, in the order in which the relatives meet. ref, alt: the alleles; (g0, g1): those of this person, or -1 without reads; ad: reads that
    // show each; dp: all reads; l(a, b): log-posterior of a pair of alleles. Returns the number of the place
    std::vector<Call> common;
    template <class L>
    int write_common(const ChunkData& C, int pos, std::string ref, std::vector<std::string> alt, int g0, int g1, std::vector<int> ad, int dp, int successor,
                     const Descent& descent, L l) {
        Call c;
        c.tid = C.tid;
        c.pos = pos;
        c.successor = successor;
        c.ref = std::move(ref);
        c.alt = std::move(alt);
        c.ploidy = ploidy_now;
        c.g0 = std::min(g0, g1);
        c.g1 = std::max(g0, g1);
        c.descent = {ploidy_now == 2 && g0 == g1 ? 0 : g0 <= g1 ? descent.turn : -descent.turn, descent.born};
        c.dp = dp;
        c.ad = std::move(ad);
        c.place = (int)common.size();
        if (g0 >= 0) {
            std::vector<double> v;
            double all = NEG;
            for (int b = 0; b <= (int)c.alt.size(); ++b)
                for (int a = ploidy_now == 1 ? b : 0; a <= b; ++a) all = lse(all, v.emplace_back(l(a, b)));
            c.pl = phred(v);
            c.gq = std::min(99.0, -10 / LN10 * std::log(std::max(1e-10, -std::expm1(std::min(0.0, l(c.g0, c.g1) - all)))));
        }
        common.push_back(std::move(c));
        return common.back().place;
    }

    // log-ratio of P(a wrong base of this quality | a place where the read is wrong) to P(the same | an ordinary place): wrong bases have quality q
    // with probability P(q) e(q) / mean e. w: probability that the read belongs here
    double hot(const Rd& r, int q, double w) const {
        const Model& md = of(r);
        return std::log((w * md.eq[r.q[q]] / md.e_mean + (1 - w) * 0.3) / (w * r.err(q) / 3 + (1 - w) * 0.3));
    }
    // The families of reads as they show two alleles; like(i): likelihood of read i on either copy, and its weight
    template <class L>
    static std::vector<Family> split(const std::vector<std::vector<int>>& fams, L like) {
        std::vector<Family> v;
        for (auto& f : fams) {
            Family x;
            for (int i : f) {
                const std::array<double, 3> l = like(i);
                x.add(l[0], l[1], l[2]);
            }
            v.push_back(x);
        }
        return v;
    }
    // Where several machines have read a sample, one of them may be lost at a place: its reads, or all that show one of the two copies, belong
    // elsewhere, and then they tell nothing. p: how often that happens; else_: what they would say of another place
    struct Lost {
        double p = 0, on = 0, off = 0;
        double mix(double x) const { return p > 0 ? lse(x + on, off) : x; }
    };
    // cls(m): class of the mapping quality of the reads of machine m, any(m): what they would say of another place
    template <class K, class A>
    std::vector<Lost> losses(K cls, A any) const {
        std::vector<Lost> v(lab.size());
        if (lab.size() > 1)
            for (int m = 0; m < machines(); ++m)
                if (const double p = lab[m]->astray[cls(m)]; p > 0) v[m] = {p, std::log1p(-p), std::log(p) + any(m)};
        return v;
    }
    // class of the mean mapping quality of some reads of the chunk; at(i): their numbers
    template <class F>
    static int mapping(const ChunkData& C, const std::vector<int>& v, F at) {
        double q = 0;
        for (int i : v) q += C.rd[at(i)].mapq;
        return mapq_class(v.empty() ? 60.0 : q / v.size());
    }
    // What every machine says of a site by itself: of the reference on both copies, of a change on one copy and on both, and the log-odds of an artefact;
    // the class of its mapping quality, or -1 without reads; the log-chance of the change
    // call: the call that was made of it, or -1; w: its weight
    struct Eye {
        std::vector<std::array<double, 4>> l;
        std::vector<int> mq;
        double law = 0, w = 1;
        int call = -1;
    };
    std::vector<Eye>* eyes = nullptr;
    // families of the reads of each machine; of(i): the machine of read i
    template <class M>
    std::vector<std::vector<std::vector<int>>> by_machine(const std::vector<std::vector<int>>& fams, M of) const {
        std::vector<std::vector<std::vector<int>>> v(lab.size());
        for (auto& f : fams) v[of(f[0])].push_back(f);
        return v;
    }
    // What families add to the likelihood of two alleles if reads are known by other sites, where their draws are paid, to come from the first copy
    // with chance first(i)
    template <class L, class P>
    static double paid(const std::vector<std::vector<int>>& fams, L like, P first, double apart) {
        double t = 0;
        for (auto& f : fams) {
            Family now, was;
            for (int i : f) {
                const std::array<double, 3> l = like(i);
                const double q = first(i);
                now.add(q * l[0], (1 - q) * l[1], l[2]);
                was.add(q, 1 - q, l[2]);
            }
            t += kin(now, 0.5, apart) - kin(was, 0.5, apart);
        }
        return t;
    }
    // closed-form genotype at an isolated substitution site
    // per-site log evidence relative to "all reads show the reference": heterozygous, homozygous, the confined artefacts, and what the learned shapes
    // need: counts and summed log-ratios of alternative and reference reads
    // law, err: of a gap, how likely it is among variants, and among errors; fam: families of reads with the same ends; few: less than four reads are
    // there, too few to tell errors from variants
    struct SiteL {
        double het, hom, art[4], ka, sa, kr, sr, n;
        Hot hot;
        int call = -1;
        double w = 1;
        int mc = -1;
        std::vector<float> cell{};
        std::array<float, NSTR> row{};
        double law = 0, err = 0;
        std::vector<Family> fam{};
        bool few = false;
    };
    static bool few_at(const ChunkData& C, const std::vector<int>& cover) {
        int n = 0;
        for (int i : cover) n += C.rd[i].w >= 0.99;
        return n < 4;
    }
    std::vector<SiteL>* sites = nullptr;
    // Where both mates of a molecule show the same, the one that shows it farther from its ends counts: whichever of them is kept, the evidence is
    // the same.
    // What a read says about artefacts where a change can be written over [a, b); d: log-odds that the read shows it; longer: does the change alter
    // the length of the sequence? gone: bases that it takes away. A clip at a change of length is part of the change: the read goes on behind it
    ObsR witness(const Rd& R, int a, int b, double d, bool longer, int gone) const {
        auto near = [&](int p) { return longer && std::abs(p - std::clamp(p, a, b)) <= 25; };
        const bool cl = near(R.pos), cr = near(R.end);
        int r1, r2;
        const int q1 = q_le(R, a - 1, r1), q2 = q_ge(R, b, r2), first = R.m.front().q, last = R.m.back().q + R.m.back().len;
        ObsR z;
        z.d = d;
        z.rev = q1 >= 0 && q2 >= 0 && R.strand(q1) == 2 && R.strand(q2) == 2 ? 2 : R.rev;
        const int l = cl ? R.lclip : 0, r = cr ? R.rclip : 0;
        z.dend = R.edist((q1 < 0 ? 0 : q1 + 1 - first) + l, (q2 < 0 ? 0 : last - q2) + r, last - first + l + r, d > 0 ? 0 : gone);
        z.fam = R.fam;
        z.w = here(R);
        z.clip = (R.lclip > 5 && !cl) || (R.rclip > 5 && !cr);
        return z;
    }
    typedef std::array<double, 2> Two;
    // Chance that a read of either strand shows this change where the sample has the sequence b of n bases: `gone` bases lost at p, or `in` gained before
    // it, in their leftmost placement; places: at how many places they can be
    static std::array<double, 2> slips(const Model& md, const uint8_t* b, int n, int p, int gone, const std::string& in, int places) {
        const int L = gone ? gone : (int)in.size();
        const double gx = 1 - md.ge, g = md.go_base * gx * std::pow(md.ge, L - 1) * (places + (gone ? L : 0)) * (gone ? 1 : std::exp2(-2.0 * L));
        std::array<double, 2> r{g, g};
        if (!md.words.known() || p < 1 || p + gone + 1 >= n) return r;
        auto run = [&](int q) {
            std::array<int, 2> x{q, q + 1};
            while (x[0] > 0 && b[x[0] - 1] == b[q]) --x[0];
            while (x[1] < n && b[x[1]] == b[q]) ++x[1];
            return x;
        };
        // a unit less or more of the run at q; longer runs follow the law of repeats
        auto unit = [&](int q, bool more, int z) {
            const auto [s, e] = run(q);
            const int m = e - s;
            if (b[q] > 3) return -1.0;
            if (m > Words::RUN) {
                const auto& K = md.shown[slip_class(1, b[q], z)][std::min(m, KC - 1)][NQB / 2];
                return K[std::min(m, KC - 1) + (more ? 1 : -1)];
            }
            const int w = Words::at(b, n, s, e, 1, z);
            return w < 0 ? -1.0 : (double)md.words.rate[more][w];
        };
        for (int z = 0; z < 2; ++z) {
            double x = -1;
            if (gone) {
                const auto [s, e] = run(p);
                if (p + gone <= e) x = unit(p, false, z) * std::pow(md.ge, gone - 1);
                else if (gone == 2 && p + 3 < n && b[p] == b[p + 2] && b[p + 1] == b[p + 3]) {
                    int f = p + 4;
                    while (f < n && b[f] == b[f - 2]) ++f;
                    if (const int w = f - p < 6 ? Words::at(b, n, p, f, 2, z) : -1; w >= 0) x = md.words.rate[0][w];
                }
                if (x < 0) {
                    // the bases at either end tell how readily a loss begins and ends there
                    auto root = [&](int q) {
                        const auto [s, e] = run(q);
                        const double y = e - s > Words::RUN ? -1 : unit(q, false, z);
                        return y < 0 ? md.go_base : std::min(0.5, y / ((e - s) * gx));
                    };
                    x = std::sqrt(root(p) * root(p + gone - 1)) * gx * std::pow(md.ge, gone - 1) * places;
                }
            } else if (L == 1) {
                const int c = b2i(in[0]);
                if (b[p] == c) x = unit(p, true, z);
                else if (b[p - 1] == c) x = unit(p - 1, true, z);
            }
            if (x >= 0) r[z] = x;
        }
        return r;
    }
    // the same for a change of the reference, and for the way back from it
    static std::array<std::array<double, 2>, 2> machine(const Model& md, const ChunkData& C, const Ev& e) {
        const int L = e.rl ? e.rl : (int)e.alt.size(), p = e.pos - C.wb, W = (int)C.rb.size(), places = right_ext(C.ref, C.wb, e) - e.pos - e.rl + 1,
                  a = std::max(0, p - 12), z = std::min(W, p + e.rl + places + 12);
        std::array<std::array<double, 2>, 2> r;
        r[0] = slips(md, C.rb.data(), W, p, e.rl, e.alt, places);
        static thread_local std::vector<uint8_t> v;
        v.assign(C.rb.begin() + a, C.rb.begin() + p);
        for (char c : e.alt) v.push_back(b2i(c));
        v.insert(v.end(), C.rb.begin() + p + e.rl, C.rb.begin() + z);
        r[1] = e.rl ? slips(md, v.data(), (int)v.size(), p - a, 0, C.ref.substr(p, L), places) : slips(md, v.data(), (int)v.size(), p - a, L, "", places);
        return r;
    }
    // log-odds of a hidden substitution against the change of length e that k reads of every machine and either strand show, as far as these reads tell
    double hides(const ChunkData& C, const Ev& e, const Hidden& h, const std::vector<Two>& k) const {
        const int a = std::max(C.wb, std::min({e.pos, h.sub.pos, h.slip.pos}) - 45),
                  z = std::min(C.wb + (int)C.ref.size(), std::max({right_ext(C.ref, C.wb, e), h.sub.pos, h.slip.pos + h.slip.rl}) + 45);
        std::string t = C.ref.substr(a - C.wb, z - a);
        t[h.sub.pos - a] = h.sub.alt[0];
        Ev d = h.slip;
        left_norm(t, a, d, a);
        const int places = right_ext(t, a, d) - d.pos - d.rl + 1;
        // the sequence, and the repeat as those reads show it
        std::vector<uint8_t> x, v;
        for (char c : t) x.push_back(b2i(c));
        for (char c : t.substr(0, d.pos - a) + d.alt + t.substr(d.pos - a + d.rl)) v.push_back(b2i(c));
        const int n = (int)v.size(), at = d.pos - a;
        double l = ev_lp(C, h.sub) - ev_lp(C, e);
        for (size_t y = 0; y < k.size(); ++y) {
            if (!(k[y][0] + k[y][1] > 0)) continue;
            const Model& md = *lab[y];
            const auto p = slips(md, x.data(), (int)x.size(), d.pos - a, d.rl, d.alt, places);
            for (int r = 0; r < 2; ++r) {
                double keep = 1;
                if (at >= 0 && at < n && (d.rl ? d.rl : (int)d.alt.size()) == 1 && v[at] < 4 && v[at] == b2i(d.rl ? t[at] : d.alt[0])) {
                    const int c = v[at];
                    int s = at, f = at + 1;
                    while (s > 0 && v[s - 1] == c) --s;
                    while (f < n && v[f] == c) ++f;
                    const int m = std::min(f - s, KC - 1);
                    if (m > Words::RUN) keep = md.shown[slip_class(1, c, r)][m][NQB / 2][m];
                    else if (const int w = md.words.known() ? Words::at(v.data(), n, s, f, 1, r) : -1; w >= 0)
                        keep = 1 - md.words.rate[0][w] - md.words.rate[1][w];
                }
                l += k[y][r] * std::log(std::clamp(p[r], 1e-12, 1.0) / std::clamp(keep, 0.05, 1.0));
            }
        }
        return l;
    }
    // insertions and deletions in the alignments, each under its leftmost placement, with the reads that show it
    // These are pure indels. The signed extent is a reference length for
    // deletions and the negated allele length for insertions. The
    // normalization and read order are shared by training and calling.
    class Changes {
        struct Row {
            int pos,extent;
            size_t offset,index;
            int deletion()const{return std::max(0,extent);}
        };
        std::vector<Row> rows;
        std::string alleles;
        std::vector<int> votes;
        std::string_view alt(const Row& x)const{
            return {alleles.data()+x.offset,size_t(-std::min(0,x.extent))};
        }
        bool same(const Row& a,const Row& b)const{
            return a.pos==b.pos && a.extent==b.extent && alt(a)==alt(b);
        }
    public:
        void add(const Ev& e,int read){
            rows.push_back({e.pos,e.rl?e.rl:-int(e.alt.size()),alleles.size(),size_t(read)});
            alleles.append(e.alt);
        }
        // First the observed read indices, then an index into their
        // sorted column. Multiple observations by one read stay multiple.
        void close(){
            std::sort(rows.begin(),rows.end(),[&](const Row& a,const Row& b){
                if(a.pos!=b.pos)return a.pos<b.pos;
                if(a.deletion()!=b.deletion())return a.deletion()<b.deletion();
                if(!a.deletion())if(const int cmp=alt(a).compare(alt(b));cmp)return cmp<0;
                return a.index<b.index;
            });
            votes.reserve(rows.size());
            size_t n=0;
            for(const Row x:rows){
                if(!n || !same(x,rows[n-1])){
                    rows[n]=x;
                    rows[n++].index=votes.size();
                }
                votes.push_back(int(x.index));
            }
            rows.resize(n);
        }
        size_t size()const{return rows.size();}
        Ev event(size_t i)const{
            const auto& r=rows[i];
            return {r.pos,r.deletion(),std::string(alt(r))};
        }
        std::span<const int> reads(size_t i)const{
            const auto first=rows[i].index;
            const auto last=i+1<size()?rows[i+1].index:votes.size();
            return {votes.data()+first,last-first};
        }
        std::span<const int> find(const Ev& e)const{
            auto r=std::lower_bound(rows.begin(),rows.end(),e,[&](const Row& x,const Ev& y){
                if(x.pos!=y.pos)return x.pos<y.pos;
                if(x.deletion()!=y.rl)return x.deletion()<y.rl;
                return alt(x)<y.alt;
            });
            if(r==rows.end()||r->pos!=e.pos||r->deletion()!=e.rl||alt(*r)!=e.alt)return {};
            return reads(size_t(r-rows.begin()));
        }
    };
    static void changes_of(const ChunkData& C, int i, Changes& evs) {
        const Rd& r = C.rd[i];
        for (size_t k = 0; k + 1 < r.m.size(); ++k) {
            const Blk& b = r.m[k];
            const Blk& d = r.m[k + 1];
            int dl = d.r - (b.r + b.len), il = d.q - (b.q + b.len);
            int rp = b.r + b.len;
            if (rp <= (C.wb ? C.wb + 2 : 0) || rp + dl >= (C.we < C.len ? C.we - 2 : C.len)) continue;
            if (dl > 1000) continue;
            if (dl > 0) {
                Ev e{rp, dl, ""};
                left_norm(C.ref, C.wb, e, C.wb + 1);
                evs.add(e,i);
            }
            if (il > 0) {
                Ev e{rp, 0, ""};
                for (int x = 0; x < il; ++x) e.alt.push_back(i2b(r.s[b.q + b.len + x]));
                if (e.alt.find('N') == std::string::npos) {
                    left_norm(C.ref, C.wb, e, C.wb + 1);
                    evs.add(e,i);
                }
            }
        }
    }
    // Has a foreign copy the change e? Then some of the reads that lie here show it, in healthy cells as well, if only those that the aligner trusts least.
    // Log-odds of that against none; every read is taken at its word. For the lengths of repeats see new_lengths
    // Here: how much likelier such a copy makes every read
    std::vector<double> borrowed(const ChunkData& C, const Ev& e) const {
        std::vector<double> x;
        if (e.snp()) {
            for (int i : C.covering(e.pos, e.pos + 1)) {
                const Rd& r = C.rd[i];
                int rp;
                const int q = q_ge(r, e.pos, rp);
                if (q < r.qb || q >= r.qe || rp != e.pos || r.q[q] < 3 || r.s[q] > 3 || r.shadow(q)) continue;
                x.push_back(r.s[q] == b2i(e.alt[0]) ? 3 * (1 - r.err(q)) / r.err(q) : 0);
            }
        } else if ((!e.rl || e.alt.empty()) && C.tract_of(e) < 0) {
            const int a = e.pos - 10, b = right_ext(C.ref, C.wb, e) + 10;
            std::vector<std::array<double, 2>> rate;
            for (auto* m : lab) rate.push_back(machine(*m, C, e)[0]);
            for (int i : C.covering(a, b)) {
                const Rd& r = C.rd[i];
                if (r.pos > a || r.end < b) continue;
                Changes v;
                changes_of(C, i, v);
                v.close();
                x.push_back(!v.find(e).empty() ? 1 / std::clamp(rate[r.mc][r.rev], 1e-12, 1.0) : 0);
            }
        }
        return x;
    }
    // the same for all changes of a list, as the reads of the healthy cells tell it to those who call a tumour; both ask at the same place
    struct Lent {
        std::vector<double> by{};  // how much likelier every read of theirs is with it
        size_t n = 0;              // reads of the tumour that could show it
    };
    std::vector<Lent> lent(const ChunkData& C, const std::vector<Ev>& list) {
        std::vector<Lent> v(list.size());
        if (list.empty() || meet->tumour() < 0) return v;
        std::tuple<const Engine*, const ChunkData*, std::vector<Lent>*> mine{this, &C, &v};
        meet->share(self, "lent", mine, [&](const auto& w) {
            const int t = meet->tumour();
            const auto& [E, D, own] = *w[meet->parents[t][0]];
            const auto& [F, G, to] = *w[t];
            for (size_t i = 0; i < list.size(); ++i) (*to)[i] = {E->borrowed(*D, list[i]), F->borrowed(*G, list[i]).size()};
        });
        return v;
    }
    // insertions and deletions outside repeats as sites to learn from, judged by the alignments as they stand
    void gap_sites(const ChunkData& C, std::vector<SiteL>& out) const {
        Changes evs;
        for (int i = 0; i < (int)C.rd.size(); ++i)
            if (C.rd[i].w > 0) changes_of(C, i, evs);
        evs.close();
        for(size_t key=0;key<evs.size();++key){
            const Ev e=evs.event(key);
            const auto reads=evs.reads(key);
            if (e.pos < C.beg || e.pos >= C.end || C.tract_of(e) >= 0) continue;
            const int L = e.rl ? e.rl : (int)e.alt.size(), a = e.pos - 4, b = right_ext(C.ref, C.wb, e) + 4;
            // chance that the machine makes this change, or the opposite one
            std::array<double, 2> pm, pb;
            if (md.words.known()) {
                const auto x = machine(md, C, e);
                for (int z = 0; z < 2; ++z) {
                    pm[z] = std::clamp(x[0][z], 1e-12, 0.8);
                    pb[z] = std::clamp(x[1][z], 1e-12, 0.8);
                }
            } else {
                const double g = md.go_base * (1 - md.ge) * std::pow(md.ge, L - 1) * (b - a - 7), c = std::exp2(-2.0 * L);
                pm.fill(std::clamp(e.rl ? g : g * c, 1e-12, 0.45));
                pb.fill(std::clamp(e.rl ? g * c : g, 1e-12, 0.45));
            }
            SiteL s{};
            std::vector<ObsR> o;
            // d: what a read says about the change. Those that show it come first: every other read counts against it, and most changes can be
            // dropped after a few
            auto says = [&](const Rd& r, bool alt) {
                const double w = std::min<double>(r.w, 1 - md.eps_map);
                const double m = pm[r.rev], k = pb[r.rev];
                return alt ? std::log((w * (1 - k) + (1 - w) * 0.3) / (w * m + (1 - w) * 0.3))
                           : std::log((w * k + (1 - w) * 0.9) / (w * (1 - m) + (1 - w) * 0.9));
            };
            double het = 0, hom = 0;
            for (int i : reads) {
                const double d = says(C.rd[i], true);
                het += std::log(0.5 * std::exp(d) + 0.5);
                hom += d;
            }
            struct Seen {
                int i;
                bool alt;
                double d;
            };
            std::vector<Seen> seen;
            const auto cover = C.covering(a, b);
            s.few = few_at(C, cover);
            for (int i : cover) {
                const Rd& r = C.rd[i];
                int rp;
                if (r.w <= 0 || r.from() > a || r.to() < b) continue;
                const int q1 = q_le(r, e.pos - 1, rp), q2 = q_ge(r, b - 4, rp);
                if (q1 < 0 || q2 < 0 || r.shadow(q1) || r.shadow(q2)) continue;
                const bool alt = std::binary_search(reads.begin(), reads.end(), i);
                // another change here
                if (!alt) {
                    const auto k = std::partition_point(r.m.begin(), r.m.end(), [&](const Blk& m) { return m.r + m.len < a; });
                    if (k != r.m.end() && k + 1 != r.m.end() && k[1].r <= b) continue;
                }
                const double d = says(r, alt);
                seen.push_back({i, alt, d});
                if (!alt) {
                    het += std::log(0.5 * std::exp(d) + 0.5);
                    hom += d;
                    if (std::max(het, hom) < 2) break;
                }
            }
            if (std::max(het, hom) < 2) continue;
            for (auto& x : seen) {
                const Rd& r = C.rd[x.i];
                const double w = std::min<double>(r.w, 1 - md.eps_map), d = x.d;
                const bool alt = x.alt;
                s.het += std::log(0.5 * std::exp(d) + 0.5);
                s.hom += d;
                if (alt) {
                    s.ka += w;
                    s.sa += d;
                } else {
                    s.kr += w;
                    s.sr -= d;
                }
                ObsR z = witness(r, e.pos, b - 4, d, true, e.rl);
                z.h = d;
                if (r.mate >= 0 && C.rd[r.mate].from() <= a && C.rd[r.mate].to() >= b &&
                    alt == std::binary_search(reads.begin(), reads.end(), r.mate))
                    z.dend = std::max(z.dend, witness(C.rd[r.mate], e.pos, b - 4, d, true, e.rl).dend);
                o.push_back(z);
            }
            if (!(s.ka > 0) || std::max(s.het, s.hom) < 2) continue;
            s.fam = split(families((int)o.size(), [&](int i) { return o[i].fam; }),
                          [&](int i) { return std::array<double, 3>{std::exp(o[i].d), 1, o[i].w}; });
            s.n = s.ka + s.kr;
            const auto cf = confined(o, (int)md.span, md.b_stray, md.b_ghot, md.apart, md.lend, md.gside, nullptr, &s.row);
            for (int k = 0; k < 4; ++k) s.art[k] = cf[k];
            for (auto& x : o) s.hot.add(x);
            s.law = gap_law(e);
            s.err = gap_err(md, e);
            out.push_back(std::move(s));
        }
    }
    // chance that such a site is heterozygous, by the learned rates
    double het_gap(const SiteL& x) const {
        const double v = std::log(md.pi_indel / (1 + md.r_hom)) + x.law, het = v + x.het + md.even_gap.spread(x.ka, x.n, x.fam, md.apart);
        double all = lse(0, lse(het, v + std::log(md.r_hom) + x.hom));
        for (int c = 0; c < NART; ++c)
            all = lse(all, std::log(md.pi_gap[c]) +
                               (c < 4 ? x.art[c] + x.law
                                      : (c == 4 ? x.sa + drawn(x.ka, x.n, x.fam, md.apart, 1, md.b_stray) : x.hot.lr(md.b_ghot)) + x.err));
        return std::exp(het - all);
    }
    // returns 1 variant, 0 no variant, -1 errors of one strand. late: how much likelier the bases are if the change arose after the zygote
    int snp_site(const ChunkData& C, const std::vector<int>& cover, int p, int ploidy, bool do_emit = true, int* altb = nullptr,
                 int* hetb = nullptr, double* late = nullptr, BaseEvidence* save=nullptr, std::vector<Call>* into=nullptr) {
        int rb = C.rb[p - C.wb];
        if (rb > 3) return 0;
        std::vector<std::pair<int, ObsR>> ob;
        std::vector<int> who;
        std::vector<std::array<double, 4>> P;  // P[r][base] = P(read base | true base)
        const int blk = ph.block_at(p, p + 1);
        std::vector<double> pr_;
        bool phd = false;
        if (hetb) *hetb = -1;
        // the error rates of the bases hold where the sample has the base of the reference; where it has base b, the error x is likelier or rarer by
        // the ratio of the two contexts
        int ctx[2] = {0, 0};
        {
            const int j = p - C.wb;
            bool ok = j >= 2 && j + 2 < (int)C.rb.size();
            for (int k = -2; k <= 2 && ok; ++k) {
                const int b = k ? C.rb[j + k] : 0, d = k ? C.rb[j - k] : 3;
                ok = b < 4 && d < 4;
                ctx[0] = ctx[0] * 4 + b;
                ctx[1] = ctx[1] * 4 + 3 - d;
            }
            if (!ok) ctx[0] = -1;
        }
        auto turned = [&](const Model& md, bool rev, int b, int x) {
            if (ctx[0] < 0 || b == rb || md.cx5.empty()) return 1.0;
            const float* f = &md.cx5[(size_t)ctx[rev] * 4 + (rev ? 3 - x : x)];
            return (double)f[64 * (rev ? 3 - b : b)] / f[64 * (rev ? 3 - rb : rb)];
        };
        for (int i : cover) {
            const Rd& r = C.rd[i];
            int rp;
            int q = q_ge(r, p, rp);
            if (q < 0 || rp != p) continue;
            if (q < r.qb || q >= r.qe) continue;
            if (r.q[q] < 3 || r.s[q] > 3 || r.shadow(q)) continue;
            double e = r.err(q), w = here(r);
            int x = r.s[q];
            std::array<double, 4> a;
            for (int b = 0; b < 4; ++b) {
                const double eb = std::min(0.75, e * turned(of(r), r.rev, b, x));
                a[b] = w * (b == x ? 1 - eb : eb / 3) + (1 - w) * (x == rb ? 0.9 : 0.3);
            }
            P.push_back(a);
            who.push_back(i);
            pr_.push_back(ph.p(r.frag, blk, p, p + 1));
            if (std::fabs(pr_.back() - 0.5) > 1e-6) phd = true;
            ObsR o;
            o.d = 0;
            o.rev = r.strand(q);
            o.dend = r.adist(q);
            if (o.rev == 2) {
                const Rd& t = C.rd[r.mate];
                const int k = q_ge(t, p, rp);
                if (k >= 0 && rp == p) o.dend = std::max(o.dend, t.adist(k));
            }
            o.fam = r.fam;
            o.w = w;
            o.clip = r.lclip + r.rclip > 5;
            o.h = hot(r, q, w);
            ob.push_back({x, o});
        }
        // log-odds that the older branch is A, or B
        const int n = (int)P.size();
        const bool met = meet && do_emit && !wide;  // not at a first look, which every one of them has by itself
        if (n < 1 && !met) return 0;
        const auto nb = around(p, p + 1);
        const double q1 = phd ? urn(ph.share(p, p + 1, blk, md.turn), 1, 0) : 0, q2 = phd ? std::log(2 - std::exp(q1)) : 0;
        const double lost = phd ? md.misphased(turns(C, who, p, p + 1)) : 1;
        BaseEvidence here_{};
        auto& terms=save?*save:here_;
        auto& ls=terms.ls;
        for (int b = 0; b < 4; ++b) ls[b] = b == rb ? 0 : snp_lp(C, p, b);
        const double lrh = std::log(md.r_hom);
        double hr[4], hk[4], ht[4];
        // by machine: its reads, and their weights by the base that they show
        const int nm = machines();
        std::vector<std::vector<int>> mine(nm);
        std::vector<std::array<double, 4>> cnt(nm, {0, 0, 0, 0});
        double cn[4] = {0, 0, 0, 0};
        for (int i = 0; i < n; ++i) {
            const int m = C.rd[who[i]].mc;
            mine[m].push_back(i);
            cnt[m][ob[i].first] += ob[i].second.w;
            cn[ob[i].first] += ob[i].second.w;
        }
        double hs_[4] = {NEG, NEG, NEG, NEG}, odd[4] = {NEG, NEG, NEG, NEG}, few = NEG;
        const auto fams = families(n, [&](int i) { return ob[i].second.fam; });
        const auto kins = by_machine(fams, [&](int i) { return (int)C.rd[who[i]].mc; });
        // What the reads of machine m say of the copies a and b, without phase; bare: before what their numbers and strays say
        auto alone = [&](int m, int a, int b, double& bare) {
            const Model& md = *lab[m];
            double s = 0;
            for (int i : mine[m]) s += std::log(0.5 * P[i][a] + 0.5 * P[i][b]);
            bare = s;
            if (a != b) {
                auto like = [&](int i) { return std::array<double, 3>{P[i][a], P[i][b], ob[i].second.w}; };
                const double l_dip = s + md.even.spread(cnt[m][a], cnt[m][a] + cnt[m][b], split(kins[m], like), md.apart);
                const double n_m = cnt[m][0] + cnt[m][1] + cnt[m][2] + cnt[m][3];
                if (md.depth > 5.0 && cnt[m][a] >= 2.0 && cnt[m][b] >= 2.0 && cova_w > 0 && this->md.depth > 5.0 && std::lround(2.0 * n_m / md.depth) >= 3) {
                    const int ci = std::clamp(p - C.wb, 0, cova_w - 1);
                    const int cl = std::clamp(ci - 1000, 0, cova_w - 1);
                    const int cr = std::clamp(ci + 1000, 0, cova_w - 1);
                    const double d_seg_min = std::min({(double)cova[cl], (double)cova[ci], (double)cova[cr]});
                    if (std::lround(2.0 * d_seg_min / this->md.depth) >= 3) {
                        double mq_a = 0, wa_q = 0, mq_b = 0, wb_q = 0;
                        int sa0 = 0, sa1 = 0, sb0 = 0, sb1 = 0, max_mq = 0;
                        for (int i : mine[m]) {
                            const auto& rd = C.rd[who[i]];
                            max_mq = std::max(max_mq, (int)rd.mapq);
                            if (ob[i].first == a) { mq_a += rd.mapq * ob[i].second.w; wa_q += ob[i].second.w; (rd.rev ? sa1 : sa0)++; }
                            else if (ob[i].first == b) { mq_b += rd.mapq * ob[i].second.w; wb_q += ob[i].second.w; (rd.rev ? sb1 : sb0)++; }
                        }
                        const double mq_floor = std::max(25.0, 0.70 * (double)max_mq);
                        if (wa_q > 0 && wb_q > 0 && sa0 > 0 && sa1 > 0 && sb0 > 0 && sb1 > 0 &&
                            mq_a / wa_q >= mq_floor && mq_b / wb_q >= mq_floor) {
                            const int cn = std::clamp((int)std::lround(2.0 * (double)cova[ci] / this->md.depth), 3, 8);
                            double l_cn = NEG;
                            for (int k = 1; k < cn; ++k) {
                                const double fa = (double)k / (double)cn, fb = 1.0 - fa;
                                double sk = 0;
                                for (int i : mine[m]) sk += std::log(fa * P[i][a] + fb * P[i][b]);
                                l_cn = lse(l_cn, sk - std::log((double)(cn - 1)));
                            }
                            return lse(std::log(0.98) + l_dip, std::log(0.02) + l_cn);
                        }
                    }
                }
                return l_dip;
            }
            if (a == rb) return s;
            // a few reads of another origin, showing the reference, may sit on two copies without it
            double k = 0, t = 0, nw = 0;
            for (int i : mine[m]) {
                nw += ob[i].second.w;
                if (ob[i].first == rb) {
                    k += ob[i].second.w;
                    t += std::log(P[i][rb] / P[i][a]);
                }
            }
            hk[a] = k;
            ht[a] = t;
            return lse(s + std::log1p(-md.phi_hom), s + stray(t, k, nw, md.b_hom) + std::log(md.phi_hom));
        };
        const auto away = losses([&](int m) { return mapping(C, mine[m], [&](int i) { return who[i]; }); }, [&](int m) {
            double v = NEG, x;
            for (int b = 0; b < 4; ++b) {
                v = lse(v, alone(m, rb, b, x) + ls[b]);
                if (b != rb) v = lse(v, alone(m, b, b, x) + ls[b] + lrh);
            }
            return v;
        });
        // likelihood of the bases of all reads, given the two copies
        auto pair = [&](int a, int b) {
            double s = 0, t = 0, t2 = 0, bare = 0;
            for (int m = 0; m < nm; ++m) {
                double x;
                s += away[m].mix(alone(m, a, b, x));
                bare += x;
            }
            if (a == b) {
                hr[a] = bare;
                return s;
            }
            if (sites && (a == rb || b == rb)) hs_[a == rb ? b : a] = bare;
            if (!phd) return s;
            auto like = [&](int i) { return std::array<double, 3>{P[i][a], P[i][b], ob[i].second.w}; };
            for (int m = 0; m < nm; ++m) {
                double u = 0, v = 0;
                for (int i : mine[m]) {
                    u += std::log(pr_[i] * P[i][a] + (1 - pr_[i]) * P[i][b]);
                    v += std::log(pr_[i] * P[i][b] + (1 - pr_[i]) * P[i][a]);
                }
                if (!kins[m].empty()) {
                    u += paid(kins[m], like, [&](int i) { return pr_[i]; }, lab[m]->apart);
                    v += paid(kins[m], like, [&](int i) { return 1 - pr_[i]; }, lab[m]->apart);
                }
                t += away[m].mix(u);
                t2 += away[m].mix(v);
            }
            const bool x = b == rb, y = a == rb;
            const double all = phase_mix(lse(t + (x ? q1 : y ? q2 : 0), t2 + (x ? q2 : y ? q1 : 0)) - std::log(2.0), s, lost);
            const int c = x ? a : b;
            if ((!x && !y) || !fams.empty() || cn[c] <= 0) return all;
            // A change that arose after the zygote stands on one copy, but only in a share of the molecules (Jeffreys' law). The genotype is that of
            // most cells: if fewer than half of them have the change, it is that of the reference
            double most = NEG;
            few = NEG;
            for (const double f : jeffreys())
                for (int z = 0; z < 2; ++z) {
                    double v = 0, m = 1;
                    for (int i = 0; i < n; ++i) {
                        m *= P[i][rb] + (z ? pr_[i] : 1 - pr_[i]) * f * (P[i][c] - P[i][rb]);
                        if (i % 32 == 31 || i + 1 == n) v += std::log(m), m = 1;
                    }
                    (f > 0.5 ? most : few) = lse(f > 0.5 ? most : few, v);
                }
            const double u = std::log(2.0 * NJF);
            odd[c] = lse(most, few) - u - all;
            few += std::log(md.late) - u;
            return lse(all + std::log1p(-md.late), most + std::log(md.late) - u);
        };
        for(int a=0;a<4;++a)
            for(int b=a;b<4;++b) {
                if(ploidy==1 && a!=b)continue;
                few=NEG;
                const double like=pair(a,b);
                terms.at(a,b)={like,few};
            }
        terms.rb=rb;
        BasePosterior posterior(terms,ploidy,md,nb);
        auto& lp=posterior.lp;
        auto& few_=posterior.few_;
        auto& best=posterior.best;
        auto& part=posterior.part;
        const double l00=posterior.l00;
        auto& b1=posterior.b1;
        auto& b2=posterior.b2;
        const int c1=posterior.c1,c2=posterior.c2;
        if (late) *late = b1 != b2 && (b1 == rb || b2 == rb) ? odd[b1 == rb ? b2 : b1] : NEG;
        // damage that makes two different bases makes each of them half of the time
        auto witnesses = [&](int c1, int c2) {
            std::vector<ObsR> o;
            for (int i = 0; i < n; ++i) {
                int x = ob[i].first;
                ObsR y = ob[i].second;
                bool alt = (x != rb && (x == c1 || x == c2));
                y.d = x != rb && !alt ? 0
                                      : std::log((c1 != rb && c2 != rb ? 0.5 * (P[i][c1] + P[i][c2])
                                                                       : P[i][alt        ? x
                                                                              : c1 == rb ? c2
                                                                                         : c1]) /
                                                 P[i][rb]);
                o.push_back(y);
            }
            return o;
        };
        const auto o = witnesses(c1, c2);
        // how the reads of machine m among them would look as an artefact; back: what the machine says of the reference if it is not lost, above all it says
        auto confine = [&](const std::vector<ObsR>& o, int m, std::vector<float>* cell, std::array<float, NSTR>* row) {
            const Model& md = *lab[m];
            std::vector<ObsR> part;
            if (nm > 1)
                for (int i : mine[m]) part.push_back(o[i]);
            return confined(nm > 1 ? part : o, (int)md.span, md.b_stray, md.b_hot, md.apart, md.lend, md.side, cell, row);
        };
        auto back = [&](int m) {
            double x = 0;
            if (away[m].p > 0) x = alone(m, rb, rb, x), x -= away[m].mix(x);
            return x;
        };
        std::vector<float> cell;
        std::array<float, NSTR> row;
        row.fill(std::numeric_limits<float>::lowest());
        std::array<double, NART> cf;
        std::vector<double> odds, twist;  // by machine: any artefact, and errors of one strand
        for (int m = 0; m < nm; ++m) {
            const Model& md = *lab[m];
            cf = confine(o, m, sites ? &cell : nullptr, &row);
            const double x = back(m);
            odds.push_back(md.art(cf) + x);
            twist.push_back(lse(cf[0] + std::log(md.pi_art[0] / 3), cf[5] + std::log(md.pi_art[5] / 3)) + x);
        }
        if (eyes && c1 != c2 && (c1 == rb || c2 == rb)) {
            const int z = c1 == rb ? c2 : c1;
            Eye e;
            double x;
            for (int m = 0; m < nm; ++m) {
                e.l.push_back({alone(m, rb, rb, x), alone(m, rb, z, x), alone(m, z, z, x), odds[m] - back(m)});
                e.mq.push_back(mine[m].empty() ? -1 : mapping(C, mine[m], [&](int i) { return who[i]; }));
            }
            e.law = ls[z];
            eyes->push_back(std::move(e));
        }
        double art = l00 + any_of(odds), sp = l00 + any_of(twist);
        terms.one=c1;terms.two=c2;terms.art=art;terms.sp=sp;
        Descent descent;
        std::array<double, 4> born{};  // of a tumour: chance that some of its cells, but no healthy ones, have a base
        std::array<std::array<double, Growth::NU>, 4> parts{};
        std::array<Shares, 4> grid{};  // and how likely the reads are with it for every share
        const bool learns = meet && meet->alike.growth.learning;
        if (met) {
            // the alleles in order, that of the reference first
            int at[4] = {rb};
            for (int b = 0, k = 1; b < 4; ++b)
                if (b != rb) at[k++] = b;
            const double per = std::log(meet->alike.fresh), all = std::log(md.pi_snp / (1 + md.r_hom));
            Allele2 A(4, ploidy);
            for (int i = 0; i < 4; ++i)
                for (int j = i; j < 4; ++j) {
                    const int a = std::min(at[i], at[j]), b = std::max(at[i], at[j]);
                    if (ploidy == 1 && i != j) continue;
                    const double l = terms.at(a,b).like;
                    A.put(A.prior, i, j, lp[a][b] - l);
                    A.put(A.reads, i, j, l);
                    if (i != j) A.put(A.fresh, i, j, i ? per - std::log(3.0) : ls[at[j]] - all + per);
                }
            // Of a tumour, the pairs that its healthy cells can have are looked at, and what new bases these can have come to have since
            const int tum = meet->tumour();
            const auto law = self == tum ? meet->alike.growth.law(ploidy == 1) : std::array<double, Growth::K>{};
            double l[Growth::K], flat = 0;  // flat: without what the phase says
            auto say = [&](int a, int b, int c) {
                double by[3][Growth::K] = {}, s = NEG;
                std::vector<std::array<double, 3>> R;
                for (int way = 0; way < (phd ? 3 : 1); ++way)
                    for (int m = 0; m < nm; ++m) {
                        if (mine[m].empty()) continue;
                        R.clear();
                        for (int i : mine[m]) {
                            const double one = way ? 2 * (way == 1 ? pr_[i] : 1 - pr_[i]) : 1;
                            R.push_back({one * P[i][at[a]], one * P[i][at[c]], (2 - one) * P[i][at[b]]});
                        }
                        double x[Growth::K] = {};
                        shares(&R[0][0], &R[0][1], &R[0][2], 3, (int)R.size(), x);
                        for (int k = 0; k < Growth::K; ++k) by[way][k] += away[m].mix(x[k]);
                    }
                any_way(by, phd, lost, l);
                flat = NEG;
                for (int k = 0; k < Growth::K; ++k) s = lse(s, l[k] + law[k]), flat = lse(flat, by[0][k] + law[k]);
                return s;
            };
            if (tum >= 0) {
                std::array<double, 16> healthy;
                for (int i = 0; i < 4; ++i)
                    for (int j = 0; j < 4; ++j) healthy[i * 4 + j] = A.at(A.prior, i, j) > NEG ? A.at(A.prior, i, j) + A.at(A.reads, i, j) : NEG;
                meet->share(self, "healthy", healthy, [&](const auto& v) {
                    for (auto* x : v) *x = *v[meet->parents[tum][0]];
                });
                if (self == tum) {
                    const double top = *std::max_element(healthy.begin(), healthy.end());
                    for (int i = 0; i < 4; ++i)
                        for (int j = i; j < 4; ++j) {
                            const bool can = healthy[i * 4 + j] > top - 30;
                            if (!can || i != j) A.put(A.reads, i, j, can ? say(i, j, i) : NEG);
                            else if (phd) {
                                const double x = say(i, i, i);
                                A.put(A.reads, i, i, A.at(A.reads, i, i) + x - flat);
                            }
                            for (int c = 0; c < 4 && can; ++c)
                                if (c != i && c != j && cn[at[c]] > 0)
                                    for (int z = 0; z < (i == j ? 1 : 2); ++z) A.grown[{z ? j : i, z ? i : j, c}] = say(z ? j : i, z ? i : j, c);
                        }
                }
            }
            // what else can show a base is weighed if any of them may have it, until no other one has a chance
            std::array<bool, 4> some{}, had{};
            do {
                for (int i = 1; i < 4; ++i) {
                    if (!some[i] || had[i]) continue;
                    const int z = at[i];
                    auto& r = A.rivals.emplace_back(Allele2::Rival{i});
                    if (!n) continue;
                    r.other = few_[z] - l00;
                    for (int m = 0; m < nm; ++m) r.by.push_back({lab[m]->art({}), std::vector<double>(16, 0.0)});
                    // on every pair of bases that this could make as likely as the best one
                    for (int j = 0; j < 4; ++j)
                        for (int k = j; k < 4; ++k) {
                            const int a = at[j], b = at[k];
                            double most = lp[std::min(a, b)][std::max(a, b)];
                            if (j == i || k == i || !(most > NEG)) continue;
                            std::vector<ObsR> w;
                            for (auto& [x, y] : ob) {
                                const auto& f = P[w.size()];
                                const double now = 0.5 * (f[a] + f[b]);
                                w.push_back(y);
                                w.back().d = x == z || x == a || x == b ? std::log(f[z] / now) : 0;
                                w.back().h += std::log(f[rb] / now);  // it was against the reference
                                if (w.back().d > 0) most += w.back().d + (tum >= 0 && phd ? std::log(2.0) : 0);
                            }
                            if (most < best - 50) continue;
                            for (int m = 0; m < nm; ++m) {
                                double x = 0;
                                if (away[m].p > 0) x = alone(m, std::min(a, b), std::max(a, b), x), x -= away[m].mix(x);
                                if (tum < 0) {
                                    r.by[m].like[j * 4 + k] = lab[m]->art(confine(w, m, nullptr, nullptr)) + x - r.by[m].rate;
                                    continue;
                                }
                                auto& look = r.by[m].looks[j * 4 + k];
                                std::vector<Sided> on;
                                for (int i : mine[m]) look.reads.push_back(w[i]), on.push_back({P[i][a], P[i][b], pr_[i], w[i].d > 0});
                                look.phase = phd ? foreign_phase(on, lost) : 0;
                                look.b_hot = lab[m]->b_hot;
                                const double hb = meet ? meet->alike.hot_both : 0.0;
                                look.law = [own = lab[m], x, hb](const std::vector<ObsR>& o) {
                                    auto t = confined(o, (int)own->span, own->b_stray, own->b_hot, own->apart, own->lend, own->side, nullptr, nullptr, hb);
                                    for (int k = 0; k < NART; ++k) t[k] += std::log(own->pi_art[k] / 3) + x;
                                    return t;
                                };
                                look.ask();
                            }
                        }
                }
                had = some;
                for (auto& r : A.rivals) r.active = 0;
                relate("site", A);
                double tot = NEG;
                for (int i = 0; i < 4; ++i)
                    for (int j = i; j < 4; ++j) tot = lse(tot, A.at(A.post, i, j));
                for (int i = 0; i < 4; ++i)
                    for (int j = std::max(i, 1); j < 4; ++j)
                        if (n && A.at(A.post, i, j) > tot + std::log(0.01)) some[i] = some[j] = true;
                for (auto& x : A.cells)
                    if (x.c > 0 && x.l > std::log(0.01)) some[x.c] = true;
                some[0] = false;
                meet->share(self, "doubts", some, [](const auto& v) {
                    auto all = *v[0];
                    for (auto* x : v)
                        for (int i = 0; i < 4; ++i) all[i] |= (*x)[i];
                    for (auto* x : v) *x = all;
                });
            } while (had != some);
            best = NEG;
            for (int i = 0; i < 4; ++i)
                for (int j = i; j < 4; ++j) {
                    const int a = std::min(at[i], at[j]), b = std::max(at[i], at[j]);
                    lp[a][b] = A.at(A.post, i, j);
                    if (lp[a][b] > best) {
                        best = lp[a][b];
                        b1 = a;
                        b2 = b;
                        descent = {at[i] <= at[j] ? A.at(A.turn, i, j) : A.at(A.turn, j, i), A.at(A.born, i, j)};
                    }
                }
            art = part = sp = NEG;  // the weights of the pairs hold all of this now
            std::array<double, 4> most;
            most.fill(NEG);
            for (auto& x : A.cells)
                if (x.c > 0) {
                    const int b = at[x.c];
                    born[b] += std::exp(x.l);
                    if (x.l <= most[b]) continue;
                    most[b] = x.l;
                    say(x.a, x.b, x.c);
                    std::copy(l, l + Growth::K, grid[b].begin());
                }
            if (auto& g = meet->alike.growth; self == tum && learns && p >= C.beg && p < C.end)
                for (auto& x : A.cells) {
                    if (x.l < std::log(0.01) || (x.c < 0 && x.a == x.b)) continue;
                    say(x.a, x.b, x.c < 0 ? x.a : x.c);
                    if (x.c < 0) Growth::count(l, law, std::exp(x.l), &g.splits, nullptr);
                    else Growth::count(l, law, std::exp(x.l) / born[at[x.c]], nullptr, &parts[at[x.c]]);
                }
        }
        if (sites) {
            int z = c1 == rb ? c2 : c1;
            double sa = 0;
            Hot H;
            for (auto& x : o) {
                H.add(x);
                if (x.d > 0) sa += x.d;
            }
            sites->push_back({hs_[z] - l00, hr[z] - l00, {cf[0], cf[1], cf[2], cf[3]}, cn[z], sa, hk[z], ht[z], cn[z] + cn[rb], H});
            const int i = p - C.wb;
            sites->back().cell = std::move(cell);
            sites->back().row = row;
            sites->back().fam = split(fams, [&](int j) { return std::array<double, 3>{P[j][z], P[j][rb], ob[j].second.w}; });
            sites->back().mc = Model::mut_class(i > 0 ? C.rb[i - 1] : 4, rb, i + 1 < (int)C.rb.size() ? C.rb[i + 1] : 4, z);
        }
        const auto mass=posterior.total(art);
        const auto [pnr,pr0,all,post_v,post_g]=mass;
        auto L = [&](int a, int b) { return a == rb && b == rb ? pr0 : lp[std::min(a, b)][std::max(a, b)]; };
        int place = -1;
        if (met) {
            std::array<bool, 4> has{};
            const bool yes = n && (b1 != rb || b2 != rb) && post_v >= 0.5;
            if (yes) has[b1] = has[b2] = true;
            for (int b = 0; b < 4; ++b) has[b] |= born[b] >= (learns ? 0.01 : 0.5);
            has[rb] = false;
            meet->share(self, "called bases", has, [&](const auto& v) {
                meet->alike.count(0);
                auto all = *v[0];
                for (auto* x : v)
                    for (int b = 0; b < 4; ++b) all[b] |= (*x)[b];
                for (auto* x : v) *x = all;
            });
            std::vector<int> al{rb}, ad;
            std::vector<std::string> alt;
            for (int b = 0; b < 4; ++b)
                if (has[b]) {
                    al.push_back(b);
                    alt.push_back(std::string(1, i2b(b)));
                }
            auto number = [&](int b) { return !n ? -1 : yes ? (int)(std::find(al.begin(), al.end(), b) - al.begin()) : 0; };
            for (int b : al) ad.push_back((int)std::count_if(ob.begin(), ob.end(), [&](const auto& x) { return x.first == b; }));
            if (al.size() > 1)
                place = write_common(C, p, std::string(1, i2b(rb)), alt, number(b1), number(b2), ad, n, INT32_MAX, descent,
                                     [&](int a, int b) { return L(al[a], al[b]); });
            std::vector<Ev> list;
            for (size_t k = 1; k < al.size(); ++k) list.push_back({p, 1, alt[k - 1]});
            const auto foreign = lent(C, list);
            for (size_t k = 1; k < al.size() && meet->tumour() == self; ++k) {
                Renewed& r = common[place].grown.emplace_back();
                const int b = al[k];
                if (!(born[b] > 0)) continue;
                r.stands = meet->alike.growth.alike(grid[b].data(), meet->alike.growth.law(ploidy == 1), foreign[k - 1].by, foreign[k - 1].n, foreign[k - 1].by.size(), false);
                std::vector<int> v[2];
                for (int i = 0; i < n; ++i) v[ob[i].first != b].push_back(who[i]);
                r.none = unlikely(1 - born[b]);
                r.ft = feats(C, v[0], {}, v[1], p, 1);
                r.part = parts[b];
            }
            if (!n) return 0;
        }
        if(const int result=posterior.decision(mass,art,sp,altb);result!=1)return result;
        if (hetb && (b1 == rb) != (b2 == rb)) *hetb = b1 == rb ? b2 : b1;
        if (!do_emit) return 1;
        double q = std::min(990.0, -10 / LN10 * (pr0 - all)), gq = std::min(99.0, -10 / LN10 * std::log(std::max(1e-10, 1 - post_g)));
        const bool two = b1 != rb && b2 != rb && b1 != b2;
        const int al = b1 == rb ? b2 : b1;
        std::vector<int> wa, wb, wr;
        for (int i = 0; i < n; ++i) {
            const int x = ob[i].first;
            if (x == rb) wr.push_back(who[i]);
            else if (x == al) wa.push_back(who[i]);
            else if (two && x == b2) wb.push_back(who[i]);
        }
        const std::string R(1, i2b(rb)), X(1, i2b(al)), Y(1, i2b(b2));
        const Feats ft = feats(C, wa, wb, wr, p, 1);
        auto& output=into?*into:calls;
        if (two)
            publish(output,C, p, R, {X, Y}, 1, 2, q, gq, n, ft, phred({L(rb, rb), L(rb, al), L(al, al), L(rb, b2), L(al, b2), L(b2, b2)}), INT32_MAX, place);
        else
            publish(output,C, p, R, {X}, b1 == b2 ? 1 : 0, 1, q, gq, n, ft,
                 ploidy == 1 ? phred({L(rb, rb), L(al, al)}) : phred({L(rb, rb), L(rb, al), L(al, al)}), INT32_MAX, place);
        return 1;
    }
    // read evidence of a call: reads with the first and the second alternative and with the reference; self: how many of the differences of an
    // alternative read belong to the call itself
    Feat feats_of(const ChunkData& C, const std::vector<int>& a1, const std::vector<int>& a2, const std::vector<int>& ref_, int p, double self) const {
        Feat f;
        double a = 0, al = 0, b = 0, bl = 0;
        f.na = (int)a1.size();
        f.na2 = (int)a2.size();
        f.nr = (int)ref_.size();
        const int na = f.na + f.na2;
        int sd[2][3] = {{0, 0, 0}, {0, 0, 0}};
        for (int k = 0; k < 2; ++k)
            for (int i : k ? a2 : a1) {
                const Rd& r = C.rd[i];
                a += std::max(0.0, kf[r.frag] - self);
                al += lf[r.frag];
                f.mqa += r.mapq;
                f.cla += (r.lclip + r.rclip > 5);
                (k ? f.wa2 : f.wa) += r.w;
                int rp;
                const int q = q_ge(r, p, rp), st = q < 0 ? r.rev : r.strand(q);
                ++sd[k][st];
            }
        // where both mates show a base, each strand gets half
        for (int k = 0; k < 2; ++k) {
            const int both = sd[k][2], half = both / 2, odd = both & 1, first = sd[k][0] <= sd[k][1];
            (k ? f.s0_alt2 : f.s0_alt) = sd[k][0] + half + odd * first;
            (k ? f.s1_alt2 : f.s1_alt) = sd[k][1] + half + odd * !first;
        }
        for (int i : ref_) {
            const Rd& r = C.rd[i];
            b += kf[r.frag];
            bl += lf[r.frag];
            f.wr += r.w;
            f.mqr += r.mapq;
        }
        if (na) {
            f.mqa /= na;
            f.cla /= na;
            f.ka = 1000 * a / std::max(1.0, al);
        }
        if (f.nr) {
            f.mqr /= f.nr;
            f.kr = 1000 * b / std::max(1.0, bl);
        }
        const float t = std::max(1e-3f, f.wa + f.wa2 + f.wr);
        f.vaf1 = f.wa / t;
        f.vaf2 = f.wa2 / t;
        f.vaf = f.vaf1 + f.vaf2;
        f.ld = std::log2(std::max(0.5, (double)cova[std::clamp(p - C.wb, 0, (int)cova.size() - 1)]) / md.depth);
        return f;
    }
    Feats feats(const ChunkData& C, const std::vector<int>& a1, const std::vector<int>& a2, const std::vector<int>& ref_, int p, double self) const {
        Feats f{feats_of(C, a1, a2, ref_, p, self), {}};
        for (int m = 0; m < machines() && machines() > 1; ++m) {
            auto mine = [&](const std::vector<int>& v) {
                std::vector<int> x;
                std::copy_if(v.begin(), v.end(), std::back_inserter(x), [&](int i) { return C.rd[i].mc == m; });
                return x;
            };
            f.by.push_back(feats_of(C, mine(a1), mine(a2), mine(ref_), p, self));
        }
        return f;
    }
    // The phase of a neighbourhood is wrong now and then (lost: chance of that here); the unphased likelihood then still holds
    static double phase_mix(double phased, double unphased, double lost) { return lse(phased + std::log1p(-lost), unphased + std::log(lost)); }
    // A place of a tumour lies on the copies of its neighbourhood in one way (1), or in the other (2), or this is not known (0). by: what the reads say of
    // every pair of shares, by way; lost: chance that it is not known
    static void any_way(const double (*by)[Growth::K], bool phased, double lost, double* l) {
        for (int k = 0; k < Growth::K; ++k) l[k] = phased ? phase_mix(lse(by[1][k], by[2][k]) - std::log(2.0), by[0][k], lost) : by[0][k];
    }
    // How likely a read is on the two copies of a person, the chance that it is of the first of them by its phase, and whether it would be one of a foreign copy
    struct Sided {
        double a, b, p;
        bool out;
    };
    // By how much the phase makes a foreign copy likelier. Its reads have those changes beside the place that it has: they look as if all were of the first copy,
    // or all of the second one, or some of this and some of that. A tumour has its two copies in any shares. lost: chance that the phase does not hold here
    double foreign_phase(const std::vector<Sided>& v, double lost) const {
        if (std::none_of(v.begin(), v.end(), [](const Sided& x) { return std::fabs(x.p - 0.5) > 1e-6; })) return 0;
        const bool tum = meet && meet->tumour() == self;
        double one = 0, two = 0, even = 0;
        for (auto& x : v)
            if (x.out) one += std::log(2 * x.p), two += std::log(2 * (1 - x.p)), even += std::log(0.5 * (x.a + x.b));
        std::array<double, 3> all, rest;  // by the way in which the copies lie among those of the neighbourhood, see any_way
        all.fill(NEG);
        rest.fill(NEG);
        for (int i = 0; i < (tum ? Growth::NB : 1); ++i) {
            const double b = tum ? Growth::B[i] : 0.5, w = tum ? std::log(meet->alike.growth.split[i] + 1e-300) : 0;
            if (w < -200) continue;
            for (int way = 0; way < 3; ++way) {
                double x = w, y = w;
                for (auto& r : v) {
                    const double p = way == 0 ? 0.5 : way == 1 ? r.p : 1 - r.p, q = std::log(2 * (p * b * r.a + (1 - p) * (1 - b) * r.b));
                    x += q;
                    if (!r.out) y += q;
                }
                all[way] = lse(all[way], x);
                rest[way] = lse(rest[way], y);
            }
        }
        const double together = lse(lse(one, two), 0) - std::log(3.0) - std::log(2.0);
        return even + phase_mix(lse(rest[1], rest[2]) + together, rest[0], lost) - phase_mix(lse(all[1], all[2]) - std::log(2.0), all[0], lost);
    }
    double turns(const ChunkData& C, const std::vector<int>& cover, int a, int b) const {
        std::vector<int> f;
        for (int i : cover) f.push_back(C.rd[i].frag);
        return ph.lost(std::move(f), ph.block_at(a, b), a, b);
    }

    struct Reg {
        size_t i, j;
        int a, b;
        bool ns, len;
    };  // evidence items [i, j) within bases [a, b); ns: more than isolated substitutions; len: changes of length among them
    std::vector<Reg> regs;
    // The bases at which the reads of a window [a, b) are tied: some way off, and not within a repeat, where they would not show how long it is
    static constexpr int TIE = 25;
    std::array<int, 2> ties(const ChunkData& C, int a, int b, int As, int Ae) const {
        auto in = [&](int p) { return p >= C.wb && p < C.we && C.tr_of[p - C.wb] >= 0; };
        int x = std::max(As, a - TIE), y = std::min(Ae - 1, b - 1 + TIE);
        for (int k = 0; k < 15 && x > As + 1 && in(x); ++k) --x;
        for (int k = 0; k < 15 && y < Ae - 2 && in(y); ++k) ++y;
        return {x, y};
    }
    // true if another region will judge this difference. A window may see beyond its region while it compares whole haplotypes, but it only reports
    // what no other region covers
    bool elsewhere(int own,const Ev& e, int end) const {
        if (own < 0) return false;
        const int m = e.pos + end;
        const bool sub = e.rl && !e.alt.empty();
        int k = (int)(std::upper_bound(regs.begin(), regs.end(), m, [](int x, const Reg& g) { return x < 2 * g.a; }) - regs.begin()) - 1;
        for (int t = k; t >= 0 && t >= k - 1; --t)
            if (t != own && m >= 2 * regs[t].a && m <= 2 * regs[t].b && (sub || regs[t].ns)) return true;
        return false;
    }
    static constexpr int WMAX = 1500;  // longest stretch that is solved as a whole
    // the repeats that wait for the window [a, b); they wait no longer
    std::vector<int> within(const ChunkData& C, int a, int b) {
        std::vector<int> v;
        for (int t : apart)
            if (C.tr[t].s + C.wb >= a - 3 && C.tr[t].e + C.wb <= b + 3) v.push_back(t);
        for (int t : v) apart.erase(t);
        return v;
    }
    // PROBE: only report how far the candidate differences of this window reach (they decide which windows must be solved together). TOGETHER: judge
    // the changes `active` and nothing else, in every combination
    // Discovery precedes region merging. Keep only ordered edits, never
    // alignments or pricing tables. Widening or merging invalidates the
    // whole plan, including its choice of molecules.
    struct Plan {
        struct Proposal { std::vector<Ev> edits; double support; };
        std::vector<Proposal> paths;
        bool ready = false;
    };
    enum Way { SOLVE, PROBE, TOGETHER };
    void window(const ChunkData& C, const std::vector<int>& cover0, int& ca, int& cb, const std::vector<Ev>& active, int ploidy, Way way = SOLVE, Plan* plan = nullptr) {
        calculate(fitters,calls,-1,C,cover0,ca,cb,active,ploidy,way,plan);
    }
    void calculate(Workers& scratch,std::vector<Call>& destination,int region,const ChunkData& C, const std::vector<int>& cover0, int& ca, int& cb, const std::vector<Ev>& active, int ploidy, Way way = SOLVE, Plan* plan = nullptr, std::vector<std::vector<Ev>>* window_copies = nullptr) {
        if (cb - ca > WMAX) return;
        const int pad = 100, MARG = 10;
        int As = std::max(C.wb + 1, ca - pad), Ae = std::min(C.we - 1, cb + pad);
        if (Ae - As < 40) return;
        std::vector<int> cover;
        for (int i : cover0) {
            const Rd& r = C.rd[i];
            if (r.w <= 0) continue;
            if (r.from() < cb + 5 && r.to() > ca - 5) cover.push_back(i);
        }
        // at most 300 reads, and fewer in a long window, but never less than a usual depth
        const size_t most = std::clamp(120000 / (Ae - As), 80, 300);
        // whole molecules in an order that depends on nothing but their content; copies of the same content are told apart by their number, so that
        // no allele is taken or left as a block
        if (cover.size() > most) {
            std::map<int, std::vector<int>> mol;
            for (int i : cover) mol[C.rd[i].frag].push_back(i);
            typedef std::pair<uint64_t, const std::vector<int>*> K;
            std::vector<K> v;
            for (auto& m : mol) {
                uint64_t h = 0;
                for (int i : m.second) h += mix64(C.rd[i].nh);
                v.push_back({h, &m.second});
            }
            auto place = [&](const K& a) {
                std::array<int64_t, 3> t{0, 0, 0};
                for (int i : *a.second) {
                    const Rd& r = C.rd[i];
                    t[0] += r.mapq;
                    t[1] += r.end - r.pos;
                    t[2] += r.pos;
                }
                return t;
            };
            std::sort(v.begin(), v.end(), [&](const K& a, const K& b) { return a.first != b.first ? a.first < b.first : place(a) < place(b); });
            uint64_t last = 0, copy = 0;
            for (auto& x : v) {
                copy = x.first == last ? copy + 1 : 0;
                last = x.first;
                x.first = mix64(x.first + mix64(copy));
            }
            std::sort(v.begin(), v.end(), [](const K& a, const K& b) { return a.first < b.first; });
            cover.clear();
            for (auto& x : v) {
                if (cover.size() >= most) break;
                cover.insert(cover.end(), x.second->begin(), x.second->end());
            }
            std::sort(cover.begin(), cover.end());
        }
        const bool met = meet;
        if (cover.size() < 1 && !met) return;
        int n = (int)cover.size();
        int minw = n <= 12 ? 1 : (n <= 80 ? 2 : 2 + n / 80);
        std::string rs = C.ref.substr(As - C.wb, Ae - As);
        // one past the last position at which difference i of a haplotype could equally be written: along the reference, up to its next difference
        auto evend = [&](const std::vector<Ev>& v, size_t i) {
            const Ev& e = v[i];
            if (e.rl && !e.alt.empty()) return e.pos + e.rl;
            int x = std::max(e.pos + e.rl, right_ext(C.ref, C.wb, e));
            if (i + 1 < v.size()) x = std::max(e.pos + e.rl, std::min(x, v[i + 1].pos));
            return x;
        };
        // indels anywhere in the assembled region stay (the region then grows to cover them); substitutions, and gaps that the reads show no more often
        // than the machine makes them, only next to the resulting core; tracts already solved in closed form are left alone
        // far: how far losses reach that take, wherever they are written, bases at which the reads are tied: only a wider region can judge them
        std::array<int, 2> far{ca, cb};
        std::map<std::vector<Ev>, double> cand;
        cand[{}] = 1e9;
        auto add = [&](std::vector<Ev> v, double sup) {
            std::vector<Ev> k, near;
            int lo = ca, hi = cb;
            for (size_t i = 0; i < v.size(); ++i) {
                const Ev& e = v[i];
                if (e.rl && !e.alt.empty()) continue;
                int t = C.tract_of(e);
                if ((t >= 0 && solved.count(t)) || of_long(e)) continue;
                const int z = evend(v, i);
                if (z < As + 30 || e.pos > Ae - 30) continue;
                if (e.rl && (z - e.rl < As + 30 || e.pos + e.rl > Ae - 30)) {
                    far = {std::min(far[0], z - e.rl), std::max(far[1], e.pos + e.rl)};
                    continue;
                }
                Ev left = e;
                left_norm(C.ref, C.wb, left, C.wb + 1);
                if (slight.count(left)) {
                    near.push_back(e);
                    continue;
                }
                lo = std::min(lo, e.pos);
                hi = std::max(hi, z);
                k.push_back(e);
            }
            for (auto& e : v)
                if (e.rl && !e.alt.empty()) near.push_back(e);
            for (auto& e : near)
                if (e.pos + e.rl >= lo - MARG && e.pos <= hi + MARG) k.push_back(e);
            std::sort(k.begin(), k.end());
            cand[k] += sup;
        };
        // and with every change of length that a slip makes of a substitution, the substitution
        std::map<Ev, std::vector<Ev>> behind;
        std::map<Ev, std::vector<Two>> shows;  // reads of every machine and either strand that show a change of length
        auto propose = [&](const std::vector<Ev>& v, double sup) {
            add(v, sup);
            std::vector<Ev> all = v;
            int n = 0;
            for (size_t i = 0; i < v.size(); ++i) {
                if (v[i].rl && !v[i].alt.empty()) continue;
                auto x = behind.try_emplace(v[i]);
                if (x.second) {
                    Ev e = v[i];
                    left_norm(C.ref, C.wb, e, C.wb + 1);
                    const auto k = shows.find(e);
                    if (k != shows.end())
                        for (auto& h : hidden(C.ref, C.wb, e))
                            if (hides(C, e, h, k->second) > -6) x.first->second.push_back(h.sub);
                }
                for (auto& e : x.first->second) {
                    auto w = v;
                    w[i] = e;
                    add(w, sup);
                }
                if (!x.first->second.empty()) {
                    all[i] = x.first->second[0];
                    ++n;
                }
            }
            if (n > 1) add(all, sup);
        };
        // A repeat that has not changed by its own law is not for a sequence to change that was put together from reads, unless something else has changed
        // there, too. Gains of more than TG units are beyond that law
        auto unmoved = [&](const std::vector<Ev>& v) {
            std::vector<Ev> w;
            for (size_t i = 0; i < v.size(); ++i) {
                bool keep = v[i].rl && !v[i].alt.empty();
                if (!keep) {
                    Ev e = v[i];
                    left_norm(C.ref, C.wb, e, C.wb + 1);
                    const auto j = alike.find(C.tract_of(e));
                    keep = j == alike.end() || (int)e.alt.size() > TG * C.tr[j->first].u;
                    for (size_t k = 0; k < v.size() && !keep; ++k) keep = k != i && v[k].pos <= j->second[1] + 3 && v[k].pos + v[k].rl >= j->second[0] - 3;
                }
                if (keep) w.push_back(v[i]);
            }
            return w;
        };
        std::vector<Hap> H;
        std::vector<Slice> S, twin;
        std::map<std::vector<uint8_t>, int> seen;
        bool priced = false;
        if (plan && plan->ready && !met && way != TOGETHER) {
            for (const auto& p : plan->paths) {
                Hap h;
                if (!build_hap(C, As, Ae, p.edits, h)) throw std::logic_error("Invalid local assembly plan");
                h.sup = p.support;
                seen.emplace(h.b, (int)H.size());
                H.push_back(std::move(h));
            }
        } else {
            std::unordered_map<std::string,std::vector<Ev>> forms;
            auto spelling = [&](const std::string& word) -> const std::vector<Ev>& {
                auto [at,fresh] = forms.try_emplace(word);
                if (fresh) at->second = canon(C, As, Ae, word);
                return at->second;
            };
            if (way == TOGETHER) {
                const auto& sets = together;
                for (auto& v : sets) cand[v] = 2;
                // a length change that can be written on either side of another change may lie on its far side
                for (auto& e : active)
                    if (!(e.rl && !e.alt.empty())) {
                        const int z = evend({e}, 0), by = z - e.pos - e.rl;
                        if (by <= 0 || std::none_of(active.begin(), active.end(), [&](const Ev& f) { return e < f && f.pos < z; })) continue;
                        Ev far{e.pos + by, e.rl, e.alt};
                        if (!e.alt.empty()) std::rotate(far.alt.begin(), far.alt.begin() + by % e.alt.size(), far.alt.end());
                        for (auto v : sets)
                            if (auto it = std::find(v.begin(), v.end(), e); it != v.end()) {
                                *it = far;
                                std::sort(v.begin(), v.end());
                                Hap h;
                                if (!build_hap(C, As, Ae, v, h)) continue;
                                std::string q;
                                for (auto b : h.b) q.push_back(i2b(b));
                                cand.emplace(spelling(q), 1);
                            }
                    }
            } else {
                std::vector<std::string> fr;
                for (int i : cover) {
                    const Rd& r = C.rd[i];
                    if (r.w < 0.5) continue;
                    int rp, q0, q1;
                    if (r.pos <= As) {
                        q0 = q_ge(r, As, rp);
                    } else q0 = r.qb;
                    if (r.end >= Ae) {
                        q1 = q_le(r, Ae - 1, rp) + 1;
                    } else q1 = r.qe;
                    if (q0 < 0 || q1 <= q0) continue;
                    q0 = std::max(q0, r.qb);
                    q1 = std::min(q1, r.qe);
                    std::string cur;
                    for (int k = q0; k < q1; ++k) {
                        if (r.s[k] > 3 || (r.q[k] < 8 && r.q[k] != 0)) {
                            if (cur.size() > 20) fr.push_back(cur);
                            cur.clear();
                        } else cur.push_back(i2b(r.s[k]));
                    }
                    if (cur.size() > 20) fr.push_back(cur);
                }
                // differences of the reads. A length change is counted under its leftmost placement; the read's own sequence is built from its alignment as
                // it stands, for a change may only be moved along the reference, not across another difference of the read
                struct Own {
                    Ev at, key;
                };
                std::map<Ev, int> sup;
                std::vector<std::vector<Own>> own;
                for (int i : cover) {
                    const Rd& r = C.rd[i];
                    std::vector<Own> v;
                    if (r.pos > ca - 2 || r.end < cb + 2) continue;
                    const int lo = std::max(C.wb, ca - MARG), hi = std::min(C.we, cb + MARG);
                    for (size_t k = 0; k < r.m.size(); ++k) {
                        const Blk& b = r.m[k];
                        if (b.r + b.len > lo && b.r < hi)
                            for (int x = std::max(0, lo - b.r); x < b.len && b.r + x < hi; ++x) {
                                int c = r.s[b.q + x];
                                if (c < 4 && r.q[b.q + x] >= 10 && c != C.rb[b.r + x - C.wb]) {
                                    Ev e{b.r + x, 1, std::string(1, i2b(c))};
                                    v.push_back({e, e});
                                }
                            }
                        if (k + 1 < r.m.size()) {
                            const Blk& d = r.m[k + 1];
                            int dl = d.r - (b.r + b.len), il = d.q - (b.q + b.len);
                            if (d.r < ca - MARG || b.r + b.len > cb + MARG || b.r + b.len <= C.wb || d.r >= C.we) continue;
                            auto put = [&](const Ev& e) {
                                Ev l = e;
                                left_norm(C.ref, C.wb, l, C.wb + 1);
                                v.push_back({e, l});
                            };
                            if (il > 0) {
                                Ev e{b.r + b.len, 0, ""};
                                for (int x = 0; x < il; ++x) e.alt.push_back(i2b(r.s[b.q + b.len + x]));
                                if (e.alt.find('N') == std::string::npos) put(e);
                            }
                            if (dl > 0) put({b.r + b.len, dl, ""});
                        }
                    }
                    for (auto& e : v) {
                        sup[e.key]++;
                        if (!(e.key.rl && !e.key.alt.empty())) shows.try_emplace(e.key, lab.size(), Two{0, 0}).first->second[r.mc][r.rev] += 1;
                    }
                    own.push_back(std::move(v));
                }
                for (int k = 21; k <= 91; k += 10) {
                    std::vector<std::string> hs;
                    if (!assemble(rs, fr, k, minw, 48, hs)) continue;
                    double sc = 5;
                    for (auto& h : hs) {
                        propose(unmoved(spelling(h)), sc);
                        sc *= 0.95;
                    }
                    break;
                }
                std::map<Ev, bool> judged;
                auto fits = [&](const Ev& e) {
                    auto x = judged.try_emplace(e, false);
                    if (x.second) x.first->second = plausible(C, e);
                    return x.first->second;
                };
                for (auto& v : own) {
                    std::vector<Ev> at, key;
                    bool len = false;
                    for (auto& e : v)
                        if (sup[e.key] >= minw && fits(e.key)) {
                            at.push_back(e.at);
                            key.push_back(e.key);
                            len |= !(e.at.rl && !e.at.alt.empty());
                        }
                    if (key.empty()) continue;
                    std::sort(key.begin(), key.end());
                    if (key.size() == 1 || !len) {
                        propose(key, 1);
                        continue;
                    }
                    std::string q;
                    int p = As;
                    bool ok = true;
                    for (auto& e : at) {
                        if (e.pos < p || e.pos + e.rl > Ae) {
                            ok = false;
                            break;
                        }
                        q.append(C.ref, p - C.wb, e.pos - p);
                        q += e.alt;
                        p = e.pos + e.rl;
                    }
                    if (!ok) continue;
                    q.append(C.ref, p - C.wb, Ae - p);
                    propose(spelling(q), 1);
                }
                for (auto& kv : sup)
                    if (kv.second >= minw && fits(kv.first)) propose({kv.first}, 0.5);
                for (auto& e : active) add({e}, 0.5);
            }
            // relatives look at the same haplotypes
            if (met)
                meet->share(self, "haplotypes", cand, [](const auto& v) {
                    auto all = *v[0];
                    for (size_t p = 1; p < v.size(); ++p)
                        for (auto& [e, s] : *v[p]) all[e] += s;
                    for (auto* x : v) *x = all;
                });
            // ---- build haplotypes
            std::vector<std::pair<double, const std::vector<Ev>*>> ord;
            for (auto& kv : cand) ord.push_back({-kv.second, &kv.first});
            std::vector<std::pair<double, uint64_t>> tie;
            std::vector<int> ox(ord.size());
            for (size_t x = 0; x < ord.size(); ++x) {
                ox[x] = (int)x;
                tie.push_back({-set_lp(C, *ord[x].second), sym_key(C, *ord[x].second)});
            }
            std::stable_sort(ox.begin(), ox.end(), [&](int a, int b) {
                return ord[a].first != ord[b].first
                           ? ord[a].first < ord[b].first
                           : (std::fabs(tie[a].first - tie[b].first) > 1e-9 ? tie[a].first < tie[b].first : tie[a].second < tie[b].second);
            });
            {
                auto t = ord;
                for (size_t x = 0; x < ox.size(); ++x) ord[x] = t[ox[x]];
            }
            for (auto& o : ord) {
                if (H.size() >= 40) break;
                Hap h;
                if (!build_hap(C, As, Ae, *o.second, h)) continue;
                h.sup = -o.first;
                if (way != TOGETHER && h.ev.size() > 1) {
                    std::string q(h.b.size(), 'N');
                    for (size_t k = 0; k < q.size(); ++k) q[k] = i2b(h.b[k]);
                    const auto& c = spelling(q);
                    if (!(c == h.ev) && set_lp(C, c) >= h.lp - 1e-9) {
                        Hap g;
                        if (build_hap(C, As, Ae, c, g) && g.b == h.b) {
                            g.sup = h.sup;
                            h = std::move(g);
                        }
                    }
                }
                auto it = seen.find(h.b);
                if (it != seen.end()) {
                    if (it->second != 0 && h.lp > H[it->second].lp) {
                        double s = H[it->second].sup;
                        H[it->second] = h;
                        H[it->second].sup = s;
                    }
                    continue;
                }
                seen[h.b] = (int)H.size();
                H.push_back(std::move(h));
            }
            // What two reads or more show from one end to the other, base by base: aligners write one sequence in many ways, and no single change of it may be shown
            // often. Either each of its changes can be more than an error by itself, or the reads show it more often than the machine would make it of the
            // reference, or of what more of them show
            if (way != TOGETHER) {
                const auto tie = ties(C, ca, cb, As, Ae);
                const size_t nm = lab.size();
                std::map<std::vector<uint8_t>, std::vector<double>> whole;  // reads of every machine
                std::vector<double> all(nm, 0.0);
                for (int i : cover) {
                    const Rd& r = C.rd[i];
                    int from, to;
                    const int q0 = q_ge(r, tie[0], from), q1 = q_le(r, tie[1], to);
                    if (q0 < 0 || q1 < q0 || from != tie[0] || to != tie[1]) continue;
                    ++all[r.mc];
                    if (q1 - q0 > WMAX + 2 * pad) continue;  // too long to be weighed
                    std::vector<uint8_t> seq(q1 - q0 + 1);
                    bool bad_b = false;
                    for (int qi = q0; qi <= q1; ++qi) { const uint8_t b = r.s[qi]; if (b > 3) { bad_b = true; break; } seq[qi - q0] = b; }
                    if (bad_b) continue;
                    auto& k = whole[seq];
                    k.resize(nm);
                    ++k[r.mc];
                }
                typedef std::pair<double, const std::vector<Ev>*> By;  // less the number of reads, and the changes
                auto in_order = [](std::vector<By>& v) { std::stable_sort(v.begin(), v.end(), [](const By& x, const By& y) { return x.first < y.first; }); };
                auto sum = [](const std::vector<double>& k) { return std::accumulate(k.begin(), k.end(), 0.0); };
                std::map<std::vector<Ev>, std::vector<double>> sets;
                for (auto& [q, k] : whole) {
                    if (sum(k) < 2) continue;
                    std::string x = C.ref.substr(As - C.wb, tie[0] - As);
                    for (uint8_t b : q) x.push_back(i2b(b));
                    x += C.ref.substr(tie[1] + 1 - C.wb, Ae - tie[1] - 1);
                    auto& n = sets[unmoved(canon(C, As, Ae, x))];
                    n.resize(nm);
                    for (size_t m = 0; m < nm; ++m) n[m] += k[m];
                }
                std::vector<By> often;
                for (auto& [v, k] : sets) often.push_back({-sum(k), &v});
                in_order(often);
                // log-chance of a change in the person, and in a read of every machine
                std::map<Ev, std::vector<double>> odds;
                auto of_change = [&](const Ev& e) -> const std::vector<double>& {
                    auto& v = odds[e];
                    if (v.empty()) {
                        v.push_back(ev_lp(C, e));
                        for (auto* m : lab) v.push_back(std::log(std::clamp(makes(*m, C, e), 1e-6, 0.8)));
                    }
                    return v;
                };
                // log-odds that k reads show the changes x because they are there, on one copy or both, against errors that the machine has made of the changes y
                auto real = [&](const std::vector<Ev>& x, const std::vector<double>& k, const std::vector<Ev>& y) {
                    std::vector<double> l(nm + 1, 0.0);
                    for (auto [a, b] : {std::pair{&x, &y}, std::pair{&y, &x}})
                        for (auto& e : *a)
                            if (std::find(b->begin(), b->end(), e) == b->end())
                                for (size_t m = a == &x ? 0 : 1; m <= nm; ++m) l[m] += of_change(e)[m];
                    double het = 0, hom = 0, any = 0;
                    for (size_t m = 0; m < nm; ++m) {
                        const double p = std::exp(l[m + 1]), rest = all[m] - k[m];
                        het += k[m] * (lse(-l[m + 1], 0) - std::log(2.0)) + rest * std::log(0.5 + 0.5 * p);
                        hom += k[m] * (std::log(0.97) - l[m + 1]) + rest * std::log(0.03 / (1 - p));
                        if (all[m] > 0) any += lbeta(k[m] + 1, rest + 1) - k[m] * l[m + 1] - rest * std::log1p(-p);
                    }
                    return l[0] + std::max(ploidy == 1 ? hom : std::max(het, hom), meet && meet->tumour() == self ? any : NEG) > -6;
                };
                std::map<std::vector<Ev>, double> more;
                for (size_t i = 0; i < often.size() && i < 20; ++i) {
                    const auto& x = *often[i].second;
                    const bool each = std::all_of(x.begin(), x.end(), [&](Ev e) {
                        if (!e.snp()) left_norm(C.ref, C.wb, e, C.wb + 1);
                        return plausible(C, e);
                    });
                    bool good = !x.empty() && (each || real(x, sets[x], {}));
                    for (size_t j = 0; j < i && good && !each; ++j) {
                        const auto& y = *often[j].second;
                        good = std::all_of(x.begin(), x.end(), [&](const Ev& e) { return std::find(y.begin(), y.end(), e) != y.end(); }) || real(x, sets[x], y);
                    }
                    if (good) more[x] = -often[i].first;
                }
                if (met)
                    meet->share(self, "shown", more, [](const auto& v) {
                        auto all = *v[0];
                        for (size_t p = 1; p < v.size(); ++p)
                            for (auto& [x, n] : *v[p]) all[x] += n;
                        for (auto* x : v) *x = all;
                    });
                often.clear();
                for (auto& [v, n] : more) often.push_back({-n, &v});
                in_order(often);
                for (auto& [n, v] : often) {
                    Hap h;
                    if (!build_hap(C, As, Ae, *v, h) || !seen.emplace(h.b, (int)H.size()).second) continue;
                    h.sup = -n;
                    H.push_back(std::move(h));
                }
            }
            if (plan && !met && way == PROBE) {
                plan->ready = true;
                plan->paths.clear();
                for (const auto& h : H) plan->paths.push_back({h.ev, h.sup});
            }
        }
        // in the same order
        auto enlist = [&](const std::vector<std::vector<Ev>>& v) {
            for (auto& e : v) {
                Hap h;
                if (!build_hap(C, As, Ae, e, h)) throw std::logic_error("relatives do not see the same reference");
                if (priced) dress(h);
                if (seen.emplace(h.b, (int)H.size()).second) H.push_back(std::move(h));
            }
        };
        if (met) {
            std::vector<std::vector<Ev>> order;
            for (auto& h : H) order.push_back(h.ev);
            meet->share(self, "order", order, [](const auto& v) {
                for (auto* x : v)
                    if (x != v[0]) *x = *v[0];
            });
            if (self) {
                H.clear();
                seen.clear();
                enlist(order);
            }
        }
        auto reach_core = [&] {
            for (auto& h : H)
                for (size_t i = 0; i < h.ev.size(); ++i) {
                    ca = std::max(As + 30, std::min(ca, h.ev[i].pos));
                    cb = std::min(Ae - 30, std::max(cb, evend(h.ev, i)));
                }
        };
        reach_core();
        if (way == PROBE) {
            if (met)
                meet->share(self, "far", far, [](const auto& v) {
                    std::array<int, 2> all = *v[0];
                    for (auto* x : v) all = {std::min(all[0], (*x)[0]), std::max(all[1], (*x)[1])};
                    for (auto* x : v) *x = all;
                });
            if (far[1] - far[0] <= WMAX) {
                ca = std::min(ca, far[0]);
                cb = std::max(cb, far[1]);
            }
            return;
        }
        if (H.size() < 2) {
            // nothing stands beside the repeats after all
            const auto now = within(C, ca, cb);
            for (int t : now) repeat(C, t, ploidy, true);
            return;
        }
        for (auto& h : H) dress(h);
        priced = true;
        struct PR {
            int a, b;
            double ll, lp;
        };
        std::vector<PR> G;
        std::vector<Descent> gave;           // by pair of haplotypes
        std::vector<Allele2::Cells> cells;   // of a tumour: what its cells can have, by haplotype
        std::array<double, Growth::NU> told{};  // and what that tells about the share that has changed
        std::map<std::array<int, 3>, Shares> tells;  // how likely the reads are for every pair of shares, by what the cells have
        PR best{0, 0, 0, 0};
        int nh = 0, nr = 0;
        std::vector<double> Lm, Y, art;
        std::vector<char> alive;
        // all changes that a haplotype may have, in order, with the log-chance of each; bits: which haplotype has which, longer: which alter the
        // length
        std::vector<Ev> all;
        std::vector<double> alp;
        std::vector<uint64_t> bits, longer_;
        size_t nw = 0;
        auto id = [&](const Ev& e) {
            const auto x = std::lower_bound(all.begin(), all.end(), e);
            return x != all.end() && *x == e ? (int)(x - all.begin()) : -1;
        };
        auto enroll = [&] {
            all.clear();
            for (auto& h : H) all.insert(all.end(), h.ev.begin(), h.ev.end());
            std::sort(all.begin(), all.end());
            all.erase(std::unique(all.begin(), all.end()), all.end());
            nw = all.size() / 64 + 1;
            bits.assign(H.size() * nw, 0);
            longer_.assign(nw, 0);
            alp.clear();
            for (size_t i = 0; i < all.size(); ++i) {
                alp.push_back(ev_lp(C, all[i]));
                if (!all[i].snp()) longer_[i / 64] |= 1ull << i % 64;
            }
            for (size_t h = 0; h < H.size(); ++h)
                for (auto& e : H[h].ev) {
                    const int i = id(e);
                    bits[h * nw + i / 64] |= 1ull << i % 64;
                }
        };
        auto with = [&](int h, int i) { return i >= 0 && (bits[h * nw + i / 64] >> i % 64 & 1); };
        auto has = [&](int h, const Ev& e) { return with(h, id(e)); };
        // one past the last position at which the change could equally be written
        auto reach = [&](const Ev& e) { return e.rl > 0 && !e.alt.empty() ? e.pos + e.rl : std::max(e.pos + e.rl, right_ext(C.ref, C.wb, e)); };
        // A change that no read shows would win if every haplotype with a change that the reads do show had both. The winners are therefore judged
        // again beside themselves without each of their changes, until nothing new comes up
        std::vector<Locus> places;
        double loose_ = 1;
        std::set<int> tried;                                      // haplotypes that have been looked at without each of their changes
        std::map<int, std::vector<std::pair<int, size_t>>> less;  // the last ones of them: without which change, and what number that has
        for (;;) {
            // ---- read slices
            const auto had = S;
            const int nh0 = nh;
            std::vector<double> L0;
            L0.swap(Lm);
            std::map<int, int> fs;
            int wide_ = 0;  // reads that show more than fits into the window
            S.clear();
            twin.clear();
            const auto tie = ties(C, ca, cb, As, Ae);
            for (int i : cover) {
                const Rd& r = C.rd[i];
                Slice s;
                s.ri = i;
                s.al = false;
                s.ar = false;
                s.qs = r.qb;
                s.qe = r.qe;
                s.rl = s.rr = 0;
                if (r.pos <= tie[0]) {
                    int rp;
                    int q = q_ge(r, tie[0], rp);
                    if (q >= r.qb && rp < ca) {
                        s.al = true;
                        s.qs = q;
                        s.rl = rp;
                    }
                }
                if (r.end > tie[1]) {
                    int rp;
                    int q = q_le(r, tie[1], rp);
                    if (q >= 0 && q < r.qe && rp >= cb) {
                        s.ar = true;
                        s.qe = q + 1;
                        s.rr = rp;
                    }
                }
                // bases lost from before the window, or to behind it: more than the window can show
                auto out = [&](int p, bool tied) {
                    int x, y;
                    return !tied && r.pos <= p && r.end > p && q_le(r, p, x) >= 0 && q_ge(r, p, y) >= 0 && x < p && y > p && (x < As || y >= Ae);
                };
                if (out(tie[0], s.al) || out(tie[1], s.ar)) {
                    ++wide_;
                    continue;
                }
                if (s.qe - s.qs < 12) continue;
                // tied to the longest matched block that lies outside the core, at its outer end; if there is none, to the middle of the longest one
                // inside
                if (!s.al && !s.ar) {
                    int bl = -1, bv = 0, in = -1;
                    for (int k = 0; k < (int)r.m.size(); ++k) {
                        const Blk& b = r.m[k];
                        int a = std::max(b.r, As), e = std::min(b.r + b.len, Ae);
                        int left = std::min(e, ca) - a, right = e - std::max(a, cb);
                        if (left > bv) {
                            bv = left;
                            bl = k * 2;
                        }
                        if (right > bv) {
                            bv = right;
                            bl = k * 2 + 1;
                        }
                        if (e - a >= 20 && (in < 0 || b.len > r.m[in].len)) in = k;
                    }
                    if (bl < 0 || bv < 8) {
                        if (in < 0) continue;
                        const Blk& b = r.m[in];
                        s.rl = std::clamp(b.r + b.len / 2, As, Ae - 1);
                        s.rr = b.q + (s.rl - b.r);
                        if (s.rr < r.qb || s.rr >= r.qe) continue;
                    } else {
                        const Blk& b = r.m[bl / 2];
                        if (bl % 2 == 0) {
                            int p = std::max(b.r, As);
                            s.al = true;
                            s.rl = p;
                            s.qs = b.q + (p - b.r);
                            if (s.qs < r.qb) continue;
                        } else {
                            int p = std::min(b.r + b.len, Ae) - 1;
                            s.ar = true;
                            s.rr = p;
                            s.qe = b.q + (p - b.r) + 1;
                            if (s.qe > r.qe) continue;
                        }
                    }
                }
                // a loose end reaches no further than the shortest haplotype does, so that every haplotype is judged on the same bases
                {
                    int l = 1 << 29, t = l;
                    const int at = s.al || !s.ar ? s.rl : s.rr, q = s.al ? s.qs : s.ar ? s.qe - 1 : s.rr;
                    for (auto& h : H) {
                        l = std::min(l, h.r2h[at - As]);
                        t = std::min(t, (int)h.b.size() - h.r2h[at - As]);
                    }
                    if (!s.al) s.qs = std::max(s.qs, q - l);
                    if (!s.ar) s.qe = std::min(s.qe, q + t);
                }
                if (s.qe - s.qs > WMAX + 2 * pad) ++wide_;
                if (s.qe - s.qs < 12 || s.qe - s.qs > WMAX + 2 * pad) continue;
                // of two mates the one is kept that shows more; twin: the other one
                if (r.paired) {
                    auto it = fs.find(r.frag);
                    if (it != fs.end()) {
                        Slice &o = S[it->second], &t = twin[it->second];
                        auto sc = [&](const Slice& z) {
                            const Rd& R = C.rd[z.ri];
                            double x = 0;
                            for (int k = z.qs; k < z.qe; ++k) x += 1 - R.err(k);
                            return R.w * ((z.al ? 1000 : 0) + (z.ar ? 1000 : 0) + x);
                        };
                        const double a = sc(s), b = sc(o);
                        t = s;
                        if (a > b || (a == b && r.nh > C.rd[o.ri].nh)) std::swap(o, t);
                        continue;
                    }
                    fs[r.frag] = (int)S.size();
                }
                S.push_back(s);
                twin.push_back(Slice());
                twin.back().ri = -1;
            }
            nh = (int)H.size();
            nr = (int)S.size();
            // most reads show something that is too long for a window: the few others are no witnesses of what is here
            if (wide_ > nr) {
                if (!met) return;
                S.clear();
                twin.clear();
                nr = 0;
            }
            if (nr < 1 && !met) return;
            enroll();
            const int blk = ph.block_at(ca, cb);
            std::vector<double> pr_(nr);
            bool phd = false;
            for (int r = 0; r < nr; ++r) {
                pr_[r] = ph.p(C.rd[S[r].ri].frag, blk, ca - 2, cb + 2);
                if (std::fabs(pr_[r] - 0.5) > 1e-6) phd = true;
            }
            double& loose = loose_ = 1;  // chance that the phase does not hold here
            if (phd) {
                std::vector<int> f;
                for (auto& x : S) f.push_back(C.rd[x.ri].frag);
                loose = md.misphased(ph.lost(std::move(f), blk, ca - 2, cb + 2));
            }
            // top: log-likelihood of every read on the haplotype that fits it best
            std::vector<double> top(nr);
            Lm.assign(nr * nh, 0.0);
            Y.assign(nr * nh, 0.0);
            int maxd = 0;
            for (auto& h : H) maxd = std::max(maxd, std::abs((int)h.b.size() - (int)H[0].b.size()));
            // what is known from the round before is kept
            for (int again : {1, 0}) {
                const int from = again ? nh0 : 0;
                std::vector<char> set(lab.size(), 0);
                for (int r = 0; r < nr; ++r)
                    if ((r < (int)had.size() && had[r] == S[r]) == again) {
                        std::copy(L0.begin() + r * (again ? nh0 : 0), L0.begin() + (again ? (r + 1) * nh0 : 0), Lm.begin() + r * nh);
                        if (from == nh) continue;
                        const Rd& rd = C.rd[S[r].ri];
                        Fitter& fitter = *scratch[rd.mc];
                        if (!set[rd.mc]) fitter.set(H, from, nh);
                        set[rd.mc] = 1;
                        fitter.fit(rd, S[r], As, 12 + maxd, &Lm[r * nh + from]);
                    }
            }
            // ---- diploid posterior over haplotype pairs. A haplotype whose support looks more like an artefact is withdrawn and the others are judged
            // without it; its pairs keep the share that they have if it is real (lost), and the others have the rest (sure: its logarithm)
            std::vector<PR> lost;
            double tot = NEG, sure = 0;
            best = {0, 0, 0, 0};
            G.clear();
            alive.assign(nh, 1);
            art.assign(nh, NEG);
            const double lrh = std::log(md.r_hom);
            const auto nb = around(ca, cb);
            const auto old = ph.share(ca, cb, blk, md.turn);
            // prior of a pair of haplotypes; na, nz: changes that only the first, only the second has; uneven: do the two differ in length?
            struct Prior {
                double lp = 0;
                int na = 0, nz = 0;
                bool uneven = false;
            };
            std::vector<std::vector<int>> which(nh);
            for (int h = 0; h < nh; ++h)
                for (auto& e : H[h].ev) which[h].push_back(id(e));
            places = loci(C, As, Ae, all, alp, which, nb[0], lrh + nb[1]);
            // A haplotype with many changes in one stretch can have come about at once, by the loss of this stretch and the gain of another one in its place. The
            // log-chance of the likeliest way, and the number of changes that it takes; replaced: is that ever likelier than one change after the other?
            std::vector<std::pair<double, int>> made(nh, {0.0, 0});
            bool replaced = false;
            auto gap = [&](int L) { return L > 0 ? std::log(md.pi_indel / (1 + md.r_hom)) + gap_law(L) : 0.0; };
            for (int h = 0; h < nh; ++h) {
                const auto& v = H[h].ev;
                std::vector<std::pair<double, int>> w(v.size() + 1, {0.0, 0});  // of the first of its changes
                for (size_t j = 0; j < v.size(); ++j) {
                    w[j + 1] = {w[j].first + alp[which[h][j]], w[j].second + 1};
                    int more = (int)v[j].alt.size() - v[j].rl;
                    for (size_t i = j; i-- > 0;) {
                        more += (int)v[i].alt.size() - v[i].rl;
                        const int n = v[j].pos + v[j].rl - v[i].pos;
                        if (const double x = w[i].first + gap(n) + gap(n + more); x > w[j + 1].first) w[j + 1] = {x, w[i].second + 2}, replaced = true;
                    }
                }
                made[h] = w.back();
            }
            auto prior = [&](int a, int b) {
                Prior p;
                const uint64_t *x = &bits[a * nw], *y = &bits[b * nw];
                for (size_t w = 0; w < nw; ++w) {
                    p.na += std::popcount(x[w] & ~y[w]);
                    p.nz += std::popcount(y[w] & ~x[w]);
                    p.uneven |= ((x[w] ^ y[w]) & longer_[w]) != 0;
                }
                for (auto& l : places) p.lp += l.pair[l.at[a] * l.n + l.at[b]];
                if (!replaced) return p;
                // the two have come about each by itself, or the one from the other
                auto alone = [&](int h, double each) { return made[h].first + made[h].second * each; };
                const double once = nb[0], both = lrh + nb[1];
                if (a == b) p.lp = std::max(p.lp, alone(a, both));
                else {
                    double ab = alone(a, both), ba = alone(b, both);
                    for (auto& l : places)
                        if (const int i = l.at[a], j = l.at[b]; i != j) ab += l.by[i * l.n + j] + once, ba += l.by[j * l.n + i] + once;
                    p.lp = std::max({p.lp, alone(a, once) + alone(b, once), ab, ba});
                }
                return p;
            };
            std::vector<Prior> pri((size_t)nh * nh);
            for (int a = 0; a < nh; ++a)
                for (int b = a; b < nh; ++b)
                    if (ploidy == 2 || a == b) pri[(size_t)a * nh + b] = prior(a, b);
            // How well every read fits every haplotype (Y); V: the same by haplotype, vw, vq: weights of the reads, and chance that they come from the
            // first copy. In these three the reads of each machine stand together (part: where they begin), filled up to a multiple of four with reads
            // that say nothing; slot: the place of every read
            const int nm = machines();
            std::vector<int> slot(nr), part(nm + 1, 0);
            for (int m = 0; m < nm; ++m) {
                int k = part[m];
                for (int r = 0; r < nr; ++r)
                    if (C.rd[S[r].ri].mc == m) slot[r] = k++;
                part[m + 1] = part[m] + (k - part[m] + 3) / 4 * 4;
            }
            const int R4 = part[nm];
            std::vector<double> V((size_t)nh * R4 + 1, 1.0), vw(R4 + 1, 0.0), vq(R4 + 1, 0.5);
            for (int r = 0; r < nr; ++r) {
                vw[slot[r]] = C.rd[S[r].ri].w;
                vq[slot[r]] = pr_[r];
            }
            auto weigh = [&] {
                for (int r = 0; r < nr; ++r) {
                    top[r] = NEG;
                    for (int h = 0; h < nh; ++h)
                        if (alive[h]) top[r] = std::max(top[r], Lm[r * nh + h]);
                    const double w = here(C.rd[S[r].ri]);
                    for (int h = 0; h < nh; ++h)
                        V[(size_t)h * R4 + slot[r]] = Y[r * nh + h] = alive[h] ? w * std::exp(Lm[r * nh + h] - top[r]) + (1 - w) : 1e-300;
                }
            };
            const auto kins = by_machine(families(nr, [&](int r) { return C.rd[S[r].ri].fam; }), [&](int r) { return (int)C.rd[S[r].ri].mc; });
            const Loops& K = loops();
            std::vector<std::pair<double, std::pair<int, int>>> line;
            // What the reads of machine m say of a pair of haplotypes: without phase (even), known one way (one) and the other (two); few: what reads of
            // another origin have added to the first
            struct Part {
                double even = 0, one = 0, two = 0, few = 0;
            };
            auto say = [&](int m, int a, int b) {
                const Model& md = *lab[m];
                const int at = part[m];
                Part p;
                if (part[m + 1] == at) return p;
                const bool strays = a && b && alive[0], uneven = pri[(size_t)a * nh + b].uneven;
                auto like = [&](int r) { return std::array<double, 3>{Y[r * nh + a], Y[r * nh + b], C.rd[S[r].ri].w}; };
                const PairSums t = K.pair(&V[(size_t)a * R4 + at], &V[(size_t)b * R4 + at], &V[at], &vw[at], &vq[at], part[m + 1] - at, phd && a != b, strays);
                // how far the reads of the two are out of balance
                auto spread = [&](double k, double n, auto like) { return a == b ? 0 : (uneven ? md.even_gap : md.even).spread(k, n, split(kins[m], like), md.apart); };
                p = {t.even + spread(t.k, t.m, like), t.one, t.two, 0};
                if (a != b && phd && !kins[m].empty()) {
                    p.one += paid(kins[m], like, [&](int r) { return pr_[r]; }, md.apart);
                    p.two += paid(kins[m], like, [&](int r) { return 1 - pr_[r]; }, md.apart);
                }
                if (!strays) return p;
                // A few reads of another origin, showing the reference, may sit on two non-reference copies. They say nothing of the balance of these
                const double few = spread(t.k0, t.m0, [&](int r) {
                    auto l = like(r);
                    if (const double c = Y[r * nh]; c > std::max(l[0], l[1]) * (1 + 1e-9)) l[0] = l[1] = c;
                    return l;
                });
                const double no = std::log1p(-md.phi_hom), yes = std::log(md.phi_hom) + stray(t.few - t.even, t.kr, t.mr, md.b_hom), known = lse(no, yes);
                p.one += known;
                p.two += known;
                p.few = lse(no + p.even, yes + t.even + few) - p.even;
                p.even += p.few;
                return p;
            };
            std::vector<Lost> away;
            // log-likelihood of a pair of haplotypes
            auto fit_pair = [&](int a, int b) {
                const Prior& p = pri[(size_t)a * nh + b];
                double l = 0, t1 = 0, t2 = 0;
                for (int m = 0; m < nm; ++m) {
                    const Part x = say(m, a, b);
                    l += away[m].mix(x.even);
                    t1 += away[m].mix(x.one);
                    t2 += away[m].mix(x.two);
                }
                return a != b && phd ? phase_mix(lse(t1 + urn(old, p.na, p.nz), t2 + urn(old, p.nz, p.na)) - std::log(2.0), l, loose) : l;
            };
            // no pair can be likelier than if every read came from the haplotype that fits it best
            auto most = [&](int a, int b) {
                const int c = alive[0] ? 0 : a;
                if (nm == 1) return K.best(&V[(size_t)a * R4], &V[(size_t)b * R4], &V[(size_t)c * R4], R4);
                double s = 0;
                for (int m = 0; m < nm; ++m) {
                    const int at = part[m];
                    const double x = part[m + 1] > at ? K.best(&V[(size_t)a * R4 + at], &V[(size_t)b * R4 + at], &V[(size_t)c * R4 + at], part[m + 1] - at) : 0;
                    s += away[m].p > 0 ? lse(x, away[m].off) : x;
                }
                return s;
            };
            // The reads of haplotype h as an artefact, on a genome with the haplotypes g1 and g2: log-odds against none, by machine. oth: the one of the two
            // from which h has come; base: gets the log-likelihood of all reads without it, with the prior; parts: the log-chance of it at a
            // place, and what the reads say, by machine
            auto artefact = [&](int h, int g1, int g2, int oth, double* base, std::vector<std::array<double, 2>>* parts = nullptr,
                                std::vector<Allele2::Rival::Look>* looks = nullptr) {
                std::vector<double> odds;
                // [fa, fb): where the differences of this haplotype can be written
                int fa = 1 << 30, fb = -1, nd = 0, gone = 0;
                bool longer = false;
                const Ev* gap = nullptr;
                auto new_ = [&](const Ev& e) { return !has(g1, e) && !has(g2, e); };
                for (auto& e : H[h].ev)
                    if (new_(e)) {
                        longer |= !e.snp();
                        gone += std::max(0, e.rl - (int)e.alt.size());
                        fa = std::min(fa, e.pos);
                        fb = std::max(fb, reach(e));
                        ++nd;
                        if (!e.snp() && (!e.rl || e.alt.empty())) gap = C.tract_of(e) < 0 ? &e : nullptr;
                    }
                if (nd != 1) gap = nullptr;
                const bool twice = g1 == g2;
                double all = twice ? pri[(size_t)g1 * nh + g1].lp : base && alive[g1] && alive[g2] ? fit_pair(g1, g2) + pri[(size_t)g1 * nh + g2].lp : NEG;
                if (fb < 0 || (base && !(all > NEG))) return odds;
                double pe = 0;
                for (auto& l : places) pe += l.by[l.at[oth] * l.n + l.at[h]];
                if (replaced) pe = std::max(pe, made[h].first);
                std::vector<double> bare(nm, 0.0);     // by machine: the other haplotype twice
                std::vector<std::vector<ObsR>> o(nm);  // by machine: an artefact is one of its own
                std::vector<std::vector<Sided>> on(nm);
                for (int r = 0; r < nr; ++r) {
                    const Rd& R = C.rd[S[r].ri];
                    const double y = twice ? Y[r * nh + g1] : 0.5 * (Y[r * nh + g1] + Y[r * nh + g2]), d = std::log(Y[r * nh + h] / y);
                    if (twice) (nm > 1 ? bare[R.mc] : all) += std::log(y);
                    if (looks && phd) on[R.mc].push_back({Y[r * nh + g1], Y[r * nh + g2], pr_[r], d >= 1});
                    if (std::fabs(d) < 1.0) continue;
                    const Model& md = of(R);
                    ObsR z = witness(R, fa, fb, d, longer, gone);
                    // log-chance of the qualities of these bases among errors, relative to all bases
                    if (gap) z.h = d;
                    else if (!longer && d > 0) {
                        double u = 0;
                        for (auto& e : H[h].ev)
                            if (new_(e)) {
                                int rp;
                                const int q = q_ge(R, e.pos, rp);
                                if (q >= 0 && rp == e.pos && R.s[q] == b2i(e.alt[0]) && R.q[q] >= 3) u += std::log(md.eq[R.q[q]] / md.e_mean);
                            }
                        z.h = std::log((here(R) * std::exp(Lm[r * nh + h] - top[r] + u) + 1 - here(R)) / y);
                    }
                    if (const Slice& w = twin[r]; w.ri >= 0 && C.rd[w.ri].from() <= fa && C.rd[w.ri].to() >= fb) {
                        auto fit = [&](int x) { return scratch[C.rd[w.ri].mc]->one(H, x, C.rd[w.ri], w, As, 12 + maxd); };
                        const double u = fit(g2), v = fit(h) - (twice ? u : lse(u, fit(g1)) - std::log(2.0));
                        if (v * d > 0 && std::fabs(v) >= 1) z.dend = std::max(z.dend, witness(C.rd[w.ri], fa, fb, d, longer, gone).dend);
                    }
                    o[R.mc].push_back(z);
                }
                for (int m = 0; m < nm; ++m) {
                    const Model& own = *lab[m];
                    // log-chance of every kind at a place; of several differences at once, one is the artefact
                    std::array<double, NART> law;
                    for (int c = 0; c < NART; ++c)
                        law[c] = gap ? std::log(own.pi_gap[c]) + (c >= 4 ? gap_err(own, *gap) : gap_law(*gap))
                                     : std::log(own.pi_art[c] / 3) + (nd == 1 && !longer ? 0 : pe - std::log(md.pi_snp / 3 / (1 + md.r_hom)));
                    const double hb = !gap && meet && meet->tumour() >= 0 ? meet->alike.hot_both : 0.0;
                    auto by_kind = [&own, law, gap = gap != nullptr, hb](const std::vector<ObsR>& o) {
                        auto t = confined(o, (int)own.span, own.b_stray, gap ? own.b_ghot : own.b_hot, own.apart, own.lend, gap ? own.gside : own.side, nullptr, nullptr, hb);
                        for (int c = 0; c < NART; ++c) t[c] += law[c];
                        return t;
                    };
                    auto any = [](const std::array<double, NART>& t) {
                        double v = NEG;
                        for (double x : t) v = lse(v, x);
                        return v;
                    };
                    const auto kinds = by_kind(o[m]);
                    const double art = any(kinds);
                    // it stands in place of what this machine says of the other haplotypes, lost or not
                    if (twice && nm > 1) all += away[m].mix(bare[m]);
                    double found = 0;
                    if (away[m].p > 0) {
                        const Part y = twice ? Part{bare[m]} : say(m, g1, g2);
                        const double x = y.even - y.few;
                        found = x - away[m].mix(x);
                    }
                    odds.push_back(art + found);
                    if (parts) {
                        // the pair is weighed with reads of another origin on it, which such an artefact makes needless
                        const double rate = any(law), more = found - say(m, g1, g2).few;
                        parts->push_back({rate, art - rate + more});
                        if (looks) {
                            auto& x = looks->emplace_back();
                            x.b_hot = own.b_hot;
                            x.reads = std::move(o[m]);
                            x.phase = phd ? foreign_phase(on[m], loose_) : 0;
                            x.law = [by_kind, more](const std::vector<ObsR>& o) {
                                auto t = by_kind(o);
                                for (double& x : t) x += more;
                                return t;
                            };
                            x.ask();
                        }
                    }
                }
                if (base) *base = all;
                return odds;
            };
            // Relatives judge the pairs of haplotypes together. What else can show a haplotype is weighed if it is in the best changed pair of any of them,
            // and this pair has a chance, until no such pair has another one. A haplotype that this person more likely shows by an artefact than has is
            // withdrawn, as above, for one artefact may hide another; true if that has happened to any of them. G gets the chances after all that all have
            // said
            auto consult = [&] {
                // log-chance that haplotype a has become c in one of the cells: a change at every place where they differ
                const double per = std::log(meet->alike.fresh) - std::log(md.pi_snp / (1 + md.r_hom)), more = std::log(meet->alike.growth.length);
                auto renewed = [&](int a, int c) {
                    double x = 0;
                    for (auto& l : places)
                        if (const int i = l.at[a], j = l.at[c]; i != j) x += l.by[i * l.n + j] + per + (l.len[i] != l.len[j] ? more : 0);
                    return std::max(x, NEG);
                };
                // Of a tumour, the pairs that its healthy cells can have are looked at, and what new haplotypes these can have come to have since
                const int tum = meet->tumour();
                std::map<std::array<int, 3>, double> grown;
                tells.clear();
                std::set<int> fresh;
                if (tum >= 0) {
                    std::vector<std::pair<double, std::array<int, 2>>> healthy;
                    for (auto& x : G)
                        if (x.lp > best.lp - 30) healthy.push_back({-x.lp, {x.a, x.b}});
                    std::sort(healthy.begin(), healthy.end());
                    if (healthy.size() > 12) healthy.resize(12);
                    meet->share(self, "healthy", healthy, [&](const auto& v) {
                        for (auto* x : v) *x = *v[meet->parents[tum][0]];
                    });
                    if (self == tum) {
                        const auto law = meet->alike.growth.law(ploidy == 1);
                        double l[Growth::K], flat = 0;  // flat: without what the phase says
                        auto mixed = [&](int a, int b, int c) {
                            double by[3][Growth::K] = {}, s = NEG;
                            for (int way = 0; way < (phd ? 3 : 1); ++way)
                                for (int m = 0; m < nm; ++m) {
                                    const int at = part[m], R = part[m + 1] - at;
                                    if (!R) continue;
                                    const double* on[3] = {&V[(size_t)a * R4 + at], &V[(size_t)c * R4 + at], &V[(size_t)b * R4 + at]};
                                    std::array<std::vector<double>, 3> v;
                                    for (int z : {0, 1, 2}) {
                                        v[z].assign(on[z], on[z] + R);
                                        for (int r = 0; r < R && way; ++r) v[z][r] *= 2 * ((way == 1) == (z < 2) ? vq[at + r] : 1 - vq[at + r]);
                                    }
                                    double x[Growth::K] = {};
                                    shares(v[0].data(), v[1].data(), v[2].data(), 1, R, x);
                                    if (a && b && c && alive[0]) {  // reads of another origin, as above
                                        double k = 0, all = 0, y[Growth::K] = {};
                                        for (int r = 0; r < R; ++r) {
                                            const double o = V[at + r], t = std::max({on[0][r], on[1][r], on[2][r]}), h = vw[at + r] * (std::max(o, t) * 2 / (o + t) - 1);
                                            all += h;
                                            if (!(o > t * (1 + 1e-9))) continue;
                                            k += h;
                                            for (auto& u : v) u[r] = o;
                                        }
                                        shares(v[0].data(), v[1].data(), v[2].data(), 1, R, y);
                                        const Model& own = *lab[m];
                                        const double no = std::log1p(-own.phi_hom), yes = std::log(own.phi_hom) + stray(0, k, all, own.b_hom);
                                        for (int k = 0; k < Growth::K; ++k) x[k] = lse(no + x[k], yes + y[k]);
                                    }
                                    for (int k = 0; k < Growth::K; ++k) by[way][k] += away[m].mix(x[k]);
                                }
                            any_way(by, phd, loose, l);
                            flat = NEG;
                            for (int k = 0; k < Growth::K; ++k) s = lse(s, l[k] + law[k]), flat = lse(flat, by[0][k] + law[k]);
                            return s;
                        };
                        G.clear();
                        best = {0, 0, 0, NEG};
                        double top = NEG;
                        for (auto& [x, t] : healthy) {
                            const auto [a, b] = t;
                            if (!alive[a] || !alive[b]) continue;
                            double l = a == b && !phd ? 0 : mixed(a, b, a);
                            if (a == b) l += fit_pair(a, a) - (phd ? flat : 0);
                            G.push_back({a, b, l, l + pri[(size_t)a * nh + b].lp});
                            if (G.back().lp > best.lp) best = G.back();
                            top = std::max(top, l - x);
                        }
                        std::sort(G.begin(), G.end(), [](const PR& x, const PR& y) { return x.a != y.a ? x.a < y.a : x.b < y.b; });
                        for (auto& [x, t] : healthy)
                            for (int c = 0; c < nh && nr; ++c)
                                for (int z = 0; z < (t[0] == t[1] ? 1 : 2); ++z) {
                                    const int a = t[z], b = t[1 - z];
                                    if (!alive[a] || !alive[b] || !alive[c] || c == a || c == b) continue;
                                    // No share can make the reads likelier than if each came from the one that fits it best. That the healthy cells have this
                                    // pair may cost less than it seems to: an artefact can show the new haplotype in their reads
                                    double can = renewed(a, c);
                                    for (int r = 0; r < nr; ++r) can += std::log(2 * std::max(pr_[r], 1 - pr_[r]) * std::max({Y[r * nh + a], Y[r * nh + b], Y[r * nh + c]}));
                                    if (can < top - 12) continue;
                                    const double y = grown[{a, b, c}] = mixed(a, b, c);
                                    if (y + renewed(a, c) > top - 12) fresh.insert(c);
                                    std::copy(l, l + Growth::K, tells[{a, b, c}].begin());
                                }
                    }
                }
                // The haplotypes that somebody may have, each by his own reads alone: those of the pairs within e^-50 of the best one. of: their numbers, that
                // of the reference first
                const double full = best.lp;
                std::set<int> may{0};
                std::map<int, const PR*> known;  // the pairs whose reads have been weighed
                for (auto& x : G) {
                    known[x.a * nh + x.b] = &x;
                    if (nr && x.lp > full - 50) may.insert({x.a, x.b});
                }
                auto unite = [&](const char* name, std::set<int>& mine) {
                    meet->share(self, name, mine, [](const auto& v) {
                        auto all = *v[0];
                        for (auto* x : v) all.insert(x->begin(), x->end());
                        for (auto* x : v) *x = all;
                    });
                };
                may.insert(fresh.begin(), fresh.end());
                unite("haplotypes", may);
                const std::vector<int> of(may.begin(), may.end());
                const int n = (int)of.size();
                std::vector<int> nth(nh, -1);
                for (int i = 0; i < n; ++i) nth[of[i]] = i;
                Allele2 A(n, ploidy);
                A.kind = 1;
                std::fill(A.reads.begin(), A.reads.end(), NEG);
                for (int i = 0; i < n; ++i) {
                    for (int j = i; j < n; ++j) {
                        const int pair = of[i] * nh + of[j];
                        if (ploidy == 2 || i == j) A.put(A.prior, i, j, pri[pair].lp);
                        if (const auto x = known.find(pair); x != known.end()) A.put(A.reads, i, j, x->second->ll);
                    }
                    for (int j = 0; j < n; ++j) A.at(A.fresh, i, j) = i == j ? NEG : renewed(of[i], of[j]);
                }
                for (auto& [t, l] : grown)
                    if (nth[t[0]] >= 0 && nth[t[1]] >= 0 && nth[t[2]] >= 0) A.grown[{nth[t[0]], nth[t[1]], nth[t[2]]}] = l;
                std::set<int> some, had;
                // for every one that is looked at, by pair of the reference and of all others of them: log-chance of an artefact at a place, and what the
                // reads say of it, by machine
                std::map<int, std::map<int, std::vector<std::array<double, 2>>>> looks;
                std::map<int, std::map<int, std::vector<Allele2::Rival::Look>>> reads;  // of a tumour, the reads themselves
                do {
                    std::vector<int> base{0};
                    base.insert(base.end(), some.begin(), some.end());
                    for (int h : some) {
                        auto r = std::find_if(A.rivals.begin(), A.rivals.end(), [&](const auto& x) { return x.allele == nth[h]; });
                        if (r == A.rivals.end()) r = A.rivals.insert(r, Allele2::Rival{nth[h]});
                        if (!nr || !alive[h]) continue;
                        auto& on = looks[h];
                        for (size_t i = 0; i < base.size(); ++i)
                            for (size_t j = i; j < base.size(); ++j) {
                                const int a = base[i], b = base[j];
                                const auto x = known.find(a * nh + b);
                                if (a == h || b == h || x == known.end() || on.count(nth[a] * n + nth[b])) continue;
                                double most = x->second->ll + pri[a * nh + b].lp, far[2] = {0, 0};
                                for (int k = 0; k < nr; ++k)
                                    if (const double x = std::log(2 * Y[k * nh + h] / (Y[k * nh + a] + Y[k * nh + b])); x > 0) most += x + (tum >= 0 && phd ? std::log(2.0) : 0);
                                if (most < full - 50) continue;
                                for (auto& l : places)
                                    for (int z : {0, 1}) far[z] += l.by[l.at[z ? b : a] * l.n + l.at[h]];
                                const int p = nth[a] * n + nth[b];
                                artefact(h, a, b, far[0] > far[1] ? a : b, nullptr, &on[p], tum < 0 ? nullptr : &reads[h][p]);
                            }
                        // the rate is that of the likeliest way in which it can come about
                        r->by.clear();
                        for (int m = 0; m < nm; ++m) {
                            auto& y = r->by.emplace_back(Allele2::Rival::One{NEG, std::vector<double>((size_t)n * n, 0.0)});
                            for (auto& [pair, v] : on)
                                if (!v.empty()) y.rate = std::max(y.rate, v[m][0]);
                            for (auto& [pair, v] : on)
                                if (!v.empty()) y.like[pair] = v[m][0] + v[m][1] - y.rate;
                            if (tum < 0) continue;
                            for (auto& [pair, v] : reads[h])
                                if (!v.empty()) y.looks[pair] = v[m];
                        }
                    }
                    had = some;
                    for (auto& r : A.rivals) r.active = 0;
                    relate("window", A);
                    best = {0, 0, 0, NEG};
                    tot = NEG;
                    for (auto& x : G) {
                        x.lp = nth[x.a] < 0 || nth[x.b] < 0 ? NEG : A.at(A.post, nth[x.a], nth[x.b]);
                        tot = lse(tot, x.lp);
                        if (x.lp > best.lp) best = x;
                    }
                    const PR* top = nullptr;
                    for (auto& x : G)
                        if ((x.a || x.b) && x.lp > tot + std::log(0.01) && (!top || x.lp > top->lp)) top = &x;
                    if (top && nr)
                        for (int h : {top->a, top->b})
                            if (h) some.insert(h);
                    for (auto& x : A.cells)
                        if (x.c > 0 && x.l > std::log(0.01)) some.insert(of[x.c]);
                    unite("doubts", some);
                } while (had != some);
                gave.assign((size_t)nh * nh, {});
                for (int i = 0; i < n; ++i)
                    for (int j = 0; j < n; ++j) gave[(size_t)of[i] * nh + of[j]] = {A.at(A.turn, i, j), A.at(A.born, i, j)};
                std::map<int, std::array<double, 2>> doubt;  // how likely an artefact shows a haplotype, and how likely it is there
                for (auto& r : A.rivals) {
                    const int h = of[r.allele];
                    double real = 0;
                    for (auto& x : G)
                        if (x.a == h || x.b == h) real += std::exp(x.lp - tot);
                    for (auto& x : A.cells)
                        if (x.c == r.allele) real += std::exp(x.l);
                    if (nr && alive[h]) doubt[h] = {r.active, real};
                }
                // a tumour and the healthy cells withdraw it together: an artefact of the place is asked of the reads of both
                if (tum >= 0)
                    meet->share(self, "doubt", doubt, [](const auto& v) {
                        auto all = *v[0];
                        for (auto* x : v)
                            for (auto& [h, y] : *x)
                                for (int k : {0, 1}) all[h][k] = std::max(all[h][k], y[k]);
                        for (auto* x : v) *x = all;
                    });
                std::set<int> out;
                for (auto& [h, x] : doubt)
                    if (x[0] > x[1]) out.insert(h);
                cells.clear();
                for (auto& x : A.cells) cells.push_back({of[x.a], of[x.b], x.c < 0 ? -1 : of[x.c], x.l});
                told.fill(0);
                for (auto& x : cells)
                    if (const auto y = tells.find({x.a, x.b, x.c}); y != tells.end())
                        Growth::count(y->second.data(), meet->alike.growth.law(ploidy == 1), std::exp(x.l), nullptr, &told);
                double left = 0;
                for (auto& x : G)
                    if (out.count(x.a) || out.count(x.b)) lost.push_back({x.a, x.b, x.ll, sure + x.lp - tot});
                    else left += std::exp(x.lp - tot);
                bool any = !out.empty();
                meet->share(self, "withdrawn", any, [&](const auto& v) {
                    meet->alike.count(1);
                    bool all = false;
                    for (auto* x : v) all |= *x;
                    for (auto* x : v) *x = all;
                });
                if (any) {
                    for (int h : out) alive[h] = 0;
                    sure += std::log(std::max(left, 1e-300));
                }
                return any;
            };
            for (int round = 0; round < nh + 1; ++round) {
                weigh();
                away = losses(
                    [&](int m) {
                        std::vector<int> v;
                        for (int r = 0; r < nr; ++r)
                            if (C.rd[S[r].ri].mc == m) v.push_back(S[r].ri);
                        return mapping(C, v, [](int i) { return i; });
                    },
                    [&](int m) {
                        double v = NEG;
                        for (int h = 0; h < nh; ++h)
                            if (alive[h])
                                for (int o : {0, h})
                                    if (alive[o] && (o == h || h)) {
                                        const Part x = say(m, o, h);
                                        v = lse(v, x.even + pri[(size_t)o * nh + h].lp);
                                    }
                        return v;
                    });
                G.clear();
                tot = NEG;
                // Pairs are taken in the order of what they can reach at most, and those that stay a factor of 10^-104 behind the best one, which no
                // quality can tell, are left out
                line.clear();
                for (int a = 0; a < nh; ++a)
                    if (alive[a])
                        for (int b = a; b < nh; ++b)
                            if (alive[b] && (ploidy == 2 || a == b)) {
                                const Prior& p = pri[(size_t)a * nh + b];
                                line.push_back({p.lp + (p.na + p.nz + 2) * 0.6931471805599453 + most(a, b), {a, b}});
                            }
                std::sort(line.begin(), line.end(),
                          [](const auto& x, const auto& y) { return x.first != y.first ? x.first > y.first : x.second < y.second; });
                double ahead = NEG;
                for (auto& x : line) {
                    if (x.first < ahead - 240) break;
                    const auto [a, b] = x.second;
                    const double l = fit_pair(a, b), p = l + pri[(size_t)a * nh + b].lp;
                    G.push_back({a, b, l, p});
                    ahead = std::max(ahead, p);
                }
                std::sort(G.begin(), G.end(), [](const PR& x, const PR& y) { return x.a != y.a ? x.a < y.a : x.b < y.b; });
                for (auto& x : G) tot = lse(tot, x.lp);
                size_t mi = 0;
                for (size_t i = 1; i < G.size(); ++i)
                    if (G[i].lp > G[mi].lp) mi = i;
                best = G[mi];
                bool killed = false;
                if (met) {
                    killed = consult();
                    if (!killed) break;
                    continue;
                }
                for (int t = 0; t < (best.a == best.b ? 1 : 2) && !killed; ++t) {
                    const int h = t ? best.b : best.a, oth = best.a == best.b ? 0 : (t ? best.a : best.b);
                    if (h == 0) continue;
                    // The reads of this haplotype may be an artefact, on a genome that has the other one twice, or, where that one is not the reference,
                    // beside the reference
                    art[h] = NEG;
                    for (int k = 0; k < (oth ? 2 : 1); ++k) {
                        double base;
                        const auto odds = artefact(h, k ? 0 : oth, oth, oth, &base);
                        if (!odds.empty()) art[h] = lse(art[h], base + any_of(odds));
                    }
                    double ph = NEG;
                    for (auto& x : G)
                        if (x.a == h || x.b == h) ph = lse(ph, x.lp);
                    if (art[h] > ph) {
                        alive[h] = 0;
                        killed = true;
                        for (auto& x : G)
                            if (x.a == h || x.b == h)
                                lost.push_back({x.a, x.b, x.ll, sure + x.lp - ph - std::log1p(std::exp(std::min(art[h] - ph, 700.0)))});
                        sure -= std::log1p(std::exp(ph - art[h]));
                    }
                }
                if (!killed) break;
            }
            for (auto& x : G) x.lp += sure - tot;
            for (double& x : art) x += sure - tot;
            if (!lost.empty()) {
                G.insert(G.end(), lost.begin(), lost.end());
                for (auto& x : G)
                    if (x.lp > best.lp + sure - tot) best = {x.a, x.b, x.ll, x.lp - sure + tot};
            }
            if (!alive[best.a] || !alive[best.b]) {
                alive[best.a] = alive[best.b] = 1;
                weigh();
            }
            std::set<int> won{best.a, best.b};
            for (auto& x : cells)
                if (x.c >= 0 && x.l > std::log(0.01)) won.insert(x.c);
            if (!met && best.a == 0 && best.b == 0) return;
            // what is looked at next: winners that are better without several of their changes, without all of these; if there is none, the new winners without
            // each of their changes
            std::pair<std::set<std::vector<Ev>>, std::set<int>> next;
            auto without = [&](const std::vector<Ev>& ev, auto gone) {
                std::vector<Ev> v;
                for (size_t i = 0; i < ev.size(); ++i)
                    if (!gone(i)) v.push_back(ev[i]);
                return v;
            };
            if (nr) {
                std::vector<std::array<double, 2>> worth(nh, {NEG, NEG});  // the best answer that every haplotype is part of
                for (auto& x : G)
                    for (int h : {x.a, x.b}) worth[h][0] = std::max(worth[h][0], x.lp);
                for (auto& x : cells)
                    if (x.c >= 0) worth[x.c][1] = std::max(worth[x.c][1], x.l);
                for (auto& [h, one] : less) {
                    std::set<size_t> gone;
                    for (auto& [g, i] : one)
                        if ((worth[g][0] > worth[h][0] && worth[h][0] > NEG) || (worth[g][1] > worth[h][1] && worth[h][1] > NEG)) gone.insert(i);
                    if (gone.size() < 2) continue;
                    auto v = without(H[h].ev, [&](size_t i) { return gone.count(i) > 0; });
                    Hap g;
                    if (build_hap(C, As, Ae, v, g) && !seen.count(g.b)) next.first.insert(std::move(v));
                }
                for (int h : won)
                    if (H[h].ev.size() > 1 && !tried.count(h)) next.second.insert(h);
            }
            if (met)
                meet->share(self, "next", next, [](const auto& v) {
                    auto all = *v[0];
                    for (auto* x : v) all.first.insert(x->first.begin(), x->first.end()), all.second.insert(x->second.begin(), x->second.end());
                    for (auto* x : v) *x = all;
                });
            less.clear();
            enlist({next.first.begin(), next.first.end()});
            if ((int)H.size() == nh)
                for (int h : next.second) {
                    tried.insert(h);
                    for (size_t i = 0; i < H[h].ev.size(); ++i) {
                        const int n = (int)H.size();
                        enlist({without(H[h].ev, [&](size_t k) { return k == i; })});
                        if ((int)H.size() > n) less[h].push_back({n, i});
                    }
                }
            if ((int)H.size() == nh) break;
            reach_core();
        }
        // ---- marginal genotype of every event in the winning pair
        std::set<Ev> evs(H[best.a].ev.begin(), H[best.a].ev.end());
        evs.insert(H[best.b].ev.begin(), H[best.b].ev.end());
        if (!nr) evs.clear();
        struct Out {
            Ev e;
            int gt;
            bool ha, hb;
            double q, gq, ar;
        };
        std::vector<Out> outs;
        // allele number of a haplotype with respect to one difference, or two that exclude each other; posterior of every genotype, summed over the
        // haplotype pairs that show it; reads that clearly show each allele
        auto allele = [&](int h, int e, int f) { return with(h, e) ? 1 : with(h, f) ? 2 : 0; };
        // ar: artefacts that look like the difference
        auto likes = [&](const Ev& e, const Ev* f, double ar) {
            const int i = id(e), j = f ? id(*f) : -1;
            std::vector<double> l(f ? 6 : 3, NEG);
            for (auto& x : G) {
                int u = allele(x.a, i, j), v = allele(x.b, i, j);
                if (u > v) std::swap(u, v);
                double& y = l[v * (v + 1) / 2 + u];
                y = lse(y, x.lp);
            }
            l[0] = lse(l[0], ar);
            if (ploidy == 1) l = {l[0], l[2]};
            return phred(l);
        };
        // does a read lie over a change, or stop at it?
        auto over = [&](const Slice& x, int a, int b) {
            const Rd& R = C.rd[x.ri];
            return R.from() < std::max(b, a + 1) && R.to() > a;
        };
        auto depth = [&](int a, int b) {
            int n = 0;
            for (auto& x : S) n += over(x, a, b);
            return n;
        };
        // The reads of either allele, by their fit to the two haplotypes of the answer and to the reference. What is written counts those over the
        // change; the test for foreign copies takes in those that tell by another change of the window
        auto reads = [&](const Ev& e, const Ev* f, int h) {
            const int i = id(e), j = f ? id(*f) : -1, end = std::max(reach(e), f ? reach(*f) : 0), mid = (e.pos + reach(e)) / 2;
            std::vector<int> v[3], u[3];
            double self = 0;
            for (auto& z : H[h].ev) self += z.snp();
            for (int r = 0; r < nr; ++r) {
                double m[3] = {0, 0, 0};
                for (int x : {0, best.a, best.b}) {
                    double& y = m[allele(x, i, j)];
                    y = std::max(y, Y[r * nh + x]);
                }
                for (int k = 0; k < 3; ++k)
                    if (m[k] > 3 * std::max(m[(k + 1) % 3], m[(k + 2) % 3])) {
                        v[k].push_back(S[r].ri);
                        if (over(S[r], e.pos, end)) u[k].push_back(S[r].ri);
                    }
            }
            Feats t = feats(C, v[1], v[2], v[0], mid, self);
            t.count(feats(C, u[1], u[2], u[0], mid, self));
            return t;
        };
        for (auto& e : evs) {
            double g[3] = {NEG, NEG, NEG};
            const int ie = id(e);
            for (auto& x : G) {
                const int c = with(x.a, ie) + with(x.b, ie);
                g[c] = lse(g[c], x.lp);
            }
            int gt = (has(best.a, e) ? 1 : 0) + (has(best.b, e) ? 1 : 0);
            double ar = has(best.a, e) ? art[best.a] : art[best.b];
            if (gt == 2 && best.a != best.b) ar = NEG;
            double nul = lse(g[0], ar), all = lse(nul, lse(g[1], g[2]));
            double pv = 1 - std::exp(nul - all), pg = std::exp(g[gt] - all);
            if (pv < 0.5) continue;
            {
                const auto& w = H[has(best.a, e) ? best.a : best.b].ev;
                if (elsewhere(region,e, evend(w, std::find(w.begin(), w.end(), e) - w.begin()))) continue;
            }
            outs.push_back({e, gt, has(best.a, e), has(best.b, e), std::min(990.0, -10 / LN10 * (nul - all)),
                            std::min(99.0, -10 / LN10 * std::log(std::max(1e-10, 1 - pg))), ar});
        }
        if (way == SOLVE && region >= 0 && window_copies) {
            auto& on = *window_copies;
            on.assign(2, {});
            for (auto& o : outs) {
                if (o.ha) on[0].push_back(o.e);
                if (o.hb) on[1].push_back(o.e);
            }
            if (on[0] == on[1]) on.pop_back();
        }
        auto successor = [&](const Out& o) {
            int stop = INT32_MAX;
            auto visit = [&](int h) {
                const auto& edits = H[h].ev;
                auto at = std::find(edits.begin(), edits.end(), o.e);
                if (at != edits.end() && ++at != edits.end()) stop = std::min(stop, at->pos);
            };
            if (o.ha) visit(best.a);
            if (o.hb) visit(best.b);
            return stop;
        };
        // ---- VCF representation: length changes include the base before them, or the one behind them at the start of a contig; same-anchor alleles
        // merged
        struct V {
            int pos;
            std::string r, a;
            const Out* o;
            Ev e;
            int place;
        };
        auto written = [&](const Ev& e, const Out* own) {
            V v;
            v.o = own;
            v.e = e;
            v.place = -1;
            if (e.rl > 0 && !e.alt.empty()) {
                v.pos = e.pos;
                v.r = C.ref.substr(e.pos - C.wb, e.rl);
                v.a = e.alt;
            } else {
                const int o = e.pos - C.wb;
                const bool left = o > 0;
                const std::string an(1, C.ref[left ? o - 1 : e.rl]), x = C.ref.substr(o, e.rl);
                v.pos = e.pos - left;
                v.r = left ? an + x : x + an;
                v.a = left ? an + e.alt : e.alt + an;
            }
            return v;
        };
        auto in_order = [](const V& a, const V& b) { return a.pos != b.pos ? a.pos < b.pos : a.r.size() < b.r.size(); };
        // changes that are written at one place as alternatives of each other; returns their alleles, that of the reference first
        auto alternatives = [&](const V& a, const V& b) { return a.pos == b.pos && (b.e.pos < reach(a.e) || b.e.pos == a.e.pos); };
        auto alleles = [&](const V* v, int n) {
            const int p0 = v[0].pos;
            int p1 = p0;
            for (int i = 0; i < n; ++i) p1 = std::max(p1, v[i].pos + (int)v[i].r.size());
            std::vector<std::string> x{C.ref.substr(p0 - C.wb, p1 - p0)};
            for (int i = 0; i < n; ++i) x.push_back(x[0].substr(0, v[i].pos - p0) + v[i].a + x[0].substr(v[i].pos - p0 + v[i].r.size()));
            while (std::all_of(x.begin(), x.end(), [&](const std::string& y) { return y.size() > 1 && y.back() == x[0].back(); }))
                for (auto& y : x) y.pop_back();
            return x;
        };
        std::vector<V> vs;
        for (auto& o : outs) vs.push_back(written(o.e, &o));
        std::sort(vs.begin(), vs.end(), in_order);
        if (met && meet->tumour() >= 0) {
            // how long the repeats of this window are in the cells of the tumour, each measured along the copies of the healthy cells
            const int tum = meet->tumour();
            for (int t : within(C, ca, cb)) {
                const Tract& T = C.tr[t];
                std::array<int, 2> pair{best.a, best.b};
                meet->share(self, "copies", pair, [&](const auto& v) {
                    for (auto* x : v) *x = *v[meet->parents[tum][0]];
                });
                Copies K;
                if (T.s + C.wb < As + 12 || T.e + C.wb > Ae - 12 || !copies_of(C, T, H[pair[0]], H[pair[1]], As, K)) continue;
                // haplotypes on which some reads of both persons fit better than on either copy
                std::map<int, int> others;
                for (int r = 0; r < nr; ++r) {
                    const double* l = &Lm[r * nh];
                    const int h = (int)(std::max_element(l, l + nh) - l);
                    if (l[h] > std::max(l[pair[0]], l[pair[1]]) + 1) ++others[h];
                }
                meet->share(self, "others", others, [](const auto& v) {
                    auto all = *v[0];
                    for (size_t i = 1; i < v.size(); ++i)
                        for (auto& [h, n] : *v[i]) all[h] += n;
                    for (auto* x : v) *x = all;
                });
                for (auto& [h, n] : others)
                    if (n > 1) beside(C, T, H[h], As, K);
                const auto Qs = loci_along(C, T, K, S, twin, As, ca, cb, loose_);
                int no = 0;
                for (auto& Q : Qs) no += (int)Q.o.size();
                const auto shown = shown_to_all(Qs);
                TR r;
                std::vector<Told> told_;
                if (no && self != tum) r = score_locs(lab, gp, Qs, ploidy, &shown, &told_);
                const auto fresh = new_lengths(C, T, Qs, r, told_, ploidy, true);
                struct News {
                    Ev e;
                    int c;
                };
                std::vector<News> news;
                for (auto& [c, g] : fresh) {
                    if (g.chance < (meet->alike.growth.learning ? 0.01 : 0.5)) continue;
                    const Hap &h = *K.on[g.side], y = stretched(h, K.at[g.side], K.bases(g.side, T, c));
                    std::vector<Ev> whole;
                    auto v = renewal(C.ref, C.wb, As, Ae, h.ev, h.b, y.b, &whole);
                    whole.insert(whole.end(), v.begin(), v.end());
                    std::string z;
                    for (uint8_t b : y.b) z.push_back(i2b(b));
                    if (auto w = canon(C, As, Ae, z); way_cost(whole) > way_cost(w) + 1e-6) v = std::move(w);
                    for (auto& e : v)
                        if (!has(pair[0], e) && !has(pair[1], e)) news.push_back({e, c});
                }
                meet->share(self, "new lengths", news, [&](const auto& v) {
                    for (auto* x : v)
                        if (x != v[tum]) *x = *v[tum];
                });
                const auto fits = plain(lab, C, T, Qs);
                for (auto& x : news) {
                    int n = 0, all_ = 0;
                    for (size_t m = 0; m < Qs.size(); ++m)
                        for (auto& o : Qs[m].o)
                            if (!o.cens) {
                                const double l = fits(m, o, x.c);
                                ++all_;
                                n += l > fits(m, o, r.s1) && l > fits(m, o, r.s2);
                            }
                    const V v = written(x.e, nullptr);
                    const int g = no ? 0 : -1;
                    const int at = write_common(C, v.pos, v.r, {v.a}, g, g, {all_ - n, n}, no, INT32_MAX, {}, [](int a, int b) { return a || b ? NEG : 0.0; });
                    if (self == tum) common[at].grown.push_back(fresh.at(x.c).r);
                }
            }
        }
        if (met) {
            // every relative writes the changes that any of them has
            struct Seen {
                int next = INT32_MAX;  // the next change on a copy that has it
                std::set<int> on;      // the haplotypes that have it, although they are written otherwise
            };
            std::map<Ev, Seen> any;
            for (auto& o : outs) any[o.e].next = successor(o);
            // Of a tumour: chance that some of its cells have a change that the healthy ones have not, the likeliest haplotype with it, and all of them. A
            // haplotype is written as the reference with its changes, or as that on which it arose with new ones, whichever has less that is new
            struct Born {
                double chance = 0, most = NEG;
                int h = -1;
                std::array<int, 3> cell{};  // the pair of the healthy cells and the haplotype
                std::set<int> on;
            };
            std::map<Ev, Born> born;
            for (auto& x : cells)
                if (x.c >= 0)
                    for (auto& l : places) {
                        const int i = l.at[x.a], j = l.at[x.c];
                        if (i == j) continue;
                        if (slipped(C, l, i, j)) continue;
                        auto fresh = renewal(C.ref, C.wb, l.lo, l.hi, l.has[i], l.seq[i], l.seq[j]);
                        // the lengths of repeats are judged by their own law
                        if (!std::erase_if(fresh, [&](const Ev& e) { return judged.count(C.tract_of(e)) > 0; })) {
                            std::vector<Ev> other;
                            for (auto& e : l.has[j])
                                if (std::find(l.has[i].begin(), l.has[i].end(), e) == l.has[i].end()) other.push_back(e);
                            if (way_cost(fresh) > way_cost(other) + 1e-6) fresh = std::move(other);
                        }
                        for (auto& e : fresh) {
                            if (has(x.a, e) || has(x.b, e) || judged.count(C.tract_of(e))) continue;
                            auto& y = born[e];
                            y.chance += std::exp(x.l);
                            if (x.l > y.most) y.most = x.l, y.h = x.c, y.cell = {x.a, x.b, x.c};
                            y.on.insert(x.c);
                        }
                    }
            for (auto& [e, y] : born) {
                int next = INT32_MAX;
                for (auto& x : H[y.h].ev)
                    if (x.pos > e.pos) next = std::min(next, x.pos);
                if (elsewhere(region, e, std::max(e.pos + e.rl, std::min(reach(e), next)))) continue;
                if (y.chance >= (meet->alike.growth.learning ? 0.01 : 0.5)) {
                    auto& z = any.try_emplace(e, Seen{next, {}}).first->second;
                    z.on.insert(y.on.begin(), y.on.end());
                }
            }
            // the reads that show a new change best, on the haplotype h, and those that show the others best
            auto looks_ = [&](const Ev& e, double sure, int h) {
                Renewed z;
                z.none = unlikely(1 - sure);
                const int i = id(e);
                const auto& on = born.at(e).on;
                std::vector<int> v[2];
                double self = 0;
                for (auto& x : H[h].ev) self += x.snp();
                for (int r = 0; r < nr; ++r) {
                    double m[2] = {0, 0};
                    for (auto& x : cells)
                        if (x.l > -5)
                            for (int k : {x.a, x.b, x.c})
                                if (k >= 0) {
                                    double& y = m[!with(k, i) && !on.count(k)];
                                    y = std::max(y, Y[r * nh + k]);
                                }
                    for (int k : {0, 1})
                        if (m[k] > 3 * m[!k]) v[k].push_back(S[r].ri);
                }
                z.ft = feats(C, v[0], {}, v[1], (e.pos + reach(e)) / 2, self);
                const double all = std::accumulate(told.begin(), told.end(), 1e-300);
                for (int k = 0; k < Growth::NU; ++k) z.part[k] = told[k] / all;
                return z;
            };
            meet->share(self, "called changes", any, [&](const auto& v) {
                auto all = *v[0];
                for (auto* x : v)
                    for (auto& [e, y] : *x) {
                        auto& z = all[e];
                        z.next = std::min(z.next, y.next);
                        z.on.insert(y.on.begin(), y.on.end());
                    }
                for (auto* x : v) *x = all;
            });
            std::vector<V> u;
            for (auto& x : any) u.push_back(written(x.first, nullptr));
            std::sort(u.begin(), u.end(), in_order);
            // How much likelier every read of the healthy cells is on a haplotype with a new change than on the two that these cells have, and how many reads of
            // the tumour there are. Each is taken at its word, also where the aligner trusts it least: it may tell of a foreign copy
            struct Fits {
                const std::map<Ev, Born>* born;
                std::map<Ev, Lent>* out;
                std::function<void(const Ev&, const std::array<int, 3>&, Lent&, bool)> tell;
            };
            std::map<Ev, Lent> shown;
            Fits mine{&born, &shown, [&](const Ev& e, const std::array<int, 3>& cell, Lent& x, bool healthy) {
                                for (int r = 0; r < nr; ++r) {
                                    if (!over(S[r], e.pos, reach(e))) continue;
                                    const double *l = &Lm[r * nh], w = 1 - of(C.rd[S[r].ri]).eps_map, t = std::max({l[cell[0]], l[cell[1]], l[cell[2]]});
                                    auto fit = [&](int h) { return w * std::exp(l[h] - t) + 1 - w; };
                                    if (healthy) x.by.push_back(2 * fit(cell[2]) / (fit(cell[0]) + fit(cell[1])));
                                    else ++x.n;
                                }
                            }};
            meet->share(self, "how they fit", mine, [&](const auto& v) {
                const int t = meet->tumour();
                if (t < 0) return;
                for (auto& [e, y] : *v[t]->born)
                    if (y.chance > 1e-9) {
                        auto& x = (*v[t]->out)[e];
                        v[t]->tell(e, y.cell, x, false);
                        v[meet->parents[t][0]]->tell(e, y.cell, x, true);
                    }
            });
            for (size_t i = 0, j; i < u.size(); i = j) {
                for (j = i + 1; j < u.size() && std::any_of(u.begin() + i, u.begin() + j, [&](const V& x) { return alternatives(x, u[j]); }); ++j) {}
                const int k = (int)(j - i);
                std::vector<int> of(nh, 0);  // the allele of every haplotype
                std::vector<double> l((k + 1) * (k + 1), NEG);
                int stop = INT32_MAX, end = 0;
                for (int x = 0; x < k; ++x) {
                    const Ev& e = u[i + x].e;
                    const int n = id(e);
                    for (int h = 0; h < nh; ++h)
                        if (!of[h] && (with(h, n) || any[e].on.count(h))) of[h] = x + 1;
                    stop = std::min(stop, any[e].next);
                    end = std::max(end, reach(e));
                }
                for (auto& x : G) {
                    double& y = l[std::min(of[x.a], of[x.b]) * (k + 1) + std::max(of[x.a], of[x.b])];
                    y = lse(y, x.lp);
                }
                auto has = [&](int h) {
                    if (!nr) return -1;
                    return of[h] && std::any_of(outs.begin(), outs.end(), [&](const Out& o) { return o.e == u[i + of[h] - 1].e; }) ? of[h] : 0;
                };
                std::vector<int> ad(k + 1, 0);
                std::vector<double> m(k + 1);
                for (int r = 0; r < nr; ++r) {
                    std::fill(m.begin(), m.end(), 0.0);
                    for (int h = 0; h < nh; ++h)
                        if (alive[h]) m[of[h]] = std::max(m[of[h]], Y[r * nh + h]);
                    const int x = (int)(std::max_element(m.begin(), m.end()) - m.begin());
                    if (over(S[r], u[i].e.pos, end) && std::all_of(m.begin(), m.end(), [&](const double& y) { return &y == &m[x] || m[x] > 3 * y; })) ++ad[x];
                }
                auto x = alleles(&u[i], k);
                const int place = write_common(C, u[i].pos, x[0], {x.begin() + 1, x.end()}, has(best.a), has(best.b), ad, depth(u[i].e.pos, end), stop,
                                               gave[(size_t)best.a * nh + best.b], [&](int a, int b) { return l[a * (k + 1) + b]; });
                for (int y = 0; y < k && meet->tumour() == self; ++y) {
                    const auto b = born.find(u[i + y].e);
                    common[place].grown.push_back(b == born.end() ? Renewed() : looks_(b->first, b->second.chance, b->second.h));
                    if (b != born.end())
                        if (const auto t = tells.find(b->second.cell); t != tells.end()) {
                            const Lent& x = shown[b->first];
                            common[place].grown.back().stands = meet->alike.growth.alike(t->second.data(), meet->alike.growth.law(ploidy == 1), x.by, x.n, x.by.size(), false);
                        }
                }
                for (auto& v : vs)
                    for (size_t y = i; y < j; ++y)
                        if (v.e == u[y].e) v.place = place;
            }
        }
        for (size_t i = 0; i < vs.size(); ++i) {
            // two overlapping changes written at the same place, one on each copy: one record with two alternatives, as certain to be variable as the
            // surer of them and as certain of its genotype as the other
            if (i + 1 < vs.size() && alternatives(vs[i], vs[i + 1]) && vs[i].o->gt == 1 && vs[i + 1].o->gt == 1 && vs[i].o->ha != vs[i + 1].o->ha) {
                const auto x = alleles(&vs[i], 2);
                const Ev &e = vs[i].e, &f = vs[i + 1].e;
                publish(destination,C, vs[i].pos, x[0], {x[1], x[2]}, 1, 2, std::max(vs[i].o->q, vs[i + 1].o->q), std::min(vs[i].o->gq, vs[i + 1].o->gq),
                     depth(e.pos, std::max(reach(e), reach(f))), reads(e, &f, best.a), likes(e, &f, NEG),
                     std::min(successor(*vs[i].o), successor(*vs[i + 1].o)), vs[i].place);
                ++i;
                continue;
            }
            const Out& o = *vs[i].o;
            publish(destination,C, vs[i].pos, vs[i].r, {vs[i].a}, o.gt == 2 || ploidy == 1 ? 1 : 0, 1, o.q, o.gq, depth(o.e.pos, reach(o.e)),
                 reads(o.e, nullptr, o.ha ? best.a : best.b), likes(o.e, nullptr, o.ar), successor(o), vs[i].place);
        }
    }

    struct Lone {
        int a, b, unit;
    };
    std::vector<Lone> lone;  // very long repeats of the current chunk
    // is it a length change of one of them?
    bool of_long(const Ev& e) const {
        for (auto& g : lone)
            if (e.pos >= g.a && e.pos + e.rl <= g.b && 2 * std::abs((int)e.alt.size() - e.rl) >= g.unit) return true;
        return false;
    }
    // the changed lengths of a genotype: one, or two that differ
    static std::array<int, 2> changes(const TR& r) { return {r.s1 ? r.s1 : r.s2, r.s1 && r.s2 && r.s1 != r.s2 ? r.s2 : 0}; }
    // Writes the genotype r of the repeat [s, e) of the chunk, whose unit has u bases. v: reads that show the reference and either change; n: number
    // of reads
    void write_repeat(const ChunkData& C, int s, int e, int u, const TR& r, const std::vector<int> (&v)[3], int n, int ploidy, int place = -1) {
        const double q = std::min(990.0, -10 / LN10 * r.l0), gq = std::min(99.0, -10 / LN10 * std::log(std::max(1e-10, 1 - r.post)));
        const auto a = changes(r);
        const Feats ft = feats(C, v[1], v[2], v[0], C.wb + (s + e) / 2, 0);
        const auto x = a[1] ? lengths(C, s, u, {0, a[0], a[1]}) : lengths(C, s, u, {0, a[0]});
        if (x.empty()) return;
        const int at = C.wb + s - (s > 0);
        if (a[1])
            emit(C, at, x[0], {x[1], x[2]}, 1, 2, q, gq, n, ft,
                 phred({r.lp(0, 0), r.lp(0, a[0]), r.lp(a[0], a[0]), r.lp(0, a[1]), r.lp(a[0], a[1]), r.lp(a[1], a[1])}), INT32_MAX, place);
        else
            emit(C, at, x[0], {x[1]}, r.s1 == r.s2 ? 1 : 0, 1, q, gq, n, ft,
                 ploidy == 1 ? phred({r.lp(0, 0), r.lp(a[0], a[0])}) : phred({r.lp(0, 0), r.lp(0, a[0]), r.lp(a[0], a[0])}), INT32_MAX, place);
    }
    // the repeat at s of the chunk, whose unit has u bases, changed by each number of units in k, as VCF writes it: with the base before it, or behind the
    // removed copies at the start of a contig; empty if there is no such base
    static std::vector<std::string> lengths(const ChunkData& C, int s, int u, const std::vector<int>& k) {
        const bool left = s > 0;
        const int mn = *std::min_element(k.begin(), k.end());
        if (!left && s - mn * u >= (int)C.ref.size()) return {};
        const std::string an(1, C.ref[left ? s - 1 : -mn * u]), un = C.ref.substr(s, u);
        std::vector<std::string> v;
        for (int x : k) {
            std::string z;
            for (int i = mn; i < x; ++i) z += un;
            v.push_back(left ? an + z : z + an);
        }
        return v;
    }
    // lengths of the branches copy A, copy B and common of the family tree at a place
    std::array<double, 3> branches(int a, int b) const {
        const auto nb = around(a, b);
        const auto z = ph.share(a, b, ph.block_at(a, b), md.turn);
        const double h = gp.mu[0] * std::exp(nb[0]) / (z[0] + z[1]);
        return {h * z[0], h * z[1], gp.mu[1] * std::exp(nb[1])};
    }
    // The length of a repeat [a, b) that is too long to be solved as sequence. A change can be written, and is found, anywhere in it; every read that
    // spans it shows a sum of changes, in steps of its unit. u: a multiple of the unit
    void long_repeat(const ChunkData& C, int a, int b, int u, int ploidy) {
        // the changes found may all be of several units
        for (int p = 1; 2 * p <= u; ++p)
            if (u % p == 0 && std::equal(C.ref.begin() + (a - C.wb), C.ref.begin() + (b - C.wb - p), C.ref.begin() + (a - C.wb + p))) u = p;
        const int s = a - C.wb, left = s > 0;
        if (!here(C, a - left)) return;
        const int lo = std::max(C.wb, a - 5), hi = std::min(C.we, b + 5), blk = ph.block_at(a, b);
        std::vector<TO> o;
        const auto cv = C.covering(a - 5, b + 5);
        for (int i : cv) {
            const Rd& r = C.rd[i];
            if (r.w <= 0 || r.from() > lo || r.to() < hi) continue;
            int x = 0;
            for (size_t k = 1; k < r.m.size(); ++k) {
                const auto &p = r.m[k - 1], &n = r.m[k];
                const int g = (n.q - p.q - p.len) - (n.r - p.r - p.len);
                if (p.r + p.len >= lo && n.r <= hi && 2 * std::abs(g) >= u) x += g;
            }
            TO t{};
            t.d = (int)std::lround(x / (double)u);
            t.st = r.rev;
            t.p = ph.p(r.frag, blk, a - 2, b + 2);
            t.w = here(r);
            t.ri = i;
            o.push_back(t);
        }
        if (o.empty()) return;
        const TR r = score_long(gp, o, (b - a) / u, ploidy, branches(a, b), md.misphased(turns(C, cv, a - 2, b + 2)));
        if ((!r.s1 && !r.s2) || r.pv < 0.5) return;
        const auto c = changes(r);
        std::vector<int> v[3];
        for (auto& x : o) {
            const int g = std::abs(x.d), g1 = std::abs(x.d - c[0]), g2 = std::abs(x.d - c[1]);
            v[c[1] && g2 < std::min(g, g1) ? 2 : g1 < g].push_back(x.ri);
        }
        write_repeat(C, s, b - C.wb, u, r, v, (int)o.size(), ploidy);
    }

    // the same by machine
    std::vector<TLoc> loci_of(const ChunkData& C, const Tract& T, const std::vector<int>& cover) const {
        std::vector<TLoc> v;
        for (int m = 0; m < machines(); ++m) v.push_back(locus(C, T, cover, m));
        return v;
    }
    // what the reads of machine m say about the length of a repeat
    TLoc locus(const ChunkData& C, const Tract& T, const std::vector<int>& cover, int m = 0) const {
        const int a = T.s + C.wb, b = T.e + C.wb;
        TLoc L;
        L.u = T.u;
        L.base = unit_code(C.rb.data(), T);
        L.cp = std::min((T.e - T.s) / T.u, KC - 1);
        L.cx = C.flanks(T);
        L.br = branches(a, b);
        L.turns = turns(C, cover, a - 2, b + 2);
        L.lost = lab[m]->misphased(L.turns);
        if (machines() == 1) tract_obs(C, md, &ph, T, cover, L.o);
        else {
            std::vector<int> mine;
            std::copy_if(cover.begin(), cover.end(), std::back_inserter(mine), [&](int i) { return C.rd[i].mc == m; });
            tract_obs(C, *lab[m], &ph, T, mine, L.o);
            std::vector<int> v;
            for (auto& x : L.o) v.push_back(x.ri);
            L.mq = (uint8_t)mapping(C, v, [](int i) { return i; });
        }
        return L;
    }
    // A repeat on the two copies that the healthy cells of a tumour's person have of a window, and what else its reads show there. bases: of a repeat of the
    // copy i that differs from the reference by d units
    struct Copies {
        std::vector<const Hap*> on;
        std::vector<Tract> at;           // the repeat on each; without a base: it is there no more
        std::vector<int> d, rest, side;  // by how many units each differs from the reference, what is left over, and the copy that it is (-1: neither)
        int n = 1;                       // number of copies of the healthy cells that differ in more than the length of the repeat
        int bases(int i, const Tract& T, int d) const { return T.e - T.s + rest[i] + d * T.u; }
        void add(const Hap& h, const Tract& T, const Tract& X, int units, int copy) {
            on.push_back(&h);
            at.push_back(X);
            d.push_back(units);
            rest.push_back((X.e - X.s) - (T.e - T.s) - units * T.u);
            side.push_back(copy);
        }
    };
    bool copies_of(const ChunkData& C, const Tract& T, const Hap& a, const Hap& b, int As, Copies& K) const {
        for (auto* h : {&a, &b}) {
            const Tract X = tract_on(C, *h, T, As);
            const int x = (X.e - X.s) - (T.e - T.s), r = ((x % T.u) + T.u) % T.u;
            if (X.e == X.s) return false;
            K.add(*h, T, X, (x - r) / T.u, (int)K.on.size());
        }
        K.n = &a != &b && stretched(a, K.at[0], K.bases(0, T, 0)).b != stretched(b, K.at[1], K.bases(1, T, 0)).b ? 2 : 1;
        return true;
    }
    // Another haplotype that the reads show. If it is as long as a copy, bases have changed there but not the length: one that has changed at the end of a
    // repeat is no loss of a unit. If not, reads of it say nothing of the length. One that looks like a copy with another length is that copy
    void beside(const ChunkData& C, const Tract& T, const Hap& h, int As, Copies& K) const {
        const int n = T.e - T.s;
        // around the repeat, and as far as those go that lie next to it
        int a = T.s - 12, b = T.e + 12;
        C.tracts_at(a, b, [&](int i) { a = std::min(a, C.tr[i].s - 1), b = std::max(b, C.tr[i].e + 1); });
        a = std::max(a + C.wb - As, 0);
        b = std::min(b + C.wb - As, (int)h.r2h.size() - 1);
        auto there = [&](const Hap& g) { return std::vector<uint8_t>(g.b.begin() + g.r2h[a], g.b.begin() + g.r2h[b]); };
        const Tract X = tract_on(C, h, T, As);
        const auto x = there(h);
        int side = -1, least = 1 << 30;
        for (int z : {0, 1}) {
            const auto y = there(*K.on[z]);
            if (x == y || (X.e > X.s && there(stretched(h, X, n)) == there(stretched(*K.on[z], K.at[z], n)))) return;
            if (x.size() != y.size()) continue;
            int k = 0;
            for (size_t i = 0; i < x.size(); ++i) k += x[i] != y[i];
            if (k < least) least = k, side = z;
        }
        K.add(h, T, side < 0 ? Tract{0, 0, T.u} : X, side < 0 ? 0 : K.d[side], side);
    }
    // What the reads of a window show of a repeat, by machine: every read is laid along both copies, with every length that the repeat can have, and along
    // what else there is; what it shows is the length on which it fits best. p: chance that it is of the first copy by all else that it shows. twin: the other
    // read of a molecule
    // [ca, cb): the window; lost: chance that the phase of its neighbourhood does not hold
    std::vector<TLoc> loci_along(const ChunkData& C, const Tract& T, const Copies& K, const std::vector<Slice>& S, const std::vector<Slice>& twin, int As, int ca,
                                 int cb, double lost) {
        const int gs = T.s + C.wb, ge = T.e + C.wb, L = T.e - T.s, u = T.u, blk = ph.block_at(ca, cb);
        int lo = std::min(K.d[0], K.d[1]), hi = std::max(K.d[0], K.d[1]);
        for (auto* v : {&S, &twin})
            for (auto& z : *v) {
                if (z.ri < 0) continue;
                int a, b;
                const int qa = q_le(C.rd[z.ri], gs - 1, a), qb = q_ge(C.rd[z.ri], ge, b);
                if (qa < 0 || qb < 0) continue;
                const double d = (double)((qb - qa) - (b - a)) / u;
                lo = std::min(lo, (int)std::floor(std::max(d, -1e3)));
                hi = std::max(hi, (int)std::ceil(std::min(d, 1e3)));
            }
        std::array<int, 2> range{lo, hi};
        meet->share(self, "range", range, [](const auto& v) {
            auto all = *v[0];
            for (auto* x : v) all = {std::min(all[0], (*x)[0]), std::max(all[1], (*x)[1])};
            for (auto* x : v) *x = all;
        });
        lo = range[0], hi = range[1];
        lo = std::clamp(lo - 1, -std::min(TG, L / u), TG);
        hi = std::clamp(hi + 1, lo, TG);
        const int nk = hi - lo + 1;
        std::vector<Hap> V;
        // by what is laid out: the copy, where its lengths begin among V, how many there are, the shortest first, and which it has itself
        struct Lengths {
            int copy, at, n, own;
        };
        std::vector<Lengths> ways;
        for (int i = 0; i < (int)K.on.size(); ++i) {
            if (i == 1 && K.n < 2) continue;
            const bool all = K.at[i].e > K.at[i].s;
            ways.push_back({K.side[i] < 0 || K.n > 1 ? K.side[i] : 0, (int)V.size(), all ? nk : 1, K.d[i] - lo});
            if (!all) V.push_back(*K.on[i]);
            for (int d = lo; d <= hi && all; ++d) V.push_back(stretched(*K.on[i], K.at[i], std::max(0, K.bases(i, T, d))));
        }
        int far = 0;
        for (auto& h : V) far = std::max(far, std::abs((int)h.b.size() - (int)h.r2h.size() + 1));
        std::vector<TLoc> Q;
        std::vector<double> l(V.size());
        for (int m = 0; m < machines(); ++m) {
            const Model& md = *lab[m];
            TLoc& Z = Q.emplace_back();
            Z.u = T.u;
            Z.base = unit_code(C.rb.data(), T);
            Z.cp = std::min(L / u, KC - 1);
            Z.cx = C.flanks(T);
            Z.br = branches(gs, ge);
            Z.turns = 0;
            Z.lost = lost;
            ruler(m).set(V, 0, (int)V.size());
            auto show = [&](Slice z, TO& t) {
                if (z.ri < 0 || (!z.al && !z.ar)) return false;
                const Rd& r = C.rd[z.ri];
                int left = 1 << 29, right = left;
                const int at = z.al ? z.rl : z.rr, q = z.al ? z.qs : z.qe - 1;
                for (auto& h : V) {
                    left = std::min(left, h.r2h[at - As]);
                    right = std::min(right, (int)h.b.size() - h.r2h[at - As]);
                }
                if (!z.al) z.qs = std::max(z.qs, q - left);
                if (!z.ar) z.qe = std::min(z.qe, q + right);
                if (z.qe - z.qs < 12) return false;
                ruler(m).fit(r, z, As, 12 + far, l.data());
                // the best length on either copy, and on neither; where two fit alike the one that has not changed counts
                double top[3] = {NEG, NEG, NEG};
                std::array<int, 2> best[3] = {};
                for (int i = 0; i < (int)ways.size(); ++i)
                    for (int k = 0; k < ways[i].n; ++k) {
                        const int c = ways[i].copy < 0 ? 2 : ways[i].copy;
                        const int far = ways[i].n > 1 ? std::abs(k - ways[i].own) : 0;
                        if (const double x = l[ways[i].at + k] - 1e-4 * far; x > top[c]) top[c] = x, best[c] = {i, k};
                    }
                const int side = top[1] > top[0];
                if (top[2] > top[side] + 1) return false;
                const auto [i, k] = best[side];
                const Lengths& w = ways[i];
                // where the read ends inside of the repeat, all greater lengths fit alike
                int first = k;
                while (first > 0 && l[w.at + first - 1] > top[side] - 3) --first;
                t.cens = w.n > 1 && l[w.at + w.n - 1] > top[side] - 3 && first < w.n - 1;
                if (t.cens && !first) return false;
                t.d = lo + (t.cens ? first : w.n > 1 ? k : w.own);
                t.p = K.n < 2 ? 0.5 : std::clamp(sigm(top[0] - top[1]), 1e-4, 1 - 1e-4);
                t.by = ph.p(r.frag, blk, ca - 2, cb + 2);
                int a, b, n = 0;
                double e = 0;
                const int qa = q_le(r, gs - 1, a), qb = q_ge(r, ge, b);
                auto add = [&](int q) {
                    if (q < r.qb || q >= r.qe) return;
                    e += r.q[q] < 3 ? 0.05 : md.eq[r.q[q]];
                    ++n;
                };
                for (int k = 0; k < std::min(L, 60); ++k) {
                    if (qa >= 0) add(qa + 1 + k);
                    if (qb >= 0) add(qb - 1 - k);
                }
                t.me = (float)(n ? e / n : 0.01);
                t.qb = md.qbin(t.me);
                t.cls = slip_class(T.u, Z.base, r.rev);
                t.st = r.rev;
                t.w = std::min<double>(r.w, 1 - md.eps_map);
                t.ri = z.ri;
                return true;
            };
            std::vector<int> v;
            for (size_t i = 0; i < S.size(); ++i) {
                if (C.rd[S[i].ri].mc != m) continue;
                TO a{}, b{};
                const bool x = show(S[i], a), y = (!x || a.cens) && show(twin[i], b);
                if (!x && !y) continue;
                Z.o.push_back(!x || (y && (!b.cens || b.d > a.d)) ? b : a);
                v.push_back(Z.o.back().ri);
            }
            Z.mq = (uint8_t)mapping(C, v, [](int i) { return i; });
        }
        return Q;
    }
    // The law of a repeat knows errors of one strand and places that err more often than others. Changes that only show near the ends of reads, in copies
    // of one molecule or in reads that align only in part are artefacts of a repeat as well as of any other place: their log-odds, len: bases of the
    // change
    static std::array<double, 3> confined_repeat(const Model& md, const std::vector<ObsR>& o, int len) {
        const auto cf = confined(o, (int)md.span, md.b_stray, md.b_ghot, md.apart, md.lend, md.gside);
        std::array<double, 3> v;
        for (int c : {1, 2, 3}) v[c - 1] = cf[c] + std::log(md.pi_gap[c]) + std::log(0.5) - 1.6 * std::log((double)std::max(1, len)) - std::log(2.286);
        return v;
    }
    // What the relatives say of the length of a repeat changes the answer r; returns what they add to the log-odds of it against two unchanged copies
    double relate_repeat(const ChunkData& C, const Tract& T, const std::array<double, 3>& br, TR& r, const std::vector<Told>& told, int ploidy,
                         Descent& descent) {
        const int pc = pair_class(T.u, unit_code(C.rb.data(), T)), cp = std::min((T.e - T.s) / T.u, KC - 1);
        const Branches tree(gp, pc, cp, br, ploidy);
        const bool read = !r.t.empty();
        if (!read) {
            r.t.assign(TS * TS, NEG);
            for (int a = -std::min(cp, TG); a <= TG; ++a)
                for (int b = -std::min(cp, TG); b <= TG; ++b)
                    if (const double p = tree.pair(a, b); p > 0) r.t[(a + TG) * TS + b + TG] = std::log(p);
        }
        // lengths that the reads of one of them leave possible, the unchanged one first
        std::set<int> some{0};
        if (read) {
            double top = NEG;
            for (double x : r.t) top = std::max(top, x);
            for (int a = -TG; a <= TG; ++a)
                for (int b = a; b <= TG; ++b)
                    if (r.lp(a, b) > top - 30) some.insert({a, b});
        }
        meet->share(self, "lengths", some, [](const auto& v) {
            auto all = *v[0];
            for (auto* x : v) all.insert(x->begin(), x->end());
            for (auto* x : v) *x = all;
        });
        std::vector<int> len{0};
        for (int k : some)
            if (k) len.push_back(k);
        const int n = (int)len.size();
        Allele2 A(n, ploidy);
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j) {
                const double p = i == j ? tree.pair(len[i], len[i]) : tree.pair(len[i], len[j]) + tree.pair(len[j], len[i]), l = r.lp(len[i], len[j]);
                A.at(A.prior, i, j) = p > 0 ? std::log(p) : NEG;
                A.at(A.reads, i, j) = p > 0 && l > NEG ? l - std::log(p) : NEG;
                if (i != j && cp + std::min(len[i], len[j]) >= 0)
                    A.at(A.fresh, i, j) = unit_lp(pc, std::min(KC - 1, cp + len[i]), len[j] - len[i]) - std::log(gp.mu[0]) + std::log(meet->alike.fresh);
            }
        const double base = A.prior[0];
        for (double& x : A.prior)
            if (x > NEG) x -= base;
        if (told.size() == 1 && !told[0].by.empty()) {
            A.law = &md.pair[pc][cp];
            A.by = told[0].by;
            A.at_.resize((size_t)n * n);
            for (int i = 0; i < n; ++i)
                for (int j = 0; j < n; ++j) {
                    const int x = (len[i] + TG) * TS + len[j] + TG, y = (len[j] + TG) * TS + len[i] + TG;
                    A.at_[(size_t)i * n + j] = told[0].at[r.t[x] >= r.t[y] ? x : y];
                }
        }
        relate("repeat", A);
        std::vector<double> t(TS * TS, NEG);
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                if (const double k = A.at(A.kin, i, j); k > NEG) {
                    const int at = (len[i] + TG) * TS + len[j] + TG;
                    if (r.t[at] > NEG) t[at] = r.t[at] + k;
                }
        r.t.swap(t);
        r.settle();
        const auto at = [&](int k) { return (int)(std::find(len.begin(), len.end(), k) - len.begin()); };
        descent = {A.at(A.turn, at(r.s1), at(r.s2)), A.at(A.born, at(r.s1), at(r.s2))};
        return A.at(A.kin, at(r.s1), at(r.s2)) - A.kin[0];
    }
    // What the healthy cells of a tumour's person show of a repeat: how likely every pair of lengths is, how well their reads fit every effect of the place for
    // each of them, and what every read shows
    struct Healthy {
        std::vector<double> t;
        std::vector<Told> told;
        std::vector<TLoc> q;
        std::vector<const Model*> lab;
    };
    // What the cells of a tumour have at a repeat: the pair of lengths of the healthy cells, and a new one or none (NONE). The reads of both persons slip
    // alike at a place, in a share of the repeats: there, the healthy ones tell how often every slip is made. Q: what each machine has read of the tumour;
    // sides: do the reads of both persons tell of the same two copies from which of them they are?
    static constexpr int NONE = 1 << 20;
    // Chance that a read comes from the first of the two copies. p: by what it shows of the place, if that tells the two apart (sides); by: by its phase, if the
    // place lies on the copies of its neighbourhood in this way, see any_way
    static double first_copy(double p, double by, bool sides, int way) {
        const double x = sides ? p : 0.5, y = !way ? 0.5 : way == 1 ? by : 1 - by;
        return x * y / (x * y + (1 - x) * (1 - y));
    }
    std::vector<Allele2::Cells> renewed_repeat(const ChunkData& C, const Tract& T, const std::vector<TLoc>& Q, const Healthy& H, int ploidy, bool sides) const {
        const int pc = pair_class(T.u, unit_code(C.rb.data(), T)), cp = std::min((T.e - T.s) / T.u, KC - 1), nm = machines();
        const Growth& g = meet->alike.growth;
        // reads that show the same, and are of one kind
        struct Kind {
            int m, d, qb, cls, st, cens;
            float w, p, by;  // p, by: chance that they are of the first copy, see first_copy
            auto operator<=>(const Kind&) const = default;
        };
        std::map<Kind, int> kinds;
        std::array<double, TS> count{};
        bool phased = false;
        auto rounded = [](double p) { return (float)sigm(std::round(2 * std::clamp(std::log(p / (1 - p)), -9.0, 9.0)) / 2); };
        for (int m = 0; m < nm; ++m)
            for (auto& x : Q[m].o) {
                ++kinds[{m, x.d, x.qb, x.cls, x.st, x.cens, (float)x.w, sides ? rounded(x.p) : 0.5f, rounded(x.by)}];
                phased |= std::fabs(x.by - 0.5) > 1e-6;
                if (!x.cens && std::abs(x.d) <= TG) count[x.d + TG] += x.w;
            }
        // pairs of lengths of the healthy cells
        struct Pair {
            int a, b;
            double l;
        };
        std::vector<Pair> pairs;
        double top = NEG;
        for (int a = -TG; a <= TG; ++a)
            for (int b = sides ? -TG : a; b <= TG; ++b) {
                const double x = H.t[(a + TG) * TS + b + TG], y = H.t[(b + TG) * TS + a + TG], l = a == b || sides ? x : lse(x, y);
                if (l > NEG / 2) pairs.push_back({a, b, l}), top = std::max(top, l);
            }
        std::erase_if(pairs, [&](const Pair& x) { return x.l < top - 12; });
        std::vector<Allele2::Cells> out;
        constexpr int LQ = (NSH + 3) / 4 * 4;
        // effects of the place on either strand, by machine
        std::vector<std::array<std::array<double, LQ>, 2>> ve(nm);
        for (int m = 0; m < nm; ++m)
            for (int z = 0; z < 2; ++z) {
                const double cm = lab[m]->context(Q[m].u, Q[m].base, Q[m].cp, Q[m].cx.data(), z);
                for (int q = 0; q < LQ; ++q) ve[m][z][q] = q < NSH ? std::exp(-cm - SHN[q]) : 1.0;
            }
        int mid = 0;
        for (int q = 0; q < NSH; ++q)
            if (std::fabs(SHN[q]) < std::fabs(SHN[mid])) mid = q;
        const auto law = g.law(ploidy == 1);
        const bool same = nm == 1 && H.lab.size() == 1 && !H.told.empty() && !H.told[0].by.empty();
        std::vector<std::vector<std::array<int, 4>>> can(pairs.size());  // new lengths that may matter, by pair: from, beside, to, and which copy has changed
        for (size_t turn = 0; turn < 2 * pairs.size(); ++turn) {
            const bool rough = turn < pairs.size();  // first a rough look at all of them, then the pairs once more if there is anything to be seen
            const size_t at = turn % pairs.size();
            const Pair& pr = pairs[at];
            // how often the reads of the healthy cells slip by every number of units, if they have this pair of lengths; by strand
            std::array<std::array<double, TS>, 2> slips{};
            std::array<double, 2> all{};
            const Told::Strands* fit = nullptr;
            if (same) {
                for (const int k : {H.told[0].at[(pr.a + TG) * TS + pr.b + TG], H.told[0].at[(pr.b + TG) * TS + pr.a + TG]})
                    if (k >= 0 && !fit) fit = &H.told[0].by[k];
                const Model& md = *H.lab[0];
                for (auto& o : H.q[0].o)
                    if (!o.cens && std::abs(o.d) <= TG) {
                        const double at = sides ? o.p : 0.5, x = at * kern(md, o.cls, cp + pr.a, NQB / 2, o.d - pr.a),
                                     y = (1 - at) * kern(md, o.cls, cp + pr.b, NQB / 2, o.d - pr.b), p = x / (x + y);
                        if (std::abs(o.d - pr.a) <= TG) slips[o.st][o.d - pr.a + TG] += o.w * p;
                        if (std::abs(o.d - pr.b) <= TG) slips[o.st][o.d - pr.b + TG] += o.w * (1 - p);
                        all[o.st] += o.w;
                    }
            }
            const double tau = md.alike[pc][cp] / (1 - md.alike[pc][cp]);
            // chance of what a read of a kind shows on a copy that has changed by x, at every effect; known: with what the healthy ones tell
            auto shows = [&](const Kind& k, int x, bool known, double* t) {
                kerns(*lab[k.m], k.cls, cp + x, k.qb, k.d - x, k.cens, ve[k.m][k.st].data(), LQ, t);
                const double n = known && !k.cens && std::abs(k.d - x) <= TG ? slips[k.st][k.d - x + TG] : 0, w = known && !k.cens ? 1 + tau * all[k.st] : 1;
                for (int q = 0; q < LQ; ++q) t[q] = k.w * (t[q] + tau * n) / w + (1 - k.w) * 0.05;
            };
            // Log-likelihood of all reads for a pair of copies and a new length c, or none, summed over the shares and the effects of the place; side: is the
            // copy that has changed the second one?
            typedef std::array<double, NSH * NSH> Joint;
            auto fit_way = [&](int a, int b, int c, int side, bool known, const Joint& J, bool plain, int way) {
                std::vector<double> S((size_t)2 * Growth::K * NSH, 0.0);
                const bool one = a == b && c == NONE && !sides && !way;
                for (auto& [k, n] : kinds) {
                    double x[LQ], y[LQ], v[LQ];
                    shows(k, a, known, x);
                    if (b != a) shows(k, b, known, y);
                    else std::copy(x, x + LQ, y);
                    if (c != NONE) shows(k, c, known, v);
                    else std::copy(x, x + LQ, v);
                    double* s = &S[(size_t)k.st * Growth::K * NSH];
                    const double z = first_copy(k.p, k.by, sides, way), of = 2 * (side ? 1 - z : z);
                    for (int h = 0; h < (one ? 1 : Growth::K); ++h) {
                        if (law[h] < -200 && !one) continue;
                        const double p = Growth::B[h / Growth::NU] * of, u = Growth::U[h % Growth::NU], o = (1 - Growth::B[h / Growth::NU]) * (2 - of);
                        for (int q = plain ? mid : 0; q < (plain ? mid + 1 : NSH); ++q)
                            s[h * NSH + q] += n * std::log(p * (1 - u) * x[q] + p * u * v[q] + o * y[q]);
                    }
                }
                double sum = NEG;
                for (int h = 0; h < (one ? 1 : Growth::K); ++h) {
                    if (law[h] < -200 && !one) continue;
                    const double *x = &S[(size_t)h * NSH], *y = &S[(size_t)(Growth::K + h) * NSH];
                    double l;
                    if (plain) l = x[mid] + y[mid];
                    else {
                        const double p = *std::max_element(x, x + NSH), r = *std::max_element(y, y + NSH);
                        double e[NSH], f[NSH], t = 0;
                        for (int q = 0; q < NSH; ++q) e[q] = std::exp(x[q] - p), f[q] = std::exp(y[q] - r);
                        for (int q = 0; q < NSH; ++q)
                            for (int i = 0; i < NSH; ++i) t += J[q * NSH + i] * e[q] * f[i];
                        l = p + r + std::log(t + 1e-300);
                    }
                    sum = lse(sum, one ? l : l + law[h]);
                }
                return sum;
            };
            auto fits = [&](int a, int b, int c, int side, bool known, const Joint& J, bool plain) {
                auto in = [&](int way) { return fit_way(a, b, c, side, known, J, plain, way); };
                return phased ? phase_mix(lse(in(1), in(2)) - std::log(2.0), in(0), Q[0].lost) : in(0);
            };
            Joint own = lab[0]->pair[pc][cp], both = own;
            if (fit)
                for (int q = 0; q < NSH; ++q)
                    for (int p = 0; p < NSH; ++p) both[q * NSH + p] = 0.5 * (own[q * NSH + p] + H.lab[0]->pair[pc][cp][q * NSH + p]) * (*fit)[0][q] * (*fit)[1][p];
            // log-chance that one copy changes from a to c in one of the cells
            auto chance = [&](int a, int c) {
                return cp + c < 0 ? NEG : unit_lp(pc, std::min(KC - 1, cp + a), c - a) - std::log(gp.mu[0]) + std::log(meet->alike.fresh * g.length);
            };
            const double rho = fit ? meet->alike.repeats : 0;
            if (g.learning && fit && rough && pr.l == top && T.s + C.wb >= C.beg && T.s + C.wb < C.end)
                meet->alike.odds.push_back(fits(pr.a, pr.b, NONE, 0, true, both, false) - fits(pr.a, pr.b, NONE, 0, false, own, false));
            auto told = [&](int a, int b, int c, int side) {
                double l = NEG;
                if (rho > 0) l = std::log(rho) + fits(a, b, c, side, true, both, false);
                if (rho < 1) l = lse(l, std::log1p(-rho) + fits(a, b, c, side, false, own, false));
                return l;
            };
            if (rough) {  // at a place without effects of its own
                double none = NEG;
                for (int c = -TG; c <= TG; ++c)
                    if (count[c + TG] >= 1.5)
                        for (int z = 0; z < (pr.a == pr.b && !sides ? 1 : 2); ++z) {
                            const int a = z ? pr.b : pr.a, b = z ? pr.a : pr.b;
                            // a copy that has come to be as long as the other one looks as if it was lost
                            if (c == a || c == b) continue;
                            if (none <= NEG) none = fits(pr.a, pr.b, NONE, 0, rho > 0.5, own, true);
                            if (fits(a, b, c, z, rho > 0.5, own, true) + chance(a, c) > none - 9) can[at].push_back({a, b, c, z});
                        }
                continue;
            }
            if (std::all_of(can.begin(), can.end(), [](const auto& x) { return x.empty(); })) break;
            out.push_back({pr.a, pr.b, NONE, pr.l + told(pr.a, pr.b, NONE, 0)});
            for (auto& [a, b, c, z] : can[at]) {
                const double p = chance(a, c) + (a == b && ploidy == 2 && !sides ? std::log(2.0) : 0);
                out.push_back({a, b, c, pr.l + told(a, b, c, z) + p, p, z});
            }
        }
        double sum = NEG;
        for (auto& x : out) sum = lse(sum, x.l);
        for (auto& x : out) x.l -= sum;
        return out;
    }
    // log-chance of the genotype r of a repeat before any read, relative to that of two unchanged copies
    double chance_of(const ChunkData& C, const TR& r, const Tract& T, const std::array<double, 3>& br, int ploidy) const {
        const Branches t(gp, pair_class(T.u, unit_code(C.rb.data(), T)), std::min((T.e - T.s) / T.u, KC - 1), br, ploidy);
        return std::log((t.pair(r.s1, r.s2) + (r.s1 != r.s2 ? t.pair(r.s2, r.s1) : 0.0) + 1e-300) / t.pair(0, 0));
    }
    // the changes of a repeat that the reads of any relative show
    std::array<bool, TS> shown_to_all(const std::vector<TLoc>& Qs) {
        std::array<bool, TS> shown{};
        for (auto& Q : Qs)
            for (auto& x : Q.o)
                for (int a = 0; a < TS; ++a) shown[a] |= speaks(x, a - TG);
        meet->share(self, "shown", shown, [](const auto& v) {
            auto all = *v[0];
            for (auto* x : v)
                for (int a = 0; a < TS; ++a) all[a] |= (*x)[a];
            for (auto* x : v) *x = all;
        });
        return shown;
    }
    // how well a read of machine m fits a copy that has changed by s units, at a place without effects of its own
    static std::function<double(size_t m, const TO& x, int s)> plain(const std::vector<const Model*>& lab, const ChunkData& C, const Tract& T,
                                                                     const std::vector<TLoc>& Qs) {
        std::vector<std::array<double, 2>> cm;
        for (size_t m = 0; m < Qs.size(); ++m) {
            auto side = [&](bool rev) { return lab[m]->context(T.u, C.rb[T.s], Qs[m].cp, Qs[m].cx.data(), rev); };
            cm.push_back({side(false), side(true)});
        }
        return [lab, cp = (T.e - T.s) / T.u, cm = std::move(cm)](size_t m, const TO& x, int s) {
            return kern(*lab[m], x.cls, cp + s, x.qb, x.d - s, x.cens, std::exp(-cm[m][x.st]));
        };
    }
    // A length of a repeat that some cells of a tumour have, but no healthy ones: how likely it is, the log-chance of such a change before any read, whether it
    // arose on the second copy of the healthy cells, and the reads that show it
    struct Grown {
        double chance = 0, prior = NEG, most = NEG;
        int side = 0;
        Renewed r;
    };
    // All such lengths. r, told: what the reads of the healthy cells say; the tumour gets it from them. sides: see renewed_repeat
    std::map<int, Grown> new_lengths(const ChunkData& C, const Tract& T, const std::vector<TLoc>& Qs, TR& r, const std::vector<Told>& told, int ploidy, bool sides) {
        std::map<int, Grown> out;
        const int tum = meet->tumour(), gs = T.s + C.wb, ge = T.e + C.wb;
        int no = 0;
        for (auto& Q : Qs) no += (int)Q.o.size();
        Healthy H;
        if (self != tum && no) H = {r.t, told, Qs, lab};
        meet->share(self, "healthy", H, [&](const auto& v) {
            for (auto* x : v)
                if (x != v[meet->parents[tum][0]]) *x = *v[meet->parents[tum][0]];
        });
        if (self == tum && !H.t.empty()) {
            r.t = H.t;
            r.settle();
            if (no)
                for (auto& x : renewed_repeat(C, T, Qs, H, ploidy, sides))
                    if (x.c != NONE) {
                        Grown& y = out[x.c];
                        y.chance += std::exp(x.l);
                        y.prior = std::max(y.prior, x.prior);
                        if (x.l > y.most) y.most = x.l, y.side = x.side;
                    }
        }
        // the length of the copy with the change and of the other one, in a pair r
        auto copies = [sides](const TR& r, int side) {
            const int one = sides ? r.s1 : std::min(r.s1, r.s2), two = sides ? r.s2 : std::max(r.s1, r.s2);
            return std::array<int, 2>{side ? two : one, side ? one : two};
        };
        // how well read x of machine m fits the copy as it was, the other one and the change
        auto three = [&](const TO& x, int side, const std::array<int, 2>& on, int c, auto fit, int way = 0) {
            const double b = (1 - x.w) * 0.05, p = first_copy(x.p, x.by, sides, way), of = 2 * (side ? 1 - p : p);
            return std::array<double, 3>{of * (x.w * fit(x, on[0]) + b), (2 - of) * (x.w * fit(x, on[1]) + b), of * (x.w * fit(x, c) + b)};
        };
        // The reads of either person as they would look if an artefact showed them the new length, by machine
        typedef std::vector<std::vector<ObsR>> Seen;
        auto look = [&](const TR& r, int c, int side) {
            const auto fits = plain(lab, C, T, Qs);
            const auto on = copies(r, side);
            Seen v(Qs.size());
            for (size_t m = 0; m < Qs.size(); ++m)
                for (auto& x : Qs[m].o)
                    if (!x.cens) {
                        const auto z = three(x, side, on, c, [&](const TO& x, int s) { return fits(m, x, s); });
                        const double d = std::log(z[2] / std::max(z[0], z[1]));
                        if (std::fabs(d) >= 1) v[m].push_back(witness(C.rd[x.ri], gs, ge, d, true, T.u * std::max(0, -c)));
                    }
            return v;
        };
        std::map<int, std::array<Seen, 2>> seen;
        struct Ask {
            const std::map<int, Grown>* out;
            const TR* r;
            std::map<int, std::array<Seen, 2>>* seen;
            std::function<Seen(const TR&, int, int)> look;
        } ask{&out, &r, &seen, look};
        meet->share(self, "how they look", ask, [&](const auto& v) {
            const auto &t = *v[tum], &h = *v[meet->parents[tum][0]];
            for (auto& [c, y] : *t.out)
                if (y.chance > 1e-9) (*t.seen)[c] = {h.look(*t.r, c, y.side), t.look(*t.r, c, y.side)};
        });
        if (self != tum || out.empty()) return out;
        const auto fits = plain(lab, C, T, Qs);
        // how often the reads of the healthy cells show a length at this place, by what they themselves tell of its effects
        const int pc = pair_class(T.u, unit_code(C.rb.data(), T)), cp = std::min((T.e - T.s) / T.u, KC - 1);
        constexpr int LQ = (NSH + 3) / 4 * 4;
        std::vector<std::array<std::array<double, LQ>, 2>> effect(H.q.size()), how(H.q.size());
        for (size_t m = 0; m < H.q.size(); ++m) {
            const Told::Strands* f = nullptr;
            if (m < H.told.size() && !H.told[m].by.empty())
                for (const int k : {H.told[m].at[(r.s1 + TG) * TS + r.s2 + TG], H.told[m].at[(r.s2 + TG) * TS + r.s1 + TG]})
                    if (k >= 0 && !f) f = &H.told[m].by[k];
            double all = 0;
            for (auto& x : how[m]) x.fill(0);
            for (int q = 0; q < NSH; ++q)
                for (int p = 0; p < NSH; ++p) {
                    const double x = H.lab[m]->pair[pc][cp][q * NSH + p] * (f ? (*f)[0][q] * (*f)[1][p] : 1);
                    how[m][0][q] += x;
                    how[m][1][p] += x;
                    all += x;
                }
            for (int z : {0, 1}) {
                const double cm = H.lab[m]->context(T.u, C.rb[T.s], H.q[m].cp, H.q[m].cx.data(), z);
                for (int q = 0; q < LQ; ++q) {
                    effect[m][z][q] = q < NSH ? std::exp(-cm - SHN[q]) : 1.0;
                    how[m][z][q] /= all;
                }
            }
        }
        auto healthy = [&](size_t m, const TO& x, int s) {
            double t[LQ], v = 0;
            kerns(*H.lab[m], x.cls, cp + s, x.qb, x.d - s, x.cens, effect[m][x.st].data(), LQ, t);
            for (int q = 0; q < NSH; ++q) v += how[m][x.st][q] * t[q];
            return v;
        };
        const auto law = meet->alike.growth.law(ploidy == 1);
        for (auto& [c, y] : out) {
            // The reads with a new length can be an artefact as well: how much better do they fit that than a new length in some share, at a place without
            // effects of its own?
            const auto now_on = copies(r, y.side);
            const int from = now_on[0], beside = now_on[1];
            std::vector<double> odds;
            std::vector<int> v[2];
            double l[Growth::K] = {}, l0[Growth::K] = {}, by[3][Growth::K] = {}, by0[3][Growth::K] = {}, now = NEG, same = NEG;
            bool phased = false;
            for (auto& Q : Qs)
                for (auto& x : Q.o) phased |= std::fabs(x.by - 0.5) > 1e-6;
            for (size_t m = 0; m < Qs.size(); ++m) {
                for (int way = 0; way < (phased ? 3 : 1); ++way) {
                    std::vector<double> f[3];
                    for (auto& x : Qs[m].o)
                        if (!x.cens) {
                            const auto z = three(x, y.side, now_on, c, [&](const TO& x, int s) { return fits(m, x, s); }, way);
                            for (int k = 0; k < 3; ++k) f[k].push_back(z[k]);
                            if (!way) v[z[2] <= std::max(z[0], z[1])].push_back(x.ri);
                        }
                    shares(f[0].data(), f[2].data(), f[1].data(), 1, (int)f[0].size(), by[way]);
                    shares(f[0].data(), f[0].data(), f[1].data(), 1, (int)f[0].size(), by0[way]);
                }
                // an artefact in the reads of the tumour alone, or one of the place, which shows in the same strength in those of the healthy cells
                double odd = NEG;
                if (const auto it = seen.find(c); it != seen.end()) {
                    const int len = T.u * std::max(1, std::min(std::abs(c - r.s1), std::abs(c - r.s2)));
                    auto& w = it->second[1][m];
                    const auto one = confined_repeat(*lab[m], w, len);
                    const int alone = strength(w);
                    if (m < it->second[0].size())
                        for (auto& x : it->second[0][m]) {
                            w.push_back(x);
                            w.back().fam ^= 0x9e3779b97f4a7c15ull;
                        }
                    const auto both = confined_repeat(*lab[m], w, len);
                    const int all = strength(w);
                    const auto& common = meet->alike.common[1];
                    for (int k : {1, 2, 3}) {
                        odd = lse(odd, one[k - 1] + std::log1p(-common[k][alone]));
                        if (k != 2) odd = lse(odd, both[k - 1] + std::log(common[k][all]));
                    }
                }
                odds.push_back(odd);
            }
            any_way(by, phased, Qs[0].lost, l);
            any_way(by0, phased, Qs[0].lost, l0);
            for (int k = 0; k < Growth::K; ++k) now = lse(now, l[k] + law[k]), same = lse(same, l0[k] + law[k]);
            y.chance /= 1 + y.chance * std::exp(std::min(same + any_of(odds) - now - y.prior, 600.0));
            y.r.none = unlikely(1 - y.chance);
            // A foreign copy with this length shows in some of the reads of the healthy cells as well. If reads are known to be of one copy, those that the copy with
            // the change has got are compared
            std::vector<double> z;
            double n[2] = {0, 0};
            auto on = [&](const TO& x) { return !sides ? 1 : y.side ? 1 - x.p : x.p; };
            for (auto& Q : Qs)
                for (auto& x : Q.o) n[0] += on(x);
            for (size_t m = 0; m < H.q.size(); ++m)
                for (auto& x : H.q[m].o) {
                    const double b = (1 - x.w) * 0.05, p = on(x), q[3] = {x.w * healthy(m, x, from) + b, x.w * healthy(m, x, beside) + b, x.w * healthy(m, x, c) + b};
                    n[1] += p;
                    z.push_back(sides ? (p * q[2] + (1 - p) * q[1]) / (p * q[0] + (1 - p) * q[1]) : q[2] / (0.5 * (q[0] + q[1])));
                }
            y.r.stands = meet->alike.growth.alike(l, law, z, n[0], n[1], sides);
            y.r.ft = feats(C, v[0], {}, v[1], (gs + ge) / 2, 0);
            Growth::count(l, law, 1, nullptr, &y.r.part);
        }
        return out;
    }
    // The length of the repeat number t, by a law of its own. mixed: something else stands beside it, and only new lengths in the cells of a tumour are asked for
    void repeat(const ChunkData& C, int t, int ploidy, bool mixed) {
        const Tract& T = C.tr[t];
        const int gs = T.s + C.wb, ge = T.e + C.wb, tum = meet ? meet->tumour() : -1;
        const bool left = T.s > 0;  // the change is written with the base before the repeat
        if (!here(C, gs - left)) return;
        const auto Qs = loci_of(C, T, C.covering(gs - 1, ge + 1));
        int no = 0;
        for (auto& Q : Qs) no += (int)Q.o.size();
        if (!no && !meet) return;
        TR r;
        std::array<bool, TS> shown{};
        if (meet) shown = shown_to_all(Qs);
        std::vector<Told> told;
        if (no && self != tum) r = score_locs(lab, gp, Qs, ploidy, meet ? &shown : nullptr, meet ? &told : nullptr);
        std::map<int, Grown> born;
        if (tum >= 0) born = new_lengths(C, T, Qs, r, told, ploidy, false);
        Descent descent;
        const double said = meet && tum < 0 ? relate_repeat(C, T, Qs[0].br, r, told, ploidy, descent) : 0;
        const auto fits = plain(lab, C, T, Qs);
        bool changed = no && (r.s1 || r.s2) && r.pv >= 0.5;
        std::vector<int> v[3];
        if (changed) {
            const auto a = changes(r);
            std::vector<double> odds;
            const int g1 = r.s1 ? 1 + (r.s1 != a[0]) : 0, g2 = r.s2 ? 1 + (r.s2 != a[0]) : 0;
            double same = 0;  // how much better the reads fit two unchanged copies than those of the answer
            for (size_t m = 0; m < Qs.size(); ++m) {
                std::vector<ObsR> w;
                for (auto& x : Qs[m].o)
                    if (!x.cens) {
                        const double l[3] = {fits(m, x, 0), fits(m, x, a[0]), fits(m, x, a[1])};
                        v[a[1] && l[2] > std::max(l[0], l[1]) ? 2 : l[1] > l[0]].push_back(x.ri);
                        const double b = (1 - x.w) * 0.05, d = std::log((x.w * (a[1] ? std::max(l[1], l[2]) : l[1]) + b) / (x.w * l[0] + b));
                        if (std::fabs(d) >= 1) w.push_back(witness(C.rd[x.ri], gs, ge, d, true, T.u * std::max({0, -a[0], -a[1]})));
                        same += std::log((x.w * l[0] + b) / (x.w * 0.5 * (l[g1] + l[g2]) + b));
                    }
                const auto k = confined_repeat(*lab[m], w, T.u * std::abs(a[0]));
                odds.push_back(lse(lse(k[0], k[1]), k[2]));
            }
            r.doubt(same + any_of(odds) - chance_of(C, r, T, Qs[0].br, ploidy) - said);
            changed = r.pv >= 0.5;
        }
        int place = -1;
        if (meet) {
            // every relative writes the lengths that any of them has
            std::pair<std::set<int>, bool> of_all;
            auto& [any, fresh] = of_all;
            if (changed) any = {r.s1, r.s2};
            for (auto& [c, y] : born)
                if (y.chance >= (meet->alike.growth.learning ? 0.01 : 0.5)) any.insert(c), fresh = true;
            meet->share(self, "called lengths", of_all, [](const auto& v) {
                auto all = *v[0];
                for (auto* x : v) all.first.insert(x->first.begin(), x->first.end()), all.second |= x->second;
                for (auto* x : v) *x = all;
            });
            if (mixed && !fresh) return;  // what the healthy cells have there is for the window to say
            std::vector<int> k{0};
            for (int d : any)
                if (d) k.push_back(d);
            if (const auto x = lengths(C, T.s, T.u, k); k.size() > 1 && !x.empty()) {
                std::vector<int> ad(k.size(), 0);
                for (size_t m = 0; m < Qs.size(); ++m)
                    for (auto& y : Qs[m].o)
                        if (!y.cens) ++ad[std::max_element(k.begin(), k.end(), [&](int a, int b) { return fits(m, y, a) < fits(m, y, b); }) - k.begin()];
                auto at = [&](int d) { return !no ? -1 : changed ? (int)(std::find(k.begin(), k.end(), d) - k.begin()) : 0; };
                place = write_common(C, gs - left, x[0], {x.begin() + 1, x.end()}, at(r.s1), at(r.s2), ad, no, INT32_MAX, descent,
                                     [&](int a, int b) { return r.lp(k[a], k[b]); });
                for (size_t x = 1; x < k.size() && self == tum; ++x) common[place].grown.push_back(born[k[x]].r);
            }
        }
        if (changed && !mixed) write_repeat(C, T.s, T.e, T.u, r, v, no, ploidy, place);
    }
    // Pure repeat-length evidence is genotyped in closed form; anything mixed stays with the haplotype engine. Whether a repeat has changed in the cells of a
    // tumour is always asked here, where the healthy cells show how often reads slip at this place
    void tract_stage(const ChunkData& C, std::vector<Item>& it, const std::vector<Ev>& el, int ploidy) {
        std::vector<char> used(it.size(), 0);
        std::map<int, std::vector<int>> byT;
        for (size_t i = 0; i < it.size(); ++i)
            if (it[i].kind == 1) {
                int t = C.tract_of(el[it[i].idx]);
                if (t >= 0) byT[t].push_back((int)i);
            }
        for (auto& kv : byT) {
            const Tract& T = C.tr[kv.first];
            int gs = T.s + C.wb, ge = T.e + C.wb;
            if (gs < C.beg - BEYOND - 30 || gs > C.end + BEYOND + 30) continue;
            std::set<int> mine(kv.second.begin(), kv.second.end());
            bool mixed = false;
            // the length of a repeat too long for a window is judged on its own
            for (size_t i = 0; i < it.size() && !mixed; ++i) {
                if (it[i].b < gs - 3) continue;
                if (it[i].a > ge + 3) break;
                if (mine.count((int)i)) continue;
                const Item& x = it[i];
                if (x.kind == 0 ? (x.a >= gs - 3 && x.a < ge + 3 && x.llr > 6 && ge - gs < WMAX - 200) : true) mixed = true;
            }
            const int tum = meet ? meet->tumour() : -1;
            if (mixed && tum < 0) continue;
            if (tum >= 0) judged.insert(kv.first);
            if (mixed) {
                if (here(C, gs - (T.s > 0))) apart.insert(kv.first);
                continue;
            }
            for (int i : kv.second) used[i] = 1;
            solved.insert(kv.first);
            repeat(C, kv.first, ploidy, false);
        }
        std::vector<Item> k;
        for (size_t i = 0; i < it.size(); ++i)
            if (!used[i]) k.push_back(it[i]);
        it.swap(k);
    }
    // pileup of the current chunk; clean heterozygous and homozygous substitutions in its core
    int ploidy_now = 2;
    std::vector<Pile> pl;
    std::vector<std::array<int, 2>> piled;
    int nhet = 0, nhom = 0;
    // everything both calibration and calling need: pileup, candidate substitutions, per-molecule difference counts, smoothed depth, phase
    void prepare(ChunkData& C, std::vector<Item>& it) {
        const int W = C.we - C.wb;
        aged = false;
        settle_errors(C);
        it.clear();
        const bool any = meet && meet->tumour() == self;  // any share of the copies can have changed
        C.each_covered([&](int p) {
            const Pile& P = pl[p];
            if (!P.n) return;
            int rb = C.rb[p];
            double m = NEG;
            for (int b = 0; b < 4; ++b)
                if (b != rb && P.c[b]) {
                    m = std::max(m, std::max((double)P.A[b] + P.R, (double)P.H[b] + P.HR));
                    if (any) m = std::max(m, lbeta(P.c[b] + 1.0, P.n - P.c[b] + 1.0) + P.H[b]);
                }
            if (m > 2.0) it.push_back({p + C.wb, p + C.wb + 1, 0, -1, m});
        });
        kf.assign(C.nfrag, 0);
        lf.assign(C.nfrag, 0);
        if ((int)cova.size() < W) {
            cova.resize(W, 0);
        }
        cova_w = W;
        std::fill_n(cova.data(), W, 0);
        rec.reset(W);
        for(auto& x:it)if(x.llr>5)rec.mark(x.a-C.wb);
        for(auto& r:C.rd)
            for(auto& b:r.m){
                lf[r.frag]+=b.len;
                const int p=b.r-C.wb;
                rec.interval(std::max(0,p),std::min(W,p+b.len),[&](int j){
                    const int q=b.q+(j-p),c=r.s[q];
                    if(c<4 && r.q[q]>=10 && !r.shadow(q) && c!=C.rb[j] && pl[j].c[c]>=3)kf[r.frag]+=1;
                });
            }
        // depth, smoothed over 200 bases on either side
        std::vector<int> d;
        std::vector<int64_t> sum;
        size_t i = 0;
        for (auto& w : C.on) {
            const int n = w[1] - w[0];
            d.assign(n + 1, 0);
            for (; i < C.rd.size() && std::max(0, C.rd[i].pos - C.wb) < w[1]; ++i) {
                d[std::max(0, C.rd[i].pos - C.wb) - w[0]]++;
                d[std::min(W, C.rd[i].end - C.wb) - w[0]]--;
            }
            int c = 0;
            sum.assign(n + 1, 0);
            for (int p = 0; p < n; ++p) {
                c += d[p];
                sum[p + 1] = sum[p] + c;
            }
            for (int p = 0; p < n; ++p) {
                const int a = std::max(0, p - 200), b = std::min(n, p + 201), m = b - a;
                cova[w[0] + p] = (int)((2 * (sum[b] - sum[a]) + m) / (2 * m));
            }
        }
        ph.clear();
        solved.clear();
        judged.clear();
        apart.clear();
        nhet = nhom = 0;
        std::vector<Phaser::Het> hs;
        for (auto& x : it) {
            const Pile& P = pl[x.a - C.wb];
            int rb = C.rb[x.a - C.wb], ab = -1;
            for (int c = 0; c < 4; ++c)
                if (c != rb && (ab < 0 || P.c[c] > P.c[ab])) ab = c;
            bool in = x.a >= C.beg && x.a < C.end;
            if (P.c[ab] >= 4 && P.c[ab] >= 0.85 * P.n && in) ++nhom;
            if (!clean_het(C, P, x.a, rb, ab, 2)) continue;
            if (in) ++nhet;
            hs.push_back({x.a, (uint8_t)rb, (uint8_t)ab});
        }
        if (phasing) {
            ph.H.swap(hs);
            ph.run(C);
        }
    }
    // share of the heterozygous sites at which d reads show either allele twice or more often
    static double both(double d) { return std::max(0.0, 1 - (1 + d) * std::exp2(1 - d)); }
    // How many places of a stretch have each depth, one by one up to 32 reads, then sixteen steps to an octave. A place counts as far as its reads
    // can show a heterozygous site, so that places with a stray read or two do not count, however many they are. seen: number of positions at which
    // the reads can show one
    struct Depth {
        std::array<float, 224> n{};
        std::array<float, 224> raw{};
        double seen = 0, cov = 0;
        static constexpr int NB = 224;
        static double at(double b) { return b <= 32 ? b : 32 * std::exp2((b - 32) / 16); }
        void place(double x, double k) {
            const int bin = x < 32 ? (int)(x + 0.5) : std::min(NB - 1, 32 + (int)std::lround(16 * std::log2(x / 32)));
            n[bin] += (float)(k * both(x));
            raw[bin] += (float)k;
            seen += k * both(x);
            cov += k;
        }
        void add(const Depth& o) {
            for (int b = 0; b < NB; ++b) {
                n[b] += o.n[b];
                raw[b] += o.raw[b];
            }
            seen += o.seen;
            cov += o.cov;
        }
        // of `seen`, what places with less than x reads contribute
        double below(double x) const {
            double w = 0;
            for (int b = 0; b < NB && at(b) < x; ++b) w += n[b];
            return w;
        }
        // of covered bases `cov`, what places with less than x reads contribute
        double cov_below(double x) const {
            double w = 0;
            for (int b = 0; b < NB && at(b) < x; ++b) w += raw[b];
            return w;
        }
        // a place counts by its reads, but never by more than `most`
        double weight(double most) const {
            double w = 0;
            for (int b = 0; b < NB; ++b) w += n[b] * std::min(at(b), most);
            return w;
        }
        double median(double most) const {
            double h = 0.5 * weight(most);
            for (int b = 0; b < NB; ++b) {
                const double w = n[b] * std::min(at(b), most);
                if (w > 0 && h <= w) {
                    const double lo = at(b - 0.5), hi = at(b + 0.5);
                    return lo + (hi - lo) * h / w;
                }
                h -= w;
            }
            return 0;
        }
    };
    // every twentieth place of the part to call
    static Depth core_depth(const ChunkData& C) {
        static thread_local std::vector<double> d;
        Depth D;
        size_t i = 0;
        for (auto& w : C.cov) {
            d.assign(w[1] - w[0] + 1, 0.0);
            for (; i < C.rd.size() && std::max(0, C.rd[i].pos - C.wb) < w[1]; ++i) {
                d[std::max(0, C.rd[i].pos - C.wb) - w[0]] += C.rd[i].w;
                d[std::min(C.we, C.rd[i].end) - C.wb - w[0]] -= C.rd[i].w;
            }
            double x = 0;
            for (int p = w[0]; p < w[1]; ++p) {
                x += d[p - w[0]];
                if (const int k = p + C.wb; k >= C.beg && k < C.end && (k - C.beg) % 20 == 0 && x > 1) D.place(x, 20);
            }
        }
        return D;
    }
    // calibration view of one chunk: substitution sites with their class evidence, substitution calls, repeat observations
    void collect(ChunkData& C, RepeatRanks& out, std::vector<SiteL>& sl, std::vector<SiteL>& gl, Ancestry::Track& tk,
                 std::array<double, NTURN>& tu) {
        // every phased substitution as told by its neighbours
        std::vector<Item> it;
        prepare(C, it);
        open_track(C, tk, C.beg, C.end, 2);
        for (size_t j = 0; j < ph.P.size(); ++j)
            if (ph.bk[j] >= 0)
                for (int t = 0; t < NTURN; ++t) {
                    const auto s = ph.share(ph.P[j], ph.P[j] + 1, ph.bk[j], TURN[t]);
                    tu[t] += std::log(s[ph.ori[j] > 0 ? 0 : 1] / (s[0] + s[1]));
                }
        sites = &sl;
        ploidy_now = 2;
        for (auto& x : it)
            if (x.a >= C.beg && x.a < C.end) {
                const size_t n0 = calls.size(), n1 = sl.size();
                const auto cover = C.covering(x.a, x.a + 1);
                snp_site(C, cover, x.a, 2);
                if (sl.size() > n1) {
                    sl.back().few = few_at(C, cover);
                    if (calls.size() > n0) sl.back().call = (int)n0;
                }
            }
        sites = nullptr;
        gap_sites(C, gl);
        out.gather(C,md,gp,ph,lab);
    }
    // The same for several machines, for what is learned from all of them together: calls of single sites go to `calls`, what every machine says of the
    // sites to `seen`, and what it has read of the repeats to out, by machine
    void gather(ChunkData& C, RepeatRanks& out, std::vector<Eye>& seen) {
        std::vector<Item> it;
        prepare(C, it);
        ploidy_now = 2;
        for (auto& x : it)
            if (x.a >= C.beg && x.a < C.end) {
                eyes = C.tr_of[x.a - C.wb] < 0 ? &seen : nullptr;
                const size_t n0 = calls.size(), n1 = seen.size();
                snp_site(C, C.covering(x.a, x.a + 1), x.a, 2);
                if (seen.size() > n1 && calls.size() > n0) seen.back().call = (int)n0;
            }
        eyes = nullptr;
        out.gather(C,md,gp,ph,lab);
    }
    // a substitution that is heterozygous without any help from phase and balanced enough to separate the two copies
    bool clean_het(const ChunkData& C, const Pile& P, int pos, int rb, int ab, int ploidy) {
        double het = P.A[ab] + P.R, hom = P.H[ab] + P.HR;
        int nr = P.c[rb], na = P.c[ab];
        if (nr < 2 || na < 2 || het < 10 || het < hom + 3 || nr + na < 0.9 * P.n || na < 0.22 * (nr + na) || nr < 0.22 * (nr + na)) return false;
        int hb = -1;
        auto* sv = sites;
        sites = nullptr;
        snp_site(C, C.covering(pos, pos + 1), pos, ploidy, false, nullptr, &hb);
        sites = sv;
        return hb == ab;
    }
    // what a base says at every error level, by the weight of its read
    struct Says : std::array<std::array<double, 4>, NEL> {std::array<double,NEL> ref,hom;};
    std::map<double, Says> says;
    const Says& of_weight(double w) {
        const auto x = says.try_emplace(w);
        if (x.second)
            for (int z = 0; z < NEL; ++z) {
                auto& t = x.first->second[z];
                base_ll(w, err_table()[z], t[0], t[1], t[2], t[3]);
                x.first->second.ref[z]=t[0];x.first->second.hom[z]=t[1];
            }
        return x.first->second;
    }
    void reset_pile(const ChunkData& C) {
        for (auto& w : piled) std::fill(pl.begin() + w[0], pl.begin() + w[1], Pile());
        piled = C.cov;
        if (pl.size() < C.rb.size()) pl.resize(C.rb.size());
    }
    void add_row(const ChunkData& C,const Rd& r){
            if (r.w > 0) {
                const Says& T = of_weight(here(r));
                C.each_base(r, [&](int p, int i) {
                    const int c = r.s[i], rb = C.rb[p];
                    if (r.q[i] < 3 || c > 3 || rb > 3 || r.shadow(i)) return;
                    const auto& t = T[r.z[i]];
                    Pile& P = pl[p];
                    P.n += P.n < 65000;
                    P.c[c] += P.c[c] < 65000;
                    if (c == rb) {
                        P.R += t[0];
                        P.HR += t[1];
                    } else {
                        P.A[c] += t[2];
                        P.H[c] += t[3];
                    }
                });
            }
    }
    void pileup(const ChunkData& C){
        reset_pile(C);
        for(auto& r:C.rd)add_row(C,r);
    }
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
    // A code is an observed base, a quality and its oriented reference
    // context. The first row is the unmodified quality, including where
    // no context exists. Do not read past a clipped tail.
    __attribute__((target("avx512f,avx512bw,avx512vl,avx2")))
    static void align_levels(uint8_t* dst,const Rd& r,const LevelBook& book,
                             const int16_t* sequence,int q0,int n){
        const auto on=_mm512_set1_epi32(1),four=_mm512_set1_epi32(4),three=_mm512_set1_epi32(3);
        const auto strand=_mm512_set1_epi32(r.rev?3:0),pitch=_mm512_set1_epi32(LevelBook::pitch);
        const auto mask=_mm512_set1_epi32(r.s.mask);
        for(int i=0;i<n;){
            const int m=std::min(n-i,16);
            const __mmask16 active=(1u<<m)-1;
            const auto raw=_mm512_cvtepu8_epi32(_mm_maskz_loadu_epi8(active,r.s.p+q0+i));
            const auto b=_mm512_and_si512(raw,mask);
            const auto q=r.q.shift?_mm512_srli_epi32(raw,2):
                _mm512_cvtepu8_epi32(_mm_maskz_loadu_epi8(active,r.q.p+q0+i));
            auto f=_mm512_cvtepi16_epi32(_mm256_maskz_loadu_epi16(active,sequence+i));
            const auto valid=_mm512_cmplt_epi32_mask(b,four)&_mm512_cmpge_epi32_mask(f,_mm512_setzero_si512());
            auto key=_mm512_maskz_add_epi32(valid,on,_mm512_add_epi32(_mm512_slli_epi32(f,2),_mm512_xor_si512(b,strand)));
            auto index=_mm512_add_epi32(_mm512_mullo_epi32(key,pitch),_mm512_srli_epi32(q,2));
            auto z=_mm512_i32gather_epi32(index,book.code.data(),sizeof(int));
            z=_mm512_srlv_epi32(z,_mm512_slli_epi32(_mm512_and_si512(q,three),3));
            _mm_mask_storeu_epi8(dst+q0+i,active,_mm512_cvtepi32_epi8(z));
            i+=m;
        }
    }
#endif
    // error level of every base: calibrated quality times the factor of its sequence context
    void prepare_levels(ChunkData& C) {
        for(auto& r:C.rd)r.begin_epoch(C.store);
        books.resize(lab.size());
        for(size_t i=0;i<lab.size();++i)prepare_book(C,*lab[i],books[i]);
    }
    static void prepare_book(ChunkData& C,const Model& md,LevelBook& book){
        static constexpr int PITCH=LevelBook::pitch;
        // The fives buffers retain capacity from previous windows.
        book.wb=C.wb;book.we=C.we;
        auto& lv=book.level;
        float lq[94];
        auto level = [](double e) { return (float)(-40 * std::log10(e / 0.75)); };
        for (int q = 0; q < 94; ++q) {
            lv[q] = err_level(md.eq[q]);
            lq[q] = level(md.eq[q]) + 0.5f;
        }
        const bool cx = !md.cx5.empty();
        std::vector<float> lc;
        auto& words=book.code;
        words.clear();
        if (cx) {
            lc.resize(md.cx5.size());
            for (size_t k = 0; k < lc.size(); ++k) lc[k] = (float)(-40 * std::log10(std::max(1e-12, (double)md.cx5[k])));
            C.fives(book.fw,book.rv);
            words.resize((md.cx5.size() + 1) * PITCH);
            for (int t = 0; t < PITCH; ++t) {
                uint32_t w = 0;
                for (int q = 4 * t; q < std::min(94, 4 * t + 4); ++q) w |= uint32_t(lv[q]) << (8 * (q & 3));
                words[t] = std::bit_cast<int>(w);
            }
            for (size_t i = 0; i < lc.size(); ++i) {
                const float d = lc[i];
                for (int t = 0; t < PITCH; ++t) {
                    uint32_t w = 0;
                    for (int q = 4 * t; q < std::min(94, 4 * t + 4); ++q)
                        w |= uint32_t((uint8_t)std::clamp(lq[q] + d, 0.f, 255.f)) << (8 * (q & 3));
                    words[(i + 1) * PITCH + t] = std::bit_cast<int>(w);
                }
            }
        }
    }
    void write_levels(const ChunkData& C,Rd& r,uint8_t* target) const {
        const auto& book=books[r.mc];
        r.z={target,r.q.n};r.predictor=nullptr;
        const auto& X=r.rev?book.rv:book.fw;
        int done=0;
        auto raw=[&](int upto){
            for(;done<upto;++done)target[done]=book.level[r.q.raw(done)];
        };
        if(!book.code.empty())for(const auto& b:r.m){
            const int first=std::max(0,C.wb-b.r),last=std::min(b.len,C.we-b.r);
            if(last<=first)continue;
            const int q=b.q+first,p=b.r+first;
            raw(q);
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
            if(__builtin_cpu_supports("avx512f") && __builtin_cpu_supports("avx512bw") &&
               __builtin_cpu_supports("avx512vl") && __builtin_cpu_supports("avx2"))
                align_levels(target,r,book,X.data()+(p-C.wb),q,last-first);
            else
#endif
            for(int i=0;i<last-first;++i)target[q+i]=book(p+i,r.s.raw(q+i),r.q.raw(q+i),r.rev);
            done=b.q+last;
        }
        raw(int(r.s.n));
    }
    void base_errors(ChunkData& C) {
        prepare_levels(C);
        zstore.clear();
        for(auto& r:C.rd)write_levels(C,r,zstore.take<uint8_t>(r.s.size()).p);
    }
    // the errors of one molecule as seen from each of its bases: lam = expected, ew = probability that a mismatch is an error and not a variant of
    // the sample; both 0 where the base says nothing
    struct Trace {
        std::vector<float> lam, ew, S, M;
    };
    // least: smallest number of reads at a position that says something
    void trace(const ChunkData& C, const Rd& r, Trace& t, int least = 0) const {
        const int n = (int)r.s.size();
        t.lam.assign(n, 0.f);
        t.ew.assign(n, 0.f);
        const double lp = std::log(md.pi_snp / 3);
        const auto& ER = err_table();
        C.each_base(r, [&](int p, int i) {
            const int c = r.s[i], rb = C.rb[p];
            if (r.q[i] < 3 || c > 3 || rb > 3 || r.shadow(i) || pl[p].n < least) return;
            t.lam[i] = (float)ER[r.level_at(i,C.wb+p)];
            if (c != rb) {
                const Pile& P = pl[p];
                const double m = std::max((double)P.A[c] + P.R, (double)P.H[c] + P.HR) + lp;
                t.ew[i] = (float)(1 / (1 + std::exp(std::clamp(m, -40.0, 40.0))));
                if (P.c[c] == 0) t.ew[i] = 0;
            }
        });
    }
    // errors (S) and expected errors (M) around every base but not of the base itself, weighted by exp(-distance / tau)
    static void around(Trace& t, double tau) {
        const int n = (int)t.lam.size();
        const float d = (float)std::exp(-1.0 / tau);
        t.S.assign(n, 0.f);
        t.M.assign(n, 0.f);
        float s = 0, m = 0;
        for (int i = 0; i < n; ++i) {
            t.S[i] = s;
            t.M[i] = m;
            s = (s + t.ew[i]) * d;
            m = (m + t.lam[i]) * d;
        }
        s = m = 0;
        for (int i = n - 1; i >= 0; --i) {
            t.S[i] += s;
            t.M[i] += m;
            s = (s + t.ew[i]) * d;
            m = (m + t.lam[i]) * d;
        }
    }
    using Effects=std::vector<std::array<float,4>>;
    void smooth_one(const ChunkData& C,Rd& r,const Effects& effects){
        Trace t;
        const auto& md=of(r);
        t.lam.assign(r.z.n,0.f);t.ew.assign(r.z.n,0.f);
        const auto& er=err_table();
        C.each_base(r,[&](int p,int i){
            const int b=r.s[i];
            if(r.q[i]<3 || b>3 || C.rb[p]>3 || r.shadow(i))return;
            t.lam[i]=float(er[r.z[i]]);t.ew[i]=effects[p][b];
        });
        around(t,md.th_tau);
        loops().relevel(r.z.p,t.S.data(),t.M.data(),int(r.z.n),float(md.th_k),float(md.th_b));
    }
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
    struct IncidenceBits {
        int ref,query;
        uint64_t known,equal;
    };
    struct Incidence {
        std::vector<IncidenceBits> words;
        std::vector<size_t> begin;
        // Bit j denotes the pair (p+j,q+j). Only valid letters have
        // bits. Word boundaries never change membership or ordering.
        __attribute__((target("avx512f,avx512bw,avx512vl,avx2"))) void place(const ChunkData& C,size_t start,size_t stop) {
            words.clear();begin.resize(C.rd.size()+1);
            const auto three=_mm512_set1_epi8(3),ceded=_mm512_set1_epi8(Rd::ceded);
            for(size_t id=start;id<stop;++id){
                const auto& r=C.rd[id];
                begin[id]=words.size();
                for(const auto& b:r.m){
                    int x=std::max({0,C.wb-b.r,r.qb-b.q});
                    const int last=std::min({b.len,C.we-b.r,r.qe-b.q});
                    while(x<last){
                        const int count=std::min(last-x,64),p=b.r+x-C.wb,q=b.q+x;
                        const uint64_t active=~uint64_t{}>>(64-count);
                        auto raw=_mm512_maskz_loadu_epi8(active,r.s.p+q);
                        auto u=_mm512_and_si512(_mm512_set1_epi8(r.s.mask),raw);
                        auto v=_mm512_maskz_loadu_epi8(active,C.rb.data()+p);
                        auto w=_mm512_maskz_loadu_epi8(active,r.q.p+q);
                        if(r.q.shift)w=_mm512_and_si512(_mm512_srli_epi16(w,2),_mm512_set1_epi8(63));
                        uint64_t live=_mm512_cmple_epu8_mask(_mm512_max_epu8(u,v),three)&
                                      _mm512_cmpge_epu8_mask(w,three);
                        if(r.s.mask==Rd::base_mask)live&=~_mm512_test_epi8_mask(raw,ceded);
                        if(live)words.push_back({p,q,live,live&_mm512_cmpeq_epi8_mask(u,v)});
                        x+=count;
                    }
                }
            }
            begin[stop]=words.size();
        }
    };
    // A pile's three reference statistics are mutable at nearly every
    // position. Place neighboring positions next to one another. Updates
    // to the other three letters are sparse. No addition ever crosses a
    // lane: each float accumulator sees the same double in read order.
    struct Plane {
        std::vector<float> R,H;
        std::vector<uint16_t> covered;
        void clear(const ChunkData& C) {
            if(C.rb.size()+32>R.size()) {
                R.resize(C.rb.size()+32);H.resize(R.size());covered.resize(R.size());
            }
            for(auto [i,j]:C.cov){
                std::fill(R.begin()+i,R.begin()+j,0.f);
                std::fill(H.begin()+i,H.begin()+j,0.f);
                std::fill(covered.begin()+i,covered.begin()+j,0);
            }
        }
        __attribute__((target("avx512f,avx512bw,avx512vl,avx2"))) inline __attribute__((always_inline)) void add(int p,const uint8_t* z,
                                           uint64_t mask,const Says& T) {
            auto plus=_mm512_set1_epi16(1);
            for(int j=0;j<64&&mask>>j;j+=32) {
                auto* loc=covered.data()+p+j;
                auto n=_mm512_loadu_si512(loc);
                _mm512_storeu_si512(loc,_mm512_mask_adds_epu16(n,mask>>j,n,plus));
            }
            while(mask){
                const int j=std::countr_zero(mask)&~7;
                __mmask8 a=mask>>j;
                const auto key=_mm256_cvtepu8_epi32(_mm_maskz_loadu_epi8(a,z+j));
                const auto ref=_mm512_i32gather_pd(key,T.ref.data(),8);
                const auto hom=_mm512_i32gather_pd(key,T.hom.data(),8);
                auto* r=R.data()+p+j;auto* h=H.data()+p+j;
                auto r1=_mm512_add_pd(_mm512_cvtps_pd(_mm256_loadu_ps(r)),ref);
                auto h1=_mm512_add_pd(_mm512_cvtps_pd(_mm256_loadu_ps(h)),hom);
                _mm256_mask_storeu_ps(r,a,_mm512_cvtpd_ps(r1));
                _mm256_mask_storeu_ps(h,a,_mm512_cvtpd_ps(h1));
                mask&=~(uint64_t(255)<<j);
            }
        }
    };
    __attribute__((target("avx512f,avx512bw,avx512vl,avx2"))) void column_pile(const ChunkData& C,const Incidence& tape,Plane& dense,size_t start,size_t stop) {
        for(size_t i=start;i<stop;++i) {
            const auto& r=C.rd[i];if(!(r.w>0))continue;
            const auto& T=of_weight(here(r));
            for(size_t t=tape.begin[i];t<tape.begin[i+1];++t){
                const auto& a=tape.words[t];
                dense.add(a.ref,r.z.data()+a.query,a.equal,T);
                uint64_t others=a.known&~a.equal;
                while(others){
                    int j=std::countr_zero(others);others&=others-1;
                    int q=a.query+j,c=r.s[q];
                    auto& P=pl[a.ref+j];const auto& v=T[r.z[q]];
                    P.c[c]+=P.c[c]<65000;
                    P.A[c]+=v[2];P.H[c]+=v[3];
                }
            }
        }
    }
    void publish_columns(const ChunkData& C,const Plane& dense){
        // min(K,sum n) = min(K,sum min(K,n)). A counter saturating at
        // the hardware limit before this projection gives the same sum.
        C.each_covered([&](int p){
            auto& P=pl[p];P.R=dense.R[p];P.HR=dense.H[p];
            if(C.rb[p]<4)P.c[C.rb[p]]=std::min<int>(65000,dense.covered[p]);
            P.n=uint16_t(std::min(65000,P.c[0]+P.c[1]+P.c[2]+P.c[3]));
        });
    }
    // Transpose eight independent timelines. The high byte of each
    // code selects its null (unobserved) or calibrated expectation;
    // the low byte is the original level, even for shadowed bases.
    struct ErrorFront {
        std::vector<uint8_t> live,flat;
        std::vector<uint16_t> code;
        std::vector<float> signal,S,M;
        std::array<float,2*NEL> expectation{};
        ErrorFront(){for(int i=0;i<NEL;++i)expectation[NEL+i]=float(err_table()[i]);}
        __attribute__((target("avx512f,avx512bw,avx512vl,avx2"))) inline __attribute__((always_inline)) static void transpose(__m128i (&v)[8]){
            __m128i a[8],b[8];
            for(int j=0;j<8;j+=2){a[j]=_mm_unpacklo_epi16(v[j],v[j+1]);a[j+1]=_mm_unpackhi_epi16(v[j],v[j+1]);}
            for(int j:{0,4})for(int i=0;i<2;++i){
                b[j+2*i]=_mm_unpacklo_epi32(a[j+i],a[j+i+2]);
                b[j+2*i+1]=_mm_unpackhi_epi32(a[j+i],a[j+i+2]);
            }
            for(int j=0;j<4;++j){
                v[2*j]=_mm_unpacklo_epi64(b[j],b[j+4]);
                v[2*j+1]=_mm_unpackhi_epi64(b[j],b[j+4]);
            }
        }
        __attribute__((target("avx512f,avx512bw,avx512vl,avx2")))
        static inline __m128i adjust(__m512i z,__m512 S,__m512 M,__m512 k,__m512 b){
            const auto one=_mm512_set1_ps(1.f);
            const auto v=_mm512_div_ps(_mm512_mul_ps(b,_mm512_add_ps(S,k)),_mm512_add_ps(M,k));
            const auto pivot=_mm512_set1_epi32(0x3f3504f3);
            const auto u=_mm512_sub_epi32(_mm512_castps_si512(v),pivot);
            const auto ex=_mm512_cvtepi32_ps(_mm512_srai_epi32(u,23));
            const auto m=_mm512_castsi512_ps(_mm512_add_epi32(_mm512_and_si512(u,_mm512_set1_epi32(0x7fffff)),pivot));
            const auto t=_mm512_div_ps(_mm512_sub_ps(m,one),_mm512_add_ps(m,one)),t2=_mm512_mul_ps(t,t);
            auto q=_mm512_add_ps(_mm512_set1_ps(0.2f),_mm512_mul_ps(t2,_mm512_set1_ps(0.142857143f)));
            q=_mm512_add_ps(_mm512_set1_ps(0.333333333f),_mm512_mul_ps(t2,q));
            q=_mm512_add_ps(one,_mm512_mul_ps(t2,q));
            q=_mm512_add_ps(ex,_mm512_mul_ps(_mm512_mul_ps(_mm512_set1_ps(2.88539008f),t),q));
            q=_mm512_add_ps(_mm512_sub_ps(_mm512_cvtepi32_ps(z),_mm512_mul_ps(_mm512_set1_ps(12.0411998f),q)),_mm512_set1_ps(0.5f));
            q=_mm512_min_ps(_mm512_max_ps(q,_mm512_setzero_ps()),_mm512_set1_ps(255.f));
            return _mm512_cvtepi32_epi8(_mm512_cvttps_epi32(q));
        }
        __attribute__((target("avx512f,avx512bw,avx512vl,avx2"))) void update(const ChunkData& C,const Model& md,const Incidence& tape,
                           const Effects& effects,const size_t* ids,int count) {
            static_assert(NEL==256);
            size_t n=0;
            for(int lane=0;lane<count;++lane)n=std::max(n,C.rd[ids[lane]].z.size());
            if(!n)return;
            size_t h=(n+7)&~size_t(7),all=8*h;
            code.resize(all);flat.resize(all);S.resize(all);M.resize(all);
            signal.assign(all,0.f);live.assign(all,0);
            const auto one=_mm512_set1_epi8(1);
            for(int a=0;a<count;++a){
                auto i=ids[a];const auto& r=C.rd[i];
                for(size_t t=tape.begin[i];t<tape.begin[i+1];++t){
                    const auto& v=tape.words[t];
                    _mm512_mask_storeu_epi8(live.data()+a*h+v.query,v.known,one);
                    uint64_t bits=v.known&~v.equal;
                    while(bits){
                        const int j=std::countr_zero(bits);bits&=bits-1;
                        signal[size_t(v.query+j)*8+a]=effects[v.ref+j][r.s[v.query+j]];
                    }
                }
            }
            for(size_t top=0;top<h;top+=8){
                __m128i x[8];
                for(int a=0;a<8;++a){
                    x[a]=_mm_setzero_si128();
                    if(a>=count)continue;
                    auto z=C.rd[ids[a]].z;
                    if(top>=z.size())continue;
                    auto mask=(1U<<std::min<size_t>(z.size()-top,8))-1;
                    auto raw=_mm_maskz_loadu_epi8(mask,z.data()+top);
                    auto use=_mm_loadl_epi64(reinterpret_cast<const __m128i*>(live.data()+a*h+top));
                    x[a]=_mm_unpacklo_epi8(raw,use);
                }
                transpose(x);
                for(int a=0;a<8;++a){
                    const size_t i=(top+a)*8;
                    _mm_storeu_si128(reinterpret_cast<__m128i*>(code.data()+i),x[a]);
                }
            }
            // Left and right histories are independent. Walk both at
            // once, a lane for each strand of the recurrence, not of the
            // read. Before crossing, remember the two outer states. After
            // crossing, each matching inner state completes a site. In a
            // shorter read the absent tail leaves the right start at 0.
            const auto decay=_mm512_set1_ps(float(std::exp(-1./md.th_tau)));
            const auto k=_mm512_set1_ps(float(md.th_k)),b=_mm512_set1_ps(float(md.th_b));
            auto s=_mm512_setzero_ps(),m=s;
            for(size_t j=0;j<h;++j){
                const size_t lo=8*j,hi=8*(h-1-j);
                auto uz=_mm256_castsi128_si256(_mm_loadu_si128(reinterpret_cast<const __m128i*>(code.data()+lo)));
                uz=_mm256_inserti128_si256(uz,_mm_loadu_si128(reinterpret_cast<const __m128i*>(code.data()+hi)),1);
                const auto key=_mm512_cvtepu16_epi32(uz);
                const auto lam=_mm512_i32gather_ps(key,expectation.data(),4);
                auto ew=_mm512_castps256_ps512(_mm256_loadu_ps(signal.data()+lo));
                ew=_mm512_mask_expandloadu_ps(ew,0xff00,signal.data()+hi);
                if(lo<hi){
                    _mm512_storeu_ps(S.data()+lo*2,s);_mm512_storeu_ps(M.data()+lo*2,m);
                }else{
                    const auto f=_mm512_loadu_ps(S.data()+hi*2),g=_mm512_loadu_ps(M.data()+hi*2);
                    const auto se=_mm512_add_ps(_mm512_shuffle_f32x4(f,f,0x4e),s);
                    const auto me=_mm512_add_ps(_mm512_shuffle_f32x4(g,g,0x4e),m);
                    const auto level=adjust(_mm512_and_si512(key,_mm512_set1_epi32(255)),se,me,k,b);
                    _mm_storel_epi64(reinterpret_cast<__m128i*>(flat.data()+lo),level);
                    _mm_storel_epi64(reinterpret_cast<__m128i*>(flat.data()+hi),_mm_srli_si128(level,8));
                }
                s=_mm512_mul_ps(_mm512_add_ps(s,ew),decay);
                m=_mm512_mul_ps(_mm512_add_ps(m,lam),decay);
            }
            for(size_t top=0;top<h;top+=8){
                __m128i x[8];
                for(int a=0;a<8;++a)x[a]=_mm_cvtepu8_epi16(_mm_loadl_epi64(reinterpret_cast<const __m128i*>(flat.data()+(top+a)*8)));
                transpose(x);
                for(int a=0;a<count;++a){
                    auto z=C.rd[ids[a]].z;if(top>=z.size())continue;
                    auto mask=(1U<<std::min<size_t>(z.size()-top,8))-1;
                    _mm_mask_storeu_epi8(z.data()+top,mask,_mm_cvtepi16_epi8(x[a]));
                }
            }
        }
    };
    void condition(ChunkData& C,const Incidence& tape,ErrorFront& block,const Effects& effects,size_t start,size_t stop) {
        struct Queue {size_t index[8];int n=0;};
        using Set=std::array<Queue,1+std::numeric_limits<size_t>::digits>;
        std::vector<Set> queues(lab.size());
        for(size_t i=start;i<stop;++i){
            const auto& md=of(C.rd[i]);
            if(md.th_k>1e8)continue;
            auto& q=queues[C.rd[i].mc][std::bit_width(C.rd[i].z.size())];
            q.index[q.n++]=i;
            if(q.n==8){block.update(C,md,tape,effects,q.index,q.n);q.n=0;}
        }
        for(auto& shape:queues)for(auto& q:shape)if(q.n){
            const auto& md=of(C.rd[q.index[0]]);
            if(q.n==1)smooth_one(C,C.rd[q.index[0]],effects);
            else block.update(C,md,tape,effects,q.index,q.n);
        }
    }
#endif
    // For the first pile, a mismatch is the only consumer of a column.
    // It uses one pair of alternative sums and one pair of reference
    // sums, in the original order. A missing alternative sets its trace
    // to zero even for a zero-weight read. The final pile remains full.
    void first_effects(const ChunkData& C,Effects& effects){
        reset_pile(C);
        Positions needed;
        needed.reset(C.rb.size());
        for(const auto& r:C.rd)if(r.w>0){
            const Says& T=of_weight(here(r));
            const auto& book=books[r.mc];
            for(const auto& b:r.m){
                const int first=std::max({0,C.wb-b.r,r.qb-b.q});
                const int last=std::min({b.len,C.we-b.r,r.qe-b.q});
                if(first>=last)continue;
                const int p=b.r+first-C.wb,q=b.q+first;
                Positions::differences(r.s,q,C.rb.data()+p,last-first,[&](int i){
                    const int j=q+i,c=r.s.raw(j),level=r.q.raw(j);
                    if(level<3 || r.shadow(j))return;
                    auto& P=pl[p+i];
                    const auto& t=T[book(C.wb+p+i,c,level,r.rev)];
                    P.A[c]+=t[2];P.H[c]+=t[3];
                    P.c[c]+=P.c[c]<65000;
                    needed.mark(p+i);
                });
            }
        }
        for(const auto& r:C.rd)if(r.w>0){
            const Says& T=of_weight(here(r));
            const auto& book=books[r.mc];
            for(const auto& b:r.m){
                const int first=std::max({0,C.wb-b.r,r.qb-b.q});
                const int last=std::min({b.len,C.we-b.r,r.qe-b.q});
                const int base=b.r-C.wb;
                if(first>=last)continue;
                needed.interval(base+first,base+last,[&](int p){
                    const int j=b.q+(p-base),c=r.s.raw(j),level=r.q.raw(j);
                    if(c!=C.rb[p] || level<3 || r.shadow(j))return;
                    auto& P=pl[p];
                    const auto& t=T[book(C.wb+p,c,level,r.rev)];
                    P.R+=t[0];P.HR+=t[1];
                });
            }
        }
        effects.resize(C.rb.size());
        const double prior=std::log(md.pi_snp/3);
        needed.interval(0,int(C.rb.size()),[&](int p){
            const auto& P=pl[p];
            for(int b=0;b<4;++b)if(P.c[b]){
                const double t=std::max(double(P.A[b])+P.R,double(P.H[b])+P.HR)+prior;
                effects[p][b]=float(1/(1+std::exp(std::clamp(t,-40.,40.))));
            }
        });
    }
    void settle_errors(ChunkData& C) {
        prepare_levels(C);
        zstore.clear();
        const bool smooth=std::any_of(lab.begin(),lab.end(),[](const Model* m){return !(m->th_k>1e8);});
        Effects effects;
        LevelChanges changes;
        std::vector<uint8_t> strip;
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
        const bool wide=__builtin_cpu_supports("avx512f") && __builtin_cpu_supports("avx512bw") && __builtin_cpu_supports("avx512vl") && __builtin_cpu_supports("avx2");
        Incidence tape;
        Plane dense;
        ErrorFront block;
#endif
        if(smooth)first_effects(C,effects);
        reset_pile(C);
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
        if(wide)dense.clear(C);
#endif
        for(size_t first=0,stop;first<C.rd.size();first=stop){
            // Half an arena extent per plane, or one complete long read.
            stop=first+1;
            size_t n=C.rd[first].s.n;
            while(stop<C.rd.size() && n+C.rd[stop].s.n<=Store::extent/2)n+=C.rd[stop++].s.n;
            strip.resize((1+smooth)*n);
            size_t at=0;
            for(size_t i=first;i<stop;++i){
                auto& r=C.rd[i];
                write_levels(C,r,strip.data()+at);
                at+=r.s.n;
            }
            if(smooth)std::memcpy(strip.data()+n,strip.data(),n);
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
            if(wide){
                tape.place(C,first,stop);
                if(smooth)condition(C,tape,block,effects,first,stop);
                column_pile(C,tape,dense,first,stop);
            }else
#endif
            {
                for(size_t i=first;i<stop;++i){
                    auto& r=C.rd[i];
                    if(smooth && !(of(r).th_k>1e8))smooth_one(C,r,effects);
                    add_row(C,r);
                }
            }
            for(size_t i=first;i<stop;++i){
                auto& r=C.rd[i];
                if(of(r).th_k>1e8){r.z={};r.predictor=&books[r.mc];}
                else if(changes.put(zstore,r.z,r.z.p+n,r.z.p,r.s.n))r.predictor=&books[r.mc];
            }
        }
#if defined(__x86_64__) && (defined(__GNUC__) || defined(__clang__))
        if(wide)publish_columns(C,dense);
#endif
    }
    // The changes that a call stands for, each without the bases that it shares with the reference
    static std::vector<Ev> changes_in(const Call& c) {
        std::vector<Ev> v;
        for (auto& a : c.alt) {
            size_t r = c.ref.size(), q = a.size(), k = 0;
            while (k < r && k < q && c.ref[k] == a[k]) ++k;
            while (r > k && q > k && c.ref[r - 1] == a[q - 1]) --r, --q;
            v.push_back({c.pos + (int)k, (int)(r - k), a.substr(k, q - k)});
        }
        return v;
    }
    std::map<int, std::vector<std::vector<Ev>>> copies_of_window;  // the changes that every window wrote, by copy
    std::vector<std::vector<Ev>> together;                         // haplotypes among which a place is judged once more
    // Calls that touch are judged once more together: a repeat judged on its own, a single site and a window can each have taken the same difference
    // of the reads for a change of their own, none knowing of the others. by: who made each call. Relatives go through the places that they have in common
    void agree(const ChunkData& C, std::vector<int> by, int ploidy) {
        if (meet && meet->tumour() >= 0) return;  // new changes stand alone
        struct At {
            int a, b;
            size_t i;
            std::vector<Ev> ev;
            bool len;
        };
        std::vector<At> v;
        const auto& all_ = meet ? common : calls;
        std::vector<char> gone(all_.size(), 0);
        std::vector<Call> more;
        for (size_t i = 0; i < all_.size(); ++i) {
            At x{1 << 30, 0, i, changes_in(all_[i]), false};
            for (auto& e : x.ev) {
                x.a = std::min(x.a, e.pos);
                x.b = std::max(x.b, e.rl && !e.alt.empty() ? e.pos + e.rl : std::max(e.pos + e.rl, right_ext(C.ref, C.wb, e)));
                x.len |= !e.snp();
            }
            v.push_back(std::move(x));
        }
        std::sort(v.begin(), v.end(), [](const At& x, const At& y) { return x.a != y.a ? x.a < y.a : x.b != y.b ? x.b < y.b : x.i < y.i; });
        if (meet)
            meet->share(this->self, "copies of windows", copies_of_window, [](const auto& v) {
                auto all = *v[0];
                for (size_t p = 1; p < v.size(); ++p)
                    for (auto& [w, on] : *v[p])
                        for (auto& x : on)
                            if (auto& y = all[w]; std::find(y.begin(), y.end(), x) == y.end()) y.push_back(x);
                for (auto* x : v) *x = all;
            });
        auto judge = [&](auto&& self, size_t i, size_t j) -> void {
            if (j - i < 2) return;
            std::set<Ev> all;
            bool len = false, two = false;
            for (size_t k = i; k < j; ++k) {
                all.insert(v[k].ev.begin(), v[k].ev.end());
                len |= v[k].len;
                two |= by[v[k].i] != by[v[i].i];
            }
            if (!len || !two) return;
            int a = v[i].a, b = v[i].b;
            for (size_t k = i; k < j; ++k) b = std::max(b, v[k].b);
            // Every combination of the changes; where these are many, of what each source of the calls has found: a window two copies, the others single changes
            together.assign(1, {});
            auto times = [&](std::vector<std::vector<Ev>> also) {
                const size_t n = together.size();
                for (auto& x : also)
                    for (size_t k = 0; k < n && !x.empty(); ++k) {
                        together.push_back(together[k]);
                        auto& y = together.back();
                        y.insert(y.end(), x.begin(), x.end());
                        std::sort(y.begin(), y.end());
                    }
            };
            if (all.size() <= 5)
                for (auto& e : all) times({std::vector<Ev>{e}});
            else {
                std::set<int> of;
                for (size_t k = i; k < j && together.size() <= 40; ++k)
                    if (of.insert(by[v[k].i]).second) {
                        std::vector<std::vector<Ev>> x;
                        if (const auto w = copies_of_window.find(by[v[k].i]); w != copies_of_window.end())
                            for (auto& on : w->second) {
                                std::vector<Ev> y;
                                for (auto& e : on)
                                    if (e.pos >= a && e.pos < std::max(b, a + 1)) y.push_back(e);
                                if (std::find(x.begin(), x.end(), y) == x.end()) x.push_back(std::move(y));
                            }
                        else
                            for (auto& e : v[k].ev) x.push_back({e});
                        times(std::move(x));
                    }
            }
            together.erase(together.begin());
            if (together.size() > 40) {  // too many: cut where the gap is widest, in the middle if several are
                size_t at = i + 1;
                int wide = -(1 << 30), mid = 1 << 30, e = v[i].b;
                for (size_t k = i + 1; k < j; e = std::max(e, v[k].b), ++k) {
                    const int g = v[k].a - e, m = std::abs((int)(2 * k) - (int)(i + j));
                    if (g > wide || (g == wide && m < mid)) {
                        wide = g;
                        mid = m;
                        at = k;
                    }
                }
                self(self, i, at);
                self(self, at, j);
                return;
            }
            if (b - a > WMAX) return;
            // on how many copies every change is, as it was told and as it is now
            auto copies = [](std::map<Ev, int>& m, const Call& c, const std::vector<Ev>& ev) {
                for (size_t k = 0; k < ev.size(); ++k) m[ev[k]] += (c.g0 == (int)k + 1) + (c.g1 == (int)k + 1);
            };
            std::map<Ev, int> told, tell;
            for (size_t k = i; k < j; ++k) copies(told, (meet ? common : calls)[v[k].i], v[k].ev);
            const size_t had_common = common.size();
            std::vector<Call> was;
            was.swap(calls);
            window(C, C.covering(a - 5, b + 5), a, b, {all.begin(), all.end()}, ploidy, TOGETHER);
            std::vector<Call> now;
            now.swap(calls);
            calls.swap(was);
            std::set<Ev> left;
            for (auto& c : now) {
                const auto ev = changes_in(c);
                left.insert(ev.begin(), ev.end());
                copies(tell, c, ev);
            }
            bool same = told == tell;
            if (meet) {
                meet->share(this->self, "changes left", left, [](const auto& v) {
                    auto all = *v[0];
                    for (auto* x : v) all.insert(x->begin(), x->end());
                    for (auto* x : v) *x = all;
                });
                meet->share(this->self, "told alike", same, [](const auto& v) {
                    const bool all = std::all_of(v.begin(), v.end(), [](const bool* x) { return *x; });
                    for (auto* x : v) *x = all;
                });
            }
            if (left.empty() || same) {
                common.resize(had_common);
                return;
            }
            for (size_t k = i; k < j; ++k) gone[v[k].i] = 1;
            for (auto& c : now) more.push_back(std::move(c));
        };
        for (size_t i = 0, j; i < v.size(); i = j) {
            int e = v[i].b;
            bool len = v[i].len, window = by[v[i].i] >= 0;
            for (j = i + 1; j < v.size();) {
                size_t to = v[j].a - e <= 10 ? j + 1 : j;
                // and those that change the length, one of them by a window, if the reads of the one show that of the other
                for (size_t k = j; k < v.size() && len && v[k].a - e <= 100; ++k)
                    if (v[k].len && (window || by[v[k].i] >= 0) && (v[k].a <= ties(C, v[i].a, e, C.wb, C.we)[1] || ties(C, v[k].a, v[k].b, C.wb, C.we)[0] < e)) to = k + 1;
                if (to == j) break;
                for (; j < to; ++j) {
                    e = std::max(e, v[j].b);
                    len |= v[j].len;
                    window |= by[v[j].i] >= 0;
                }
            }
            judge(judge, i, j);
        }
        if (meet) {
            std::vector<int> remap(common.size(), -1);
            std::vector<Call> kept_common;
            for (size_t i = 0; i < common.size(); ++i)
                if (i >= gone.size() || !gone[i]) {
                    remap[i] = (int)kept_common.size();
                    kept_common.push_back(std::move(common[i]));
                    kept_common.back().place = remap[i];
                }
            common.swap(kept_common);
            std::vector<Call> k;
            for (auto& c : calls)
                if (c.place < 0 || (c.place < (int)remap.size() && remap[c.place] >= 0)) {
                    if (c.place >= 0) c.place = remap[c.place];
                    k.push_back(std::move(c));
                }
            for (auto& c : more) {
                if (c.place >= 0) c.place = remap[c.place];
                k.push_back(std::move(c));
            }
            calls.swap(k);
        } else {
            std::vector<Call> k;
            for (size_t i = 0; i < calls.size(); ++i)
                if (!gone[i]) k.push_back(std::move(calls[i]));
            for (auto& c : more) k.push_back(std::move(c));
            calls.swap(k);
        }
    }
    std::set<int> solved;  // tracts of this chunk that the closed-form genotyper has taken
    typedef std::array<double, Growth::K> Shares;  // a number for every pair of shares
    std::set<int> judged;  // those of which it has said, or will say, whether they have changed in a tumour
    std::set<int> apart;   // of these, the ones that wait for the window that solves what stands beside them
    std::map<int, std::array<int, 2>> alike;  // and those that have not changed by their own law, although reads show it: start and end
    // insertions and deletions that the reads of this chunk show more often than the machine alone would make them, and those outside repeats that
    // they do not
    std::set<Ev> likely, slight;
    // log Bayes factor of "any share of the reads shows it" against "the machine makes it with chance p in a read": k of n reads show it
    static double any_share(double k, double n, double p) { return lbeta(k + 1, n - k + 1) - k * std::log(p) - (n - k) * std::log1p(-p); }
    // Can this change of single reads be more than an error? Only such changes make up haplotypes
    bool plausible(const ChunkData& C, const Ev& e) const {
        if (e.snp()) {
            const Pile& P = pl[e.pos - C.wb];
            const int c = b2i(e.alt[0]);
            if (c > 3 || !P.c[c]) return false;
            const double k = P.c[c], n = P.n;
            return std::max({(double)P.A[c] + P.R, (double)P.H[c] + P.HR, lbeta(k + 1, n - k + 1) + P.H[c]}) + std::log(md.pi_snp / 3) > -6;
        }
        return (e.rl && !e.alt.empty()) || likely.count(e);
    }
    // chance that the machine makes a change of the reference in a read
    double makes(const Model& md, const ChunkData& C, const Ev& e) const {
        if (e.snp() || (e.rl && !e.alt.empty())) return md.e_mean;
        const int L = e.rl ? e.rl : (int)e.alt.size();
        if (const int t = C.tract_of(e); t >= 0) {
            const Tract& T = C.tr[t];
            const int c = std::min(KC - 1, (T.e - T.s) / T.u), code = unit_code(C.rb.data(), T);
            return 1 - 0.5 * (stay(md, slip_class(T.u, code), c) + stay(md, slip_class(T.u, code, true), c));
        }
        if (!md.words.known()) return md.go_base * std::pow(md.ge, L - 1) * (right_ext(C.ref, C.wb, e) - e.pos + 1);
        const auto p = machine(md, C, e)[0];
        return 0.5 * (p[0] + p[1]);
    }
    // what the reads of one of the relatives show is looked at in all of them
    void pool_items(const ChunkData& C, std::vector<Item>& it, std::vector<Ev>& el) {
        struct Found {
            std::vector<Item>* it;
            std::vector<Ev>* el;
            Engine* E;
        } mine{&it, &el, this};
        meet->share(self, "evidence", mine, [&](const std::vector<Found*>& v) {
            std::map<int, Item> sites;
            std::map<Ev, Item> changes;
            std::map<std::pair<int, int>, Item> clips;
            std::set<Ev> sure;
            std::set<int> open;  // repeats that have changed in one of them
            auto put = [](auto& m, const auto& key, const Item& x) {
                const auto [at, fresh] = m.try_emplace(key, x);
                if (fresh) return;
                Item& y = at->second;
                y.a = std::min(y.a, x.a);
                y.b = std::max(y.b, x.b);
                y.llr = std::max(y.llr, x.llr);
                y.of |= x.of;
            };
            for (auto* f : v) {
                for (auto& x : *f->it)
                    if (x.kind == 0) put(sites, x.a, x);
                    else if (x.kind == 1) put(changes, (*f->el)[x.idx], x);
                    else put(clips, std::pair{x.a, x.b}, x);
                sure.insert(f->E->likely.begin(), f->E->likely.end());
            }
            std::vector<Item> I;
            std::vector<Ev> L;
            for (auto& x : sites) I.push_back(x.second);
            for (auto& [e, x] : changes) {
                x.idx = (int)L.size();
                L.push_back(e);
                I.push_back(x);
                if (const int t = C.tract_of(e); t >= 0) open.insert(t);
            }
            for (auto& x : clips) I.push_back(x.second);
            for (auto* f : v) {
                *f->it = I;
                *f->el = L;
                f->E->likely = sure;
                std::erase_if(f->E->slight, [&](const Ev& e) { return sure.count(e) > 0; });
                for (int t : open) f->E->alike.erase(t);
            }
        });
    }
    static bool by_a(const Item& x, const Item& y) {
        return x.a != y.a ? x.a < y.a : x.b < y.b;
    }
    // Votes, clip histograms and per-strand bounds are input to
    // discovery, not to assembly. Only accepted items cross this edge.
    void discover(ChunkData& C, int ploidy, std::vector<Item>& it, std::vector<Ev>& elist) {
        const int W = C.we - C.wb;
        prepare(C, it);
        std::vector<BaseEvidence> evidence;
        if (age) look(C, it, ploidy, evidence);
        ploidy_now = ploidy;
        for (auto& x : it) x.of = 1u << self;
        // where reads begin and end
        Changes evs;
        std::map<int, int> clipL, clipR;
        const int nm = machines();
        std::vector<int> from, to;
        std::vector<std::array<std::vector<int>, 2>> from2(nm), to2(nm);  // by machine and strand
        auto upto = [](const std::vector<int>& v, int x) { return (int)(std::upper_bound(v.begin(), v.end(), x) - v.begin()); };
        for (int i = 0; i < (int)C.rd.size(); ++i) {
            const Rd& r = C.rd[i];
            if (r.w <= 0) continue;
            from.push_back(std::max(0, r.pos - C.wb));
            to.push_back(std::clamp(r.end - C.wb, 0, W));
            from2[r.mc][r.rev].push_back(from.back());
            to2[r.mc][r.rev].push_back(to.back());
            changes_of(C, i, evs);
            auto good = [&](int a, int b) {
                double s = 0;
                for (int k = a; k < b; ++k) s += r.q[k];
                return b > a && s / (b - a) >= 18;
            };
            if (r.w >= 0.99) {
                if (r.lclip >= 10 && good(r.qb, r.lclip)) clipL[r.pos]++;
                if (r.rclip >= 10 && good(r.qe - r.rclip, r.qe)) clipR[r.end]++;
            }
        }
        for (auto* v : {&from, &to}) std::sort(v->begin(), v->end());
        for (auto* w : {&from2, &to2})
            for (auto& v : *w)
                for (auto& x : v) std::sort(x.begin(), x.end());
        // reads of machine m on strand z over [a, b)
        auto spanning = [&](int m, int z, int a, int b) {
            const int x = std::clamp(a - 4 - C.wb, 0, W), y = std::clamp(b + 3 - C.wb, 0, W);
            return upto(from2[m][z], x) - upto(to2[m][z], y);
        };
        // indel evidence: (a) length changes of one repeat tract pooled over its reads, (b) one recurrent event, (c) large indels pooled over
        // placement jitter
        {
            evs.close();
            std::vector<int> re(evs.size()), tof(evs.size(), -1);
            // log-odds of a change on one copy or both against errors: of the reads of every machine over [a, b) those in v show it, and the machine
            // makes it with chance rate(m)
            auto test = [&](const std::vector<std::span<const int>>& v, int a, int b, auto rate) {
                std::vector<double> k(nm, 0.0);
                for (auto x : v) {
                    std::vector<double> part(nm, 0.0);
                    for (int y : x) part[C.rd[y].mc] += C.rd[y].w;
                    for (int m = 0; m < nm; ++m) k[m] += part[m];
                }
                double het = 0, hom = 0;
                for (int m = 0; m < nm; ++m) {
                    const double e = std::clamp((double)rate(m), 1e-6, 0.97);
                    const int n = std::max(std::max(0, spanning(m, 0, a, b) + spanning(m, 1, a, b)), (int)std::ceil(k[m]));
                    het += k[m] * std::log(0.5 / e + 0.5) + (n - k[m]) * std::log(0.5 + 0.5 * e);
                    hom += k[m] * std::log(0.97 / e) + (n - k[m]) * std::log(0.03 / (1 - e));
                }
                return ploidy == 1 ? hom : std::max(het, hom);
            };
            auto push = [&](const Ev& e, int a, int b, double llr) {
                it.push_back({std::min(a, e.pos), std::max({b, right_ext(C.ref, C.wb, e), e.pos + e.rl}), 1, (int)elist.size(), llr, 1u << self});
                elist.push_back(e);
            };
            const bool some = meet && meet->tumour() == self;  // any share of the copies of a tumour can have changed
            likely.clear();
            slight.clear();
            alike.clear();
            std::map<int, std::vector<size_t>> byT;
            std::vector<size_t> big;
            for (size_t i = 0; i < evs.size(); ++i) {
                const Ev& e = evs.event(i);
                re[i] = right_ext(C.ref, C.wb, e);
                int t = C.tract_of(e), len = e.rl ? e.rl : (int)e.alt.size();
                if (t >= 0) {
                    tof[i] = t;
                    byT[t].push_back(i);
                }
                if (len >= 5 && (t < 0 || len > TG * C.tr[t].u)) big.push_back(i);
            }
            struct Trial {
                int tract;
                double llr;
                bool seen=false,unchanged=false;
                std::array<double,TS> weights{};
            };
            std::vector<Trial> trials;
            for (auto& kv : byT) {
                const Tract& T = C.tr[kv.first];
                int a = T.s + C.wb, b = T.e + C.wb, c = std::min(KC - 1, (T.e - T.s) / T.u), sc = slip_class(T.u, unit_code(C.rb.data(), T));
                std::vector<std::span<const int>> v;
                for (size_t x : kv.second) v.push_back(evs.reads(x));
                const int back = slip_class(T.u, unit_code(C.rb.data(), T), true);
                if (some) {
                    std::map<Ev, double> n;
                    std::vector<double> k(nm, 0.0);
                    double any = std::log(2 * meet->alike.fresh * meet->alike.growth.length * gp.m[pair_class(T.u, unit_code(C.rb.data(), T))][c] + 1e-12);
                    for (size_t x : kv.second) {
                        const Ev ev_x = evs.event(x);
                        for (int y : evs.reads(x)) n[ev_x] += C.rd[y].w, k[C.rd[y].mc] += C.rd[y].w;
                    }
                    for (int m = 0; m < nm; ++m)
                        if (const double all = std::max(k[m], (double)(spanning(m, 0, a, b) + spanning(m, 1, a, b))); all > 0)
                            any += any_share(k[m], all, std::clamp(1 - 0.5 * (stay(*lab[m], sc, c) + stay(*lab[m], back, c)), 1e-6, 0.97));
                    if (any > -9)
                        for (auto& [e, w] : n)
                            if (w >= 1.5) push(e, a, b, any), likely.insert(e);
                    continue;
                }
                double llr = test(v, a, b, [&](int m) { return 1 - 0.5 * (stay(*lab[m], sc, c) + stay(*lab[m], back, c)); });
                if (llr + std::log(md.pi_rep[sc][c]) > -6 && llr > -3)
                    trials.push_back({kv.first,llr});
            }
            // All these likelihoods see the same reads, phase, and local
            // ancestry. Only the subsequent evidence list is ordered.
            independent(trials.size(),[&](size_t i){
                auto& t=trials[i];
                const auto& repeat=C.tr[t.tract];
                const auto Q=loci_of(C,repeat,C.covering(C.wb+repeat.s-1,C.wb+repeat.e+1));
                if(std::all_of(Q.begin(),Q.end(),[](const TLoc& l){return l.o.empty();}))return;
                const TR R=score_locs(lab,gp,Q,ploidy);
                t.seen=true;
                t.unchanged=R.pv<(meet?0.01:0.5);
                if(!t.unchanged)t.weights=R.each();
            });
            for(const auto& t:trials)if(t.seen){
                const Tract& T=C.tr[t.tract];
                const int a=T.s+C.wb,b=T.e+C.wb;
                if(t.unchanged){alike[t.tract]={a,b};continue;}
                const auto& each=t.weights;
                for (int d = -TG; d <= TG; ++d) {
                    if (!d || each[d + TG] < sigm(-6)) continue;
                    Ev e{a, d < 0 ? -d * T.u : 0, ""};
                    for (int x = 0; x < d * T.u; ++x) e.alt.push_back(i2b(C.rb[T.s + x % T.u]));
                    left_norm(C.ref, C.wb, e, C.wb + 1);
                    push(e, a, b, t.llr);
                    likely.insert(e);
                }
            }
            for (size_t i = 0; i < evs.size(); ++i)
                if (tof[i] < 0) {
                    const Ev& e = evs.event(i);
                    int len = e.rl ? e.rl : (int)e.alt.size();
                    double llr;
                    if (std::all_of(lab.begin(), lab.end(), [](const Model* m) { return m->words.known(); })) {
                        // by machine and strand, against what the machine makes of this very place
                        double het = 0, hom = 0, any = 0;
                        std::vector<Two> k(nm, Two{0, 0});
                        for (int y : evs.reads(i)) k[C.rd[y].mc][C.rd[y].rev] += C.rd[y].w;
                        for (int m = 0; m < nm; ++m) {
                            const auto p = machine(*lab[m], C, e)[0];
                            for (int z = 0; z < 2; ++z) {
                                const double r = std::clamp(p[z], 1e-6, 0.8), n = std::max(k[m][z], (double)spanning(m, z, e.pos, re[i]));
                                het += k[m][z] * std::log(0.5 / r + 0.5) + (n - k[m][z]) * std::log(0.5 + 0.5 * r);
                                hom += k[m][z] * std::log(std::max(1.0, 0.97 / r)) + (n - k[m][z]) * std::log(0.03 / (1 - r));
                                if (n > 0) any += any_share(k[m][z], n, r);
                            }
                        }
                        llr = ploidy == 1 ? hom : std::max(het, hom);
                        if (some) llr = std::max(llr, any);
                        (std::max(llr, any) + std::log(md.pi_indel) > -6 ? likely : slight).insert(e);
                    } else {
                        auto err = [&](int m) { return lab[m]->go_base * std::pow(lab[m]->ge, len - 1) * (re[i] - e.pos + 1); };
                        llr = test({evs.reads(i)}, e.pos, re[i], err);
                    }
                    if (llr + std::log(md.pi_indel) > -6) push(e, e.pos, re[i], llr);
                }
            for (size_t i = 0; i < big.size();) {
                size_t j = i;
                int a = evs.event(big[i]).pos, b = re[big[i]];
                std::vector<std::span<const int>> v;
                while (j < big.size() && evs.event(big[j]).pos <= b + 10) {
                    b = std::max(b, re[big[j]]);
                    v.push_back(evs.reads(big[j]));
                    ++j;
                }
                std::vector<double> r(nm);
                for (int m = 0; m < nm; ++m) r[m] = lab[m]->go_base * std::pow(lab[m]->ge, 4.0) * (b - a + 10);
                // a repeat that has changed by more than its own law covers: how often does the machine itself show that?
                for (size_t x = i; x < j; ++x)
                    if (const int t = tof[big[x]]; t >= 0) {
                        const Tract& T = C.tr[t];
                        const int c = std::min(KC - 1, (T.e - T.s) / T.u);
                        for (int m = 0; m < nm; ++m)
                            for (bool z : {false, true}) {
                                const auto& p = lab[m]->shown[slip_class(T.u, unit_code(C.rb.data(), T), z)][c][NQB / 2];
                                double s = 0;
                                for (int n = 0; n < KC + KD; ++n)
                                    if (std::abs(n - c) > TG && (n < c) == (evs.event(big[x]).rl > 0)) s += p[n];
                                r[m] = std::max(r[m], s);
                            }
                    }
                double llr = test(v, a, b, [&](int m) { return r[m]; });
                if (llr + std::log(md.pi_indel) > -6)
                    for (size_t x = i; x < j; ++x) {
                        push(evs.event(big[x]), a, b, llr);
                        likely.insert(evs.event(big[x]));
                        slight.erase(evs.event(big[x]));
                    }
                i = j;
            }
        }
        for (auto* cm : {&clipL, &clipR})
            for (auto& kv : *cm) {
                const int at = std::clamp(kv.first - C.wb - (cm == &clipR ? 1 : 0), 0, W - 1), n = upto(from, at) - upto(to, at);
                double k = kv.second;
                if (k < 2 && n > 12) continue;
                double e = 2e-3;
                double het = k * std::log(0.5 / e) + (n - k) * std::log(0.5);
                if (het > 0) it.push_back({kv.first - 1, kv.first + 1, 2, -1, het, 1u << self});
            }
        if (meet) pool_items(C, it, elist);
        auto covering = [&](int a, int b) { return C.covering(a, b); };
        std::sort(it.begin(), it.end(), by_a);
        {
            std::vector<Item> keep;
            std::vector<uint32_t> error(it.size(), 0);  // the relatives in whose reads this is an error of one strand
            std::vector<int> base(it.size(), 4);        // and what they show
            // Only the age prior has changed since the first look. A site
            // contributes at most once to this ordered walk; edits of a
            // different query column do not change its observations or
            // frozen calibration. The artefact likelihood is keyed by the
            // competing alleles and is invalid when those change.
            size_t cursor=0;
            auto strand_error=[&](int p,int& alt){
                while(cursor<evidence.size() && evidence[cursor].position<p)++cursor;
                if(!meet && cursor<evidence.size() && evidence[cursor].position==p){
                    const auto& e=evidence[cursor++];
                    if(e.rb>=0){
                        const BasePosterior post(e,ploidy,md,around(p,p+1));
                        if(post.c1==e.one && post.c2==e.two)
                            return post.decision(post.total(e.art),e.art,e.sp,&alt);
                    }
                }
                return snp_site(C,covering(p,p+1),p,ploidy,false,&alt);
            };
            for (size_t i = 0; i < it.size(); ++i) {
                const Item& x = it[i];
                if (x.kind == 0 && x.of >> self & 1) {
                    int ab=-1;
                    if (strand_error(x.a,ab)<0 && ab>=0){
                        const auto cv=covering(x.a,x.a+1);
                        // One change can often be written in two ways, as a gap before a new base or behind it, say, and the reads of either strand may
                        // prefer different ones. So a base that most of its reads show beside the same change of length is not judged by itself
                        std::vector<int> with;
                        for (int y : cv) {
                            int rp;
                            const int q = q_ge(C.rd[y], x.a, rp);
                            if (q >= 0 && rp == x.a && C.rd[y].s[q] == ab) with.push_back(y);
                        }
                        const bool beside = std::any_of(it.begin(), it.end(), [&](const Item& g) {
                            if (g.kind != 1 || g.a > x.a + 10 || g.b < x.a - 10) return false;
                            const auto v = evs.find(elist[g.idx]);
                            auto has = [&](int y) { return !v.empty() && std::binary_search(v.begin(), v.end(), y); };
                            return 2 * std::count_if(with.begin(), with.end(), has) > (long)with.size();
                        });
                        if (beside) continue;
                        base[i] = ab;
                        error[i] = 1u << self;
                    }
                }
            }
            std::vector<BaseEvidence>().swap(evidence);
            if (meet)
                meet->share(self, "errors", error, [](const auto& v) {
                    auto all = *v[0];
                    for (auto* x : v)
                        for (size_t i = 0; i < all.size(); ++i) all[i] |= (*x)[i];
                    for (auto* x : v) *x = all;
                });
            // it is one if the reads of all who show it say so. What one of them set aside alone would look new in the others
            for (size_t i = 0; i < it.size(); ++i) {
                const Item& x = it[i];
                if (x.kind || x.of & ~error[i]) {
                    keep.push_back(x);
                    continue;
                }
                for (int y : covering(x.a, x.a + 1)) {
                    Rd& r = C.rd[y];
                    int rp;
                    const int q = q_ge(r, x.a, rp);
                    if (q >= 0 && rp == x.a && r.s[q] == base[i] && base[i] < 4) r.hide(C.store, q);
                }
            }
            it.swap(keep);
        }
        copies_of_window.clear();
    }
    void run(ChunkData& C, int ploidy) {
        std::vector<Item> it;
        std::vector<Ev> elist;
        discover(C, ploidy, it, elist);
        auto covering = [&](int a, int b) { return C.covering(a, b); };
        // by: who made a call, the number of the window or, for repeats and single sites, a number of its own
        tract_stage(C, it, elist, ploidy);
        std::vector<int> by;
        auto made = [&](int window) {
            while (by.size() < (meet ? common : calls).size()) by.push_back(window < 0 ? -1 - (int)by.size() : window);
        };
        made(-1);
        // active regions: neighbouring evidence is solved jointly; regions whose candidate haplotypes reach into each other are merged first
        std::vector<Reg> R;
        // changes that can be written over more than WMAX bases show very long repeats. All length changes in there of at least half a unit are
        // theirs; what else lies in them stands on its own
        lone.clear();
        for (auto& x : it)
            if (x.kind == 1 && x.b - x.a > WMAX) {
                const Ev& c = elist[x.idx];
                const int a = c.pos, b = std::max(c.pos + c.rl, right_ext(C.ref, C.wb, c)), u = std::abs((int)c.alt.size() - c.rl);
                if (b - a <= WMAX) continue;
                if (lone.empty() || a > lone.back().b) lone.push_back({a, b, u});
                else {
                    auto& g = lone.back();
                    g.a = std::min(g.a, a);
                    g.b = std::max(g.b, b);
                    g.unit = std::min(g.unit, u);
                }
            }
        if (!lone.empty()) {
            std::vector<Item> k;
            for (auto& x : it) {
                if (x.kind == 1) {
                    const Ev& c = elist[x.idx];
                    if (of_long(c)) continue;
                    if (x.b - x.a > WMAX) {
                        x.a = c.pos;
                        x.b = std::max(c.pos + c.rl, right_ext(C.ref, C.wb, c));
                    }
                }
                k.push_back(x);
            }
            it.swap(k);
            std::sort(it.begin(), it.end(), by_a);
        }
        // a run of evidence longer than 400 bases is cut at its widest gap (the most central one if several are equally wide), again and again
        auto cut = [&](auto&& self, size_t i, size_t j) -> void {
            int b = it[i].b, mid = 0;
            size_t at = j;
            int wide = -1;
            for (size_t k = i; k < j; ++k) b = std::max(b, it[k].b);
            if (b - it[i].a > 400)
                for (int e = it[i].b, k = (int)i + 1; k < (int)j; e = std::max(e, it[k].b), ++k) {
                    const int gap = it[k].a - e, m = std::abs(it[k].a + e - it[i].a - b);
                    if (gap >= 0 && (gap > wide || (gap == wide && m < mid))) {
                        wide = gap;
                        mid = m;
                        at = k;
                    }
                }
            if (at < j) {
                self(self, i, at);
                self(self, at, j);
                return;
            }
            bool len = false;
            for (size_t k = i; k < j; ++k) len |= it[k].kind != 0;
            R.push_back({i, j, it[i].a, b, len || j - i >= 3, len});
        };
        for (size_t i = 0; i < it.size();) {
            size_t j = i + 1;
            for (int e = it[i].b; j < it.size() && it[j].a - e <= 10; ++j) e = std::max(e, it[j].b);
            cut(cut, i, j);
            i = j;
        }
        // the changes that each piece of evidence stands for
        std::vector<std::vector<Ev>> act(it.size());
        for (size_t x = 0; x < it.size(); ++x)
            if (it[x].kind == 1) act[x].push_back(elist[it[x].idx]);
            else if (it[x].kind == 0) {
                int p = it[x].a - C.wb;
                for (int c = 0; c < 4; ++c)
                    if (c != C.rb[p] && pl[p].c[c] >= 2) act[x].push_back({it[x].a, 1, std::string(1, i2b(c))});
            }
        if (meet)
            meet->share(self, "changes", act, [](const auto& v) {
                auto all = *v[0];
                for (size_t x = 0; x < all.size(); ++x) {
                    std::set<Ev> s;
                    for (auto* y : v) s.insert((*y)[x].begin(), (*y)[x].end());
                    all[x].assign(s.begin(), s.end());
                }
                for (auto* y : v) *y = all;
            });
        auto events_of = [&](const Reg& g) {
            std::vector<Ev> v;
            for (size_t x = g.i; x < g.j; ++x) v.insert(v.end(), act[x].begin(), act[x].end());
            return v;
        };
        std::vector<Reg> M;
        std::vector<Plan> plans;
        for (auto& g : R) {
            Reg h = g;
            Plan plan;
            if (g.ns && g.b >= C.beg - 1000 && g.a <= C.end + 1000) window(C, covering(g.a - 5, g.b + 5), h.a, h.b, events_of(g), ploidy, PROBE, &plan);
            // they are one if their changes meet, and if both change the length and the reads of the one show that of the other: a repeat that has grown at its
            // far end would look as if it had at this one
            auto meets = [&](const Reg& x, const Reg& y) {
                return y.a <= x.b || (x.len && y.len && (y.a <= ties(C, x.a, x.b, C.wb, C.we)[1] || ties(C, y.a, y.b, C.wb, C.we)[0] < x.b));
            };
            while (!M.empty() && (M.back().ns || h.ns) && meets(M.back(), h) && std::max(h.b, M.back().b) - std::min(h.a, M.back().a) <= WMAX) {
                h.a = std::min(h.a, M.back().a);
                h.b = std::max(h.b, M.back().b);
                h.i = M.back().i;
                h.ns = true;
                h.len |= M.back().len;
                M.pop_back();
                plans.pop_back();
            }
            if (h.i != g.i || h.a != g.a || h.b != g.b) plan = {};
            M.push_back(h);
            plans.push_back(std::move(plan));
        }
        regs.swap(M);
        std::vector<Reg>().swap(R);
        std::vector<Ev>().swap(elist);
        // Runs only after all merges and all primary exclusions have
        // completed. Joining by original index also preserves the order
        // of isolated substitutions relative to haplotype calls.
        std::vector<size_t> work;
        for(size_t i=0;i<regs.size();++i) {
            const auto& g=regs[i];
            if(dispatch && g.ns && g.b-g.a<=WMAX && g.b>=C.beg-BEYOND && g.a<=C.end+BEYOND)work.push_back(i);
        }
        std::vector<std::vector<Call>> pending(work.size());
        std::vector<std::vector<std::vector<Ev>>> pending_copies(work.size());
        auto solve=[&](Workers& f,size_t k){
            const size_t id=work[k];
            const auto& g=regs[id];
            int a=g.a,b=g.b;
            calculate(f,pending[k],int(id),C,covering(a-5,b+5),a,b,events_of(g),ploidy,SOLVE,&plans[id],&pending_copies[k]);
            plans[id] = {};
        };
        if(dispatch)dispatch->windows(fitters,work.size(),solve);
        size_t joined=0;
        for (int own = 0; own < (int)regs.size(); ++own) {
            const Reg& g = regs[own];
            if (g.b < C.beg - BEYOND || g.a > C.end + BEYOND) continue;
            // where evidence overlaps without a gap over more than WMAX bases, reads of many places have piled up: no two haplotypes explain them,
            // and only the substitutions are judged, one by one
            if (!g.ns || g.b - g.a > WMAX) {
                for (size_t x = g.i; x < g.j; ++x)
                    if (it[x].kind == 0 && here(C, it[x].a)) snp_site(C, covering(it[x].a, it[x].a + 1), it[x].a, ploidy);
                made(-1);
            } else {
                if(dispatch){
                    const size_t j = joined++;
                    if (!pending_copies[j].empty()) copies_of_window[own] = std::move(pending_copies[j]);
                    for(auto& c:pending[j])calls.push_back(std::move(c));
                } else {
                    int a=g.a,b=g.b;
                    std::vector<std::vector<Ev>> wc;
                    calculate(fitters,calls,own,C,covering(a-5,b+5),a,b,events_of(g),ploidy,SOLVE,&plans[own],&wc);
                    if (!wc.empty()) copies_of_window[own] = std::move(wc);
                    plans[own] = {};
                }
                made(own);
            }
        }
        for (auto& g : lone) long_repeat(C, g.a, g.b, g.unit, ploidy);
        made(-1);
        agree(C, by, ploidy);
        if (meet && self == meet->tumour() && meet->alike.growth.learning) {
            auto& g = meet->alike.growth;
            double n = 0;
            for (auto& w : C.cov) n += std::max(0, std::min(w[1] + C.wb, C.end) - std::max(w[0] + C.wb, C.beg));
            g.looked[0] += ploidy * n;
            g.looked[1] += ploidy * n * md.pi_indel / md.pi_snp;
            for (auto& T : C.tr)
                if (T.s + C.wb >= C.beg && T.s + C.wb < C.end)
                    g.looked[1] += ploidy * gp.m[pair_class(T.u, unit_code(C.rb.data(), T))][std::min(KC - 1, (T.e - T.s) / T.u)];
        }
        for (auto& c : common)
            if (c.pos < C.beg || c.pos >= C.end) c.grown.clear();
        likely.clear();
        slight.clear();
        calls.erase(std::remove_if(calls.begin(), calls.end(), [&](const Call& c) { return c.pos < C.beg || c.pos >= C.end; }), calls.end());
    }
};
}  // namespace hap
