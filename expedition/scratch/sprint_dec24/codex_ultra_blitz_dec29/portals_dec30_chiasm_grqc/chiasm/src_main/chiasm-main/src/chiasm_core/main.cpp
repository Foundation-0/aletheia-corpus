#include <cstdlib>
#include <iostream>
#include <string>
#if defined(__GLIBC__)
#include <malloc.h>
#endif
#include "caller.hpp"
#include "trio_joint.hpp"
#include "somatic.hpp"

void print_usage() {
    std::cerr << "Usage:\n"
              << "  chiasm_cli [call|sv|small] -b <in.bam> [-b <more.bam> ...] -f <ref.fa> -o <out.vcf> "
              << "[-r chrom:beg-end] [-t threads] [-s sample] [--paradigm unified|mdl|flow|cavity] [-q]\n"
              << "  chiasm_cli family -b <child.bam> [-m <mother.bam>] [-p <father.bam>] -f <ref.fa> -o <out.vcf> "
              << "[-r chrom:beg-end] [-t threads] [-q]\n"
              << "  chiasm_cli somatic -b <tumor.bam> -n <normal.bam> -f <ref.fa> -o <out.vcf> "
              << "[-r chrom:beg-end] [-t threads] [--tumor-name TUMOR] [--normal-name NORMAL] [-q]\n";
}

int main(int argc, char** argv) {
#if defined(__GLIBC__)
    mallopt(M_MMAP_THRESHOLD, 4 * 1024 * 1024);
    mallopt(M_TRIM_THRESHOLD, 4 * 1024 * 1024);
#endif
    // a family: -b child, -m mother, -p father (each may be given more than once, for several machines)
    if (argc > 1 && std::string(argv[1]) == "family") {
        chiasm::TrioJointConfig c;
        std::array<std::vector<std::string>, 3> f;
        try {
            auto need = [&](int& i, const std::string& flag) -> std::string {
                if (i + 1 >= argc) throw std::runtime_error("missing argument for " + flag);
                return argv[++i];
            };
            for (int i = 2; i < argc; ++i) {
                const std::string a = argv[i];
                if (a == "-b" || a == "--bam") f[0].push_back(need(i, a));
                else if (a == "-m" || a == "--maternal") f[1].push_back(need(i, a));
                else if (a == "-p" || a == "--paternal") f[2].push_back(need(i, a));
                else if (a == "-f" || a == "--ref") c.ref_path = need(i, a);
                else if (a == "-o" || a == "--out") c.out_vcf = need(i, a);
                else if (a == "-r" || a == "--region") c.region = need(i, a);
                else if (a == "-t" || a == "--threads") c.threads = std::stoi(need(i, a));
                else if (a == "-q" || a == "--quiet") c.verbose = false;
                else if (a == "-h" || a == "--help") { print_usage(); return 0; }
                else throw std::runtime_error("unknown option for family: " + a);
            }
            if (f[0].empty() || c.ref_path.empty() || c.out_vcf.empty())
                throw std::runtime_error("usage: family -b child.bam -m mother.bam -p father.bam -f ref.fa -o out.vcf");
            for (int z = 0; z < 3; ++z)
                if (!f[z].empty()) {
                    (z == 0 ? c.proband_bam : z == 1 ? c.maternal_bam : c.paternal_bam) = f[z][0];
                    c.more[z].assign(f[z].begin() + 1, f[z].end());
                }
            chiasm::run_trio_joint_call(c);
            return 0;
        } catch (const std::exception& ex) {
            std::cerr << "[CHIASM ERROR] " << ex.what() << "\n";
            return 2;
        }
    }
    // a tumour: -b tumour, -n healthy cells of the same person
    if (argc > 1 && std::string(argv[1]) == "somatic") {
        chiasm::SomaticConfig c;
        try {
            auto need = [&](int& i, const std::string& flag) -> std::string {
                if (i + 1 >= argc) throw std::runtime_error("missing argument for " + flag);
                return argv[++i];
            };
            for (int i = 2; i < argc; ++i) {
                const std::string a = argv[i];
                if (a == "-b" || a == "--tumor" || a == "--tumour") c.tumour.push_back(need(i, a));
                else if (a == "-n" || a == "--normal") c.healthy.push_back(need(i, a));
                else if (a == "-f" || a == "--ref") c.ref = need(i, a);
                else if (a == "-o" || a == "--out") c.out = need(i, a);
                else if (a == "-r" || a == "--region") c.region = need(i, a);
                else if (a == "-t" || a == "--threads") c.threads = std::stoi(need(i, a));
                else if (a == "--tumor-name") c.names[0] = need(i, a);
                else if (a == "--normal-name") c.names[1] = need(i, a);
                else if (a == "-s" || a == "--names") {
                    const std::string v = need(i, a);
                    const auto comma = v.find(',');
                    if (comma == std::string::npos) c.names[0] = v;
                    else { c.names[0] = v.substr(0, comma); c.names[1] = v.substr(comma + 1); }
                }
                else if (a == "-q" || a == "--quiet") c.verbose = false;
                else if (a == "-h" || a == "--help") { print_usage(); return 0; }
                else throw std::runtime_error("unknown option for somatic: " + a);
            }
            if (c.tumour.empty() || c.healthy.empty() || c.ref.empty() || c.out.empty())
                throw std::runtime_error("usage: somatic -b tumour.bam -n normal.bam -f ref.fa -o out.vcf");
            return chiasm::run_somatic_call(c);
        } catch (const std::exception& ex) {
            std::cerr << "[CHIASM ERROR] " << ex.what() << "\n";
            return 2;
        }
    }
    chiasm::CallConfig cfg;
    int arg_start = 1;
    if (argc > 1) {
        std::string cmd = argv[1];
        if (cmd == "call") { arg_start = 2; }
        else if (cmd == "sv") { cfg.sv_only = true; arg_start = 2; }
        else if (cmd == "small") { cfg.small_only = true; arg_start = 2; }
    }
    for (int i = arg_start; i < argc; ++i) {
        std::string a = argv[i];
        if ((a == "-b" || a == "--bam") && i + 1 < argc) {
            if (cfg.bam_path.empty()) cfg.bam_path = argv[++i];
            else cfg.more_bams.push_back(argv[++i]);
        }
        else if ((a == "-f" || a == "--ref") && i + 1 < argc) cfg.ref_path = argv[++i];
        else if ((a == "-o" || a == "--out") && i + 1 < argc) cfg.out_vcf = argv[++i];
        else if ((a == "-r" || a == "--region") && i + 1 < argc) cfg.region = argv[++i];
        else if ((a == "-t" || a == "--threads") && i + 1 < argc) cfg.threads = std::stoi(argv[++i]);
        else if ((a == "-s" || a == "--sample") && i + 1 < argc) cfg.sample_name = argv[++i];
        else if (a == "--paradigm" && i + 1 < argc) {
            std::string p = argv[++i];
            if (p == "unified") cfg.paradigm = chiasm::Paradigm::UNIFIED;
            else if (p == "mdl") cfg.paradigm = chiasm::Paradigm::MDL;
            else if (p == "flow") cfg.paradigm = chiasm::Paradigm::FLOW;
            else if (p == "cavity") cfg.paradigm = chiasm::Paradigm::CAVITY;
            else { std::cerr << "Unknown paradigm: " << p << "\n"; return 1; }
        }
        else if (a == "-q" || a == "--quiet") cfg.verbose = false;
        else if (a == "-h" || a == "--help") { print_usage(); return 0; }
    }
    if (cfg.bam_path.empty() || cfg.ref_path.empty() || cfg.out_vcf.empty()) {
        print_usage();
        return 1;
    }
    try {
        return chiasm::run_chiasm_call(cfg);
    } catch (const std::exception& ex) {
        std::cerr << "[CHIASM ERROR] " << ex.what() << "\n";
        return 2;
    }
}
