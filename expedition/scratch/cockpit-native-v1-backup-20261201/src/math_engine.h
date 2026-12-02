#pragma once

#include "shm_arena.h"

#include <cstdint>
#include <string>
#include <utility>
#include <vector>

namespace cockpit {

// Exact 64-bit rational number (zero float in Steklov-Schur Galois-descent invariants).
struct RatQ {
    int64_t num = 0;
    int64_t den = 1;

    static RatQ make(int64_t n, int64_t d = 1);
    RatQ operator+(const RatQ &o) const;
    RatQ operator-(const RatQ &o) const;
    RatQ operator*(const RatQ &o) const;
    RatQ operator/(const RatQ &o) const;
    bool operator==(const RatQ &o) const { return num == o.num && den == o.den; }
    bool operator<(const RatQ &o) const;
    bool operator<=(const RatQ &o) const { return (*this < o) || (*this == o); }
    double toDouble() const { return static_cast<double>(num) / static_cast<double>(den); }
    std::string toString() const;
};

struct PolytopeSpec {
    std::string id;
    std::string name;
    std::string ambient;
    int vertices;
    std::string dichotomyClass;  // "Class I", "Class II", "Class III"
    std::string thetaPack;
    std::string thetaCov;
    std::string minPoly;
    std::string zenerA;
    std::string obstruction;
    std::string leanTheorem;
};

struct SteklovSummary {
    int N = 12;
    int M = 6;
    RatQ s0;
    std::string galoisClass;
    std::string galoisLabel;
    std::string fieldName;
    bool isRationalSn = false;
    bool isStrictDescent = false;
    std::string exactRowText;
    std::string obstructionNote;
    RatQ archLoD1;
    RatQ archHiD1;
    double g1Value = 0.0;
    double rieszLimitD1 = 0.0;
    double maxSymbolDefect = 0.0;
};

struct MeshBundle {
    std::vector<Vertex4D> vertices;
    std::vector<uint32_t> edges;
    uint32_t highlightOffset = 0;
    uint32_t highlightCount = 0;
    uint32_t renderPrimitive = 0;
};

const std::vector<PolytopeSpec> &polytopeAtlas();

// Exact-Q Steklov-Schur oracle (STRIKE-0, track-s243).
SteklovSummary computeSteklovExact(int N);

// GPU float32 geometry builders for the 3 live interactive GPU scenes.
MeshBundle buildPolytopeMesh(int atlasIndex, bool showCoveringWitness, bool showShallowSplit);
MeshBundle buildSteklovMorphMesh(int N);
MeshBundle buildKahlerBregmanMesh(float gamma);

// Scene 3: Wave-33 live swarm constellation. status: 0 = unanimous PASS (emerald),
// 1 = in audit rounds R2/R3 (cyan), 2 = exploring / R1 (violet).
struct Wave33Node {
    int theorems = 0;
    int status = 2;
};
// bridges: pairs of node indices joined by golden exact-operator arcs.
MeshBundle buildWave33GraphMesh(const std::vector<Wave33Node> &nodes,
                                const std::vector<std::pair<int, int>> &bridges);

}  // namespace cockpit
