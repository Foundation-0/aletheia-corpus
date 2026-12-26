"""Generate independent PI-review patches from a clean source checkout."""
from difflib import unified_diff
from pathlib import Path

root = Path(__file__).resolve().parents[1]
patch_dir = root / "evidence" / "patches"


def patch(name, changes):
    parts = []
    for rel, replacements in changes.items():
        text = (root / "repo" / rel).read_text()
        changed = text
        for before, after in replacements:
            if changed.count(before) != 1:
                raise ValueError(f"{rel}: expected one anchor for {before!r}")
            changed = changed.replace(before, after)
        if changed == text:
            raise ValueError(f"{rel}: empty patch")
        parts.extend(unified_diff(text.splitlines(keepends=True),
                                  changed.splitlines(keepends=True),
                                  f"a/{rel}", f"b/{rel}"))
    (patch_dir / (name + ".patch")).write_text("".join(parts))


int8_changes = [
    ("bool q15_mode = false, double* max_norm_err = nullptr) {",
     "bool q15_mode = false, double* max_norm_err = nullptr,\n"
     "                                bool quantize_weights_to_q15 = true) {"),
    ("std::vector<double> Pw = P;\n    if (q15_mode) {",
     "std::vector<double> Pw = P;\n    if (q15_mode && quantize_weights_to_q15) {"),
    ("lg8, &v8, &m8, true, nullptr);",
     "lg8, &v8, &m8, true, nullptr, false);"),
]
patch("01-int8-parity", {r: int8_changes for r in
      ("src/marsv4_cpu_ref.h", "src/marsv4_train.cu")})

patch("02-decoupled-decay", {"src/mp2s_optimizer.h": [
    ("      if (pol_fnorm < 1e-12) continue;",
     "      const float wd_fac = sl.decay ? (1.0f - lr * wd) : 1.0f;\n"
     "      const auto decay_only = [&] {\n"
     "        if (wd_fac == 1.0f) return;\n"
     "        for (int i = 0; i < mn; ++i) P[sl.offset + i] *= wd_fac;\n"
     "      };\n"
     "      if (pol_fnorm < 1e-12) {\n"
     "        decay_only();\n"
     "        continue;\n"
     "      }"),
    ("      if (ump_fnorm < 1e-12) continue;",
     "      if (ump_fnorm < 1e-12) {\n"
     "        decay_only();\n"
     "        continue;\n"
     "      }"),
    ("      const float wd_fac = sl.decay ? (1.0f - lr * wd) : 1.0f;\n"
     "      for (int i = 0; i < mn; ++i) {",
     "      for (int i = 0; i < mn; ++i) {"),
]})

turn_line = "Othello8State s = board_str.empty() ? Othello8State::Initial() : ParseBoard64(board_str, blk);"
turn_replacement = "Othello8State s = ParseBoard64OrInitial(board_str, blk);"
helper = """static inline Othello8State ParseBoard64OrInitial(const std::string& raw, bool black_to_move) {
    if (!raw.empty()) return ParseBoard64(raw, black_to_move);
    Othello8State state = Othello8State::Initial();
    if (!black_to_move) {
        std::swap(state.my, state.opp);
        state.black_to_move = false;
    }
    return state;
}

"""
turn_changes = {"src/marsv4_cpu.cpp": [(turn_line, turn_replacement)]}
for rel in ("src/marsv4.cu", "mac/marsv4_metal.mm"):
    path = root / "repo" / rel
    lines = path.read_text().splitlines(keepends=True)
    occurrences = [i for i, line in enumerate(lines) if line.strip() == turn_line]
    turn_changes[rel] = []
    for i in occurrences:
        before = "".join(lines[i-2:i+3])
        turn_changes[rel].append((before, before.replace(turn_line, turn_replacement)))
turn_changes["src/othello8.h"] = [
    ("static inline std::string FormatBoard64(", helper + "static inline std::string FormatBoard64(")
]
patch("03-cpu-turn", turn_changes)

patch("04-empty-probe", {"src/marsv4_cpu.cpp": [
    ("        const int N = int(val.size());\n        const auto t0",
     "        const int N = int(val.size());\n"
     "        if (N == 0) {\n"
     "            std::fprintf(stderr, \"No probe positions in %s\\n\", probe.c_str());\n"
     "            return 1;\n"
     "        }\n"
     "        const auto t0"),
]})

patch("05-trainer-batch-domain", {"src/marsv4_train.cu": [
    ("    InitV4GeoTables();\n    if (mode == \"verify\") return VerifyV4Gates(val_path) ? 0 : 1;",
     "    if (mode == \"verify\") {\n"
     "        InitV4GeoTables();\n"
     "        return VerifyV4Gates(val_path) ? 0 : 1;\n"
     "    }"),
    ("    const int N_tr  = N_all - N_val;\n    std::vector<DistillSampleV4> val_data",
     "    const int N_tr  = N_all - N_val;\n"
     "    if (N_tr < batch_size) {\n"
     "        std::fprintf(stderr, \"Training needs a full batch of %d after reserving %d validation records; dataset has %d records.\\n\",\n"
     "                     batch_size, N_val, N_all);\n"
     "        return 1;\n"
     "    }\n"
     "    std::vector<DistillSampleV4> val_data"),
    ("    CudaV4Engine eng(sp, std::max(batch_size, 1024), 16, true);",
     "    InitV4GeoTables();\n"
     "    CudaV4Engine eng(sp, std::max(batch_size, 1024), 16, true);"),
]})
