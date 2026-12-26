"""Apply independent patches to temporary source mirrors and build CPU oracles."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

evidence = Path(__file__).resolve().parent
repo = evidence.parent / "repo"
out = evidence / "build"


def compile_cpu(sources, output, *includes):
    command = ["g++", "-O3", "-std=c++20", "-march=native", "-fopenmp"]
    for path in includes:
        command.extend(["-I", str(path)])
    command.extend([str(sources), "-o", str(output)])
    proc = subprocess.run(command, check=False, capture_output=True, text=True)
    output.with_suffix(".log").write_text(proc.stderr)
    proc.check_returncode()


def extract(text, start, end):
    index = text.index(start)
    return text[index:text.index(end, index)]


def build_oracle(source, output):
    trainer = (source / "src/marsv4_train.cu").read_text()
    local_header = source / "trainer_host_extract.h"
    fp64 = extract(trainer, "static double ForwardLossFp64V4(", "\n// ===")
    q15 = extract(trainer, "static Q15ParityRes RunQ15ParityV4(", "\n// ===")
    slots = extract(trainer, "static std::vector<std::tuple<std::string, int, int, int, bool>> BuildV4Mp2sMatrices(",
                    "static bool VerifyV4Gates")
    local_header.write_text(fp64 + "\n" + q15 + "\n" + slots)
    compile_cpu(evidence / "cpu_oracles.cpp", output, source, source / "src", source / "mac")


def build_preflight(source, output):
    trainer = (source / "src/marsv4_train.cu").read_text()
    plan = extract(trainer, "    const int N_val = std::min(4000", "    std::vector<DistillSampleV4> val_data")
    cpp = source / "preflight.cpp"
    cpp.write_text(
        "#include <algorithm>\n#include <cstdio>\n#include <cstdlib>\n"
        "int main(int argc, char** argv) {\n"
        "    if (argc != 3) return 2;\n"
        "    const int N_all = std::atoi(argv[1]);\n"
        "    const int batch_size = std::atoi(argv[2]);\n"
        + plan +
        '    std::printf("accepted N_tr=%d N_val=%d batch=%d\\n", N_tr, N_val, batch_size);\n'
        "}\n"
    )
    if "if (N_tr < batch_size)" in plan:
        distill = trainer[trainer.index("    auto all_data = LoadDistillV4(data_path);"):]
        if not (distill.index("if (N_tr < batch_size)")
                < distill.index("std::vector<DistillSampleV4> val_data")
                < distill.index("InitV4GeoTables();")
                < distill.index("CudaV4Engine eng")):
            raise ValueError("preflight no longer precedes data slicing and GPU setup")
    compile_cpu(cpp, output)


def build(variant, patches=()):
    with tempfile.TemporaryDirectory(prefix="marsmv4-cpu-") as directory:
        source = Path(directory)
        for item in ("src", "mac"):
            shutil.copytree(repo / item, source / item)
        for name in patches:
            subprocess.run(["git", "apply", str(evidence / "patches" / name)], cwd=source, check=True)
        if variant in {"upstream", "batch"}:
            build_preflight(source, out / f"preflight-{variant}")
        if variant in {"upstream", "all"}:
            build_oracle(source, out / f"oracle-{variant}")
        if variant in {"upstream", "all", "turn", "empty"}:
            compile_cpu(source / "src/marsv4_cpu.cpp", out / f"cli-{variant}", source / "src")


os.environ.update(CUDA_VISIBLE_DEVICES="", HIP_VISIBLE_DEVICES="", OMP_NUM_THREADS="1")
build("upstream")
build("all", ("01-int8-parity.patch", "02-decoupled-decay.patch", "03-cpu-turn.patch",
              "04-empty-probe.patch", "05-trainer-batch-domain.patch"))
build("turn", ("03-cpu-turn.patch",))
build("empty", ("04-empty-probe.patch",))
build("batch", ("05-trainer-batch-domain.patch",))
