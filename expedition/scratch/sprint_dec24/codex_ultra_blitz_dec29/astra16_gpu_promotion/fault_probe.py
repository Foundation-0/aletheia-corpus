import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from nvml_meter import InjectedFault, run, torch


def fail(board, pre):
    tensor = torch.ones(2**22, device="cuda")
    cycle = [tensor]
    cycle.append(cycle)
    raise InjectedFault("16 MiB tensor in a cyclic local and traceback")


if __name__ == "__main__":
    run("FAULT", fail)
