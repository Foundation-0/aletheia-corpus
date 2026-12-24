"""Run from the project root with python3 examples/run.py."""

from evidence import audit, histories, janitor, watch_entropies
from relay import lamp_cases, possible_dependencies, routes


def main():
    print("Watch. Uncertainty remaining in bits")
    print("Record                 Timely delivery   Method")
    for record, (delivery, method) in watch_entropies().items():
        print(f"{record:<23}{delivery:<18g}{method:g}")
    print("\nII. Probability that the hidden bit is one")
    before, after, coarse, revised = audit()
    print("Record                 Before audit   After audit")
    for instrument in "LR":
        record = (instrument, 1)
        print(f"{instrument} reads one            {str(before[record]):<14} {after[record]}")
    q = before["L", 1]
    print(f"Only Q = {q}          {str(coarse[q]):<14} {revised[q]}")

    print("\nIII. Probability that the proof check occurred")
    for record, probability in janitor().items():
        print(f"{record:<32} {str(probability):>8}   {float(probability):6.2%}")
    print("Matching receiver logs for a genuine sender and a display test")
    for sender, checked, log in histories():
        if log and log[-1] == ("monitor", "ENTRY"):
            print(f"{sender:<8} H={int(checked)}  {log}")

    runs = routes()
    print(f"\nIV. Countermodels after removing q ({sum(r.examined for r in runs)} cases)")
    print("a b   A0   A1")
    for run in runs:
        print(f"{run.a} {run.b}   {run.without_q[0]:>2}   {run.without_q[1]:>2}")
    print("Possible dependence bits for each local view")
    for observers in (("S1",), ("M1",), ("M2",), ("M1", "M2")):
        groups = possible_dependencies(runs, *observers)
        answers = [sorted(map(int, values)) for values in groups.values()]
        print(f"{'+'.join(observers):<8} {answers}")

    print("\nVI. Boolean case split only, assuming at most one red lamp")
    for green, pairs in lamp_cases():
        lights = "".join("G" if value else "R" for value in green)
        print(f"{lights}   green pairs {pairs}")


if __name__ == "__main__":
    main()
