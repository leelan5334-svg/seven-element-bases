"""Transcribe the small certificate table into Lean data; never generate tactics."""
import argparse
import csv
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CSV = ROOT / "experiments" / "construction" / "seed_rows.csv"
LEAN = ROOT / "lean" / "Seeds.lean"


def seed(ds, t, L):
    values = [int(x) for x in ds.split()]
    return f"⟨{values}, {int(t)}, {int(L)}, {max(values)}, {len(values) - 1}⟩"


def render():
    out = []
    with CSV.open("r", newline="", encoding="utf-8") as stream:
        for rec in csv.DictReader(stream):
            left = seed(rec["A"], rec["t"], rec["L"])
            right = seed(rec["B"], rec["u"], rec["K"])
            split = {"all": "id", "left": "(fun _ => " + str(int(rec["t"])) + ")",
                     "half": "(fun h => h / 2)"}[rec["split"]]
            out.append(f"    ⟨{int(rec['lo'])}, {int(rec['hi'])}, {split}, {left}, {right}⟩")
    return """module

public import Rows

@[expose] public section

/-!
# Finite seed table for the seven-element theorem

Generated from experiments/construction/seed_rows.csv by tools/seed_table.py.
The arithmetic and every coverage property are proved in Seven.lean.
-/

namespace Nathanson19

def sevenRows : List Row :=
  [
""" + ",\n".join(out) + """
  ]

end Nathanson19
"""


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true", help="regenerate lean/Seeds.lean")
    args = ap.parse_args()
    result = render()
    if args.write:
        LEAN.write_text(result, encoding="utf-8", newline="\n")
    if LEAN.read_text(encoding="utf-8") != result:
        raise SystemExit("ERROR: Lean data and CSV differ.")
    print("PASS Lean seed table agrees with the 22 source rows.")
