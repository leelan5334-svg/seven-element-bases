"""Verify Table 1 directly from the manuscript. No network or third-party packages.

    python check_table.py
    python check_table.py --compare ../experiments/construction/seed_rows.csv

The optional comparison checks that the printed data also encode the seed
records used to generate Seeds.lean. The first command is fully standalone
given seven-bases.tex. No Python result is imported as a proof in Lean.
"""
import argparse
import csv
from functools import cache
from math import comb, prod
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent


def require(test, detail):
    if not test:
        raise ValueError(detail)


def first_gap(A, t):
    # Full sumset. Never reuse bits written in the same iteration.
    b = 1
    for _ in range(t):
        old, b = b, 0
        for a in A:
            b |= old << a
    return ((b + 1) & ~b).bit_length() - 1


@cache
def seed(A, t, L):
    require(A == tuple(sorted(set(A))) and A[0] == 0, A)
    require(0 <= t and max(A) <= L and first_gap(A, t) == L, (A, t, L))
    return A, t, L


def length(s, p):
    A, t, L = s
    require(p >= t, (s, p))
    return L + (p - t) * max(A)


def B(h):
    cap = (comb(h + 5, 5) + comb(h + 4, 4)) // 2
    require(cap == prod(h + i for i in (1, 2, 3, 4, 10)) // 240, h)
    return cap


def rows(source):
    for row in source.read_text(encoding="utf-8").splitlines():
        if not row.startswith(r"\rowdata"):
            continue
        fields = re.findall(r"\{(V_\{\d+\}|[^{}]+)\}", row)
        require(len(fields) == 7 and row == r"\rowdata" + "".join(
            "{" + v + "}" for v in fields), row)
        interval, t, L, values, kind, margin, where = fields
        ends = list(map(int, interval.split("--")))
        lo, hi = ends[0], ends[-1]
        require(len(ends) in (1, 2) and lo <= hi, row)
        A = (0, 1, *map(int, values.split(",")))
        left = seed(A, int(t), int(L))
        if kind == "-":
            right, split = seed((0,), 0, 1), "all"
        elif kind == "A":
            right, split = left, "half"
        elif kind == "U":
            right, split = seed((0, 1), 1, 2), "left"
        else:
            d = int(re.fullmatch(r"V_\{(\d+)\}", kind).group(1))
            right, split = seed((0, 1, d), d - 1, 2 * d - 1), "left"
        yield lo, hi, left, right, split, int(margin), int(where)


def compare(records, path):
    with path.open(encoding="utf-8", newline="") as f:
        expected = list(csv.DictReader(f))
    require(len(records) == len(expected), path)
    for (lo, hi, left, right, split, _, _), r in zip(records, expected):
        point = lambda x, y, z: (tuple(map(int, r[x].split())), int(r[y]), int(r[z]))
        require((lo, hi, split) == (int(r["lo"]), int(r["hi"]), r["split"]), r)
        require(left == point("A", "t", "L") and right == point("B", "u", "K"), r)
    print("PASS printed table matches every seed, order allocation and range in the CSV.")


def reference_threshold(h):
    # Recurrence in Schubr, Section 3, restricted to k = 2,...,7 and h >= 2.
    R = [1, 2, 4, 7, 11, 16]
    for _ in range(3, h + 1):
        for j in range(1, 6):
            R[j] += R[j - 1]
    return R[-1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tex", type=Path, default=HERE / "seven-bases.tex")
    parser.add_argument("--compare", type=Path, metavar="SEED_CSV")
    args = parser.parse_args()
    records = list(rows(args.tex))
    evidence = []
    for lo, hi, left, right, split, margin, where in records:
        block = []
        for h in range(lo, hi + 1):
            p = {"all": h, "left": left[1], "half": h // 2}[split]
            P, Q = length(left, p), length(right, h - p)
            A, C = left[0], right[0]
            require(len(A) + len(C) - 1 <= 7, h)
            require(len(set(A) | {P * c for c in C}) == 7, h)
            block.append((P * Q - B(h), h))
            if h == 60:
                require((P, Q, P * Q, B(h)) == (31348, 142, 4451416, 4447632), h)
        require(margin > 0 and min(block) == (margin, where), (lo, hi, min(block)))
        evidence.extend(block)
    require(len(records) == 22 and [h for _, h in evidence] == list(range(2, 204)), "ranges")
    require(seed.cache_info().currsize == 26, "distinct seed count")
    print("PASS 22 printed rows, 26 distinct seeds, 202 orders, all minima and minimizers.")
    print("Minimum (margin, h) on [2,203]:", min(evidence))
    print("Minimum (margin, h) on [26,172]:", min(x for x in evidence if 26 <= x[1] <= 172))
    if args.compare:
        compare(records, args.compare)

    A = (0, 1, 19, 157, 896, 5656, 19313)
    require([first_gap(A, h) for h in (25, 26, 27)] == [129784, 149097, 168410], "example")
    require((B(26), reference_threshold(26), reference_threshold(27)) ==
            (98658, 146160, 173971), "thresholds")
    print("PASS separate example at h = 25, 26, 27 and all quoted thresholds.")
    require(first_gap((0, 1, 13, 34), 13) == 260, "small factor")
    require(sum(comb(26 - 3*j + 4, 4) for j in range(26//3 + 1)) == 66627 < 260**2,
            "quotient bound at h = 26")
    print("PASS four-element factor and quotient comparison 66627 < 67600.")
    # Equation (5) after division by r^5 has a decreasing left side
    # and an increasing right side. Check the single boundary value.
    r = 35
    require(240 * r**6 - prod(6 * r + j for j in (0, 1, 2, 3, 9)) == 2994893160, "tail")
    print("PASS radix comparison at r = 35.")


if __name__ == "__main__":
    main()
