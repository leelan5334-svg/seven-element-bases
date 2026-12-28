"""Offline check of seed_rows.csv and the resulting 7-element sets.

Only the Python standard library and this project's tools/baseline.py are used.
The output is a lower-bound certificate for interval lengths. It is independent
of any claim that a given threshold forces bounded extremal diameters.
"""
import csv
from functools import lru_cache
from math import comb, prod
from pathlib import Path
import sys
from time import perf_counter

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "tools"))
from baseline import prefix, threshold


def require(ok, info):
    if not ok:
        raise ArithmeticError(info)


def upper(h):
    value = (comb(h + 5, 5) + comb(h + 4, 4)) // 2
    require(value == prod(h + i for i in [1, 2, 3, 4, 10]) // 240, h)
    return value


@lru_cache(None)
def check_seed(t, L, A):
    require(t >= 0 and A == tuple(sorted(set(A))) and A[0] == 0 and A[-1] < L, A)
    require(prefix(t, A, L + 1) == L, (t, L, A, "bitset"))
    # 255 represents infinity. Distances are capped at t+1, which is enough
    # to check coverage, including the first failure. This also works for {0}.
    require(t < 254, t)
    dp = bytearray(L + 1)
    for n in range(1, L + 1):
        best = t + 1
        for a in A:
            if a and a <= n and dp[n - a] + 1 < best:
                best = dp[n - a] + 1
        dp[n] = best
        require((best > t) == (n == L), (t, L, n, A, best))
    return True


def extend(t, L, A, order):
    require(check_seed(t, L, A) and order >= t, (A, order))
    out = L + (order - t) * A[-1]
    # Independent computational cross-check of the extension lemma for each
    # individual factor. No gigantic tensor product is materialized.
    require(prefix(order, A, out) == out, (t, L, A, order, out))
    return out


def pairs(row, h):
    t, L, u, K = (int(row[k]) for k in ("t", "L", "u", "K"))
    A, B = (tuple(map(int, row[k].split())) for k in ("A", "B"))
    p = {"all": h, "left": t, "half": h // 2}[row["split"]]
    q = h - p
    P, Q = extend(t, L, A, p), extend(u, K, B, q)
    C = (*A, *(P * b for b in B if b))
    require(len(C) == 7 and C == tuple(sorted(set(C))) and C[0] == 0, C)
    N = P * Q
    R = upper(h)
    require(N > R, (h, N, R))
    if N <= 1_000_000:
        require(prefix(h, C, N) == N, (h, C, N))
    return (h, p, q, P, Q, N, R, N - R, threshold(h), *C)


def check_tail():
    # Polynomial coefficients in increasing degree, with s = r - 35.
    def multiply(poly, c, d):
        out = [0] * (len(poly) + 1)
        for j, value in enumerate(poly):
            out[j] += c * value
            out[j + 1] += d * value
        return out

    left = [240]
    for _ in range(6):
        left = multiply(left, 35, 1)
    right = [1]
    for i in (0, 1, 2, 3, 9):
        right = multiply(right, 210 + i, 6)
    coeffs = [x - y for x, y in zip(left, right + [0])]
    require(min(coeffs) > 0, coeffs)
    print("Tail coefficients at r=35+s, ascending:", *coeffs)


def main():
    start = perf_counter()
    with (HERE / "seed_rows.csv").open(encoding="utf-8", newline="") as f:
        plan = list(csv.DictReader(f))
    data = []
    for row in plan:
        lo, hi = (int(row[key]) for key in ("lo", "hi"))
        block = [pairs(row, h) for h in range(lo, hi + 1)]
        data.extend(block)
        diff, at = min((r[7], r[0]) for r in block)
        print(f"{lo:3d}..{hi:3d}  minimum margin={diff:10d} at h={at}")
    require([r[0] for r in data] == list(range(2, 204)), "coverage of orders")
    with (HERE / "witnesses.csv").open(encoding="utf8", newline="") as f:
        reader = csv.reader(f)
        require(next(reader) == ["h", "p", "q", "P", "Q", "length_lower", "upper", "margin",
                                 "Schubr_R", "a0", "a1", "a2", "a3", "a4", "a5", "a6"], "CSV header")
        require([tuple(map(int, x)) for x in reader] == data, "CSV certificate mismatch")
    print("PASS witnesses.csv agrees, all columns checked without overwriting it.")
    check_tail()
    print(f"PASS {len(plan)} ranges, {len(data)} orders, "
          f"{check_seed.cache_info().currsize} distinct seeds verified by two methods.")
    print("Interval certificates supply lower bounds on coverage only.")
    print("Elapsed seconds", round(perf_counter() - start, 3))


if __name__ == "__main__":
    main()
