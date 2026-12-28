"""Auxiliary recurrence and nonnegative interval check."""
from math import comb


def require(ok, message):
    if not ok:
        raise ValueError(message)


def threshold(h, k=7):
    """Schubr §3. R is an inclusive upper bound on the length if unbounded."""
    require(h >= 1 and k >= 2, "expected h >= 1 and k >= 2")
    if k == 2:
        return 1
    if h == 1:
        return k - 2
    row = [0, 0, 1] + [comb(j - 1, 2) + 1 for j in range(3, k + 1)]
    for _ in range(3, h + 1):
        for j in range(3, k + 1):
            row[j] += row[j - 1]
    return row[k]


def prefix(h, values, limit):
    """Count consecutive sums in [0,limit) using exactly h terms, including 0.

    Bit n is 1 iff n is reachable. All shifts use the previous round, so no
    round can spend two terms. Truncating at limit is valid only for >= 0.
    """
    require(h >= 0 and limit > 0, "invalid order or limit")
    require(0 in values and min(values) == 0, "this checker needs 0 and nonnegative values")
    mask = (1 << limit) - 1
    steps = [x for x in values if 0 < x < limit]
    bits = 1
    for _ in range(h):
        previous = bits
        for x in steps:
            bits |= previous << x
        bits &= mask
        if bits == previous or bits == mask:
            break
    return ((bits + 1) & ~bits).bit_length() - 1
