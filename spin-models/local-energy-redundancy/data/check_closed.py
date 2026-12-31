"""Independent integer checks for the local-energy displacement formulas.

Run with Python 3.10 or newer. Standard library only. This script writes no files.
The main check counts shapes by their six attained coordinate extrema. It does
not form the edge/triangle complex or enumerate spin configurations. A second,
small-radius check enumerates every nonempty binary support directly.
"""

from __future__ import annotations

import argparse
from collections.abc import Iterator
from itertools import product

Point = tuple[int, int]
Matrix = tuple[int, int, int, int]
Envelope = tuple[int, int, int, int]


def transform(g: Matrix, p: Point) -> Point:
    a, b, c, d = g
    x, y = p
    return a * x + b * y, c * x + d * y


def symmetries() -> tuple[Matrix, ...]:
    """Rotations R^i, then R^i S with R(x,y)=(-y,x+y), S(x,y)=(y,x)."""
    matrices = []
    for start in [(1, 0, 0, 1), (0, 1, 1, 0)]:
        a, b, c, d = start
        for _ in range(6):
            matrices.append((a, b, c, d))
            a, b, c, d = -c, -d, a + c, b + d
        assert (a, b, c, d) == start
    assert len(set(matrices)) == 12
    return tuple(matrices)


GROUP = symmetries()


def sites(r: int) -> set[Point]:
    return {(x, y) for x, y in product(range(-r, r + 1), repeat=2)
            if abs(x + y) <= r}


def envelopes(r: int) -> Iterator[Envelope]:
    """Each shape is translated to min x = min y = 0. Require a fit in H_r."""
    for X, Y in product(range(2 * r + 1), repeat=2):
        for lo in range(min(X, Y) + 1):
            for hi in range(max(X, Y), X + Y + 1):
                # The sum of two integer intervals has no holes.
                if max(-2 * r, -r - lo) <= min(2 * r - X - Y, r - hi):
                    yield X, Y, lo, hi


def polygon(box: Envelope) -> set[Point]:
    X, Y, lo, hi = box
    return {(x, y) for x in range(X + 1)
            for y in range(max(0, lo - x), min(Y, hi - x) + 1)}


def boundary_mask(p: Point, box: Envelope) -> int:
    x, y = p
    X, Y, lo, hi = box
    return ((x == 0) | ((x == X) << 1) | ((y == 0) << 2)
            | ((y == Y) << 3) | ((x + y == lo) << 4) | ((x + y == hi) << 5))


def cycles(perm: dict[Point, Point]) -> Iterator[list[Point]]:
    remaining = set(perm)
    while remaining:
        p = remaining.pop()
        orbit = [p]
        nxt = perm[p]
        while nxt != p:
            remaining.remove(nxt)
            orbit.append(nxt)
            nxt = perm[nxt]
        yield orbit


def covering_orbit_counts(points: set[Point], box: Envelope, g: Matrix) -> list[int] | None:
    """Count cycles entirely avoiding any chosen subset of the six faces.

    Transform and renormalize the envelope. Each lattice symmetry permutes
    x, y and x+y up to sign, so a fixed shape needs a fixed envelope.
    """
    image = {p: transform(g, p) for p in points}
    x0 = min(x for x, y in image.values())
    y0 = min(y for x, y in image.values())
    perm = {p: (x - x0, y - y0) for p, (x, y) in image.items()}
    if set(perm.values()) != points:
        return None
    counts = [0] * 64
    for orbit in cycles(perm):
        mask = 0
        for p in orbit:
            mask |= boundary_mask(p, box)
        counts[mask] += 1
    # Subset sums. counts[S] now counts cycles meeting only faces in S.
    for bit in (1, 2, 4, 8, 16, 32):
        for mask in range(64):
            if mask & bit:
                counts[mask] += counts[mask ^ bit]
    return counts


def fixed_counts(r: int, qs: tuple[int, ...]) -> tuple[int, dict[int, tuple[list[int], list[int]]]]:
    """Return fixed local supports and fixed translation classes for each g."""
    H = sites(r)
    local_cycles = [sum(1 for _ in cycles({p: transform(g, p) for p in H}))
                    for g in GROUP]
    result = {q: ([q ** k - 1 for k in local_cycles], [0] * len(GROUP)) for q in qs}
    signs = [(-1) ** mask.bit_count() for mask in range(64)]
    powers = {q: [q ** k for k in range(len(H) + 1)] for q in qs}
    nboxes = 0
    for box in envelopes(r):
        nboxes += 1
        points = polygon(box)
        for i, g in enumerate(GROUP):
            counts = covering_orbit_counts(points, box, g)
            if counts is None:
                continue
            for q in qs:
                # Include-exclude missed faces. Each cycle is empty or carries
                # a single one of q-1 labels, independently of its length.
                ways = sum(s * powers[q][k] for s, k in zip(signs, counts))
                assert ways >= 0
                result[q][1][i] += ways
    return nboxes, result


def divide(a: int, b: int) -> int:
    value, rem = divmod(a, b)
    if rem:
        raise ArithmeticError((a, b))
    return value


def formulas(r: int, q: int = 2) -> tuple[int, int]:
    n = 3 * r * r
    m = n + r
    a = q ** m - q ** divide(m, 2)
    b = q ** n + 2 * q ** divide(n, 3)
    c = q ** (m // 2 + r) - q ** (m // 2 + (r + 1) // 2)
    d = q ** divide(n + r, 2)
    return divide(a, 2) - divide(b - 3, 3), divide(a + c, 4) - divide(b - 3*d, 6)


def predicted_characters(r: int, q: int) -> list[int]:
    """Signed edge traces minus signed face traces, before group averaging."""
    n = 3 * r * r
    m = n + r
    ident = 3 * (q ** m - 1) - 2 * (q ** n - 1)
    rot120 = -2 * (q ** (n // 3) - 1)
    rot180 = -3 * (q ** (m // 2) - 1)
    refl_even = 2 * (q ** ((n + r) // 2) - 1) - (q ** (m // 2 + (r + 1) // 2) - 1)
    refl_odd = q ** (m // 2 + r) - 1
    return [ident, 0, rot120, rot180, rot120, 0] + [refl_even, refl_odd] * 3


def direct_binary(r: int) -> tuple[int, int, int, int]:
    """Compute the four orbit counts without Burnside or bounding boxes.

    Bits use stride 4*r+1, so different relative coordinate pairs remain
    distinct even when their x offsets are negative. Dividing by the lowest
    set bit removes a common translation. Small lookup tables avoid storing
    every transformed set. The largest default enumeration has 524287 masks.
    """
    if r not in (0, 1, 2):
        raise ValueError("direct enumeration is restricted to radii 0, 1 and 2")
    H = sorted(sites(r))
    stride = 4 * r + 1

    def values(xs: list[int]) -> list[int]:
        v = [0]
        for bit in xs:
            v += [x | bit for x in v]
        return v

    split = len(H) // 2
    tables = []
    for g in GROUP:
        bits = [1 << ((y + r) * stride + x + r) for x, y in map(lambda p: transform(g, p), H)]
        tables.append((values(bits[:split]), values(bits[split:])))
    c_local = d_local = 0
    c_shapes, d_shapes = set(), set()
    for idx in range(1, 1 << len(H)):
        low, high = idx & ((1 << split) - 1), idx >> split
        raw = tables[0][0][low] | tables[0][1][high]
        # Only the least local bit code in each rotational orbit is needed.
        if any((left[low] | right[high]) < raw for left, right in tables[1:6]):
            continue
        orbit = [left[low] | right[high] for left, right in tables]
        normal = [a // (a & -a) for a in orbit]
        c_local += 1
        c_shapes.add(min(normal[:6]))
        if min(orbit) == raw:
            d_local += 1
            d_shapes.add(min(normal))
    return c_local, len(c_shapes), d_local, len(d_shapes)


def check(through: int, brute_through: int) -> None:
    if not __debug__:
        raise RuntimeError("Use normal Python without -O so the checks run.")
    if through < 0:
        raise ValueError("negative radius")
    qs = (2, 3, 5)
    # Table I lists all local patterns, including the constant coordinate.
    published = {1: (28, 3, 26, 3), 2: (87600, 6753, 45336, 3504)}
    print("r sites envelopes local_C6 dim_C6 local_D6 dim_D6 direct_binary")
    for r in range(through + 1):
        nboxes, result = fixed_counts(r, qs)
        for q, (local, shapes) in result.items():
            chars = [a-b for a, b in zip(local, shapes)]
            assert chars == predicted_characters(r, q), (r, q, chars)
            c, d = divide(sum(chars[:6]), 6), divide(sum(chars), 12)
            assert formulas(r, q) == (c, d), (r, q, c, d)
        local, shapes = result[2]
        counts = (divide(sum(local[:6]), 6), divide(sum(shapes[:6]), 6),
                  divide(sum(local), 12), divide(sum(shapes), 12))
        a, b, c, d = counts
        row = (a + 1, a - b, c + 1, c - d)
        if r in published:
            assert row == published[r], (r, row)
        if r <= brute_through:
            assert direct_binary(r) == counts, (r, counts)
        print(r, len(sites(r)), nboxes, *row, "ok" if r <= brute_through else "skipped")
    print(f"PASS. All 12 character values and both group averages for q={qs}, r=0..{through}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=6, help="last radius for extrema counting")
    parser.add_argument("--brute-through", type=int, default=2, choices=(-1, 0, 1, 2),
                        help="last radius for direct binary enumeration (-1 disables it)")
    options = parser.parse_args()
    check(options.through, options.brute_through)
