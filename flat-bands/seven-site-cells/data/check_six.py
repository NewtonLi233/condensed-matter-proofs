"""Independent integer check. The Lean argument does not use this enumeration.

Pairs (a,b) represent a+b*x with x*x=4-x. A nonzero pair cannot
vanish at either irrational root of x^2+x-4.
"""

from itertools import combinations


def reduced_det(n, edges):
    """Compute det(x I - A) in Z[x]/(x^2+x-4) by row expansion."""
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    minor = [(1, 0)]
    for cols in range(1, 1 << n):
        i = n - cols.bit_count()
        rest = cols & (adj[i] | (1 << i))
        a = b = 0
        while rest:
            col = rest & -rest
            rest ^= col
            c, d = minor[cols ^ col]
            if col == 1 << i:
                c, d = 4 * d, c - d
            else:
                c, d = -c, -d
            if (cols & (col - 1)).bit_count() % 2:
                c, d = -c, -d
            a, b = a + c, b + d
        minor.append((a, b))
    return minor[-1]


def main():
    motif = [(0, 3), (0, 4), (1, 3), (1, 4), (2, 3), (2, 4),
             (2, 5), (2, 6), (5, 6)]
    if reduced_det(7, motif) != (0, 0):
        raise ValueError("Seven-site motif did not pass.")
    pairs = list(combinations(range(6), 2))
    for mask in range(1 << len(pairs)):
        edges = [e for i, e in enumerate(pairs) if mask >> i & 1]
        if reduced_det(6, edges) == (0, 0):
            raise ValueError(f"Unexpected graph {edges!r}")
    print("Seven-site remainder vanishes. None of the 32,768 six-site remainders vanish.")


if __name__ == "__main__":
    main()
