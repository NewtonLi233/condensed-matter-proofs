"""Direct search for the cheapest rearrangements. Separate from the other scripts.

For several gate distances this computes the cost of every rearrangement of up
to three charges within a few lattice periods, and of many with four charges.
It is a numerical test of the ranking, not a proof. Needs NumPy and SciPy.
"""
import itertools, math
import numpy as np
from scipy.special import k0

UNIT = 1439.9645478 / 3.9 / 7.98                       # meV, for the period 7.98 nm and dielectric constant 3.9


def square(i, j):
    return i*i + i*j + j*j


def repulsion(q, d):
    """Screened repulsion at the squared distances q."""
    r, v = np.sqrt(np.asarray(q, float)), np.zeros(np.shape(q))
    for n in range(1, 2001, 2):
        x = np.pi*n*r/d
        if x.min() > 60:
            break
        v += 4/d*k0(np.minimum(x, 700))
    return v


def background(d):
    R = math.ceil(8*d + 12)
    i, j = np.meshgrid(np.arange(-R, R+1), np.arange(-R, R+1))
    q, w = square(i, j).ravel(), np.where((i - j).ravel() % 3 == 0, 1., -.5)
    keep = (q > 0) & (q <= .75*R*R)
    u, k = np.unique(q[keep], return_inverse=True)
    return -float((np.bincount(k, w[keep])*repulsion(u, d)).sum())


def search(d):
    J = background(d)
    near = [(i, j) for i in range(-5, 6) for j in range(-5, 6) if square(i, j) <= 13]
    H, A = [s for s in near if (s[0]-s[1]) % 3 == 0], [s for s in near if (s[0]-s[1]) % 3]
    table = repulsion(np.arange(1, 200), d)

    def matrix(X, Y):
        q = np.array([[square(a[0]-b[0], a[1]-b[1]) for b in Y] for a in X])
        return np.where(q > 0, table[np.maximum(q, 1) - 1], 0.)
    hh, aa, ha, o, found = matrix(H, H), matrix(A, A), matrix(H, A), H.index((0, 0)), []
    for m in (1, 2, 3, 4):
        add = range(len(A)) if m < 4 else [k for k, s in enumerate(A) if square(*s) <= 7]
        other = [k for k, s in enumerate(H) if k != o and (m < 4 or square(*s) <= 9)]
        T = np.array(list(itertools.combinations(add, m)))
        inner = sum((aa[T[:, x], T[:, y]] for x in range(m) for y in range(x)), np.zeros(len(T)))
        for rest in itertools.combinations(other, m - 1):
            h = (o,) + rest
            E = m*J + sum(hh[x, y] for x in h for y in h if x < y) + inner - ha[list(h)].sum(0)[T].sum(1)
            found += [(float(e), m) for e in np.partition(E, min(5, len(E)-1))[:6]]
    levels = []
    for e, m in sorted(found):
        if not levels or e - levels[-1][0] > 1e-6:
            levels.append((e, m))
    V = repulsion([1, 3, 4], d)
    assert [m for e, m in levels[:2]] == [1, 3]
    assert abs(levels[0][0] - (J - V[0])) < 1e-9 and abs(levels[1][0] - (3*J - 6*V[0] + 6*V[1] - 3*V[2])) < 1e-9
    return levels[:4]


if __name__ == '__main__':
    for d in (.5, 1, 2, 5, 10, 30):
        print(f'd = {d:4}:', ', '.join(f'{e*UNIT:.4f} meV ({m} moved)' for e, m in search(d)), flush=True)
