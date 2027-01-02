"""Draw fig1 (the ground states) and fig2 (Fourier sum with its bound, and the next pattern).

    python paper/figures/make_figures.py
Input: enumeration.csv in ../../data, written by enumerate_cells.py.
Needs Python 3.10+, NumPy, SciPy and Matplotlib.
"""
from pathlib import Path
import csv, json, math, platform, sys
import numpy as np
from scipy.optimize import linprog
import matplotlib as mpl
mpl.use('Agg')
import matplotlib.pyplot as plt

HERE = Path(__file__).resolve().parent
DATA = HERE.parents[1] / 'data'
sys.path.insert(0, str(DATA))
sys.dont_write_bytecode = True
from interactions import fourier, power, P, D

MM = 25.4
BLUE, RED = '#2166ac', '#d6604d'        # occupied sites and the repulsion, lower bound
GREY, LIGHT, INK = '#636363', '#bdbdbd', '#1a1a1a'
FS, FL = 8.5, 9.5
mpl.rcParams.update({
    'font.family': 'sans-serif', 'font.sans-serif': ['Arial', 'Helvetica', 'DejaVu Sans'],
    'font.size': FS, 'axes.labelsize': FS, 'xtick.labelsize': FS, 'ytick.labelsize': FS,
    'axes.linewidth': .6, 'xtick.major.width': .6, 'ytick.major.width': .6, 'xtick.major.size': 2.5, 'ytick.major.size': 2.5,
    'xtick.major.pad': 2.2, 'ytick.major.pad': 2.2, 'axes.spines.top': False, 'axes.spines.right': False,
    'mathtext.fontset': 'custom', 'mathtext.rm': 'Arial', 'mathtext.it': 'Arial:italic', 'mathtext.bf': 'Arial:bold',
    'mathtext.fallback': 'stixsans', 'pdf.fonttype': 42, 'svg.fonttype': 'none', 'svg.hashsalt': 'triangular-stripes',
    'path.simplify': False})
STRIPES = [(lambda i, j, s=s, f=f: (f(i, j) + s) % 2 == 0) for f in (lambda i, j: j, lambda i, j: i, lambda i, j: i + j) for s in (0, 1)]
OTHERS = [('1/4', 4, lambda i, j: i % 2 == 0 and j % 2 == 0), ('1/3', 3, lambda i, j: (i - j) % 3 == 0),
          ('2/3', 3, lambda i, j: (i - j) % 3 != 0), ('3/4', 4, lambda i, j: i % 2 != 0 or j % 2 != 0)]


def pattern(ax, f, wx, wy):
    """Sites in a window. Lines join occupied nearest neighbors."""
    on = {}
    for i in range(-9, 10):
        for j in range(-9, 10):
            x, y = i + j / 2, j * math.sqrt(3) / 2
            if abs(x) < wx and abs(y) < wy:
                on[i, j] = (x, y, f(i, j))
    for (i, j), (x, y, o) in on.items():
        ax.plot(x, y, 'o', ms=4.6 if o else 2., mew=0, color=BLUE if o else LIGHT, zorder=3, clip_on=False)
        for a, b in ((1, 0), (0, 1), (1, -1)):
            q = on.get((i + a, j + b))
            if o and q and q[2]:
                ax.plot([x, q[0]], [y, q[1]], color=BLUE, lw=1., zorder=2, clip_on=False)
    ax.set(xlim=(-wx, wx), ylim=(-wy, wy))
    ax.set_aspect('equal')
    ax.set_axis_off()


def fig1():
    W, H = 178, 76
    fig = plt.figure(figsize=(W / MM, H / MM))
    for n, f in enumerate(STRIPES):
        ax = fig.add_axes([(3 + 29.6 * n) / W, 42 / H, 25 / W, 25 / H])
        pattern(ax, f, 2.6, 2.6)
    fig.text(1 / W, 75 / H, '(a)', fontsize=FL, fontweight='bold', va='top')
    fig.text(8 / W, 74.7 / H, 'Half filling: six stripes', va='top')
    for n, (name, count, f) in enumerate(OTHERS):
        x = 3 + 44.4 * n
        ax = fig.add_axes([x / W, 2 / H, 38 / W, 25 / H])
        pattern(ax, f, 3.95, 2.6)
        fig.text((x - 2) / W, 34.5 / H, '(' + 'bcde'[n] + ')', fontsize=FL, fontweight='bold', va='top')
        fig.text((x + 5) / W, 34.2 / H, f'Filling {name}: {count} patterns', va='top')
    return fig


def bound(W):
    """Coefficients with v >= v_M + a (P-1) + b D on a mesh that is fine near M. Used for the drawing only."""
    g, h = np.linspace(0, 2 * np.pi, 73)[:-1], np.linspace(-.1, .1, 21)
    x, y = [np.r_[u.ravel(), w.ravel()] for u, w in zip(np.meshgrid(g, g, indexing='ij'), np.meshgrid(np.pi + h, h, indexing='ij'))]
    v, vm = fourier(W, x, y), fourier(W, np.pi, 0)[0]
    r = linprog([0, 0, -1], A_ub=np.vstack([np.c_[P(x, y) - 1, D(x, y), 0 * x], [[-1, 0, 1], [0, -1, 1]]]),
                b_ub=np.r_[v - vm, 0, 0], bounds=[(0, None)] * 3)
    assert r.status == 0 and r.x[2] > 0
    return r.x[0], .9 * r.x[1], vm        # the term with D is never negative, so a smaller b is also a bound


def fig2():
    W, H = 178, 62
    fig = plt.figure(figsize=(W / MM, H / MM))
    a = fig.add_axes([13 / W, 10.5 / H, 68 / W, 48 / H])
    b = fig.add_axes([110 / W, 10.5 / H, 65 / W, 48 / H])
    corners = [(0, 0), (np.pi, 0), (4 * np.pi / 3, 2 * np.pi / 3), (0, 0)]
    # Lengths of the three parts of the path in reciprocal space: |k|^2 ~ x^2 - xy + y^2
    metric = lambda p: math.sqrt(p[0]**2 - p[0] * p[1] + p[1]**2)
    xs, ys, s, ticks = [], [], [], [0.]
    for p, q in zip(corners, corners[1:]):
        t = np.linspace(0, 1, 121)
        xs += list(p[0] + t * (q[0] - p[0]))
        ys += list(p[1] + t * (q[1] - p[1]))
        L = metric((q[0] - p[0], q[1] - p[1]))
        s += list(ticks[-1] + t * L)
        ticks.append(ticks[-1] + L)
    xs, ys, s = map(np.array, (xs, ys, s))
    v = fourier(power(3), xs, ys)
    A, B, vm = bound(power(3))
    low = vm + A * (P(xs, ys) - 1) + B * D(xs, ys)
    assert (v - low).min() > -1e-9
    a.plot(s, v, color=BLUE, lw=1.3)
    a.plot(s, low, color=RED, lw=1.1, ls=(0, (4, 1.6)))
    vk = fourier(power(3), 4 * np.pi / 3, 2 * np.pi / 3)[0]
    a.plot(ticks[1], vm, 'o', ms=5, mew=0, color=BLUE, zorder=4)
    a.plot(ticks[2], vk, 'o', ms=5, mew=1., mec=BLUE, mfc='white', zorder=4)
    for t in ticks[1:3]:
        a.axvline(t, color=LIGHT, lw=.6, zorder=0)
    a.set(xlim=(0, ticks[3]), ylim=(-4.2, 6.5))
    a.set_xticks(ticks, ['\u0393', '$M$', '$K$', '\u0393'])
    a.set_ylabel('Fourier sum of the repulsion', labelpad=2)
    a.text(ticks[1] + .12, vm + .75, 'Stripes', color=BLUE, ha='left', va='center')
    a.text(ticks[2] + .15, vk - .95, 'Lowest value', color=BLUE, ha='left', va='center')
    mid = (ticks[1] + ticks[2]) / 2
    plain = dict(boxstyle='square,pad=.15', fc='white', ec='none')
    a.text(mid, 4.7, 'Repulsion $1/r^3$', color=BLUE, ha='center', va='center', bbox=plain)
    a.text(mid, 3.5, 'Lower bound', color=RED, ha='center', va='center', bbox=plain)
    with (DATA / 'enumeration.csv').open(newline='', encoding='utf-8') as f:
        rows = [r for r in csv.DictReader(f) if r['repulsion'] == 'power' and r['filling'] == '1/2']
    assert all(r['patterns_at_minimum'] == '6' for r in rows)
    x = [float(r['parameters'].split('=')[1]) for r in rows]
    y = [1e3 * float(r['next_pattern_above_minimum']) for r in rows]
    b.axhline(0, color=BLUE, lw=1.3)
    b.plot(x, y, color=INK, lw=1., marker='o', ms=3.4, mew=0)
    b.set(xlim=(1.9, 8.2), ylim=(-.15, 2.6))
    b.set_xticks(range(2, 9))
    b.set_xlabel(r'Exponent $\alpha$ of the repulsion $r^{-\alpha}$', labelpad=1.5)
    b.set_ylabel(r'Energy above the stripes ($10^{-3}$)', labelpad=4)
    b.text(5.2, .17, 'Six stripes', color=BLUE, ha='center', va='center')
    b.text(5.15, 2.1, 'Best other pattern with\nup to 16 sites per cell', color=INK, ha='left', va='center', linespacing=1.15)
    for ax, x0, l in ((a, 1, 'a'), (b, 97, 'b')):
        fig.text(x0 / W, 61.4 / H, f'({l})', fontsize=FL, fontweight='bold', va='top')
    return fig, dict(a=A, b=B, v_M=float(vm), v_K=float(vk), smallest_distance_to_bound=float((v - low).min()))


def main():
    f1 = fig1()
    f2, qc = fig2()
    for name, f in (('fig1', f1), ('fig2', f2)):
        f.savefig(HERE / f'{name}.pdf', metadata={'CreationDate': None, 'ModDate': None, 'Producer': None, 'Creator': None})
        f.savefig(HERE / f'{name}.svg', metadata={'Date': None, 'Creator': None})
        f.savefig(HERE / f'{name}.png', dpi=300, metadata={'Software': None})
    qc.update(python=platform.python_version(), numpy=np.__version__, matplotlib=mpl.__version__)
    (HERE / 'qc.json').write_text(json.dumps(qc, indent=1) + '\n', encoding='utf-8', newline='\n')
    print(qc)


if __name__ == '__main__':
    main()
