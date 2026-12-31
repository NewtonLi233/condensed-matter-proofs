"""Draw fig1: the seven-site cell with its amplitudes, and the seven bands.

    python paper/figures/make_figures.py      write fig1.pdf, .svg, .png and qc.json
Input: ../../data/bands.csv. Every plotted energy is compared with a direct
diagonalization of the Bloch matrix before drawing.
Needs Python 3.10+, NumPy and Matplotlib.
"""
from pathlib import Path
import csv, json, math, platform
import numpy as np
import matplotlib as mpl
mpl.use('Agg')
import matplotlib.pyplot as plt
import matplotlib.text as mtext

HERE = Path(__file__).resolve().parent
DATA = HERE.parents[1] / 'data'
MM = 25.4
BLUE, RED, GREEN, PURPLE = '#2166ac', '#d6604d', '#1b9e77', '#7b3294'   # alpha, beta, +2x, -2x
GREY, LIGHT, INK = '#636363', '#bdbdbd', '#1a1a1a'
FS, FL = 8.5, 9.5
mpl.rcParams.update({
    'font.family': 'sans-serif', 'font.sans-serif': ['Arial', 'Helvetica', 'DejaVu Sans'],
    'font.size': FS, 'axes.labelsize': FS, 'xtick.labelsize': FS, 'ytick.labelsize': FS,
    'axes.linewidth': .6, 'xtick.major.width': .6, 'ytick.major.width': .6, 'xtick.major.size': 2.5, 'ytick.major.size': 2.5,
    'xtick.major.pad': 2.2, 'ytick.major.pad': 2.2, 'axes.spines.top': False, 'axes.spines.right': False,
    'mathtext.fontset': 'custom', 'mathtext.rm': 'Arial', 'mathtext.it': 'Arial:italic', 'mathtext.bf': 'Arial:bold',
    'mathtext.fallback': 'stixsans', 'pdf.fonttype': 42, 'svg.fonttype': 'none', 'svg.hashsalt': 'seven-site-cells',
    'path.simplify': False})

EDGES = [(0, 3), (0, 4), (1, 3), (1, 4), (2, 3), (2, 4), (2, 5), (2, 6), (5, 6)]
FLAT = ('alpha', 'beta', 'zero', 'minus_one')
CUBIC = ('cubic_low', 'cubic_mid', 'cubic_high')


def load():
    with (DATA / 'bands.csv').open(newline='', encoding='utf-8') as f:
        r = list(csv.DictReader(f))
    band = {c: np.array([float(x[c]) for x in r]) for c in r[0]}
    A = np.zeros((7, 7))
    for i, j in EDGES:
        A[i, j] = A[j, i] = 1
    b = np.zeros(7)
    b[[2, 3]] = 1
    H = A + 2 * np.cos(np.pi * band['k_over_pi'])[:, None, None] * np.outer(b, b)
    err = float(np.abs(np.linalg.eigvalsh(H) - np.sort(np.column_stack([band[c] for c in FLAT + CUBIC]), axis=1)).max())
    res = 0.
    for x in ((-1 + math.sqrt(17)) / 2, (-1 - math.sqrt(17)) / 2):
        u = np.array([-4, -4, 2 * x, -2 * x, -2 * x, 4 + x, 4 + x])
        res = max(res, float(np.abs(H @ u - x * u).max()))
    assert len(r) == 2402 and err < 1e-12 and res < 1e-12
    hit = np.flatnonzero(band['is_beta_crossing'] == 1)
    k = band['k_over_pi'][hit]
    assert len(hit) == 1 and abs(k[0] * math.pi - math.acos((-4 - band['beta'][0]) / 2)) < 1e-12
    return band, float(k[0]), err, res


def cell(ax):
    L, r = 3.05, .215
    pos = {0: (0, 1.02), 1: (0, 1.85), 2: (0, -.45), 3: (-.85, .28), 4: (.85, .98), 5: (-.62, -1.45), 6: (.62, -1.45)}
    amp = {0: '$-4$', 1: '$-4$', 2: '$2x$', 3: '$-2x$', 4: '$-2x$', 5: '$4+x$', 6: '$4+x$'}
    off = {0: (0, -.42), 1: (.52, .12), 2: (.50, -.24), 3: (-.30, .43), 4: (.42, .33), 5: (-.80, 0), 6: (.80, 0)}
    col = {2: GREEN, 3: PURPLE}
    at = lambda m, i: (pos[i][0] + m * L, pos[i][1])
    for m in (-1, 0):                                             # four bonds between neighboring cells
        for i in (2, 3):
            for j in (2, 3):
                ax.plot(*zip(at(m, i), at(m + 1, j)), color=LIGHT, lw=1., zorder=1)
    for m in (-1, 1):
        ax.plot(*zip(at(m, 2), at(m, 3)), color=LIGHT, lw=1., zorder=1)
    for i, j in EDGES:
        ax.plot(*zip(pos[i], pos[j]), color=INK, lw=1.2, zorder=2)
    for m in (-1, 0, 1):
        for i in (range(7) if m == 0 else (2, 3)):
            on = m == 0 and i in col
            ax.add_patch(plt.Circle(at(m, i), r, fc=col[i] if on else 'white', ec=col.get(i, INK) if m == 0 else LIGHT, lw=1., zorder=3))
            ax.text(*at(m, i), str(i), ha='center', va='center_baseline', color='white' if on else INK if m == 0 else GREY, zorder=4)
    for i, (dx, dy) in off.items():
        ax.text(pos[i][0] + dx, pos[i][1] + dy, amp[i], ha='center', va='center', color=col.get(i, INK), zorder=4)
    ax.text(L - .1, 1.0, '$2x-2x=0$', ha='center', va='center', color=INK)
    ax.text(-L - .4, 1.0, '$2x-2x=0$', ha='center', va='center', color=INK)
    for m, s in ((-1, 'Cell $m-1$'), (0, 'Cell $m$'), (1, 'Cell $m+1$')):
        ax.text(m * L - (.4 if m else 0), -2.12, s, ha='center', va='center', color=INK if m == 0 else GREY)
    ax.set_aspect('equal')
    ax.set_axis_off()


def bands(ax, band, k):
    x = band['k_over_pi']
    for c in CUBIC:
        ax.plot(x, band[c], color=GREY, lw=.9, zorder=2)
    for c in ('zero', 'minus_one'):
        ax.plot(x, band[c], color=INK, lw=1., ls=(0, (1, 1.6)), zorder=3)
    ax.plot(x, band['alpha'], color=BLUE, lw=1.6, zorder=4)
    ax.plot(x, band['beta'], color=RED, lw=1.6, ls=(0, (5, 1.6)), zorder=4)
    ax.plot(k, band['beta'][0], 'o', ms=5, mew=1., mec=RED, mfc='white', zorder=5)
    ax.set(xlim=(0, 1), ylim=(-4.3, 6))
    ax.set_xticks([0, .25, .5, .75, 1], ['0', '0.25', '0.5', '0.75', '1'])
    ax.set_yticks([-4, -2, 0, 2, 4, 6])
    ax.set_xlabel(r'$k/\pi$', labelpad=1.5)
    ax.set_ylabel('Energy $E$', labelpad=2)
    for y, s, c in ((band['alpha'][0], r'$\alpha$', BLUE), (0, '$0$', INK), (-1, '$-1$', INK), (band['beta'][0], r'$\beta$', RED)):
        ax.text(1.025, y, s, transform=ax.get_yaxis_transform(), ha='left', va='center', color=c)


def overlaps(fig):
    fig.set_dpi(300)
    fig.canvas.draw()
    r = fig.canvas.get_renderer()
    B = [(t.get_text(), t.get_window_extent(r)) for t in fig.findobj(mtext.Text) if t.get_visible() and t.get_text().strip()]
    B = [(s, x) for s, x in B if x.width > 0]
    bad = [f'{s} | {t}' for i, (s, p) in enumerate(B) for t, q in B[:i]
           if min(p.x1, q.x1) - max(p.x0, q.x0) > .3 and min(p.y1, q.y1) - max(p.y0, q.y0) > .3]
    W, H = fig.get_size_inches() * 300
    bad += [f'outside page: {s}' for s, x in B if x.x0 < 0 or x.y0 < 0 or x.x1 > W or x.y1 > H]
    for ax in fig.axes:
        for l in ax.lines:
            xy = l.get_transform().transform(np.column_stack([np.asarray(l.get_xdata(), float), np.asarray(l.get_ydata(), float)]))
            if len(xy) == 2:
                xy = np.linspace(xy[0], xy[1], 500)
            for s, x in B:
                if s.isdigit() and ax is fig.axes[0]:             # site numbers sit on their own circles
                    continue
                if ((xy > (x.x0, x.y0)) & (xy < (x.x1, x.y1))).all(1).any():
                    bad.append(f'line on text: {s}')
    return sorted(set(bad))


def main():
    band, k, err, res = load()
    W, H = 178, 70
    fig = plt.figure(figsize=(W / MM, H / MM))
    a = fig.add_axes([2 / W, 1 / H, 98 / W, 67 / H])
    b = fig.add_axes([113 / W, 10 / H, 57 / W, 57 / H])
    cell(a)
    a.set(xlim=(-4.35, 3.6), ylim=(-2.4, 2.4))
    bands(b, band, k)
    fig.text(1 / W, 68.5 / H, '(a)', fontsize=FL, fontweight='bold', va='top')
    fig.text(103 / W, 68.5 / H, '(b)', fontsize=FL, fontweight='bold', va='top')
    qc = {'python': platform.python_version(), 'matplotlib': mpl.__version__, 'numpy': np.__version__,
          'momenta': len(band['k_over_pi']), 'largest_difference_from_diagonalization': err, 'largest_eigenvector_residual': res,
          'crossing_k_over_pi': k, 'page_mm': [W, H], 'overlaps': overlaps(fig)}
    fig.savefig(HERE / 'fig1.pdf', metadata={'Creator': 'make_figures.py', 'CreationDate': None})
    fig.savefig(HERE / 'fig1.svg', metadata={'Date': None})
    fig.savefig(HERE / 'fig1.png', dpi=600)
    (HERE / 'qc.json').write_text(json.dumps(qc, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(qc, indent=2))


if __name__ == '__main__':
    main()
