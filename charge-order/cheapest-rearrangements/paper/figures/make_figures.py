"""Draw fig1 (the three rearrangements and their energies) and fig2 (gate distance).

    python paper/figures/make_figures.py
Input: defect_sites.csv and gates.csv in ../../data, written by scan.py.
The pair counts and the energy formulas are checked here before drawing.
Needs Python 3.10+, NumPy and Matplotlib.
"""
from pathlib import Path
import csv, json, math, platform
import numpy as np
import matplotlib as mpl
mpl.use('Agg')
import matplotlib.pyplot as plt
import matplotlib.text as mtext
from matplotlib.ticker import NullFormatter

HERE = Path(__file__).resolve().parent
DATA = HERE.parents[1] / 'data'
MM = 25.4
BLUE, RED, PURPLE = '#2166ac', '#d6604d', '#7b3294'        # removed, added, hexagon flip
GREY, LIGHT, INK = '#636363', '#bdbdbd', '#1a1a1a'
FS, FL = 8.5, 9.5
mpl.rcParams.update({
    'font.family': 'sans-serif', 'font.sans-serif': ['Arial', 'Helvetica', 'DejaVu Sans'],
    'font.size': FS, 'axes.labelsize': FS, 'xtick.labelsize': FS, 'ytick.labelsize': FS,
    'axes.linewidth': .6, 'xtick.major.width': .6, 'ytick.major.width': .6, 'xtick.major.size': 2.5, 'ytick.major.size': 2.5,
    'xtick.minor.size': 1.5, 'ytick.minor.size': 1.5, 'xtick.minor.width': .5, 'ytick.minor.width': .5,
    'xtick.major.pad': 2.2, 'ytick.major.pad': 2.2, 'axes.spines.top': False, 'axes.spines.right': False,
    'mathtext.fontset': 'custom', 'mathtext.rm': 'Arial', 'mathtext.it': 'Arial:italic', 'mathtext.bf': 'Arial:bold',
    'mathtext.fallback': 'stixsans', 'pdf.fonttype': 42, 'svg.fonttype': 'none', 'svg.hashsalt': 'cheapest-rearrangements',
    'path.simplify': False})
STATES = ('hop', 'flip', 'pair')
NAME = {'hop': 'One charge', 'flip': 'Three charges', 'pair': 'Two charges'}
CENTER = {'hop': (.5, 0), 'flip': (.5, math.sqrt(3) / 2), 'pair': (.75, math.sqrt(3) / 4)}
NEW = {'hop': 2, 'flip': 3, 'pair': 3}


def rows(name):
    with (DATA / name).open(newline='', encoding='utf-8') as f:
        return list(csv.DictReader(f))


def load():
    sites = {s: {(int(r['i']), int(r['j'])): (float(r['x_over_a']), float(r['y_over_a']), int(r['before']), int(r['after']))
                 for r in rows('defect_sites.csv') if r['state'] == s} for s in STATES}
    bonds = {}
    for s, d in sites.items():
        on = [k for k, v in d.items() if v[3]]
        bonds[s] = [(p, q) for n, p in enumerate(on) for q in on[:n]
                    if (p[0] - q[0])**2 + (p[0] - q[0]) * (p[1] - q[1]) + (p[1] - q[1])**2 == 1]
        assert len(bonds[s]) == NEW[s] and sum(v[3] - v[2] for v in d.values()) == 0
        assert all(v[2] == ((k[0] - k[1]) % 3 == 0) for k, v in d.items())
    g = {c: np.array([float(r[c]) for r in rows('gates.csv')]) for c in rows('gates.csv')[0]}
    J, A, B, C = (g[c] for c in ('J_meV', 'V1_meV', 'V2_meV', 'V3_meV'))
    err = max(np.abs(a - b).max() for a, b in ((g['neutral_min_meV'], J - A), (g['tri_flip_meV'], 3 * J - 6 * A + 6 * B - 3 * C),
                                               (g['two_move_low_meV'], 2 * J - 3 * A + B), (g['nn_second_meV'], 1.5 * (J - A))))
    assert err < 1e-11 and (g['neutral_min_meV'] < g['tri_flip_meV']).all() and (g['tri_flip_meV'] < g['nn_second_meV']).all()
    return sites, bonds, g, float(err)


def pattern(ax, d, bonds, s):
    cx, cy = CENTER[s]
    wx, wy = 3.05, 2.45
    for (x, y, b, a) in d.values():
        if abs(x - cx) > wx or abs(y - cy) > wy:
            continue
        if a and b:
            ax.plot(x, y, 'o', ms=6, mew=0, color=GREY, zorder=3)
        elif a:
            ax.plot(x, y, 'o', ms=6.6, mew=0, color=RED, zorder=5)
        elif b:
            ax.plot(x, y, 'o', ms=6, mew=1.1, mec=BLUE, mfc='white', zorder=4)
        else:
            ax.plot(x, y, 'o', ms=1.8, mew=0, color=LIGHT, zorder=1)
    for p, q in bonds:
        ax.plot([d[p][0], d[q][0]], [d[p][1], d[q][1]], color=INK, lw=1.1, zorder=2)
    if s == 'flip':
        h = [(cx + math.cos(k * math.pi / 3), cy + math.sin(k * math.pi / 3)) for k in range(7)]
        ax.plot(*zip(*h), color=PURPLE, lw=1., ls=(0, (3, 2)), zorder=1)
    ax.set(xlim=(cx - wx, cx + wx), ylim=(cy - wy, cy + wy))
    ax.set_aspect('equal')
    ax.set_axis_off()


def fig1(sites, bonds, g):
    W, H = 178, 84
    fig = plt.figure(figsize=(W / MM, H / MM))
    for n, s in enumerate(STATES):
        x = 4 + 59 * n
        ax = fig.add_axes([x / W, 36 / H, 54 / W, 41 / H])
        pattern(ax, sites[s], bonds[s], s)
        fig.text((x + 27) / W, 81 / H, NAME[s], ha='center', va='center', color=PURPLE if s == 'flip' else INK)
        fig.text((x - 3) / W, 82.7 / H, '(' + 'abc'[n] + ')', fontsize=FL, fontweight='bold', va='top')
    d = fig.add_axes([10 / W, 9.5 / H, 160 / W, 17 / H])
    k = int(np.flatnonzero(g['d_over_a'] == 10)[0])
    e = {'hop': g['neutral_min_meV'][k], 'flip': g['tri_flip_meV'][k], 'pair': g['two_move_low_meV'][k]}
    nn = g['nn_second_meV'][k]
    for s, m in zip(STATES, 'o^D'):
        c = PURPLE if s == 'flip' else INK
        d.plot(e[s], 0, m, ms=6.5 if m != 'D' else 5.5, mew=0, color=c, zorder=3)
        d.text(e[s], .55, f'{e[s]:.2f}', ha='center', va='center', color=c)
        d.text(e[s], 1.15, NAME[s], ha='center', va='center', color=c)
    d.plot(nn, 0, 's', ms=5.5, mew=1., mec=GREY, mfc='white', zorder=3)
    d.text(nn, .55, f'{nn:.2f}', ha='center', va='center', color=GREY)
    d.text(nn, 1.15, 'Three charges, nearest-neighbor model', ha='center', va='center', color=GREY)
    d.set(xlim=(23.6, 41.2), ylim=(-.65, 1.5))
    d.set_xticks(range(24, 42, 2))
    d.set_yticks([])
    d.spines['left'].set_visible(False)
    d.set_xlabel('Energy cost (meV)', labelpad=1.5)
    fig.text(1 / W, 30.5 / H, '(d)', fontsize=FL, fontweight='bold', va='top')
    return fig


def fig2(g):
    W, H = 178, 66
    fig = plt.figure(figsize=(W / MM, H / MM))
    a = fig.add_axes([13 / W, 10.5 / H, 68 / W, 52 / H])
    b = fig.add_axes([107 / W, 10.5 / H, 68 / W, 52 / H])
    x = g['d_over_a']
    a.plot(x, g['nn_second_meV'], color=GREY, lw=1., ls=(0, (5, 1.6)), marker='s', ms=2.4, mew=0)
    a.plot(x, g['tri_flip_meV'], color=PURPLE, lw=1.1, marker='^', ms=3.4, mew=0, clip_on=False)
    a.plot(x, g['neutral_min_meV'], color=INK, lw=1., marker='o', ms=2.8, mew=0, clip_on=False)
    a.set(xscale='log', xlim=(.47, 32), ylim=(-1.5, 41))
    a.set_ylabel('Energy cost (meV)', labelpad=2)
    a.text(6, 20.8, 'One charge', color=INK, ha='left', va='center')
    a.text(6, 30.4, 'Three charges', color=PURPLE, ha='left', va='center')
    a.text(4.5, 39.4, 'Nearest-neighbor model', color=GREY, ha='left', va='center')
    use = x >= 4
    for c, asy, col, m in (('large_d_deficit_meV', 'asymptotic_meV', INK, 'o'), ('tri_deficit_meV', 'tri_asymptotic_meV', PURPLE, '^')):
        b.plot(x[use], g[asy][use], color=col, lw=.8, ls=(0, (2, 2)), zorder=1)
        b.plot(x[use], g[c][use], m, ms=3.8 if m == 'o' else 4.4, mew=0, color=col, zorder=3)
    b.set(xscale='log', yscale='log', xlim=(3.7, 33), ylim=(1e-8, 5))
    b.set_ylabel('Energy below the limit (meV)', labelpad=2)
    b.text(13, .11, r'One charge, $d^{-3}$', color=INK, ha='left', va='center')
    b.text(4.1, 3e-5, r'Three charges, $d^{-7}$', color=PURPLE, ha='left', va='center')
    for ax, t in ((a, [.5, 1, 2, 5, 10, 30]), (b, [4, 6, 10, 20, 30])):
        ax.set_xticks(t, [str(v) for v in t])
        ax.minorticks_off()
        ax.xaxis.set_minor_formatter(NullFormatter())
        ax.set_xlabel('Gate separation $d/a$', labelpad=1.5)
    fig.text(1 / W, 65 / H, '(a)', fontsize=FL, fontweight='bold', va='top')
    fig.text(90 / W, 65 / H, '(b)', fontsize=FL, fontweight='bold', va='top')
    return fig


def overlaps(fig):
    fig.set_dpi(300)
    fig.canvas.draw()
    r = fig.canvas.get_renderer()
    skip = set()
    for ax in fig.axes:
        for q in (ax.xaxis, ax.yaxis):
            lo, hi = sorted(q.get_view_interval())
            for t in q.get_major_ticks() + q.get_minor_ticks():
                if not ax.axison or not lo * (1 - 1e-9) - 1e-12 <= t.get_loc() <= hi * (1 + 1e-9) + 1e-12:
                    skip |= {t.label1, t.label2}
    B = [(t.get_text(), t.get_window_extent(r)) for t in fig.findobj(mtext.Text) if t.get_visible() and t.get_text().strip() and t not in skip]
    B = [(s, x) for s, x in B if x.width > 0]
    bad = [f'{s} | {t}' for i, (s, p) in enumerate(B) for t, q in B[:i]
           if min(p.x1, q.x1) - max(p.x0, q.x0) > .3 and min(p.y1, q.y1) - max(p.y0, q.y0) > .3]
    W, H = fig.get_size_inches() * 300
    bad += [f'outside page: {s}' for s, x in B if x.x0 < 0 or x.y0 < 0 or x.x1 > W or x.y1 > H]
    for ax in fig.axes:
        for ln in ax.lines:
            xy = ln.get_transform().transform(np.column_stack([np.asarray(ln.get_xdata(), float), np.asarray(ln.get_ydata(), float)]))
            if len(xy) > 1:
                xy = np.concatenate([np.linspace(p, q, 60) for p, q in zip(xy, xy[1:])])
            for s, x in B:
                if ((xy > (x.x0, x.y0)) & (xy < (x.x1, x.y1))).all(1).any():
                    bad.append(f'line on text: {s}')
    return sorted(set(bad))


def main():
    sites, bonds, g, err = load()
    qc = {'python': platform.python_version(), 'matplotlib': mpl.__version__, 'numpy': np.__version__, 'largest_difference_from_formulas_meV': err}
    for name, fig in (('fig1', fig1(sites, bonds, g)), ('fig2', fig2(g))):
        qc[name] = {'page_mm': [round(v * MM, 2) for v in fig.get_size_inches()], 'overlaps': overlaps(fig)}
        fig.savefig(HERE / f'{name}.pdf', metadata={'Creator': 'make_figures.py', 'CreationDate': None})
        fig.savefig(HERE / f'{name}.svg', metadata={'Date': None})
        fig.savefig(HERE / f'{name}.png', dpi=600)
        plt.close(fig)
    (HERE / 'qc.json').write_text(json.dumps(qc, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(qc, indent=2))


if __name__ == '__main__':
    main()
