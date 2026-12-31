"""Draw fig1 and fig2 of the Letter as single-column vector figures.

    python figures/make_figures.py            write PDF, SVG, PNG and qc.json
Input: the CSV files in ../../data. Every plotted number is read from
them and compared with the closed formulas of the text before drawing.
Style: the shared style module of the workspace figures (Arial, open axes,
blue #2166ac, red #d6604d, purple #7b3294), at the text size required for one APS column.
Needs Python 3.10+, NumPy and Matplotlib.
"""
from pathlib import Path
import csv, json, math, platform
import numpy as np
import matplotlib as mpl
mpl.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.ticker import FixedLocator
import matplotlib.text as mtext

HERE = Path(__file__).resolve().parent
DATA = HERE.parents[1] / 'data'
MM = 25.4
BLUE, RED, PURPLE = '#2166ac', '#d6604d', '#7b3294'     # Fig. 1: A, B, flat band. Fig. 2: m=4, m=5
GREY, GUIDE, INK = '#636363', '#d0d0d0', '#1a1a1a'
FS, FL = 8.5, 9.5                                  # text and panel-letter size (pt)
mpl.rcParams.update({
    'font.family': 'sans-serif', 'font.sans-serif': ['Arial', 'Helvetica', 'DejaVu Sans'],
    'font.size': FS, 'axes.labelsize': FS, 'xtick.labelsize': FS, 'ytick.labelsize': FS,
    'axes.linewidth': .6, 'xtick.major.width': .6, 'ytick.major.width': .6,
    'xtick.minor.width': .5, 'ytick.minor.width': .5,
    'xtick.major.size': 2.5, 'ytick.major.size': 2.5, 'xtick.minor.size': 1.5, 'ytick.minor.size': 1.5,
    'xtick.major.pad': 2.2, 'ytick.major.pad': 2.2, 'xtick.direction': 'out', 'ytick.direction': 'out',
    'axes.spines.top': False, 'axes.spines.right': False, 'lines.linewidth': 1.2,
    'mathtext.fontset': 'custom', 'mathtext.rm': 'Arial', 'mathtext.it': 'Arial:italic', 'mathtext.bf': 'Arial:bold',
    'mathtext.fallback': 'stixsans', 'pdf.fonttype': 42, 'svg.fonttype': 'none', 'svg.hashsalt': 'two-site-flat-bands',
    'path.simplify': False})
KTICKS, KNAMES = [0, 1/3, 2/3, 1], ['0', '1/3', '2/3', '1']


def rows(name):
    with (DATA / name).open(newline='', encoding='utf-8') as f:
        return list(csv.DictReader(f))


def load():
    """Read the four tables and test them against the definitions in the text."""
    sets = {'short': ((0, 1, 4), (0, 2, 7)), 'm4': ((0, 1, 4), (0, 2, 10)), 'm5': ((0, 1, 5), (0, 2, 10))}
    b, h, s, r = rows('bands.csv'), rows('hoppings.csv'), rows('fig1_state.csv'), rows('rings.csv')
    band = {c: np.array([float(x[c]) for x in b]) for c in b[0]}
    band['k'] = np.arange(3601) / 3600
    assert len(b) == 3601 and np.abs(band['k'] - band['k_over_pi']).max() < 1e-15
    z = np.exp(1j * np.pi * band['k'])
    gap = {m: sum(abs(sum(z**a for a in X))**2 for X in PQ) for m, PQ in sets.items()}
    err = {'Delta_short': gap['short'], 'Delta_4': gap['m4'], 'Delta_5': gap['m5'], 'E_plus_short': gap['short'] - 3,
           'E_flat': -3 + 0 * band['k']}
    err = {c: float(np.abs(band[c] - v).max()) for c, v in err.items()}
    assert max(err.values()) < 1e-12
    hop = {p: sorted(int(x['shift']) for x in h if x['model'] == 'short' and x['source'] + x['target'] == p)
           for p in ('AA', 'AB', 'BA', 'BB')}
    P, Q = sets['short']
    want = {'AA': (P, P), 'AB': (P, Q), 'BA': (Q, P), 'BB': (Q, Q)}
    for p, (X, Y) in want.items():
        assert hop[p] == sorted(x - y for x in X for y in Y if p in ('AB', 'BA') or x != y)
    state = {t: [int(x[t]) for x in s] for t in 'AB'}
    assert state == {'A': [int(x in Q) for x in range(8)], 'B': [-int(x in P) for x in range(8)]}
    ring = {c: np.array([int(x[c]) for x in r]) for c in r[0]}
    chi = 2 * (ring['L'] % 3 == 0)
    assert list(ring['L']) == list(range(21, 37)) and (ring['D4'] == ring['L']).all() and (ring['T4'] == ring['L']).all()
    assert (ring['D5_minus_L'] == chi).all() and (ring['T5_minus_L'] == -chi).all()
    return band, hop, state, ring, err


def canvas(height, boxes, left=12.6, right=3.6):
    """86 mm wide figure; boxes are (bottom, height) in mm, all of equal width."""
    fig = plt.figure(figsize=(86 / MM, height / MM))
    axes = [fig.add_axes([left / 86, y / height, (86 - left - right) / 86, h / height]) for y, h in boxes]
    return fig, axes


def letter(fig, ax, s, dy=0.):
    box = ax.get_position()
    H = fig.get_figheight() * MM
    fig.text(.7 / 86, box.y1 + dy / H, f'({s})', fontsize=FL, fontweight='bold', ha='left', va='top', color='k')


def momentum(ax, label=True):
    ax.set_xlim(0, 1)
    ax.set_xticks(KTICKS, KNAMES if label else [])
    ax.xaxis.set_minor_locator(FixedLocator([1/6, 1/2, 5/6]))
    if label:
        ax.set_xlabel(r'$k/\pi$', labelpad=1.5)


def fig1(band, hop, state):
    fig, (a, b, c) = canvas(100, [(77.5, 19.5), (55.6, 10.6), (9.2, 36.6)])
    # (a) displacements of all bonds that leave one cell
    a.axvline(0, color=GUIDE, lw=.6, zorder=0)
    kind = {'AA': ('o', BLUE), 'AB': ('D', GREY), 'BA': ('D', GREY), 'BB': ('s', RED)}
    for y, p in enumerate(('AA', 'AB', 'BA', 'BB')):
        m, col = kind[p]
        a.plot(hop[p], [-y] * len(hop[p]), ls='none', marker=m, ms=4.6 if m != 'D' else 4., mew=0, color=col, zorder=3)
    a.set(xlim=(-7.6, 7.6), ylim=(-3.6, .6))
    a.set_yticks([0, -1, -2, -3], [f'$\\mathit{{{p}}}$' for p in ('AA', 'AB', 'BA', 'BB')])
    a.set_xticks(range(-7, 8), [str(d).replace('-', '\u2212') if d % 2 or not d else '' for d in range(-7, 8)])
    a.set_xlabel(r'Cell shift $d$', labelpad=1.5)
    # (b) compact eigenstate, amplitudes in units of 1/sqrt(6)
    for y, t, m, col in ((0, 'A', 'o', BLUE), (-1, 'B', 's', RED)):
        for x, v in enumerate(state[t]):
            if not v:
                b.plot(x, y, 'o', ms=2.2, mew=0, color='#bdbdbd')
                continue
            b.plot(x, y, m, ms=10.5 if m == 'o' else 9.6, mew=0, color=col)
            b.plot(x, y, '+' if v > 0 else '_', ms=5.6, mew=1.2, color='white')
    b.set(xlim=(-.55, 7.55), ylim=(-1.62, .62))
    b.set_yticks([0, -1], [r'$\psi_A$', r'$\psi_B$'])
    b.set_xticks(range(8))
    b.set_xlabel(r'Cell $x$', labelpad=1.5)
    for ax in (a, b):
        ax.spines['left'].set_visible(False)
        ax.tick_params(axis='y', length=0)
    # (c) Bloch energies
    c.plot(band['k'], band['E_plus_short'], color=INK, lw=1.1)
    c.plot(band['k'], band['E_flat'], color=PURPLE, lw=1.6, solid_capstyle='butt')
    momentum(c)
    c.set_ylim(-4, 16)
    c.set_yticks([-3, 0, 5, 10, 15])
    c.set_ylabel(r'$E/J$', labelpad=1.5)
    c.text(.155, 9.6, 'Dispersive band', color=INK, ha='left', va='center')
    c.text(.03, -1.55, 'Flat band', color=PURPLE, ha='left', va='center')
    tr = c.get_yaxis_transform()
    c.plot([1.012, 1.028, 1.028, 1.012], [-3, -3, -1, -1], transform=tr, color=INK, lw=.7, clip_on=False, solid_joinstyle='miter')
    c.text(.965, -1.75, r'$\Delta_{\mathrm{min}}=2$', ha='right', va='center', color=INK)
    for ax, s in ((a, 'a'), (b, 'b'), (c, 'c')):
        letter(fig, ax, s, 1.6)
    return fig, (a, b, c)


def fig2(band, ring):
    fig, (a, b) = canvas(90, [(41.0, 46.4), (9.2, 21.0)])
    k = band['k']
    at = 2400
    assert band['k'][at] == 2/3 and (band['Delta_4'][at], band['Delta_5'][at]) == (3, 0)
    a.axvline(2/3, color=GUIDE, lw=.6, ls=(0, (4, 2.5)), zorder=0)
    a.plot(k, band['Delta_4'], color=BLUE, lw=1.2, label=r'$m=4$', zorder=3)
    a.plot(k, band['Delta_5'], color=RED, lw=1.2, ls=(0, (4, 1.6)), label=r'$m=5$', zorder=4)
    a.plot(2/3, 3, 'o', ms=4.4, mew=0, color=BLUE, zorder=5)
    a.plot(2/3, 0, 'o', ms=4.4, mew=1, mec=RED, mfc='white', zorder=5, clip_on=False)
    a.text(2/3 + .013, 4.6, '3', color=BLUE, va='center', ha='left')
    a.text(2/3 + .034, -.05, '0', color=RED, va='center', ha='left')
    momentum(a)
    a.set_ylim(-.9, 19)
    a.set_yticks([0, 6, 12, 18])
    a.yaxis.set_minor_locator(FixedLocator([3, 9, 15]))
    a.set_ylabel(r'Direct gap $\Delta_m$', labelpad=2)
    a.legend(loc='upper center', bbox_to_anchor=(.5, 1.0), frameon=False, handlelength=2.6, borderaxespad=0, labelspacing=.35)
    # (b) deviations of the two counts from the number of cells
    L = ring['L']
    b.axhline(0, color=BLUE, lw=.8, zorder=0)                       # both counts of m = 4
    assert (ring['D4'] == L).all() and (ring['T4'] == L).all()
    b.plot(L, ring['D5_minus_L'], 'o', ms=6., mew=1., mec=RED, mfc='white', zorder=3)
    b.plot(L, ring['T5_minus_L'], 'o', ms=3.2, mew=0, color=RED, zorder=4)
    b.set(xlim=(20.4, 36.6), ylim=(-3, 3))
    b.set_xticks(range(21, 37, 3))
    b.xaxis.set_minor_locator(FixedLocator(range(21, 37)))
    b.set_yticks([-2, 0, 2])
    b.set_xlabel(r'Ring length $L$', labelpad=1.5)
    b.set_ylabel('Count\nrelative to $L$', labelpad=.5, linespacing=1.18)
    b.text(22.5, 2, r'$D_5-L$', color=RED, ha='center', va='center')
    b.text(22.5, -2, r'$T_5-L$', color=RED, ha='center', va='center')
    b.text(27, .95, r'$m=4$', color=BLUE, ha='center', va='center')
    letter(fig, a, 'a', .6)
    letter(fig, b, 'b', 1.6)
    return fig, (a, b)


def overlaps(fig):
    """Text on text, marker on text, curve on text and text outside the page, at 300 dpi."""
    fig.set_dpi(300)
    fig.canvas.draw()
    r = fig.canvas.get_renderer()
    skip = set()
    for ax in fig.axes:
        for q in (ax.xaxis, ax.yaxis):
            lo, hi = sorted(q.get_view_interval())
            for t in q.get_major_ticks() + q.get_minor_ticks():
                if not lo - 1e-9 <= t.get_loc() <= hi + 1e-9:
                    skip |= {t.label1, t.label2}
    B = [(t.get_text(), t.get_window_extent(r)) for t in fig.findobj(mtext.Text)
         if t.get_visible() and t.get_text().strip() and t not in skip]
    B = [(s, x) for s, x in B if x.width > 0]
    bad = [f'{s} | {t}' for i, (s, p) in enumerate(B) for t, q in B[:i]
           if min(p.x1, q.x1) - max(p.x0, q.x0) > .3 and min(p.y1, q.y1) - max(p.y0, q.y0) > .3]
    W, H = fig.get_size_inches() * 300
    bad += [f'outside page: {s}' for s, x in B if x.x0 < 0 or x.y0 < 0 or x.x1 > W or x.y1 > H]
    for ax in fig.axes:
        for l in ax.lines:
            xy = l.get_transform().transform(np.column_stack([np.asarray(l.get_xdata(), float), np.asarray(l.get_ydata(), float)]))
            if len(xy) == 2:                                        # straight guides
                xy = np.linspace(xy[0], xy[1], 400)
            m = (l.get_markersize() if l.get_marker() not in ('None', None, '') else l.get_linewidth()) * 300 / 72 / 2
            for s, x in B:
                if ((xy > (x.x0 - m, x.y0 - m)) & (xy < (x.x1 + m, x.y1 + m))).all(1).any():
                    bad.append(f'line or marker on text: {s}')
    return sorted(set(bad))


def main():
    band, hop, state, ring, err = load()
    qc = {'python': platform.python_version(), 'matplotlib': mpl.__version__, 'numpy': np.__version__,
          'largest_difference_from_formulas': err}
    for name, (fig, axes) in {'fig1': fig1(band, hop, state), 'fig2': fig2(band, ring)}.items():
        bad = overlaps(fig)
        x = [(ax.get_position().x0 * 86 * 72 / MM, ax.get_position().x1 * 86 * 72 / MM) for ax in axes]
        spread = max(max(v) - min(v) for v in zip(*x))
        size = [round(v * 72, 2) for v in fig.get_size_inches()]
        qc[name] = {'page_pt': size, 'page_mm': [round(v * MM / 72, 2) for v in size],
                    'panel_edge_spread_pt': round(spread, 4), 'overlaps': bad}
        meta = {'Creator': 'make_figures.py', 'CreationDate': None}
        fig.savefig(HERE / f'{name}.pdf', metadata=meta)
        fig.savefig(HERE / f'{name}.svg', metadata={'Date': None})
        fig.savefig(HERE / f'{name}.png', dpi=600)
        plt.close(fig)
    (HERE / 'qc.json').write_text(json.dumps(qc, indent=2, ensure_ascii=False) + '\n', encoding='utf-8')
    print(json.dumps(qc, indent=2, ensure_ascii=False))


if __name__ == '__main__':
    main()
