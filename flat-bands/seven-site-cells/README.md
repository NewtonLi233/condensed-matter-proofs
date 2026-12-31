# Two flat-band energies that need seven sites in one cell

A flat band can have an eigenstate that lives in a single unit cell and vanishes everywhere else. **For the two energies $`(-1\pm\sqrt{17})/2`$, in units of the hopping, this requires a cell with at least seven sites, and seven sites are enough.**

[Paper (PDF, 3 pages)](paper/main.pdf) · [Written proof](PROOF.md) · [Lean 4 source](lean/)

## The question

Take a connected lattice with equal hopping on all bonds and no on-site energies. Let $`F_\nu`$ be the set of all energies that have an eigenstate confined to one cell of $`\nu`$ sites, for any such lattice in any dimension.

Sabri and Youssef found $`F_2=F_3`$ and $`F_4=F_5`$. Adding one site to an even cell gave nothing new. They [asked](https://arxiv.org/pdf/2304.06465#page=14) whether $`F_{2k+1}=F_{2k}`$ holds for every $`k`$.

It does not. The first exception is $`k=3`$. With

```math
\alpha=\frac{-1+\sqrt{17}}{2}\approx 1.56,\qquad \beta=\frac{-1-\sqrt{17}}{2}\approx -2.56,
```

both $`\alpha`$ and $`\beta`$ belong to $`F_7`$, and neither belongs to $`F_6`$.

## Seven sites are enough

<img src="paper/figures/fig1.png" width="800" alt="The seven-site cell with its amplitudes and bonds to the neighboring cells, and the seven energy bands">

**(a)** The cell has seven sites and nine bonds. Four more bonds connect sites 2 and 3 to sites 2 and 3 of the next cell. The labels are the amplitudes of the eigenstate, where $`x`$ is either $`\alpha`$ or $`\beta`$. Every site in a neighboring cell that is reached at all receives $`2x-2x=0`$, so the state never leaves its cell.

**(b)** The seven bands of the chain. Four are flat, at $`\alpha`$, $`\beta`$, $`0`$ and $`-1`$. The band at $`\alpha`$ is isolated. The band at $`\beta`$ is crossed by a dispersive band at the circle.

## Six sites are not enough

1. A state confined to one cell is an eigenvector of the bonds inside that cell. So it is enough to look at graphs with six sites.
2. The two energies are the roots of $`x^2+x-4`$, which has integer coefficients and no rational root. If a graph has one of them as an eigenvalue, it also has the other.
3. The eigenvector of $`\alpha`$ must have three positive and three negative entries, and the sites of each sign must form a triangle.
4. Two triangles, with any bonds between them, have no eigenvalue below $`-5/2`$. But $`\beta\approx-2.56`$. This is a contradiction.

## What is proved, and how

| Statement | Lean 4 | Written proof |
|---|---|---|
| The seven-site chain is connected and has both states | [`seven_valid`, `seven_flat`](lean/SingleCell/Witness.lean) | [Sec. 1](PROOF.md#1-seven-sites-are-enough) |
| No cell with six or fewer sites has such a state, in any dimension and for any range | [`no_small_cell`](lean/SingleCell.lean) | [Secs. 2 to 5](PROOF.md#2-one-energy-brings-the-other) |
| Seven is the smallest cell for both energies | [`minimal_seven`, `two_new_energies`](lean/SingleCell.lean) | All sections |
| $`F_{2k+1}=F_{2k}`$ fails | [`parity_false`](lean/SingleCell.lean) | All sections |
| Seven sites are also enough in two and more dimensions | – | [Sec. 6](PROOF.md#6-bands-and-higher-dimensions) |
| Which bands touch | – | [Sec. 6](PROOF.md#6-bands-and-higher-dimensions), and exact integer algebra in [`fiber.py`](data/fiber.py) |

The Lean files contain 46 theorems, including auxiliary ones. They use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. As a separate check, [`check_six.py`](data/check_six.py) goes through all 32,768 graphs on six labeled sites with integer arithmetic. The proof does not use this search.

**Not covered:** whether $`F_7`$ contains further energies that are not in $`F_6`$, and what happens for larger $`k`$. States that spread over several cells are a different question. For those, see [Exact flat bands with two sites per cell](../two-site-chains/).

## Check it yourself

Lean, with [elan](https://github.com/leanprover/elan), Git and Python installed:

```text
cd lean
lake exe cache get
lake env python scripts/verify.py
```

Data, figure and paper, with Python 3.10+, NumPy, Matplotlib and a TeX distribution with REVTeX 4.2:

```text
python data/check_six.py
python data/fiber.py
python data/band_data.py
python paper/figures/make_figures.py
python paper/build.py
```

## Background

- M. Sabri and P. Youssef, *Flat bands of periodic graphs*, [J. Math. Phys. 64, 092101 (2023)](https://doi.org/10.1063/5.0156336), [arXiv:2304.06465](https://arxiv.org/abs/2304.06465). Source of the question and of the way the cells are connected (their Theorem 4.6).
- C. V. Morfonios, M. Röntgen, M. Pyzh and P. Schmelcher, *Flat bands by latent symmetry*, [Phys. Rev. B 104, 035105 (2021)](https://doi.org/10.1103/PhysRevB.104.035105). Earlier use of canceling amplitudes to confine a state.

The graph inside the cell is number 570 in the graph atlas of NetworkX. A literature search on 31 December 2026 found no earlier answer to the question. Such a search cannot rule one out.

**AI use.** OpenAI Codex assisted with the literature search, proposed the example and the proof, wrote the Lean files and the checking scripts, and drafted the paper. Anthropic Claude repeated the Lean check, drew the figure, and wrote this page and the written proof from the paper.
