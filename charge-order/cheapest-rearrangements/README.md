# The cheapest ways to rearrange a charge crystal

At one-third filling, charges that repel each other form a triangular crystal. **The cheapest change is to move one charge to a neighboring site. The second cheapest moves three charges at once, around a hexagon, and not two.** This holds for every distance of the metal gates that screen the repulsion.

[Paper (PDF, 5 pages)](paper/main.pdf) · [Written proof](PROOF.md) · [Lean 4 source](lean/)

## The question

In WSe<sub>2</sub>/WS<sub>2</sub> moiré bilayers, charges at one-third filling occupy every third site of a triangular lattice. Kumar, Lewandowski and Changlani [found](https://arxiv.org/pdf/2409.13814#page=7) that a much simpler model, in which only nearest neighbors repel, reproduces the ordering temperature if its one parameter is fitted to the cost of moving a single charge. They [noted](https://arxiv.org/pdf/2409.13814#page=8) that the two models may still differ for excitations of many particles.

Here we ask the simplest question of this kind. Without hopping, which rearrangements of the crystal cost the least energy? The number of charges stays the same, and any finite number of them may move.

## The answer

<img src="paper/figures/fig1.png" width="800" alt="Three rearrangements of the charge crystal and their energy costs">

Gray circles are charges that stay. Open circles are removed charges, and red circles are added ones. Black lines mark new pairs of neighboring charges.

| Rearrangement | New neighbor pairs | Full repulsion | Nearest-neighbor model |
|---|---:|---:|---:|
| **(a)** One charge | 2 | 25.05 meV | 25.05 meV (fitted) |
| **(b)** Three charges around a hexagon | 3 | 27.33 meV | 37.57 meV |
| **(c)** Two charges | 3 | 30.62 meV | 37.57 meV |

The numbers are for a lattice period of 7.98 nm, a dielectric constant of 3.9 and gates that are 79.8 nm apart, the values used by Kumar and coworkers. The first two places are proved for every gate distance. The simple model puts (b) and (c) at the same energy, because both create three new pairs, and it always overestimates the second cost.

<img src="paper/figures/fig2.png" width="800" alt="Energy costs against the gate distance and their approach to the limit of distant gates">

**(a)** The two lowest costs for different gate distances, and the second cost in the nearest-neighbor model. **(b)** With growing distance $`d`$, the cost of (a) approaches its limit as $`d^{-3}`$ and the cost of (b) much faster, as $`d^{-7}`$.

## Why it works

1. Let $`p`$ be the number of new neighbor pairs. Every rearrangement with many such pairs is expensive, however large it is: its cost is at least $`\kappa\,p`$ with a fixed $`\kappa>0`$.
2. This excludes all rearrangements with $`p\ge4`$ from the first two places.
3. For $`p\le3`$, a counting argument shows that at most four charges move. Only a few patterns are left, and they can be compared one by one.
4. The hexagon is cheap because its three added charges keep the same distances from each other as the three removed ones. Seen from far away, the change is almost invisible. This is also the reason for the fast approach in the second figure.

## What is proved, and how

| Statement | Lean 4 | Written proof |
|---|---|---|
| Local inequalities for pair counts | [`rhombus_bound`, `nn_filling`, `third_six`](lean/FullRange/Local.lean) | [Sec. 2](PROOF.md#2-many-new-pairs-are-expensive) |
| Cost at least $`\kappa\,p`$ on periodic lattices, for any interaction with the assumed properties | [`fullrange_certificate`](lean/FullRange.lean) | [Sec. 2](PROOF.md#2-many-new-pairs-are-expensive) |
| The screened repulsion has these properties | – | [Sec. 2](PROOF.md#2-many-new-pairs-are-expensive) |
| At most four charges move if $`p\le3`$ | [`small_support`](lean/FullRange/SmallSupport.lean), from the count of lost pairs | [Sec. 3](PROOF.md#3-few-new-pairs-leave-few-patterns) |
| List of the patterns with $`p\le3`$ | – | [Sec. 3](PROOF.md#3-few-new-pairs-leave-few-patterns), and exact enumeration in [`clusters.py`](data/clusters.py) |
| Order of the costs, once four inequalities hold | [`second_level_order`](lean/SecondLevel.lean) | [Sec. 4](PROOF.md#4-the-order-of-the-costs) |
| These four inequalities for every gate distance | Polynomial steps in [`SecondLevel.lean`](lean/SecondLevel.lean) | [Sec. 5](PROOF.md#5-signs-for-every-gate-distance), with exact fractions in [`gaussian_checks.py`](data/gaussian_checks.py) and [`second_checks.py`](data/second_checks.py) |
| The powers $`d^{-3}`$ and $`d^{-7}`$ | – | [Sec. 6](PROOF.md#6-distant-gates) |

**The main result as a whole is not formalized.** Lean checks the steps listed above, and the written proof connects them. The Lean files contain 114 theorems and lemmas. They use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

As a separate test, [`search.py`](data/search.py) computes the cost of all rearrangements of up to three charges within a few lattice periods, and of many with four, for six gate distances. The first two places agree in every case.

**Not covered:** hopping, spin and temperature. The first two costs differ by only 2.3 meV, which is close to the hopping of 1.81 meV given for this model. Hopping could therefore change the order in a real bilayer. The costs are not barriers, and they are not exciton energies. Place three is not proved for every gate distance.

## Check it yourself

Lean, with [elan](https://github.com/leanprover/elan), Git and Python installed:

```text
cd lean
lake exe cache get
lake env python scripts/verify.py
```

Numbers, figures and paper, with Python 3.10+, NumPy, SciPy, Matplotlib and a TeX distribution with REVTeX 4.2:

```text
python data/clusters.py
python data/gaussian_checks.py
python data/second_checks.py
python data/scan.py
python data/search.py
python paper/figures/make_figures.py
python paper/build.py
```

## Background

- A. Kumar, C. Lewandowski and H. J. Changlani, *Origin and stability of generalized Wigner crystallinity in triangular moiré systems*, [npj Quantum Mater. 10, 95 (2025)](https://doi.org/10.1038/s41535-025-00792-1), [arXiv:2409.13814](https://arxiv.org/abs/2409.13814). Source of the model, the parameters and the question.
- A. Baernstein II, *A minimum problem for heat kernels of flat tori* (1997), and L. Bétermin and H. Knüpfer, [J. Nonlinear Sci. 28, 1629 (2018)](https://doi.org/10.1007/s00332-018-9460-3). The Fourier argument behind Sec. 2.
- A. Canli, [preprint on GitHub (2026)](https://github.com/arhancanli/physics-papers). Stability of the crystal at one-third filling against finite changes at a suitable chemical potential.

A literature search on 1 January 2027 found no earlier proof of this ranking. Such a search cannot rule one out.

**AI use.** OpenAI Codex assisted with the literature search, proposed the statements and proofs, wrote the Lean files and most scripts, and drafted the paper. Anthropic Claude prepared this version, repeated the Lean check, tested the ranking with separate code, drew the figures, and wrote this page and the written proof from the paper.
