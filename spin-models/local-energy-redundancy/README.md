# How many ways can the local energy be rewritten?

The total energy of a spin model is a sum of local energies. The same total can be split into local energies in many ways. **For every finite cluster on a two-dimensional lattice, we show how fast the number of independent ways grows with the cluster size. For full hexagons on the triangular lattice, we give the exact number.**

[Paper (PDF, 5 pages)](paper/main.pdf) · [Supplement (PDF, 9 pages)](paper/supplement.pdf) · [Written proof](PROOF.md) · [Lean 4 source](lean/)

## The question

Take spins up or down on a lattice. A local energy $`u`$ depends on the spins in a cluster of $`z`$ sites around each lattice site, and the total energy is the sum of $`u`$ over all lattice sites.

Some changes of $`u`$ do nothing to the total. For example, take energy from the bond between the center and a neighbor, and give it to a bond between two neighbors. After the sum over the lattice, both bonds are the same bond, so the change cancels. Such a change is called an *energy displacement*. It can make a local pattern look more or less stable without changing the physics.

Ronceray and Le Floch [conjectured](https://arxiv.org/pdf/1908.04285#page=8) that the number of independent energy displacements grows exponentially with the cluster size. They did not specify which sequences of clusters they had in mind.

## The answer

Write $`d`$ for the number of independent energy displacements that respect the symmetry of the cluster. The growth rate is the limit of $`\log_2(1+d)/z`$, in bits per site.

| Clusters on the triangular lattice, with sixfold symmetry and containing their center | Possible growth rates |
|---|---|
| Connected through nearest neighbors | Exactly the interval from 1/3 to 1 |
| Not necessarily connected | Exactly the interval from 0 to 1 |
| Full hexagons | 1 |

The conjecture is therefore true for connected clusters of this kind. Without connectedness it can fail, even if the clusters are symmetric, contain each other and finally cover the whole lattice.

<img src="paper/figures/families.png" width="760" alt="Two clusters of 43 sites, one with connected arms and one with separated sites, and the growth rates of the two families">

Panels (a) and (b) show two clusters of 43 sites with the same 37-site core. The six extra sites are attached in (a) and separated in (b). The first cluster has 1,089,844,688 independent displacements and the second has 252,575,668. Panel (c) gives the growth rate of both families, where $`p`$ is the fraction of sites in the core.

## Why it works

1. Expand $`u`$ in products of occupation numbers, one product for each set of sites $`A`$ in the cluster. In the sum over the lattice, $`A`$ and its shifted copies give the same term. The total vanishes exactly if the coefficients of all shifted copies add up to zero.
2. So a displacement moves energy from $`A`$ to a shifted copy $`A+v`$. Both must fit in the cluster $`S`$, so $`A`$ lies in the overlap of $`S`$ and $`S-v`$. An overlap of $`M`$ sites contains $`2^M`$ such sets.
3. A shift does not count if a symmetry of the cluster already maps $`A`$ to $`A+v`$ for every $`A`$. To find out, it is enough to test single sites and pairs of sites.

   <img src="paper/figures/geometry.png" width="430" alt="A bond shifted inside a hexagon and inside a six-site ring">

   In (a) the shifted bond is of a different kind. In (b) each end alone can be matched by a rotation of 120° or 240°, but the pair cannot.
4. Let $`M`$ be the largest overlap among the shifts that count. Then $`\log_2(1+d)`$ equals $`M`$ up to a term of order $`\log z`$. The growth rate is the limit of $`M/z`$, which is pure geometry.

## Full hexagons

| Sites $`z`$ | Local patterns | Independent displacements $`d`$ | Share |
|---:|---:|---:|---:|
| 7 | 26 | 3 | 11.5% |
| 19 | 45,336 | 3,504 | 7.7% |
| 37 | 11,454,601,920 | 246,106,624 | 2.1% |

Patterns related by rotations or reflections are counted once. The first two rows agree with Table I of Ronceray and Le Floch. The number $`d`$ grows exponentially, but its share of all local parameters goes to zero as $`3/2^{2r+1}`$, where $`r`$ is the radius of the hexagon.

<img src="paper/figures/scaling.png" width="430" alt="Number of independent displacements and their share for hexagons of radius 1 to 8">

## What is proved, and how

| Statement | Lean 4 | Written proof |
|---|---|---|
| The total vanishes exactly if the coefficients of shifted copies add up to zero | [`null_iff_balanced`](lean/LEL/Kernel.lean) | [Sec. 1](PROOF.md#1-which-changes-cancel) |
| Testing single sites and pairs is enough | [`distinguishes_pair_iff`](lean/LEL/PairWitness.lean) | [Sec. 2](PROOF.md#2-two-sites-are-enough) |
| Upper and lower bounds on $`d`$, and the growth rate as the limit of $`M/z`$ | [`pair_overlap_bounds`, `pair_overlap_rate_iff`](lean/LEL/PairWitnessCriterion.lean) | [Sec. 3](PROOF.md#3-the-growth-rate) |
| The intervals from 1/3 to 1 and from 0 to 1 | [`connected_spectrum`, `unrestricted_spectrum`](lean/LEL/Spectrum.lean) | [Sec. 4](PROOF.md#4-all-possible-rates) |
| Exact $`d`$ for full hexagons of every radius | [`exact_C6`, `exact_D6`](lean/LEL/Exact.lean) | [Sec. 5](PROOF.md#5-full-hexagons) |
| Share of the local parameters | [`D6_scaled_fraction`](lean/LEL/HexResults.lean) | [Sec. 5](PROOF.md#5-full-hexagons) |
| Same definition as the covariance matrix of the original paper | [`orbit_covariance_nullity`](lean/LEL/Covariance.lean) | Supplement |
| The two numbers for 43 sites | – | Exact integer count, [`finite_counts.py`](data/finite_counts.py) |

The bounds hold for binary spins without further restrictions, for interactions of any order inside the cluster, and for any finite group of lattice symmetries that fixes the center. The Lean files contain 653 theorems and lemmas, including auxiliary ones. They use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

**Not covered:** whether a given model has long-range geometrical frustration, how to find its ground state, and lattices in three dimensions. For one four-site shape in Table I of the original paper, the count depends on how orientations are summed. The supplement gives both conventions.

## Check it yourself

Lean, with [elan](https://github.com/leanprover/elan), Git and Python installed. The full check takes about ten minutes after the download.

```text
cd lean
python -X utf8 -B scripts/prepare.py
python -X utf8 -B scripts/verify.py --label rebuild
```

Counts, figures and paper, with Python 3.10+, Matplotlib and a TeX distribution with REVTeX 4.2:

```text
python data/check_closed.py
python data/finite_counts.py
python paper/figures/make_figures.py
python paper/build.py
```

## Background

- P. Ronceray and B. Le Floch, *Range of geometrical frustration in lattice spin models*, [Phys. Rev. E 100, 052150 (2019)](https://doi.org/10.1103/PhysRevE.100.052150), [arXiv:1908.04285](https://arxiv.org/abs/1908.04285). Source of the question and of the term "energy displacement".

A literature search on 31 December 2026 found no earlier answer. Such a search cannot rule one out.

**AI use.** OpenAI Codex assisted with the literature search, proposed the proofs, wrote the Lean files and the scripts, drew the figures and drafted the paper. Anthropic Claude repeated the Lean check, recounted the 7- and 19-site hexagons with separate code, and wrote this page and the written proof from the paper.
