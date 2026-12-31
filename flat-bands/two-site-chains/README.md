# Exact flat bands with two sites per cell

Take a chain with two sites, A and B, in every cell. All bonds have the same positive hopping $`J`$, and there are no on-site energies. **For every integer $`n\ge 2`$, such a chain can have an exactly flat band at $`-nJ`$. It then needs at least $`2n^2-n`$ neighbors per site on average, and this minimum is reached.**

[Paper (PDF, 4 pages)](paper/main.pdf) · [Written proof](PROOF.md) · [Lean 4 source](lean/)

## The question

Sabri and Youssef showed that a flat band of a connected periodic graph with two vertices per cell, unit weights and no potential must have an integer energy. They then [asked](https://arxiv.org/pdf/2304.06465#page=17) whether values other than $`0,-1,-2`$ can occur.

They can. Every negative integer below $`-2`$ occurs, already in one dimension.

## Example: a flat band at $`-3J`$

<img src="paper/figures/fig1.png" width="430" alt="Hopping displacements, compact eigenstate and band structure of the chain with a flat band at -3J">

A hop by $`d`$ goes from cell $`x`$ to cell $`x+d`$.

| Hop | Displacements $`d`$ |
|---|---|
| A → A | ±1, ±3, ±4 |
| B → B | ±2, ±5, ±7 |
| A → B | −7, −6, −3, −2, −1, 0, 1, 2, 4 |

Hops from B to A are the reverse of those from A to B. Every site has 15 neighbors, which is the minimum for $`n=3`$. The longest hop spans seven cells, and no chain with a flat band at $`-3J`$ can do with less. The flat band is separated from the other band by a gap of exactly $`2J`$.

## Why it works

1. Choose two sets of $`n`$ integers. Here they are $`P=\lbrace 0,1,4\rbrace`$ and $`Q=\lbrace 0,2,7\rbrace`$. Let the A → A hops be the differences within $`P`$, the B → B hops those within $`Q`$, and the A → B hops the differences $`P-Q`$.
2. The positive differences are 1, 3, 4 within $`P`$ and 2, 5, 7 within $`Q`$. No number appears twice, neither within one set nor in both. This also makes all differences $`P-Q`$ distinct. Each bond is therefore counted once, and all hoppings are equal.
3. With $`p(k)=\sum_{a\in P}e^{ika}`$, $`q(k)=\sum_{b\in Q}e^{ikb}`$ and $`v=(p,q)^{\mathsf T}`$, the Bloch matrix satisfies

   ```math
   H(k)/J+n=v(k)\,v(k)^\dagger .
   ```

   The right side has rank at most one, so $`-n`$ is an eigenvalue at every $`k`$.
4. For the minimum, compare the constant terms and the values at $`k=0`$ in the flat-band condition $`\det(H/J+n)=0`$. This fixes how many bonds are needed and shows when equality holds.

## Same number of neighbors, different gap

<img src="paper/figures/fig2.png" width="430" alt="Direct gaps of two chains with the same coordination and range, and state counts on finite rings">

These two chains use $`P=\lbrace 0,1,m\rbrace`$ with $`m=4`$ or $`m=5`$, and $`Q=\lbrace 0,2,10\rbrace`$. Both have 15 neighbors per site, a longest hop of ten cells and a flat band at $`-3J`$.

- **(a)** For $`m=4`$ the two bands stay apart. For $`m=5`$ they touch at $`k=\pm 2\pi/3`$.
- **(b)** On a closed ring of $`L`$ cells, $`D_m`$ is the number of states at $`-3J`$, and $`T_m`$ is the number of independent states among the shifted copies of the compact state. For $`m=5`$ they differ from $`L`$ by $`+2`$ and $`-2`$ whenever 3 divides $`L`$. For $`m=4`$ both equal $`L`$.

So the number of neighbors and the range do not decide whether the flat band is isolated.

## What is proved, and how

| Statement | Lean 4 | Written proof |
|---|---|---|
| A flat band at $`-nJ`$ with a compact eigenstate exists for every $`n\ge 2`$, on a connected chain | [`optimal_family`](lean/FlatBand/Bloch.lean) | [Sec. 2](PROOF.md#2-construction-for-every-n) |
| The mean number of neighbors is at least $`2n^2-n`$ | [`min_degree_sum`](lean/FlatBand/Bloch.lean) | [Sec. 3](PROOF.md#3-optimal-mean-degree) |
| At $`-3J`$: 15 neighbors, longest hop 7 and gap $`2J`$ in one chain, with the first two optimal | [`short_optimal_model`](lean/FlatBand.lean) | Secs. 1, 3, 4 |
| The two chains of range ten: one gapped, one touching | [`Comparison.lean`](lean/Comparison.lean) | Paper |
| For every $`n\ge 2`$ the minimum is also reached with an isolated flat band | – | Paper |
| At minimum coordination, the shortest possible range grows as $`n^2`$ | Lower bound only | Paper, using a published construction |
| Number of states at $`-3J`$ on finite rings | – | Paper, and exact integer elimination for 21 to 36 cells |

The bounds compare all chains of this type, that is, one-dimensional models with finite range. The Lean files contain 68 theorems and lemmas, including auxiliary ones. They use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

**Still open:** whether a positive flat-band energy is possible in this class, and how large the gap can be for a given $`n`$ and range.

## Check it yourself

Lean, with [elan](https://github.com/leanprover/elan), Git and Python installed:

```text
cd lean
lake exe cache get
lake env python check.py
```

Data, figures and paper, with Python 3.10+, NumPy, Matplotlib and a TeX distribution with REVTeX 4.2:

```text
python data/source_data.py
python paper/figures/make_figures.py
python paper/build.py
```

## Background

- M. Sabri and P. Youssef, *Flat bands of periodic graphs*, [J. Math. Phys. 64, 092101 (2023)](https://doi.org/10.1063/5.0156336), [arXiv:2304.06465](https://arxiv.org/abs/2304.06465). Source of the question and of the two counting identities.
- T. Hazra, [arXiv:2607.22831](https://arxiv.org/abs/2607.22831). Negative integer flat bands from incidence matrices, where some hoppings have twice the amplitude of others.

A literature search on 31 December 2026 found no earlier answer under the same conditions. Such a search cannot rule one out.

**AI use.** OpenAI Codex assisted with the literature search, proposed constructions and proofs, wrote the Lean files and drafted the paper. Anthropic Claude drew the figures, repeated the Lean check and wrote this page.
