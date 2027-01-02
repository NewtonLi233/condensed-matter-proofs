# Six stripes at half filling of the triangular lattice

Put charges on half of the sites of a triangular lattice and let them repel each other over long distances. **The lowest energy belongs to exactly six patterns, all of them straight stripes. No other pattern can match them, however large its period.** This holds for every repulsion $`1/r^\alpha`$ with $`\alpha>2`$, for charges between two metal gates at any distance, and for all other repulsions that are sums of Gaussians with positive weights.

[Paper (PDF, 4 pages)](paper/main.pdf) · [Supplement with the full proofs (PDF, 17 pages)](paper/supplement.pdf) · [Written proof](PROOF.md) · [Lean 4 source](lean/)

## The question

If only nearest neighbors repel, a half-filled triangular lattice has a huge number of ground states. A repulsion with a longer range picks some of them. Calculations on finite cells keep finding stripes, and stripes are also [seen](https://doi.org/10.1038/s41563-021-00959-8) in WSe<sub>2</sub>/WS<sub>2</sub> moiré bilayers. But a search over finite cells cannot exclude a pattern with a larger period. In 2023, Koziol, Duft, Morigi and Schmidt [wrote](https://arxiv.org/pdf/2212.02091#page=16) that a rigorous proof for the full lattice was still missing.

## The answer

<img src="paper/figures/fig1.png" width="800" alt="The six stripe patterns at half filling and one ground state for each of the fillings 1/4, 1/3, 2/3 and 3/4">

Large dots are occupied sites, and lines join occupied nearest neighbors.

| Filling | Ground states | Pattern |
|---|---:|---|
| 1/2 | 6 | Stripes: three directions, two positions |
| 1/4 and 3/4 | 4 each | One of four sites is occupied, or empty |
| 1/3 and 2/3 | 3 each | One of three sites is occupied, or empty |

Three results come with the proof:

- **Ising model.** The antiferromagnet with couplings $`1/r^\alpha`$ and no magnetic field has the same six ground states for every $`\alpha>2`$.
- **Charge gap.** Adding and removing one charge costs a total energy that stays above a positive bound, for every size of the system.
- **Several charges per site.** The patterns stay the same if a site can hold more than one charge, as long as the on-site repulsion belongs to the same sum of Gaussians. Charges with a Gaussian shape between two gates are an example.

## Why it works

<img src="paper/figures/fig2.png" width="800" alt="Fourier sum of the repulsion with its lower bound, and the energy of the best pattern that is not a stripe">

**(a)** The Fourier sum of the repulsion is lowest at the corner $`K`$ of the Brillouin zone. Stripes live at the edge midpoint $`M`$, which is higher. The usual argument, that the pattern follows the lowest point, therefore fails at half filling. **(b)** Energy of the best pattern other than the six stripes, among all patterns with at most 16 sites per cell.

1. A pattern that uses only the corner $`K`$ needs the same charge on every small triangle. At half filling this would be 3/2, but charges are integers.
2. The red curve in (a) is a lower bound that touches the Fourier sum at $`M`$. It is made of two simple terms. One counts the charges on triangles, and the other measures how far the pattern is from having period two.
3. Since the counts on triangles are integers, the first term cannot be lower than it is for a stripe. The second term is zero only for patterns of period two.
4. At half filling, the patterns of period two are exactly the six stripes.

For charges that can share a site, very broad Gaussians need one more idea: the triangle sum is repeated many times. The result is still an integer at every site, and this fixes how much it must vary.

## What is proved, and how

| Statement | Lean 4 | Written proof |
|---|---|---|
| Lower bounds for the Fourier sum of every Gaussian | [`gaussian_supports`](lean/Stripe/Unified.lean), [`corner_supports`](lean/Stripe/KUnified.lean) | [Sec. 2](PROOF.md#2-three-bounds-in-fourier-space), details in the supplement, Secs. I–IV |
| The five fillings, at most one charge per site | [`positive_measure_five`](lean/Stripe/Five.lean) | [Secs. 3](PROOF.md#3-fillings-13-and-23) and [4](PROOF.md#4-half-filling) |
| The same for all powers $`\alpha>2`$ and all gate distances | [`inverse_power_five`, `two_gates_five`](lean/Stripe/Five.lean) | [Sec. 7](PROOF.md#7-powers-gates-and-gaussian-charges) |
| Ising model | [`ising_power`](lean/Stripe/Ising.lean) | [Sec. 6](PROOF.md#6-infinite-systems-and-the-ising-model) |
| Any number of charges per site, and the charge gaps | [`universal_crystals`, `projected_crystals`](lean/Stripe/Crystals.lean) | [Sec. 5](PROOF.md#5-several-charges-per-site) |
| The change at filling 2/3 when only the on-site repulsion is varied | [`hubbard_two_thirds_threshold`](lean/Stripe/HubbardPhase.lean) | [Sec. 3](PROOF.md#3-fillings-13-and-23) |
| Coulomb repulsion with a neutralizing background, fixed filling | [`neutral_coulomb_stripes`](lean/Stripe/NeutralMinima.lean), [`neutral_box_ground_states`](lean/Stripe/NeutralBox.lean) | Supplement, Sec. IX |

The Lean files contain 1,716 theorems and lemmas in 215 files. They use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

Three scripts test the results without using the proof. [`enumerate_cells.py`](data/enumerate_cells.py) computes the energy of every pattern with up to 16 sites per cell, for 13 powers and 12 gate geometries. The patterns above have the lowest energy in all cases. [`several_charges.py`](data/several_charges.py) does the same for up to three charges per site and 9 sites per cell. [`bounds.py`](data/bounds.py) evaluates the bounds in Fourier space on a fine mesh.

**Not covered:** hopping and temperature. With hopping, the charges of a real bilayer can move, and the proof does not say when the stripes survive. For the unscreened Coulomb repulsion, the result is for a fixed number of charges only.

## Check it yourself

Lean, with [elan](https://github.com/leanprover/elan), Git and Python installed:

```text
cd lean
lake exe cache get
lake env python scripts/verify.py
```

The check compiles every file from the start. It took 35 minutes with three files at a time. Set `STRIPE_JOBS` to choose this number. The default is one.

Numbers, figures and paper, with Python 3.10+, NumPy, SciPy, Matplotlib and a TeX distribution with REVTeX 4.2:

```text
python data/interactions.py
python data/bounds.py
python data/enumerate_cells.py
python data/several_charges.py
python paper/figures/make_figures.py
python paper/build.py
```

## Background

- J. A. Koziol, A. Duft, G. Morigi and K. P. Schmidt, *Systematic analysis of crystalline phases in bosonic lattice models with algebraically decaying density-density interactions*, [SciPost Phys. 14, 136 (2023)](https://doi.org/10.21468/SciPostPhys.14.5.136), [arXiv:2212.02091](https://arxiv.org/abs/2212.02091). Source of the question.
- Generalised Superintelligence, *Certified ground states of long-range lattice gases*, [white paper (16 November 2026)](https://generalised.si/research/lattice-gas-ground-states), not peer reviewed. Proves the same five patterns for 56 powers and 26 gate distances, and the Ising result for 60 powers. It already combines a nearest-neighbor term with a bound in Fourier space. New here are all powers and gate distances at once, all other positive sums of Gaussians, and several charges per site.
- OpenAI, *Universal optimality of the triangular lattice*, [preprint (2026)](https://github.com/openai/math/tree/main/preprints/Universal-optimality-of-the-triangular-lattice-September-23-2026). Gives the lowest energy at fillings 1/4 and 1/3, where the charges form a triangular lattice. Stripes do not.
- A. Canli, [preprint on GitHub (2026)](https://github.com/arhancanli/physics-papers). Charge order near filling 1/3 with hopping.
- A. Baernstein II, *A minimum problem for heat kernels of flat tori* (1997). The minimum at the corner $`K`$.

A literature search on 2 January 2027 found no earlier proof for all powers $`\alpha>2`$. Such a search cannot rule one out.

**AI use.** OpenAI Codex assisted with the literature search, proposed the statements and proofs, wrote the Lean files, and drafted the supplement and parts of the paper. Anthropic Claude prepared this version, repeated the Lean check, wrote the tests in `data/`, drew the figures, and wrote this page and the written proof from the paper.
