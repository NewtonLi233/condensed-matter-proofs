# The two cheapest rearrangements

**Research note, 1 January 2027.** This page gives the argument of the [paper](paper/main.pdf) in a form that can be read on GitHub.

## Setting

Lengths are in units of the lattice period, and energies in units of $`e^2/(4\pi\epsilon_0\varepsilon a)`$. The sites are $`i\,\boldsymbol u+j\,\boldsymbol v`$ with two unit vectors at 60°. Each site holds at most one charge. Two metal gates at a distance $`d`$ from each other, with the lattice halfway between them, screen the repulsion:

```math
V_d(r)=\sum_{\ell\in\mathbb Z}\frac{(-1)^\ell}{\sqrt{r^2+\ell^2d^2}}\qquad(r>0).
```

The crystal occupies the sites with $`i-j=0`$ mod 3. Give the three classes of $`i-j`$ mod 3 three colors. Let $`\boldsymbol K`$ be the wave vector with $`\boldsymbol K\cdot\boldsymbol u=2\pi/3`$ and $`\boldsymbol K\cdot\boldsymbol v=-2\pi/3`$, and put

```math
J=-\sum_{x\ne0}V_d(|x|)\cos(\boldsymbol K\cdot x),\qquad A=V_d(1),\quad B=V_d(\sqrt3),\quad C=V_d(2).
```

A *rearrangement* removes $`m\ge1`$ charges and adds $`m`$ charges at empty sites. Here $`m`$ is finite. Let $`p`$ be the number of pairs of occupied nearest neighbors afterwards. In the crystal there are none.

**Theorem.** For every $`d>0`$, the two lowest different costs are

```math
D_1=J-A,\qquad D_2=3J-6A+6B-3C,\qquad 0<D_1<D_2<\tfrac32D_1 .
```

$`D_1`$ belongs only to the move of one charge to a nearest neighbor. $`D_2`$ belongs only to three charges that reverse the occupation of the six sites around an empty site.

## 1. The cost of a rearrangement

In the crystal, the potential at an empty site is higher than at an occupied site by $`J`$, if the charge at the site itself is not counted. Let $`\delta=-1`$ at the removed charges and $`+1`$ at the added ones. The cost is

```math
\Delta=mJ+\sum_{\text{pairs }\{x,y\}}\delta_x\delta_y\,V_d(|x-y|).
```

One charge moved by $`r`$ costs $`J-V_d(r)`$. For the hexagon, take charges away at $`0,\ \boldsymbol u+\boldsymbol v,\ 2\boldsymbol v-\boldsymbol u`$ and add them at $`\boldsymbol u,\ \boldsymbol v-\boldsymbol u,\ 2\boldsymbol v`$. There are six pairs of equal sign at distance $`\sqrt3`$, and six pairs of opposite sign at distance 1 and three at distance 2. This gives $`D_2`$.

**At least two new pairs.** Let $`h`$ be the number of charges in a unit triangle that points up. Since the total charge is unchanged, $`\sum(h-1)^2=2p`$. In the highest row of triangles that are affected, at least two have $`h\ne1`$, and in the lowest at least one. So the sum is at least 3. It is even, so $`p\ge2`$.

## 2. Many new pairs are expensive

**Claim.** There is a number $`\kappa>0`$, depending only on $`d`$, with $`\Delta\ge\kappa\,p`$ for every rearrangement.

Write $`z=e^{-t}`$. The repulsion is a sum of Gaussians with positive weights:

```math
V_d(r)=\int_0^\infty z^{r^2}\,\theta_d(t)\,\frac{dt}{\sqrt{\pi t}},\qquad \theta_d(t)=\sum_{\ell\in\mathbb Z}(-1)^\ell z^{d^2\ell^2}.
```

By the Jacobi product, $`0<\theta_d(t)<1`$, and $`\theta_d(t)`$ increases with $`t`$ and with $`d`$. Divide the integral at $`t_0=3/5`$. We work on a large periodic lattice with $`N`$ sites and $`M=N/3`$ charges. Since $`V_d`$ decays fast, the result carries over to a finite rearrangement of the infinite crystal.

**Wide Gaussians, $`t<t_0`$.** The Fourier transform of a Gaussian on the triangular lattice is smallest at $`\pm\boldsymbol K`$ (Baernstein). Among all arrangements of $`N/3`$ charges, the crystal therefore has the lowest energy for each of these Gaussians. This part contributes at least zero to $`\Delta`$.

**Narrow Gaussians, $`t>t_0`$.** Let $`b`$ and $`c`$ be the numbers of occupied pairs at distances $`\sqrt3`$ and 2. Denote by $`W_k`$ the integral of $`z^k`$ over $`t>t_0`$ with the weight above, and by $`S`$ and $`T`$ the integrals of

```math
\sum_{i\ge1,\,j\ge0}z^{3(i^2+ij+j^2)}\qquad\text{and}\qquad\sum_{i\ge1,\,j\ge0}(i+j)\,z^{3(i^2+ij+j^2)} .
```

- *Pairs of the same color.* For a shift $`h`$, let the loss be the number of charges that have no charge at distance $`h`$. A shift by $`h+h'`$ loses at most as much as the shifts by $`h`$ and $`h'`$ together. Any shift between sites of the same color is a path of steps of length $`\sqrt3`$. Three such steps in different directions lose $`3M-b`$ together. Summed over all shifts, the energy of these pairs is at least $`3MS-T(3M-b)`$. For the crystal it is $`NS`$.
- *Pairs of different colors.* Keep only the first and third neighbors, $`W_1p+W_4c`$. The crystal has no such pairs.

Two local inequalities hold for any arrangement. They follow from counting charges in unit rhombi and around each site:

```math
5p+b\ge12M-3N,\qquad 6p+2b+c\ge15M-3N .
```

Use the second one to remove $`c`$, and then the first one to remove $`b`$. The second step needs $`T>2W_4`$, which holds by Sec. 5. With $`M=N/3`$ the result is

```math
\Delta\ge\kappa\,p,\qquad \kappa=W_1-5T+4W_4 .
```

## 3. Few new pairs leave few patterns

Let $`p\le3`$. The first inequality above bounds the number of lost pairs at distance $`\sqrt3`$:

```math
N-b\le5p\le15 .
```

**At most four charges move.** Let $`H`$ be the set of removed charges, and $`Y_1,Y_2`$ the added charges of the other two colors. For a finite set $`X`$ of one color, let $`f_X`$ be its number of pairs at distance $`\sqrt3`$. Then

```math
N-b=\sum_{X=H,\,Y_1,\,Y_2}(3|X|-f_X).
```

On a line in one of the three directions, $`k`$ points form at most $`k-1`$ such pairs. So $`3|X|-f_X`$ is at least the number of occupied lines in all three directions together. Two lines of different directions meet in one point. Hence for each two directions, the product of the numbers of lines is at least $`m`$. If $`m\ge5`$, the three numbers add up to at least 8, for the removed and for the added charges. The loss would be at least 16. So $`m\le4`$.

**The remaining cases.** Every added charge sits at the center of a triangle of crystal sites. Choose these $`m`$ triangles. Let $`r`$ count the corners at which a charge was removed, $`e`$ the pairs of triangles with a common edge, and $`s`$ the triangles that lost all three corners. Then $`p=3m-r+e`$, and counting removed pairs in each triangle gives

```math
f_H\ge2m-p+s .
```

If equality holds, each pair of removed charges at distance $`\sqrt3`$ is an edge of a chosen triangle.

- $`m=4`$: four sites have at most five such pairs, and five only in a rhombus. The inequality then requires $`s=0`$ and that the middle edge belongs to a chosen triangle. But both triangles at this edge lost all corners. This is impossible.
- $`m=3`$: the removed charges form a triangle, and the added ones lie outside its three edges. This is the hexagon, with $`\Delta=D_2`$.
- $`m=2`$: the removed charges are neighbors in the crystal. If both triangles at their common edge are chosen, the cost is $`2J-3A+B`$. In all other cases one added charge can be placed at $`\boldsymbol u`$ and the other at a site $`w`$ with $`|w-\boldsymbol u|<|w|`$. The cost is then higher by $`V_d(|w-\boldsymbol u|)-V_d(|w|)>0`$.
- $`m=1`$: the cost is $`J-V_d(r)`$. It is $`D_1`$ for $`r=1`$. The next possible distance is $`r=2`$.

## 4. The order of the costs

Put

```math
U=J-2A+B,\qquad X=2J-5A+6B-3C .
```

The cheapest pair of charges costs $`D_1+U`$, and the hexagon costs $`D_2=D_1+X`$. Section 5 shows, for every $`d>0`$,

```math
D_1>0,\qquad 0<X<U,\qquad D_2<4\kappa . \tag{1}
```

- If $`p\ge4`$, then $`\Delta\ge4\kappa>D_2`$.
- One charge at distance 2 or more costs at least $`D_1+(A-C)`$, and $`A-C=U+(U-X)+4(B-C)>X`$.
- Two charges cost at least $`D_1+U>D_2`$.

This leaves $`D_1`$ as the lowest and $`D_2`$ as the second cost. Finally,

```math
\tfrac32D_1-D_2=\tfrac32\,(U-X+B-C)>0 .
```

**Comparison with the nearest-neighbor model.** In this model the cost is $`p`$ times a constant. The lowest value $`p=2`$ fixes the constant to $`D_1/2`$. The next value is $`p=3`$, with the cost $`\tfrac32D_1`$. This is always more than $`D_2`$.

## 5. Signs for every gate distance

Each quantity in (1) is an integral over $`t`$ with the weight $`\theta_d(t)`$, which depends on $`d`$. The following remark removes this dependence.

**Remark.** Let $`g(t)`$ be negative for small $`t`$ and positive for large $`t`$, with one change of sign at $`t_1`$. If $`\int g\,dt/\sqrt{\pi t}>0`$, then also $`\int g\,\theta_d\,dt/\sqrt{\pi t}>0`$. This is because $`\theta_d`$ increases, so $`g\,\theta_d(t)\ge g\,\theta_d(t_1)`$ on both sides of $`t_1`$.

It is therefore enough to find, for each quantity, a lower bound $`g`$ of this kind, and to compute one integral without gates.

| Quantity | Integral of the lower bound without gates |
|---|---|
| $`W_3-2W_4`$, which gives $`T>2W_4`$ | between 0.004899 and 0.004900 |
| $`X`$ | between 0.023399 and 0.023400 |
| $`4\kappa-D_2`$ | between 0.044212 and 0.044213 |

For $`U-X`$ and $`\kappa`$ the bound is positive for every $`t`$, and no integral is needed. $`D_1>0`$ follows from the Fourier argument of Sec. 2. The lower bounds are polynomials in $`z`$. They are listed in the end matter of the paper. The integrals are enclosed with exact fractions in [`gaussian_checks.py`](data/gaussian_checks.py) and [`second_checks.py`](data/second_checks.py).

## 6. Distant gates

For fixed $`r`$ and large $`d`$, with $`\eta(s)=\sum_{n\ge1}(-1)^{n+1}n^{-s}`$,

```math
V_d(r)=\frac1r-\frac{2\ln2}{d}+\eta(3)\frac{r^2}{d^3}-\frac34\eta(5)\frac{r^4}{d^5}+\frac58\eta(7)\frac{r^6}{d^7}+O(d^{-9}),
```

and $`J`$ equals its limit minus $`2\ln2/d`$, up to an exponentially small term. The terms with $`1/d`$ cancel in both costs.

For one charge, the term with $`r^2`$ remains:

```math
D_1(\infty)-D_1(d)=\eta(3)\,d^{-3}+O(d^{-5}).
```

For the hexagon, the weights of $`r^2`$, $`r^4`$ and $`r^6`$ are

```math
-6+6\cdot3-3\cdot4=0,\qquad -6+6\cdot9-3\cdot16=0,\qquad -6+6\cdot27-3\cdot64=-36 ,
```

so that

```math
D_2(\infty)-D_2(d)=\tfrac{45}2\,\eta(7)\,d^{-7}+O(d^{-9}).
```

## What Lean covers

The Lean files prove the local inequalities, the bound $`\Delta\ge\kappa p`$ on periodic lattices for an abstract interaction with the properties used in Sec. 2, the step to $`m\le4`$, the monotonicity and signs of the polynomials, and the final ordering from (1). The Fourier minimum, the reduction of $`V_d`$ to the abstract interaction, the list of patterns in Sec. 3, and the limits in Sec. 6 are proved in writing only.
