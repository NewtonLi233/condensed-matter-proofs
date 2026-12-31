# Negative integer flat bands with two sites per cell

**Research note, 31 December 2026.** The question following Figure 11 of [Sabri and Youssef, §5.2](https://arxiv.org/pdf/2304.06465#page=17) asks whether a two-site periodic graph can have a flat adjacency band outside $`0,-1,-2`$. The answer is yes. The setting here is their general unweighted case with zero on-site potential and arbitrary finite hopping range. The reverse cross-site shifts are the negatives of the forward shifts. No extra inversion symmetry of the forward shifts is assumed.

**Theorem.** For each integer $`n\ge 2`$ there exists a connected, simple, undirected $`\mathbb Z`$-periodic graph with two vertices per cell, a flat band $`-n`$ and a nonzero finitely supported eigenfunction at that energy. The minimum mean degree among such two-site graphs is $`2n^2-n`$. At $`n=3`$ a single example attains this minimum and the smallest possible hopping radius, seven cells. Its bands have minimum separation two.

## 1. An explicit example

Put $`P=\{0,1,4\}`$ and $`Q=\{0,2,7\}`$. Use vertices $`(x,s)`$, with $`x\in\mathbb Z`$ and $`s`$ either A or B. A shift $`d`$ means that the target is in cell $`x+d`$. The AA, BB and AB shifts are

```math
A=\{\pm1,\pm3,\pm4\},\qquad
B=\{\pm2,\pm5,\pm7\},\qquad
C=\{-7,-6,-3,-2,-1,0,1,2,4\}.
```

The BA shifts are $`-C`$. These lists specify a periodic simple graph. The shifts $`1\in A`$ and $`0\in C`$ connect the entire graph. For $`z=e^{ik}`$, set $`p=1+z+z^4`$ and $`q=1+z^2+z^7`$. Direct multiplication gives the Bloch matrix

```math
H(z)=\begin{pmatrix}
|p|^2-3 & p\overline q\\
q\overline p & |q|^2-3
\end{pmatrix}.
```

The two subtracted constants remove precisely the three equal-index terms from each diagonal sum. There is no on-site potential. The eigenvalues are $`-3`$ and $`-3+|p|^2+|q|^2`$. The twelve ordered nonzero differences of $`\{0,4,5,7\}`$ are exactly the disjoint union $`A\cup B`$, each once. Hence

```math
|p|^2+|q|^2=2+|1+z^4+z^5+z^7|^2.
```

This is at least two, with equality at $`z=-1`$. At $`z=1`$ it is eighteen. The flat band is isolated and the second band disperses. The graph is 15-regular.

## 2. Construction for every n

Choose two $`n`$-element sets of integer marks $`P,Q`$. Require that the nonzero ordered differences of each set be unrepeated within that set and that every ordered difference $`P_i-Q_j`$ be unrepeated. Use $`A=(P-P)\setminus\{0\}`$, $`B=(Q-Q)\setminus\{0\}`$, $`C=P-Q`$.

An explicit family is

```math
M=2n,\quad P_i=i+Mi(i-1),\quad Q_i=MP_i,\quad 0\le i<n.
```

The $`P_i`$ are distinct modulo $`M`$. If two nonzero differences $`P_i-P_j`$ and $`P_k-P_l`$ coincide, the corresponding index differences agree modulo $`M`$. Both lie in $`[-(n-1),n-1]`$, so they agree as integers. Factoring the quadratic part as $`(i-j)(i+j-1)`$ gives $`i+j=k+l`$. This recovers the ordered pair. Scaling gives the same property for $`Q`$. Reduction of a mixed difference modulo $`M`$ determines $`i`$ and the difference itself then determines $`j`$. Connectivity again follows from $`P_0=Q_0=0`$ and $`P_1=1`$.

Write $`p(z)=\sum_{a\in P}z^a`$ and $`q(z)=\sum_{b\in Q}z^b`$. With $`v=(p,q)^{\mathsf T}`$ the coefficient conditions yield

```math
H(z)+nI_2=v(z)v(z)^\dagger .
```

The right side has rank at most one, even at common zeros of the two polynomials. Thus $`-n`$ is an eigenvalue for every Bloch phase. The simplicity of the graph and the unit weights come from the uniqueness of the ordered differences. The underlying incidence-matrix mechanism is related to that in [Hazra, especially equations (35) and (38)](https://arxiv.org/pdf/2607.22831#page=14). In that two-orbital triangle sector some edges carry weight two.

A compact state on the infinite graph is
$`\psi_A(x)=\mathbf 1_Q(x)`$ and $`\psi_B(x)=-\mathbf 1_P(x)`$.
Writing $`\delta`$ for the Kronecker mass at zero, the A component of $`(H+nI)\psi`$ equals

```math
\sum_{i,j,l}\delta(x+P_i-P_j-Q_l)
-\sum_{i,j,l}\delta(x+P_i-Q_j-P_l)=0.
```

Interchanging $`j,l`$ gives the cancellation. The B component follows by exchanging $`P,Q`$ and changing the sign. The state is nonzero, and translations with disjoint supports give infinitely many linearly independent eigenstates. The Lean proof checks existence and the equations pointwise on the whole integer line. The disjoint-translation consequence is stated here as a paper argument.

## 3. Optimal mean degree

Consider any competing graph of the same type at $`-n`$, with finite displacement sets $`A,B,C`$. Put $`a=|A|`$, $`b=|B|`$, $`c=|C|`$, $`t=|A\cap B|`$. Denote the corresponding sums of monomials by $`f,g,h`$. At every unit phase,

```math
(f+n)(g+n)=h(z)h(z^{-1}).
```

Equality on the circle determines every Laurent coefficient, since multiplication by a large power of $`z`$ turns the difference into a polynomial with infinitely many zeros. The constant coefficient and evaluation at $`z=1`$ give the counting identities used in [Sabri and Youssef, §5](https://arxiv.org/pdf/2304.06465#page=16),

```math
c=n^2+t,\qquad (a+n)(b+n)=c^2 .
```

Indeed $`0\notin A,B`$, $`B=-B`$ and the constant coefficient of the right side counts equal pairs in $`C`$. The arithmetic-geometric mean inequality gives $`a+b+2n\ge 2c`$. Thus

```math
\bar d=(a+b)/2+c\ \ge\ 2c-n=2n^2-n+2t\ \ge\ 2n^2-n .
```

Equality in the full bound is equivalent to $`a=b`$ and $`t=0`$. The construction has $`a=b=n(n-1)`$, $`c=n^2`$, so both sites have optimal degree. The Lean formalization uses a finite linear combination of phase rotations to extract the constant coefficient.

## 4. Shortest range at energy −3

The same count yields $`|A\cup B|\ge 2(n^2-n)+t`$. Thus for $`n\ge2`$ some same-site shift has magnitude at least $`r=n^2-n`$. Suppose $`n\equiv3\pmod4`$ and no same-site shift exceeds $`r`$. Equality forces $`t=0`$, $`a=b=r`$ and $`A\cup B=\{\pm1,\ldots,\pm r\}`$. At $`z=-1`$ the two diagonal sums add to zero because $`r`$ is even. Put $`F=f(-1)`$. Odd shifts occur in opposite pairs, so $`F\equiv a\equiv2\pmod4`$. Consequently

```math
h(-1)^2=n^2-F^2\equiv 1-4\equiv5\pmod8 .
```

No integer square has this residue. Hence at least one same-site edge reaches $`n^2-n+1`$ or farther. At $`n=3`$ this forces range seven, independent of the cross-site shifts or a change of cell representatives. Every edge of the example in §1 has magnitude at most seven.

## Scope

The existence question is settled by §1. This note does not decide whether positive energies occur. A literature search on 31 December 2026 did not locate a previous direct answer under these hypotheses. This is a bounded search, with no guarantee of priority. The [entry theorem](lean/FlatBand.lean) and [family theorem](lean/FlatBand/Bloch.lean) identify the claims checked by Lean.
