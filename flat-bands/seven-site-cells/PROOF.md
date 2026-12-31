# Seven sites are necessary and sufficient

**Research note, 31 December 2026.** Energies are in units of the hopping. All bonds have weight one, and there are no on-site energies. Put

```math
\alpha=\frac{-1+\sqrt{17}}{2},\qquad \beta=\frac{-1-\sqrt{17}}{2}.
```

These are the two roots of $`x^2+x=4`$. We use that $`\alpha>3/2`$, $`\beta<-5/2`$ and $`|\beta|>\alpha`$.

**Theorem.** Let $`x`$ be $`\alpha`$ or $`\beta`$. Some connected periodic lattice with seven sites per cell has an eigenstate at energy $`x`$ that vanishes outside one cell. No such lattice exists with six or fewer sites per cell, in any dimension.

## 1. Seven sites are enough

Number the sites of a cell from 0 to 6. Inside the cell, join each of 0, 1, 2 to both 3 and 4, and join 2, 5, 6 to a triangle. Between neighboring cells of a chain, join sites 2 and 3 of one cell to sites 2 and 3 of the next in all four ways. The chain is connected.

Let $`x^2+x=4`$ and take these amplitudes in one cell, and zero elsewhere:

| Site | Amplitude $`u_i`$ | Sum over neighbors in the cell | Equal to $`x\,u_i`$ because |
|---|---|---|---|
| 0, 1 | $`-4`$ | $`-2x-2x=-4x`$ | – |
| 2 | $`2x`$ | $`-4x+2(4+x)=8-2x`$ | $`2x^2=8-2x`$ |
| 3, 4 | $`-2x`$ | $`-8+2x`$ | $`-2x^2=-8+2x`$ |
| 5, 6 | $`4+x`$ | $`2x+4+x=4+3x`$ | $`x^2+4x=4+3x`$ |

Sites 2 and 3 of the neighboring cells receive $`u_2+u_3=2x-2x=0`$. All other sites outside the cell receive nothing. So the eigenvalue equation holds on the whole chain.

## 2. One energy brings the other

Suppose an eigenstate at $`\alpha`$ or $`\beta`$ is confined to a cell with at most six sites. The equations at the sites of this cell involve only the bonds inside it. So the graph inside the cell has this eigenvalue. This graph need not be connected. If it has fewer than six sites, add isolated sites. We obtain a simple graph on six sites with adjacency matrix $`M`$.

The characteristic polynomial of $`M`$ has integer coefficients, and $`x^2+x-4`$ has no rational root. So if one of $`\alpha,\beta`$ is an eigenvalue, both are. Let $`v`$ and $`w`$ be real eigenvectors, $`Mv=\alpha v`$ and $`Mw=\beta w`$.

## 3. Signs of the two eigenvectors

**No entry of $`w`$ is zero.** Every entry of $`M`$ is 0 or 1, so $`2M_{ij}w_iw_j\ge w_iw_j-|w_iw_j|`$. Summing over $`i`$ and $`j`$ gives

```math
2\beta\sum_i w_i^2\ \ge\ \Big(\sum_i w_i\Big)^2-\Big(\sum_i|w_i|\Big)^2 .
```

If one entry of $`w`$ were zero, the Cauchy–Schwarz inequality for the other five would give $`(\sum|w_i|)^2\le5\sum w_i^2`$, hence $`\beta\ge-5/2`$. This is false.

**$`v`$ has entries of both signs.** From $`Mw=\beta w`$ we get $`M|w|\ge|\beta|\,|w|`$ in every entry. If all entries of $`v`$ were nonnegative, multiplying by $`v`$ and summing would give $`\alpha\sum v_i|w_i|\ge|\beta|\sum v_i|w_i|`$. The sum is positive, so $`\alpha\ge|\beta|`$. This is false. The same holds for $`-v`$.

## 4. Two triangles

Look at the largest positive entry $`v_i`$. The equation $`\alpha v_i=\sum_j M_{ij}v_j`$ with $`\alpha>1`$ needs at least two neighbors with positive entries. So there are at least three positive entries. Applied to $`-v`$, this gives at least three negative entries. With six sites, there are exactly three of each.

The three positive sites form a triangle. Suppose two of them, $`i`$ and $`j`$, are not joined, and let $`l`$ be the third. Neighbors with negative entries only lower the sums, so

```math
\alpha(v_i+v_j)\le2v_l,\qquad \alpha v_l\le v_i+v_j .
```

Together these give $`\alpha^2\le2`$. But $`\alpha^2>9/4`$. The negative sites form a triangle for the same reason.

## 5. The contradiction

Let $`S`$ and $`T`$ be the sums of the entries of $`w`$ on the two triangles, and $`U`$ and $`V`$ the sums of their absolute values. Inside each triangle all entries of $`M+1`$ equal one. For the bonds between the triangles, use the inequality of Sec. 3. This gives

```math
(\beta+1)\sum_i w_i^2\ \ge\ S^2+T^2+ST-UV\ \ge\ -\tfrac14(U+V)^2\ \ge\ -\tfrac32\sum_i w_i^2 .
```

The last step is the Cauchy–Schwarz inequality for six entries. So $`\beta\ge-5/2`$, which is false. This proves the theorem.

## 6. Bands and higher dimensions

Let $`A`$ be the adjacency matrix of the seven-site cell and $`b`$ the vector with ones at sites 2 and 3. The Bloch matrix of the chain is $`H(k)=A+t\,b\,b^{\mathsf T}`$ with $`t=2\cos k`$, and

```math
\det(E-H)=E\,(E+1)\,(E^2+E-4)\,C(E,t),\qquad C(E,t)=E^3-2(1+t)E^2+2(t-1)E+t .
```

The first three factors give the four flat bands. For $`x=\alpha`$ or $`\beta`$, the relation $`x^2+x=4`$ reduces the last factor to

```math
C(x,t)=(4x-7)\,(t+4+x).
```

A dispersive band meets the flat band at $`x`$ only if $`t=-4-x`$. For $`\alpha`$ this is about $`-5.56`$ and lies outside the range from $`-2`$ to $`2`$, so the band is isolated. For $`\beta`$ it is about $`-1.44`$, so the bands cross at $`\cos k=(-4-\beta)/2`$.

In $`D`$ dimensions, use the same four bonds along every axis. Then $`t=2\sum_j\cos k_j`$, and the amplitudes cancel in every neighboring cell as before. So seven sites are enough in every dimension. The range of $`t`$ is from $`-2D`$ to $`2D`$. The band at $`\alpha`$ stays isolated for $`D=2`$ and is touched from $`D=3`$ on.
