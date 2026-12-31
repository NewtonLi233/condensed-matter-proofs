# Counting energy displacements of binary spin clusters

**Research note, 31 December 2026.** This page gives the main argument. The [supplement](paper/supplement.pdf) contains the remaining details, and the [Lean files](lean/) contain formal proofs of the results in all five sections. For Sec. 5, Lean uses a different counting argument, which the supplement also explains.

## Setting

A cluster $`S`$ is a finite set of $`z`$ sites of the lattice $`\mathbb Z^2`$. A finite group $`G`$ of $`h`$ linear lattice symmetries maps $`S`$ to itself. A spin pattern on $`S`$ is the set $`X\subseteq S`$ of its up spins, and every pattern is allowed. A local energy is a real function $`u(X)`$ that does not change under $`G`$.

On a periodic lattice, the total energy is the sum of $`u`$ over all positions of the cluster. An *energy displacement* is a local energy whose total is zero for every period and every spin configuration. These functions form a vector space. Its dimension is $`d`$.

## 1. Which changes cancel

For $`A\subseteq S`$, let $`\chi_A(X)=1`$ if $`A\subseteq X`$, and $`0`$ otherwise. The matrix $`\chi_A(X)`$ is triangular with ones on the diagonal when the sets are ordered by inclusion. The functions $`\chi_A`$ are therefore a basis, and $`u=\sum_A c_A\chi_A`$ with unique coefficients. Symmetry means $`c_{gA}=c_A`$ for all $`g\in G`$.

In the sum over the lattice, $`\chi_A`$ and $`\chi_{A+v}`$ give the same total, because a shift only renames the positions. Sets that are not shifted copies of each other give different monomials once the period is large enough, so they cannot cancel. Hence $`u`$ is an energy displacement exactly if

```math
\sum_{B\subseteq S,\ B\ \text{is a shifted copy of}\ A} c_B=0\qquad\text{for every } A\subseteq S .
```

## 2. Two sites are enough

For a shift $`v\neq 0`$, let $`K_v=S\cap(S-v)`$ be the sites that stay inside $`S`$ when shifted by $`v`$. We say that $`v`$ *counts* if some set $`A\subseteq K_v`$ satisfies $`gA\neq A+v`$ for every $`g\in G`$.

**Claim.** The shift $`v`$ counts if and only if such a set exists with one or two sites.

One direction is clear. For the other, assume that every single site and every pair in $`K_v`$ is matched, that is, mapped to its shifted copy by some element of $`G`$. We show that every $`A\subseteq K_v`$ is matched.

The form $`Q(x)=\sum_{g\in G}|gx|^2`$ is invariant under $`G`$ and positive definite. Since single sites are matched, $`Q(x+v)=Q(x)`$ for all $`x\in K_v`$. This is a linear equation for $`x`$, so $`K_v`$ lies on a straight line.

- If $`Q`$ takes two different values at $`p,q\in K_v`$, the element $`g`$ that matches the pair cannot exchange the two sites. So $`gp=p+v`$ and $`gq=q+v`$. The linear map $`g`$ agrees with the shift at two points of the line, hence on the whole line, and matches every $`A\subseteq K_v`$.
- If $`Q`$ is constant on $`K_v`$, the line meets the curve $`Q=\text{const}`$ in at most two points. Every $`A\subseteq K_v`$ then has at most two sites and is matched by assumption.

## 3. The growth rate

Let $`M`$ be the largest $`|K_v|`$ among the shifts that count, and $`M=0`$ if there are none. Then

```math
\frac{2^{\max(M-2h,\,0)}}{h}\le 1+d ,\qquad d\le z^2\,2^M .
```

**Upper bound.** Suppose $`c_A\neq 0`$ in an energy displacement. If all shifted copies of $`A`$ in $`S`$ were related to $`A`$ by symmetry, they would have the same coefficient, and the sum in Sec. 1 could not vanish. So some copy $`A+v\subseteq S`$ is not of the form $`gA`$. The shift $`v`$ counts and $`A\subseteq K_v`$. There are fewer than $`z^2`$ shifts, and each $`K_v`$ has at most $`2^M`$ subsets.

**Lower bound.** Take a shift $`v`$ that counts with $`|K_v|=M`$, and a set $`W\subseteq K_v`$ with $`gW\neq W+v`$ for all $`g`$. For each $`g`$ choose $`a_g\in W`$ with $`ga_g\notin W+v`$. Let $`\mathcal F`$ be the family of all $`A\subseteq K_v`$ that contain every $`a_g`$ and avoid every $`ga_g-v`$. These conditions do not contradict each other, since $`W`$ satisfies them. They fix at most $`2h`$ sites, so $`\mathcal F`$ has at least $`2^{\max(M-2h,0)}`$ members.

For $`A,B\in\mathcal F`$ and any $`g`$, the set $`gA`$ contains $`ga_g`$ and $`B+v`$ does not, so $`gA\neq B+v`$. Define

```math
u_A=\sum_{g\in G}\left(\chi_{gA}-\chi_{g(A+v)}\right).
```

Each $`u_A`$ is symmetric and is an energy displacement by Sec. 1. Choose one $`A`$ from each symmetry orbit that meets $`\mathcal F`$. The coefficient of $`\chi_A`$ is positive in $`u_A`$ and zero in all the others, so the chosen functions are independent. There are at least $`|\mathcal F|/h`$ of them.

**Result.** For a fixed group and $`z\to\infty`$,

```math
\frac{\log_2(1+d)}{z}=\frac{M}{z}+O\!\left(\frac{\log z}{z}\right).
```

## 4. All possible rates

Now take the triangular lattice, with $`G`$ the six rotations or all twelve point symmetries. Let $`\rho`$ be the limit of $`\log_2(1+d)/z`$, when it exists. Since $`d\le 2^z`$, we have $`0\le\rho\le1`$.

**Connected clusters have $`\rho\ge 1/3`$.** A cluster connected through nearest neighbors has at least $`z-1`$ bonds in three directions. So some unit shift $`v`$ has $`|K_v|\ge (z-1)/3`$. If the cluster contains its center $`0`$ and $`z>1`$, it also contains all six neighbors of $`0`$ by symmetry. The shift counts because $`G`$ fixes $`0`$ and cannot map it to $`v`$.

**Every value occurs.** Let $`H_r`$ be the full hexagon of radius $`r`$ and $`U`$ the six unit vectors. Compare

```math
S^{\rm arm}=H_r\cup\bigcup_{j=1}^{k}(r+j)\,U ,\qquad
S^{\rm sep}=H_r\cup\bigcup_{j=0}^{k-1}5^j\,U .
```

The first adds six connected arms, the second adds separated sites. Both have $`z=3r^2+6k+O(r)`$ sites, and in both a unit shift keeps $`3r^2+r`$ sites of the hexagon.

- In the arms, a shift along one of the three axes keeps $`2k`$ further sites up to $`O(r)`$. Any other shift keeps $`O(r)`$. So $`M=3r^2+2k+O(r)`$.
- In the separated sites, a shift is a difference $`5^iu-5^jw`$. Its digits in base five, taken from $`-2`$ to $`2`$, determine the two sites up to a bounded number of choices. A nonzero shift therefore keeps at most four of these sites. So $`M=3r^2+O(r)`$.

If the hexagon contains a fraction $`p`$ of all sites in the limit, the rates are

```math
\rho_{\rm arm}=\frac{1+2p}{3},\qquad \rho_{\rm sep}=p .
```

The choice $`k=\lfloor\lambda r^2\rfloor`$ gives $`p=1/(1+2\lambda)`$, and a faster growth of $`k`$ gives $`p=0`$. All values of $`p`$ from 0 to 1 occur. The rates fill the interval from 1/3 to 1 for connected clusters, and from 0 to 1 without connectedness.

## 5. Full hexagons

Let $`z=3r(r+1)+1`$, $`m=3r^2+r`$ and $`b=3r^2`$. Here $`m`$ is the number of sites that stay in $`H_r`$ under a unit shift, and $`b`$ is the number that stay under two neighboring unit shifts.

**Without symmetry.** Fix a nonempty set $`A`$. The positions where a copy of $`A`$ fits in $`H_r`$ are the lattice points of a convex region bounded by lattice lines, cut into unit triangles. For such a region, points − edges + triangles = 1. By Sec. 1, the copies of $`A`$ contribute (number of positions − 1) displacements, which equals edges − triangles. Now sum over all $`A`$ up to shifts. Edges come in three directions, and each direction has $`2^m-1`$ of them. Triangles come in two orientations, with $`2^b-1`$ each. The dimension is

```math
3\,(2^m-1)-2\,(2^b-1).
```

**With symmetry.** Averaging over $`G`$ gives $`d=\frac1h\sum_{g}\chi(g)`$, where $`\chi(g)`$ is the number of sets fixed by $`g`$ minus the number of shift classes fixed by $`g`$. The supplement derives these values, with $`s=\lceil r/2\rceil`$:

| Symmetry $`g`$ | How many | $`\chi(g)`$ |
|---|---:|---|
| Identity | 1 | $`3(2^m-1)-2(2^b-1)`$ |
| Rotation by ±60° | 2 | $`0`$ |
| Rotation by ±120° | 2 | $`-2(2^{r^2}-1)`$ |
| Rotation by 180° | 1 | $`-3(2^{m/2}-1)`$ |
| Mirror through neighbors of the center | 3 | $`2^{m/2+r}-1`$ |
| Mirror between neighbors of the center | 3 | $`2(2^{m/2}-1)-(2^{m/2+s}-1)`$ |

The sums over the first four rows and over all rows give

```math
\begin{aligned}
6\,d_{C_6}&=3\left(2^m-2^{m/2}\right)-2\left(2^b+2\cdot2^{r^2}-3\right),\\
12\,d_{D_6}&=3\left(2^m-2^{m/2}+2^{m/2+r}-2^{m/2+s}\right)-2\left(2^b+2\cdot2^{r^2}-3\cdot2^{m/2}\right).
\end{aligned}
```

**Share of the parameters.** The number $`n`$ of local patterns up to symmetry behaves as $`2^z/h`$, since every symmetry except the identity fixes far fewer patterns. With $`m=z-2r-1`$ this gives

```math
\frac{\log_2 d}{z}\to1,\qquad \frac{d}{n}\sim\frac{3}{2^{2r+1}} .
```
