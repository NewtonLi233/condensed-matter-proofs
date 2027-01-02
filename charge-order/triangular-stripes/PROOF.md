# Six stripes at half filling

**Research note, 2 January 2027.** This page gives the main argument of the [paper](paper/main.pdf) in a form that can be read on GitHub. The long estimates of Sec. 2 are in the [supplement](paper/supplement.pdf). Three letters differ from the paper, because some browsers show bold and script letters as plain ones: $`R`$, $`c`$ and $`T`$ are a bold $`x`$, a $`k`$ and a script $`D`$ there.

## 1. Setting

The sites are $`\boldsymbol r=i\,\boldsymbol e+j\,\boldsymbol f`$ with two unit vectors at 60°, so $`|\boldsymbol r|^2=Q(i,j)=i^2+ij+j^2`$. The repulsion is a sum of Gaussians with positive weights:

```math
V(\boldsymbol r)=\int_0^\infty e^{-tQ(\boldsymbol r)}\,d\mu(t)\quad(\boldsymbol r\ne0),\qquad \sum_{\boldsymbol r\ne0}V(\boldsymbol r)<\infty .
```

Let $`n_{\boldsymbol R}`$ be the number of charges at site $`\boldsymbol R`$ of an $`L\times L`$ torus with $`N=L^2`$ sites. Every periodic pattern of the infinite lattice fits on such a torus for a suitable $`L`$. The energy $`H`$ counts each pair once, including all periodic images:

```math
2H=\sum_{\boldsymbol R,\boldsymbol r}V(\boldsymbol r)\,n_{\boldsymbol R}n_{\boldsymbol R+\boldsymbol r}-V(0)\sum_{\boldsymbol R}n_{\boldsymbol R}.
```

In Secs. 3 and 4 each site holds at most one charge, and $`V(0)`$ plays no role. Section 5 treats any number of charges, with $`V(0)=\int d\mu`$.

**Theorem.** At the fillings 1/4, 1/3, 1/2, 2/3 and 3/4, the patterns of lowest energy are exactly the 4, 3, 6, 3 and 4 patterns in the [figure](paper/figures/fig1.png). The side $`L`$ must be a multiple of the period, which is 2 for quarters and 3 for thirds.

Write $`x=\boldsymbol k\cdot\boldsymbol e`$, $`y=\boldsymbol k\cdot\boldsymbol f`$ and $`v(\boldsymbol k)=\sum_{\boldsymbol r}V(\boldsymbol r)\cos(ix+jy)`$. By Parseval's identity,

```math
\sum_{\boldsymbol R,\boldsymbol r}V(\boldsymbol r)\,n_{\boldsymbol R}n_{\boldsymbol R+\boldsymbol r}=\sum_{\boldsymbol k}w_{\boldsymbol k}\,v(\boldsymbol k),\qquad w_{\boldsymbol k}\ge0,\qquad \sum_{\boldsymbol k}w_{\boldsymbol k}=\sum_{\boldsymbol R}n_{\boldsymbol R}^2 .
```

The points $`\Gamma`$, $`M`$ and $`K`$ have $`(x,y)=(0,0)`$, $`(\pi,0)`$ and $`(4\pi/3,2\pi/3)`$. Stripes have all their weight at $`\Gamma`$ and at one of the three edge midpoints $`M`$.

## 2. Three bounds in Fourier space

Define

```math
P=\left|1+e^{ix}+e^{iy}\right|^2,\qquad D=3-\cos2x-\cos2y-\cos2(x-y).
```

Both have a simple meaning. $`P`$ is the form factor of a small triangle. It is zero only at $`K`$, and 1 at $`M`$. $`D`$ compares sites at distance two. It is zero only at $`\Gamma`$ and at the points $`M`$.

For a single Gaussian of width $`t`$, let $`\theta_t`$ be its Fourier sum, including the site $`\boldsymbol r=0`$. For every $`t>0`$ there are positive numbers $`a`$, $`b`$, $`c`$ with

```math
\begin{aligned}
\theta_t&\ge\theta_t(K)+c\,P, &&(1)\\
\theta_t&\ge\theta_t(M)+a\,(P-1)+b\,D. &&(2)
\end{aligned}
```

For broad Gaussians, $`t\le3/4`$, there is also a power version with $`p=\lceil3/(5t)\rceil`$:

```math
\theta_t\ge\theta_t(M)\,P^{\,p}+b'D,\qquad b'>0.\qquad(3)
```

For narrow Gaussians the sum over sites converges fast and is compared term by term. For broad ones the same is done after Poisson summation. The remaining inequalities between explicit functions are reduced to polynomials with rational coefficients. See the supplement, Secs. II–IV.

Integration over $`\mu`$ turns (1) and (2) into bounds for $`v`$, with new positive constants $`a`$, $`b`$, $`c`$.

## 3. Fillings 1/3 and 2/3

Put $`\rho=m/3`$ with $`m=1,2`$. Insert (1) into Parseval's identity. The term with $`P`$ becomes a sum over all small triangles of the squared charge $`t_\triangle^2`$. At fixed filling this gives

```math
H\ge N e_\rho+\frac c4\sum_\triangle(t_\triangle-m)^2,
```

where $`Ne_\rho`$ is the energy of a pattern with weight only at $`\Gamma`$ and $`K`$. Equality needs exactly $`m`$ charges on every triangle. Two triangles that share an edge then have equal charges at their opposite corners, so the pattern depends only on $`i-j`$ mod 3. This leaves three patterns.

**Filling 2/3 with up to two charges per site.** Now vary $`V(0)=U`$ alone. Let $`X=\sum n_{\boldsymbol R}(n_{\boldsymbol R}-1)`$. The bound gets the extra term $`v(K)X/2`$, and $`v(K)=U-U_c`$ with

```math
U_c=-\sum_{\boldsymbol r\ne0}V(\boldsymbol r)\cos(\boldsymbol k_K\cdot\boldsymbol r)>0 .
```

With two charges on every triangle, the three color classes hold either 1, 1, 0 or 2, 0, 0. The first has the lower energy for $`U>U_c`$, the second for $`U<U_c`$. At $`U=U_c`$ both have the same energy, and no other pattern joins them.

## 4. Half filling

The same idea fails with (1), because no integer charge on a triangle equals 3/2. Use (2) instead. Put $`\rho=m/4`$ with $`m=1,2,3`$. Half filling is $`m=2`$.

**Triangles.** The term $`a(P-1)`$ counts pairs of nearest neighbors. Let $`C`$ be their number, and let $`\nu`$ be the filling. For every integer $`t_\triangle`$,

```math
(t_\triangle-m)(t_\triangle-m+1)\ge0 .
```

The sum over all triangles gives

```math
C\ge N\left[3(m-1)\nu-\tfrac{m(m-1)}2\right].
```

At $`\nu=m/4`$, the patterns of period two reach this value. For stripes, every triangle holds one or two charges.

**Period two.** The term $`b\,D`$ becomes

```math
\frac b2\,T,\qquad T=\sum_{\boldsymbol R}\ \sum_{\boldsymbol u=\boldsymbol e,\boldsymbol f,\boldsymbol e-\boldsymbol f}(n_{\boldsymbol R+2\boldsymbol u}-n_{\boldsymbol R})^2 .
```

Together, at filling $`m/4`$,

```math
H\ge N e_\rho+\frac b4\,T ,
```

where $`Ne_\rho`$ is the energy of a pattern of period two with this filling. Equality forces $`T=0`$, so the pattern repeats after two steps in every direction. It is fixed by the occupation of a $`2\times2`$ cell. There are 4, 6 and 4 ways to fill $`m=1,2,3`$ of its sites. For $`m=2`$, two sites of the cell always form a line, and these are the six stripes. $`\square`$

**Charge gap.** Keep a part $`\delta=\min(a,b)`$ of the nearest-neighbor term and apply it to blocks of four sites $`\{0,\boldsymbol e,\boldsymbol f,\boldsymbol e+\boldsymbol f\}`$ instead of triangles. At filling $`m/4`$ each block should hold $`m`$ charges. Since the block charges are integers, a change $`s`$ of the filling costs at least $`\delta N|s|`$ in addition to a linear term. Adding and removing one charge costs at least $`2\delta`$ in total, for every $`L`$.

## 5. Several charges per site

If a site can hold more than one charge, the bound of Sec. 4 contains the term $`(v(M)-a+\delta)X/2`$. For broad Gaussians its sign is not clear. Use (3).

Let $`A`$ be the triangle sum, $`An_{\boldsymbol R}=n_{\boldsymbol R}+n_{\boldsymbol R+\boldsymbol e}+n_{\boldsymbol R+\boldsymbol f}`$. Then $`\sum_{\boldsymbol k}w_{\boldsymbol k}P^{\,p}`$ is the sum of the squares of $`g=A^pn`$. The field $`g`$ has integer values, and its mean is $`3^p\rho`$. Because $`3^p`$ is 1 or 3 mod 4, this mean is at distance $`\rho`$ or $`1-\rho`$ from the integer below it. An integer field with such a mean has a variance of at least

```math
\rho(1-\rho).
```

A pattern of period two with at most one charge per site has exactly this variance, because $`P=1`$ at $`M`$. So the first term of (3) is never lower than for the stripes, and the second again forces period two. At period two, each pair of charges on one site costs $`\theta_t(M)>0`$.

Since the exponent $`p`$ depends on $`t`$, the integration over $`\mu`$ and the charge gap need more care. This is in the supplement, Sec. VI.

## 6. Infinite systems and the Ising model

Take a random pattern of the infinite lattice whose averages do not change under translations. Cut out a large square and continue it periodically. The energy per site changes by an amount that vanishes as the square grows, so the bounds above hold for the averages. Equality forces zero losses at every site, with probability one. The pattern is then one of those in the theorem.

For the Ising model set $`\sigma_{\boldsymbol R}=2n_{\boldsymbol R}-1`$. Without a magnetic field the filling is not fixed. The bound with the term $`\delta N|s|`$ shows that the lowest energy has zero magnetization, and then Sec. 4 applies. The ground states are the six stripes.

## 7. Powers, gates and Gaussian charges

Each of these repulsions is a positive sum of Gaussians.

- **Powers.** $`\displaystyle r^{-\alpha}=\frac1{\Gamma(\alpha/2)}\int_0^\infty t^{\alpha/2-1}e^{-tr^2}dt`$. The sum over the lattice converges for $`\alpha>2`$.
- **Two gates** at distance $`d`$, with the charges at distance $`\xi d`$ from one of them, $`0<\xi<1`$. The weight is

```math
W(t)=\frac1{dt}\sum_{n\in\mathbb Z}\sin^2(\pi n\xi)\,\exp\left(-\frac{\pi^2n^2}{4d^2t}\right)>0 .
```

- **Gaussian charges.** If the relative distance of two charges has the mean square $`h`$, each Gaussian $`e^{-tr^2}`$ becomes $`(1+ht)^{-1}e^{-tr^2/(1+ht)}`$. The weights stay positive, and $`V(0)`$ becomes finite. The result of Sec. 5 then applies.

## What is not covered

Hopping and temperature are not included. The unscreened Coulomb repulsion $`\alpha=1`$ needs a neutralizing background. With a uniform background on the sites, the same patterns have the lowest energy at fixed filling (supplement, Sec. IX). That section also shows that, with this background, the patterns at quarters and at half filling are not stable against a change of the filling if $`\alpha`$ is above a value between 1 and 4/3.
