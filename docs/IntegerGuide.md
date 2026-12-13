# The integer harmonic equations in Section 8

Write $F_k$ for the Mellin coefficient of the rate determined by the candidate probability on 5-adic units. The goal is $F_0=\lambda>0$ and $F_k=0$ at every nonzero integer. A single trial sequence $u$ determines all grid displacements.

## The signs and the diagonal

[Bilateral.lean](../Bilateral.lean) uses a finite grid `ZMod n`. The coefficient at $-k$ is the conjugate of the coefficient at $k$. Its paired sum is real before multiplication by the sign-dependent phase. `SignedGrid.delta_conj` checks that reflection conjugates the two displacements. `linear_grid` and `reflected_grid` compute the linearized averages. Orthogonality selects indices congruent to $k$ modulo the grid size. The support and the output range force equality of the indices, eliminating aliases in that range.

## A compact set of trials

Let $\psi_\ell$ be the cutoff at dyadic scale $2^\ell$. [DiscreteBall.lean](../DiscreteBall.lean) imposes the conditions

$$
u_{-k}=\overline{u_k}, \qquad
\left|\sum_{k\in\mathbb Z}\psi_\ell(k)u_k e^{2\pi i k y}\right|\le R
\quad\text{for all } \ell,y.
$$

Each sum is finite. Each inequality is closed in the topology of coordinatewise convergence. A coefficient is bounded by the supremum of its trigonometric polynomial. At each integer at least one cutoff is nonzero. Dividing by the value of that cutoff bounds the corresponding coordinate. These coordinate bounds suffice for compactness. The proof does not require a common constant for all coordinates.

## Finite equations and passage to the limit

[FejerBands.lean](../FejerBands.lean) proves that multiplication by $(1-|k|/h)_+$ cannot increase the norm of any band. It uses a finite quadrature of the nonnegative Fejér kernel, with the quadrature size chosen to avoid aliasing on the tested band. The resulting projection $P_h$ has finite rank.

[FejerFixed.lean](../FejerFixed.lean) applies [Brouwer's theorem](../Brouwer.lean) on the projection of the compact convex set. Extension by zero gives $u_h=P_hT(u_h)$ in the original set. Extract a convergent subsequence. At each fixed $k$ the Fejér weight tends to one, and continuity gives $u_k=T(u)_k$. The subsequence was selected in the product space, so the same $u$ works at every $k$.

## The normalized map

[DiscreteEquation.lean](../DiscreteEquation.lean) defines

$$
\mathcal F(u)_k=\frac{e^{-2\pi i kU}F_k}{B(k)},\qquad
T(u)=u-\mathcal F(u)+(R/4)\mathbf 1_{\{k=0\}}.
$$

The envelope $B$ is even and strictly positive. The zero impulse contributes $R/4$ to the lowest band and zero to all other bands. The theorem `IntegerBands.solve_discrete` therefore needs the quantitative estimate $\|\mathcal F(u)-u\|_{\mathcal Y}\le3R/4$ on the whole admissible set. It proves coordinate continuity from continuity of the individual rate functions using [UnitDensity.lean](../UnitDensity.lean).

At a fixed point, $\mathcal F(u)=(R/4)\mathbf 1_{\{k=0\}}$. Undoing the normalization gives $\lambda=RB(0)/4>0$ and $F_k=0$ for $k\ne0$. The proof uses no contraction of the full discrete map. [BandConstruction.lean](../BandConstruction.lean) transfers these equations for the selected measure to the real-frequency solver. Deriving the quantitative estimate from the chosen sites and weights is an additional obligation.
