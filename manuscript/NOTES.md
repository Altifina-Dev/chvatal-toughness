# Reading notes for v49

These notes refer to the pages of the [December 13 preprint](chvatal_toughness.pdf).
The [LaTeX source](chvatal_toughness.tex) is unchanged.

### End incidences in Step 4, page 16

In a first-level module, the auxiliary matching uses one new vertex
for each end incidence. An isolated vertex of the path cover has two
such incidences. On replacing the auxiliary vertices by their positions,
two edges can therefore share that isolated vertex. Read $M_D$ in the
assembly as the resulting set of edges. The two edges extend the
trivial path to two distinct roots.

### Probability bounds in Lemma 4.4(2), pages 26 and 29–31

For each event use its individual probability bound when summing
square roots at a mark. The weak events have bound
$\exp(-p^2 l/(4\rho))$ and the strong events have bound
$\exp(-p^2 j/8)$. For example, a strong event has $n'=2j$ and
contributes at most $\exp(-p^2j/16)$ to the sum.

The common upper bound $\exp(-c_0p^2n')$ also holds for each
individual bound. It controls the dependence on the number of
variables in the local lemma. Keeping these two uses separate gives
the estimates needed in Claim 8.2 on pages 75–76.

### The geometric series in Claim 6.1, pages 61–63

The growth process uses $\phi(a)$ only for $1\le a\le n$.
To bound its finite sum by an infinite series, use
$88/(a_j b'/2)^{1/4}$ for the summands of the series. The identity
preceding the display gives this expression for the terms in the
growth process. It also defines the additional terms when $a_j>n$,
and the ratio remains $2^{-1/4}$.
