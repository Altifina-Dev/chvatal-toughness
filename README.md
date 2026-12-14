# A Proof of Chvátal's Toughness Conjecture

**Guantao Chen, Frederic Folz, and Songling Shan**

Preprint · December 13, 2026 · v49

[Read the paper (PDF, 80 pages)](manuscript/chvatal_toughness.pdf) · [LaTeX source](manuscript/chvatal_toughness.tex) · [Lean proof](lean/V49Final.lean#L1765)

Deleting $s$ vertices from a Hamilton cycle leaves at most $s$ paths
when $s$ is positive. Consequently, a graph with a Hamilton cycle
cannot split into more than $s$ components after these deletions.
Chvátal asked whether a sufficiently strong bound on the number of
components forces a Hamilton cycle.

Write $c(G-S)$ for the number of components left after deleting $S$,
counting isolated vertices. A graph is $t$-tough if
$|S| \ge t\,c(G-S)$ whenever $c(G-S) \ge 2$.

**Theorem 1.2.** Every $10^{52}$-tough graph on at least three
vertices is Hamilton-connected.

In other words, one may choose any two distinct vertices, even
nonadjacent ones, as the ends of a path visiting every vertex exactly
once. Choosing the ends of an edge and closing the path with that
edge gives a Hamilton cycle. This proves Conjecture 1.1.

## Checking Theorem 1.2 in Lean

With Elan installed, run the following from the repository root.
The [toolchain](lean/lean-toolchain) selects Lean 4.34.1. The
[Lake manifest](lean/lake-manifest.json) pins Mathlib and its
dependencies. The first run needs network access.

```sh
cd lean
lake exe cache get
lake build
lake env lean -DwarningAsError=true CheckFinal.lean
lake env leanchecker --fresh --verbose V49Final
```

[CheckFinal.lean](lean/CheckFinal.lean) checks the stored proof bodies
and the axioms used across the project. It also checks the dependencies
of the four numerical conclusions and prints the statements. The only
axioms they use are `propext`, `Classical.choice` and `Quot.sound`.
The last command replays the final module and its imports in a fresh
environment. It can take longer than the preceding audit.

## Reading the proof

All four declarations below are in the namespace `Chvatal.V49`.

| Lean declaration | Conclusion |
| --- | --- |
| [theorem_1_2](lean/V49Final.lean#L1765) | Proves the [statement of Theorem 1.2](lean/Chvatal/V49/Statement.lean) for all finite simple graphs on at least three vertices. |
| [hamilton_connected_10_52](lean/V49Final.lean#L1791) | Spells out the deletion inequality and exhibits the path, its length and its list of vertices. |
| [real_10_52](lean/V49Final.lean#L1802) | Expresses the same toughness inequality over the real numbers. |
| [cycle_10_52](lean/V49Final.lean#L1811) | Gives a cycle visiting every vertex, with length equal to the order of the graph. |

The proof fixes the two endpoints first. If their edge is missing,
add it. This cannot increase the component count of any deletion.
A spanning cycle through the specified edge opens to the desired path
in the original graph. The key point is to keep that edge through
every change to the path cover.

The [proof guide](lean/README.md) locates the main steps and explains
some differences between the Lean argument and the paper. The
[reading notes](manuscript/NOTES.md) clarify three passages in v49.
The source is preserved as supplied. The Lean proof checks the
mathematical conclusions independently of the prose.

## Citation

See [CITATION.cff](CITATION.cff) for the paper and the
[v1.0.0 release](https://github.com/Altifina-Dev/chvatal-toughness/releases/tag/v1.0.0)
for the source of this version of the formalization.
