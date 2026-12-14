# The Lean proof of Theorem 1.2

**Guantao Chen, Frederic Folz, and Songling Shan**

Start with [the statement in terms of walks](V49Final.lean#L1791).
There is a path of length $n-1$ between any two prescribed distinct
vertices. Its vertex list has no repetitions and contains every vertex.
The only graph assumptions are finiteness, order at least three, and
the stated cut inequality for $t=10^{52}$. If the graph is complete,
no deletion leaves two or more components.

[Chvatal.lean](Chvatal.lean) imports the complete proof. To build it,
follow the [commands in the repository guide](../README.md#checking-theorem-12-in-lean).
After building, a file in this directory can use the following commands
to inspect the result.

```lean
import Chvatal

#check @Chvatal.V49.hamilton_connected_10_52
#check @Chvatal.V49.cycle_10_52
#print axioms Chvatal.V49.theorem_1_2
```

## From a specified edge to a path

The [path argument](Chvatal/V49/Path/Consequences.lean) reduces the
problem to finding a spanning cycle through one edge in the graph
obtained by adding that edge if necessary. The
[order reduction](Chvatal/V49/Range.lean) and
[reduction to a maximal graph](V49Part4.lean) narrow the cases in
which the full construction is needed. The last step of
[theorem_1_2](V49Final.lean#L1765) uses the reverse implication of
`Quant.paths_iff` to cover all cases.

The construction has a constraint on the order of its choices.
The roots have to be fixed before the path cover is known. The
matching has to work for the ends that the cover eventually gives.
The proof of [cycle](V49Final.lean#L1743) makes the order explicit.

1. [Choose](V49Final.lean#L578) the strands, extra roots and a
   conflict relation on the possible contacts in each higher module.
2. [Prepare](V49Final.lean#L1689) the paths from the roots to the
   switches. Their vertices determine the remainder to be covered.
3. [Cover](V49Final.lean#L1343) that remainder while keeping the
   prescribed edge. In every higher module, the contacts used by
   the cover are even in number and have no conflicts.
4. Choose the matching and the activations for those contacts.
   The [joining argument](Chvatal/V49/Preserve/Assembly.lean)
   preserves the edges of the paths as the cycles are joined.

## Finding the numerical arguments

Each of the thirteen files below groups related proofs. The comments
beginning with `Chvatal.V49.` identify the individual sections.

| Files | Main construction |
| --- | --- |
| [Part 1](V49Part1.lean) | Cell tests, mark paths, and the first-level cover |
| [Part 2](V49Part2.lean) | Factors, joining and sampling estimates |
| [Part 3](V49Part3.lean) | Levels, modules, reserves and cores |
| [Part 4](V49Part4.lean) | Simultaneous colour choices and the reduction to a prescribed edge |
| [Trees](V49Trees.lean) | Fifteen reserved trees, initial paths and parity |
| [Fast](V49Fast.lean) | Short path covers and separation of their ends |
| [Ten](V49Ten.lean) | Routing through ten of the reserved trees |
| [Roots](V49Roots.lean) and [Private](V49Private.lean) | Strands and disjoint trees at the roots |
| [Switch](V49Switch.lean) and [Supply](V49Supply.lean) | Switch construction and simultaneous access across levels |
| [Collector](V49Collector.lean#L2173) | An even set of extra roots and a matching for any admissible set of contacts |
| [Final](V49Final.lean) | Application to the actual modules, the spanning cycle and the prescribed path |

The formal argument sometimes takes a different route to a lemma of
the paper. For example, in the sampling step of Section 8, the Lean
proof splits a list of candidates with distinct labels into two
disjoint groups. [Hitting both groups](V49Collector.lean#L1971)
guarantees two choices. This lets the proof use the probability of
missing one entire group. The [switch estimates](V49Switch.lean)
bound the sum of the costs of successive steps by a telescoping
difference.

The library also contains an [existence proof](Chvatal/V49/Main.lean)
at an unspecified absolute threshold. The numerical proof supplies
its own estimates for $10^{52}$.

## Verification

[CheckFinal.lean](CheckFinal.lean) checks every project declaration
for unexpected axioms, rechecks all project theorem bodies with the
Lean kernel, and traverses the dependencies of the four numerical
conclusions. The [recorded output](checks/CheckFinal.txt) covers
471 modules and 8,175 theorem entries. Fourteen compiler-generated
helpers were excluded from the body check. No unsafe or partial
declaration occurs among the dependencies of the four conclusions.

The formalization proves the main theorem and its cycle consequence.
It does not establish optimality of the constant or certify the wording
of every intermediate statement in the preprint.
