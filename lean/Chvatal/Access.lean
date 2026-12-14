import Chvatal.Access.Bridge
import Chvatal.Access.LabelTree
import Chvatal.Access.Leaves

/-!
# Accesses, leaf choices and paths pairing the exits

The main theorems are Chvatal.patch_access, Chvatal.Access.Levels.choose_levels
and Chvatal.supply_switches. The last theorem returns a Supply. Its result,
isTree, subcubic, leaf and intersection fields or lemmas describe the
411 enlarged trees. Their original trees keep all their vertices and edges.

Chvatal.Access.Network.solve proves the prescribed terminal incidences
and connectivity used in Chvatal.Access.LabelTrees.spanning.
Chvatal.Access.Supply.paths pairs every exit of an even positive number
of switches and returns a tree on the switches with path witnesses.

Chvatal.Access.Supply.prepared combines these choices. From a pairing
of the roots covering the remaining vertices, Prepared.Completion.assembly
then constructs a SwitchAssembly.
-/
