
import VirtualTree.Graph.Basic
import VirtualTree.Graph.Connected
import VirtualTree.Graph.Walk
import Mathlib

/-!
# Forest

A forest is a graph where for every pair of vertices u v, there exists
at most one path from u to v.

# Edge Count Inequality

The edge count inequality describes when a graph is a forest and relates
the number of edges, number of nodes and number of connected components
of a given graph.

In all graphs, #edges + #connected_components ≥ #nodes, with equality if
and only if the graph is a forest.
-/

set_option linter.style.emptyLine false
set_option linter.style.setOption false
set_option linter.flexible false

namespace VirtualTree

def Graph.IsForest (G : Graph V) : Prop :=
  ∀ u v : V, ∀ (p q : Walk G.toDigraph u v), p.IsPath → q.IsPath → p = q

structure Forest (V : Type*) extends Graph V where
  isForest : toGraph.IsForest

def Graph.IsSpanningForest (G : Graph V) (F : Forest V) : Prop :=
  G.IsReachableEquivalent F.toDigraph
  ∧ F.IsSubgraph G.toDigraph

-- Every graph has at least one spanning forest.
theorem Graph.exists_isSpanningForest [Finite V] (G : Graph V) :
    ∃ F : Forest V, G.IsSpanningForest F := by sorry

-- Every forest follows the edge count equality
theorem Graph.IsForest.card_edges_add_card_components [Finite V]
    {G : Graph V} (hG : G.IsForest) :
    G.edgeSet.ncard + G.components.ncard = Nat.card V := by sorry

-- All spanning forests of a graph have the same amount of edges
theorem Graph.IsSpanningForest.card_edges_eq [Finite V]
    {G : Graph V} {F1 F2 : Forest V}
    (h1 : G.IsSpanningForest F1) (h2 : G.IsSpanningForest F2) :
    F1.edgeSet.ncard = F2.edgeSet.ncard := by sorry

theorem Graph.card_vertices_le_card_edges_add_card_components [Finite V]
    (G : Graph V) :
    Nat.card V ≤ G.edgeSet.ncard + G.components.ncard := by sorry

-- A graph is a forest if and only if it follows the edge count equality
theorem Graph.isForest_iff_card_edges_add_card_components [Finite V]
    (G : Graph V) :
    G.IsForest ↔ G.edgeSet.ncard + G.components.ncard = Nat.card V := by
    constructor
    · intro hG
      exact hG.card_edges_add_card_components
    · sorry

end VirtualTree
