import VirtualTree.Graph.Basic
import VirtualTree.Graph.Walk
import Mathlib

/-!
# Connectedness

A subset of vertices S of a graph is said to be connected
if and only if for all a, b in S, there exists a path
from a to b that stays in S.

A subset of vertices S of a graph is said to be walk
connected iff for all a, b in S, there exists a walk
from a to b that stays in S.

Walk connectedness is equivalent to path connectedness.

# Connected Components

A connected component is a connected subset of vertices S
such that there exist no S ⊂ S', where S' is a connected
subset.
-/

set_option linter.style.emptyLine false

namespace VirtualTree

def Digraph.IsWalkConnected (G : Digraph V) : Prop :=
  Nonempty V ∧ ∀ a b : V, Nonempty (Walk G a b)

def Digraph.IsConnected (G : Digraph V) : Prop :=
  Nonempty V ∧ ∀ a b : V, ∃ p: Walk G a b, p.IsPath

def Digraph.IsWalkConnectedSet (G : Digraph V) (S : Set V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S,
    ∃ p : Walk G a b, ∀ x ∈ p.support, x ∈ S

def Digraph.IsConnectedSet (G : Digraph V) (S : Set V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S,
    ∃ p : Walk G a b,
      p.IsPath ∧ (∀ x ∈ p.support, x ∈ S)

theorem Digraph.isConnected_iff (G : Digraph V) [Nonempty V] :
  G.IsConnected ↔ (G.IsConnectedSet Set.univ) := by
  simp [Digraph.IsConnected, Digraph.IsConnectedSet]
  grind
theorem Digraph.isWalkConnected_iff (G : Digraph V) [Nonempty V] :
  G.IsWalkConnected ↔ (G.IsWalkConnectedSet Set.univ) := by
  simp [Digraph.IsWalkConnected, Digraph.IsWalkConnectedSet]
  grind

theorem Digraph.isConnectedSet_iff_isWalkConnectedSet {G : Digraph V} (S : Set V)
  : G.IsWalkConnectedSet S ↔ G.IsConnectedSet S := by
  unfold Digraph.IsWalkConnectedSet
  unfold Digraph.IsConnectedSet

  constructor
  · intro pWalkConnected a ha b hb
    let ⟨p, hp⟩ := pWalkConnected a ha b hb
    let ⟨q, hq_path, hq_sup_p⟩ := Walk.exists_isPath p

    refine ⟨q, hq_path, ?_⟩

    intro x hx
    exact hp x (hq_sup_p x hx)

  · intro pConnected a ha b hb
    let ⟨p, hp_path, hp_sup⟩ := pConnected a ha b hb
    exact ⟨p, hp_sup⟩

theorem Digraph.isConnected_iff_isWalkConnected {G : Digraph V} [Nonempty V]
  : G.IsWalkConnected ↔ G.IsConnected := by
  rw [Digraph.isConnected_iff, Digraph.isWalkConnected_iff]
  exact G.isConnectedSet_iff_isWalkConnectedSet Set.univ

end VirtualTree
