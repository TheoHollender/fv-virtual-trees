import Mathlib

namespace VirtualTree

structure Digraph (V : Type u) where
  Adj : V → V → Prop

structure Graph (V : Type u) extends Digraph V where
  symm : ∀ {u v}, Adj u v → Adj v u
  loopless : ∀ v, ¬ Adj v v

variable {V : Type u}

def Digraph.IsSubgraph (H G : Digraph V) : Prop :=
  ∀ u v : V, H.Adj u v → G.Adj u v

def Graph.edgeSet (G : Graph V) : Set (Sym2 V) :=
  Sym2.fromRel (r := G.Adj) ⟨fun _ _ h => G.symm h⟩

end VirtualTree
