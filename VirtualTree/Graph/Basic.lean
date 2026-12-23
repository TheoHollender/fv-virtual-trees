namespace VirtualTree

structure Digraph (V : Type u) where
  Adj : V → V → Prop

structure Graph (V : Type u) extends Digraph V where
  symm : ∀ {u v}, Adj u v → Adj v u
  loopless : ∀ v, ¬ Adj v v

variable {V : Type u}

end VirtualTree
