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
set_option linter.style.setOption false
set_option linter.flexible false

namespace VirtualTree

-- The digraph is walk connected if for every pair of nodes,
--   there exists a walk from the first to the second.
def Digraph.IsWalkConnected (G : Digraph V) : Prop :=
  Nonempty V ∧ ∀ a b : V, Nonempty (Walk G a b)

-- The digraph is connected if for every pair of nodes,
--   there exists a path from the first to the second.
def Digraph.IsConnected (G : Digraph V) : Prop :=
  Nonempty V ∧ ∀ a b : V, ∃ p: Walk G a b, p.IsPath

-- A set is walk connected if for every pair of nodes in the set,
--   there exists a walk from the first to the second.
def Digraph.IsWalkConnectedSet (G : Digraph V) (S : Set V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S,
    ∃ p : Walk G a b, ∀ x ∈ p.support, x ∈ S

-- A set is connected if for every pair of nodes in the set,
--   there exists a path from the first to the second.
def Digraph.IsConnectedSet (G : Digraph V) (S : Set V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S,
    ∃ p : Walk G a b,
      p.IsPath ∧ (∀ x ∈ p.support, x ∈ S)

-- A digraph is connected iff the set of vertices is connected
theorem Digraph.isConnected_iff (G : Digraph V) [Nonempty V] :
  G.IsConnected ↔ (G.IsConnectedSet Set.univ) := by
  simp [Digraph.IsConnected, Digraph.IsConnectedSet]
  grind
-- A digraph is walk connected iff the set of vertices is walk connected
theorem Digraph.isWalkConnected_iff (G : Digraph V) [Nonempty V] :
  G.IsWalkConnected ↔ (G.IsWalkConnectedSet Set.univ) := by
  simp [Digraph.IsWalkConnected, Digraph.IsWalkConnectedSet]
  grind

-- A set is connected if and only if it is walk connected
theorem Digraph.isConnectedSet_iff_isWalkConnectedSet {G : Digraph V} (S : Set V)
  : G.IsWalkConnectedSet S ↔ G.IsConnectedSet S := by
  unfold Digraph.IsWalkConnectedSet
  unfold Digraph.IsConnectedSet

  constructor
  · -- walk connected => path connected
    -- by Walk.exists_isPath, there exists a path for every walk
    -- with a smaller support.
    intro pWalkConnected a ha b hb
    let ⟨p, hp⟩ := pWalkConnected a ha b hb
    let ⟨q, hq_path, hq_sup_p⟩ := Walk.exists_isPath p

    refine ⟨q, hq_path, ?_⟩

    intro x hx
    exact hp x (hq_sup_p x hx)

  · -- path connected => walk connected
    -- trivially as the path is a walk
    intro pConnected a ha b hb
    let ⟨p, hp_path, hp_sup⟩ := pConnected a ha b hb
    exact ⟨p, hp_sup⟩

-- Inserting a node into a connected set keeps a connected if and only if
-- there exists an edge from a node in S to that node and an edge from
-- that node to a node in S.
theorem Digraph.insert_connectedSet {G : Digraph V} {S : Set V} {node : V}
  (hS : G.IsConnectedSet S) (hnode : node ∉ S) [Nonempty S] :
  G.IsConnectedSet (insert node S) ↔
      (∃ x ∈ S, G.Adj x node) ∧ (∃ y ∈ S, G.Adj node y) := by
  constructor
  · -- connected => exists edge from S to node and edge from node to S

    -- Setup S' = insert node S and connectivity of S'
    rename_i S_nonempty
    let S' := insert node S
    have S'_def : S' = insert node S := by grind
    intro S'_is_connected
    rw [← S'_def] at S'_is_connected
    simp [Digraph.IsConnectedSet] at S'_is_connected

    -- Extract a node from S
    let ⟨x, x_in_S⟩ := S_nonempty.some
    have node_in_S' : node ∈ S' := by grind
    have x_in_S' : x ∈ S' := by grind

    constructor
    · -- Edge from S to node
      -- Find a boundary edge from the path from x to node with S.compl
      -- as the set of which we want to find the boundary.
      -- Since the boundary of S.compl is the same boundary as S.
      -- Any node in S'\S has to be node, and thus the boundary edge contains node.
      let ⟨p, p_is_path, p_support⟩ := S'_is_connected x x_in_S' node node_in_S'
      let Sc := Set.compl S
      have node_in_Sc : node ∈ Sc := by
        simp [Sc]
        simp [Set.compl]
        grind
      have x_out_of_Sc : x ∉ Sc := by
        simp [Sc]
        simp [Set.compl]
        grind
      let ⟨a, a_out_of_Sc, b, b_in_Sc, a_to_b, a_in_sup, b_in_sup⟩ := (
        p.exists_boundary_edge Sc x_out_of_Sc node_in_Sc)

      let a_in_S : a ∈ S := by
        simp [Sc, Set.compl] at a_out_of_Sc
        grind
      let b_out_of_S : b ∉ S := by
        simp [Sc, Set.compl] at b_in_Sc
        grind

      let b_in_S' := p_support b b_in_sup
      have b_is_node : b = node := by grind
      rw [← b_is_node]
      exact ⟨a, a_in_S, a_to_b⟩
    · -- Edge from node to S
      -- Find a boundary edge on the path from node to x with S.
      -- Any node in S'\S has to be node, and thus the boundary edge contains node.
      let ⟨p, p_is_path, p_support⟩ := S'_is_connected node node_in_S' x x_in_S'
      let ⟨a, a_out_of_S, b, b_in_S, a_to_b, a_in_sup, b_in_sup⟩ := (
        p.exists_boundary_edge S hnode x_in_S)
      let a_in_S' := p_support a a_in_sup
      have a_is_node : a = node := by grind
      rw [← a_is_node]
      exact ⟨b, b_in_S, a_to_b⟩
  · -- Show that if such edges exist, then (insert node S) is indeed connected
    -- Take a pair a b in (insert node S), if a = b = node, then it is trivial
    -- If a and b are in S, then since S is connected, there exists a path.
    -- If one isn't in S, use the correct edge to go back to the case where
    -- both are in S.
    rename_i S_nonempty
    intro ⟨⟨x, x_in_S, x_to_node⟩, ⟨y, y_in_S, node_to_y⟩⟩ a ha b hb
    cases Set.mem_insert_iff.mp ha with
    | inl ha_eq =>
      cases Set.mem_insert_iff.mp hb with
      | inl hb_eq =>
        -- Case a = b = node
        -- Walk.nil works
        subst a b
        refine ⟨.nil node, ?_, ?_⟩
        · simp [Walk.IsPath, Walk.support]
        · simp [Walk.support]
      | inr hbS =>
        -- Case a = node, b ∈ S
        -- Use path a -> (y path to b)
        subst a
        let ⟨p, p_path, p_support⟩ := hS y y_in_S b hbS

        let q : Walk G node b := .cons node_to_y p

        refine ⟨q, ?_, ?_⟩
        · simp [q, Walk.IsPath, Walk.support]
          constructor
          · intro n_in_psup
            let n_in_S := p_support node n_in_psup
            trivial
          · simp [Walk.IsPath] at p_path
            trivial
        · intro x hx
          simp [q, Walk.support] at hx
          simp
          cases hx
          · grind
          · rename_i hx_in_sup
            exact Or.inr (p_support x hx_in_sup)
    | inr haS =>
      cases Set.mem_insert_iff.mp hb with
      | inl hb_eq =>
        -- Case b = node, a ∈ S
        -- Use (a path to x) -> node
        subst b
        let ⟨p, p_path, p_support⟩ := hS a haS x x_in_S
        let q : Walk G x node := .cons x_to_node (.nil node)
        have q_path : q.IsPath := by
          simp [q, Walk.IsPath, Walk.support]
          grind

        have pq_support : (∀ x_1 ∈ p.support, x_1 ∈ q.support → x_1 = x) := by
          intro x1 hx1p hx1q
          simp [q, Walk.support] at hx1q
          cases hx1q
          · trivial
          · subst x1
            apply p_support at hx1p
            trivial

        let pq := p.concat q
        let pq_path := Walk.isPath_concat p p_path q q_path pq_support

        refine ⟨pq, pq_path, ?_⟩

        intro x hx
        simp [pq, Walk.support_concat, q, Walk.support] at hx
        grind

      | inr hbS =>
        -- Case a b ∈ S
        -- Use directly connectivity of S
        let ⟨p, p_path, p_support⟩ := hS a haS b hbS
        refine ⟨p, p_path, ?_⟩
        intro x hx
        simp
        exact Or.inr (p_support x hx)

-- A digraph is connected if and only if it is walk connected
theorem Digraph.isConnected_iff_isWalkConnected {G : Digraph V} [Nonempty V]
  : G.IsWalkConnected ↔ G.IsConnected := by
  rw [Digraph.isConnected_iff, Digraph.isWalkConnected_iff]
  exact G.isConnectedSet_iff_isWalkConnectedSet Set.univ

-- A connected component is a connected set that isn't the strict subset
-- of another connected set.
def Digraph.IsConnectedComponent (G : Digraph V) (S : Set V) : Prop :=
  S.Nonempty
   ∧ G.IsConnectedSet S
   ∧ ∀ (S' : Set V), (S ⊂ S') → (¬ G.IsConnectedSet S')

-- A connected component is a connected set if and only if it is impossible
-- to insert a node into the set such that it stays connected.
theorem Graph.isConnectedComponent_iff_forall_insert {G : Graph V} (S : Set V) [Nonempty S]
  : G.IsConnectedComponent S
    ↔ (S.Nonempty
     ∧ G.IsConnectedSet S
     ∧ ∀ u ∉ S, ¬ G.IsConnectedSet (insert u S)) := by
  constructor
  · -- connected component => S ⊂ (insert u S)
    -- and so it is easy to see that inserting a node cannot keep the
    -- set connected.
    simp [Digraph.IsConnectedComponent]
    intro S_nonempty S_is_connected S'_never_connected

    refine ⟨S_nonempty, S_is_connected, ?_⟩

    intro node node_not_in_S

    let S' := insert node S
    have S'_is_inserted : S' = insert node S := by trivial

    rw [← S'_is_inserted]

    have S_subset_S' : S ⊂ S' := by grind

    exact S'_never_connected S' S_subset_S'
  · -- If S ⊂ S' is connected, then we can take a node at the boundary of
    -- S, and (insert node S) will thus be connected, contradicting the hypothesis
    -- Thus no such S' shall exist.
    simp [Digraph.IsConnectedComponent]
    intro S_nonempty S_is_connected insert_not_connected

    refine ⟨S_nonempty, S_is_connected, ?_⟩

    intro S' S_subset_S' S'_connected

    -- Find a node in S'\S (x') and a node in S (x)
    have exists_in_S' : ∃ x ∈ S', x ∉ S := by grind
    let ⟨x', x'_in_S', x'_out_of_S⟩ := exists_in_S'
    let ⟨x, x_in_S⟩ := S_nonempty
    have x_in_S' : x ∈ S' := by grind
    clear S_nonempty exists_in_S' S_subset_S'

    -- Find the path from x' to x
    simp [Digraph.IsConnectedSet] at S'_connected
    let ⟨p, p_is_path, p_support⟩ := S'_connected x' x'_in_S' x x_in_S'
    clear x_in_S' S'_connected x'_in_S'

    -- Find the boundary nodes
    let ⟨a, a_out_of_S, b, b_in_S, a_to_b, a_in_support, b_in_support⟩ :=
      (p.exists_boundary_edge S x'_out_of_S x_in_S)
    have b_to_a := G.symm a_to_b
    clear p p_is_path x_in_S x'_out_of_S p_support a_in_support b_in_support x x' S'

    -- Construct the bigger component
    --   S' := (insert a S)
    have rhs_exists : ∃ y ∈ S, G.Adj a y := ⟨b, ⟨b_in_S, a_to_b⟩⟩
    have lhs_exists : ∃ x ∈ S, G.Adj x a := ⟨b, ⟨b_in_S, b_to_a⟩⟩

    have S'_is_connected := (
      (G.insert_connectedSet S_is_connected a_out_of_S).mpr
        ⟨lhs_exists, rhs_exists⟩
    )
    have S'_isnt_connected := insert_not_connected a a_out_of_S
    trivial

def Digraph.IsReachableEquivalent
  (G H : Digraph V) : Prop :=
  ∀ u v : V, Nonempty (Walk G u v) ↔ Nonempty (Walk H u v)

def Digraph.components (G : Digraph V) : Set (Set V) :=
  {S | G.IsConnectedComponent S}

end VirtualTree
