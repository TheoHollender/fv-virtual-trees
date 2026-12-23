import VirtualTree.Graph.Basic
import Mathlib

/-!
# Walk

A walk from u to v is a sequence of vertices (u1, ..., uK)
such that u1 = u, uK = v, and such that for all i, there
is an edge from ui to u(i+1).
-/

set_option linter.style.emptyLine false
set_option linter.style.setOption false
set_option linter.flexible false

namespace VirtualTree

-- Inductive definition of a walk
inductive Walk (G : Digraph V) : V → V → Type _
  | nil (u : V) : Walk G u u
  | cons {u v w : V} (h : G.Adj u v) (p : Walk G v w) : Walk G u w

-- The support of a walk is defined as the sequence
--   (u1, ..., uK) of the walk.
def Walk.support {G : Digraph V} {u v : V} : Walk G u v → List V
  | .nil _ => [u]
  | .cons _ p => u :: p.support

-- A walk is a path if and only if the vertices in the
--   sequence have no duplicates.
def Walk.IsPath {G : Digraph V} {u v : V} (p : Walk G u v) : Prop :=
  p.support.Nodup

-- The length of the walk (u1, ..., uK) is (K - 1)
def Walk.length {G : Digraph V} {u v : V} : Walk G u v → ℕ
  | .nil _ => 0
  | .cons _ p => p.length + 1

-- Get the subwalk at index i
def Walk.subwalk {G : Digraph V} {u v : V} :
  (p : Walk G u v) → (n : Fin p.support.length) → Walk G p.support[n] v
  | .nil x, ⟨0, _⟩ =>
    .nil x
  | .nil _, ⟨_ + 1, h⟩ =>
    absurd h (by simp [Walk.support])
  | .cons e p, ⟨0, _⟩ => .cons e p
  | .cons _ p, ⟨k + 1, h⟩ =>
    p.subwalk ⟨k, Nat.lt_of_succ_lt_succ h⟩

-- The subwalk starting at index i has length L-i
theorem Walk.length_subwalk {G : Digraph V} {u v : V} :
    (p : Walk G u v) → (n : Fin p.support.length) → (p.subwalk n).length + n.val = p.length
  | .nil x, ⟨0, _⟩ => by
    simp [Walk.subwalk]
    rfl
  | .nil _, ⟨_ + 1, h⟩ =>
    absurd h (by simp [Walk.support])
  | .cons e p, ⟨0, _⟩ => by
    simp [Walk.subwalk]
    rfl
  | .cons _ p, ⟨k + 1, h⟩ => by
    have ih := p.length_subwalk ⟨k, Nat.lt_of_succ_lt_succ h⟩
    exact congrArg (· + 1) ih

-- A subwalk starting at index i has a subset of the support
--   of the original walk.
theorem Walk.support_subwalk {G : Digraph V} {u v : V}
  (p : Walk G u v) (n : Fin p.support.length)
    : ∀ x ∈ (p.subwalk n).support, x ∈ p.support := by
  induction p with
  | nil u =>
    match n with
    | ⟨0, _⟩ =>
      intro x hx
      simp [Walk.support, Walk.subwalk] at *
      grind
    | ⟨d + 1, hd⟩ =>
      simp [Walk.support, List.length] at hd
  | cons h p ih =>
    match n with
    | ⟨0, _⟩ =>
      intro x hx
      simp [Walk.support, Walk.subwalk] at *
      grind
    | ⟨d + 1, hd⟩ =>
      intro x hx
      have hd2 : d < p.support.length := by
        rw [Walk.support, List.length] at hd
        omega
      have hx2 : x ∈ (p.subwalk ⟨d, hd2⟩).support := by
        simp only [Fin.getElem_fin] at hx
        exact hx
      have hxp : x ∈ p.support := by
        exact ih ⟨d, hd2⟩ x hx2
      simp [Walk.support]
      grind

-- Concatenate two walks
def Walk.concat {G : Digraph V} {u v w : V} :
  (p : Walk G u v) → (q : Walk G v w) → Walk G u w
  | .nil x, q => q
  | .cons e p, q =>
    .cons e (Walk.concat p q)

-- Length of concatenation
theorem Walk.length_concat {G : Digraph V} {u v w : V}
  (p : Walk G u v) (q : Walk G v w) : (p.concat q).length = p.length + q.length := by
  induction p with
  | nil x =>
    simp [Walk.concat, Walk.length]
  | cons e p ih =>
    simp [Walk.concat, Walk.length]
    simp [ih]
    omega

-- Support of concatenation
theorem Walk.support_concat {G : Digraph V} {u v w : V}
  (p : Walk G u v) (q : Walk G v w) : (p.concat q).support = p.support ++ q.support.tail := by
  induction p with
  | nil x =>
    simp [Walk.concat, Walk.support]
    match q with
    | nil y => simp [Walk.support]
    | cons h p => simp [Walk.support]
  | cons h p ih =>
    simp [Walk.concat, Walk.support]
    exact ih q

-- Is path of concatenation
theorem Walk.isPath_concat {G : Digraph V} {u v w : V}
    (p : Walk G u v) (hp : p.IsPath)
    (q : Walk G v w) (hq : q.IsPath)
    (hsup : ∀ (x : V), x ∈ p.support → x ∈ q.support → x = v)
  : (p.concat q).IsPath := by
  simp [IsPath]
  rw [(Walk.support_concat p q)]

  -- Check the three cases
  --   Both in p.support => distinct by p.IsPath
  --   Both in q.support.tail => distinct by q.IsPath
  --   Remains to show when in both p.support and q.support.tail
  refine List.Nodup.append hp hq.tail ?_
  intro x hxp hxqt
  have hxq : x ∈ q.support := by
    match q with
    | nil u => simp [Walk.support] at hxqt
    | cons h p =>
      simp [Walk.support] at hxqt
      simp [Walk.support]
      exact Or.inr hxqt

  have hx : x = v := hsup x hxp hxq
  simp [Walk.IsPath] at hq
  match q with
    | nil u => simp [Walk.support] at hxqt
    | cons h p =>
      simp [Walk.support] at hq
      simp [Walk.support] at hxqt
      subst x
      let ⟨hxqf, _⟩ := hq
      trivial

-- Copy a walk, changing its starting vertex
def Walk.copy_start {G : Digraph V} {a b w : V} (q : Walk G a w) (h : a = b) : Walk G b w :=
  h ▸ q

-- Copy a walk, changing its ending vertex
def Walk.copy_end {G : Digraph V} {a b w : V} (q : Walk G w a) (h : a = b) : Walk G w b :=
  h ▸ q

-- A copy with starting vertex changed has the same length
theorem Walk.length_copy_start {G : Digraph V} {a b w : V} (q : Walk G a w) (h : a = b) :
    (q.copy_start h).length = q.length := by
  subst h; rfl

-- The support of a copy start is the same support
theorem Walk.support_copy_start {G : Digraph V} {a b w : V} (q : Walk G a w) (h : a = b) :
  (q.copy_start h).support = q.support := by
  subst h; simp [Walk.copy_start]

-- A copy with ending vertex has the same length
theorem Walk.length_copy_end {G : Digraph V} {a b w : V} (q : Walk G w a) (h : a = b) :
    (q.copy_end h).length = q.length := by
  subst h; rfl

-- The support of a copy end is the same support
theorem Walk.support_copy_end {G : Digraph V} {a b w : V} (q : Walk G w a) (h : a = b) :
  (q.copy_end h).support = q.support := by
  subst h; simp [Walk.copy_end]

-- Extract indices of duplicate nodes on path
theorem Walk.exists_duplicate {G : Digraph V} {u v : V} (p : Walk G u v)
    (hp : ¬ p.IsPath) : ∃ a b, p.support.get a = p.support.get b ∧ a < b := by
  -- Extract default indices from path
  unfold Walk.IsPath at hp
  rw [List.nodup_iff_injective_get, Function.not_injective_iff] at hp
  let ⟨a, b, heq, hne⟩ := hp
  -- Order indices such that a < b without loss of generalization
  wlog h_a_lt_b : a < b generalizing a b
  · classical
    rw [← Fin.not_le] at h_a_lt_b
    rw [Classical.not_not] at h_a_lt_b
    have h_b_le_a := Fin.lt_or_eq_of_le h_a_lt_b
    rcases h_b_le_a
    · rename_i h_b_lt_a
      exact this b a heq.symm hne.symm h_b_lt_a
    · rename_i h_b_eq_a
      rw [h_b_eq_a] at hne
      trivial
  · exact ⟨a, b, heq, h_a_lt_b⟩

-- For a given walk that isn't a path, there exists a shorter walk
theorem Walk.exists_shorter {G : Digraph V} {u v : V} (p : Walk G u v)
    (hp : ¬ p.IsPath) : ∃ q : Walk G u v, q.length < p.length ∧ ∀ x ∈ q.support, x ∈ p.support := by
  induction p with
  | nil u =>
    -- A walk of length 0 is always a path, so it is absurd
    simp [Walk.IsPath, Walk.support] at hp
  | cons h p ih =>
    rename_i u v w

    -- Extract indices of duplicates
    have ⟨a, b, heq, hlt⟩ := (cons h p).exists_duplicate hp

    match a with
    | ⟨d + 1, hd⟩ =>
      -- If the duplicates appear at a non zero position
      --   It must hold that p isn't a path.
      have subPath_isntPath : ¬ p.IsPath := by
        unfold Walk.IsPath
        rw [List.nodup_iff_injective_get, Function.not_injective_iff]

        let ⟨vb, hb⟩ := b
        have hvb_geq_one : vb ≥ 1 := by
          rw [← Fin.val_fin_lt] at hlt
          simp at hlt
          omega

        -- Use (a - 1, b - 1)
        refine ⟨⟨d, ?_⟩, ⟨⟨vb - 1, ?_⟩, ⟨?_, ?_⟩⟩⟩
        · simp [Walk.support] at hd
          trivial
        · simp [Walk.support] at hb
          omega
        · simp [Walk.support] at heq
          simp [heq]
          obtain ⟨k, rfl⟩ : ∃ k, vb = k + 1 := ⟨vb - 1, by omega⟩
          simp
        · rw [← Fin.val_fin_lt] at hlt
          simp at hlt
          simp
          omega

      -- Obtain a subpath from v to w
      have ⟨subq, hsubq⟩ := ih subPath_isntPath
      -- Reconstruct a subpath from u to w
      let q := Walk.cons h subq

      refine ⟨q, ?_⟩
      constructor
      · -- Show that q.length < p.length
        unfold q

        simp [Walk.length, hsubq]
      · intro x hx
        simp only [q, Walk.support] at hx
        simp only [Walk.support]
        cases hx
        · grind
        · let ⟨hsubqlen, hsubqsup⟩ := hsubq
          rename_i hxs
          simp only [List.mem_cons]
          exact Or.inr (hsubqsup x hxs)

    | ⟨0, _⟩ =>
      simp only [Walk.support] at heq

      let heq' : u = (u :: p.support)[b] := heq

      let q := (cons h p).subwalk b
      let q' : Walk G u w := q.copy_start heq'.symm

      refine ⟨q', ?_⟩

      let hqlen := q.length_copy_start heq'.symm
      simp only [q', hqlen]

      let h_q_length : q.length + b = (cons h p).length := by
        unfold q
        simp [Walk.length_subwalk]

      constructor
      · omega
      · intro x hx
        have hxq : x ∈ q.support := by
          rw [← Walk.support_copy_start q heq'.symm]
          exact hx
        exact Walk.support_subwalk (cons h p) b x hxq

-- If there is a walk from u to v, then there exists
--   a path from u to v.
theorem Walk.exists_isPath {G : Digraph V} {u v : V} (p : Walk G u v)
  : ∃ (p' : Walk G u v), p'.IsPath ∧ ∀ x ∈ p'.support, x ∈ p.support
  := by
    generalize h_length : p.length = n
    -- Prove existence of path by strong induction
    --   over path length.
    induction n using Nat.strongRecOn generalizing p with
    | ind n ih =>
      by_cases hp : p.IsPath
      · -- If p is already a path, then trivial
        have hps : ∀ x ∈ p.support, x ∈ p.support := by
          intro x hx
          exact hx
        exact ⟨p, hp, hps⟩
      · -- If p isn't a path, then there exists a
        --   shorter path. Use strong induction on
        --   that shorter path.
        obtain ⟨q, hq, hqs⟩ := p.exists_shorter hp
        rw [h_length] at hq
        let ⟨r, hr, hrqs⟩ := ih q.length hq q rfl

        have hrs : ∀ x ∈ r.support, x ∈ p.support := by
          intro x hrx
          let hqx := hrqs x hrx
          exact hqs x hqx

        exact ⟨r, hr, hrs⟩

-- The starting node is part of the support of a walk
theorem Walk.start_in_support {G : Digraph V} {u v : V} (p : Walk G u v)
  : u ∈ p.support := by
  match p with
  | nil _ => simp [Walk.support]
  | cons _ _ => simp [Walk.support]

-- The ending node is part of the support of a walk
theorem Walk.end_in_support {G : Digraph V} {u v : V} (p : Walk G u v)
  : v ∈ p.support := by
  induction p with
  | nil x => simp [Walk.support]
  | cons h p ih =>
    rename_i u v w
    simp [Walk.support]
    grind

-- For a given walk such that the starting node isn't in a set and the ending
-- node is part of that set, then there exists an edge x y such that x
-- and y appear on the walk, and x isn't in the set and y is in the set.
theorem Walk.exists_boundary_edge {G : Digraph V} {u v : V} (p : Walk G u v)
  (S : Set V) (hu : u ∉ S) (hv : v ∈ S) :
  ∃ x ∉ S, ∃ y ∈ S, G.Adj x y ∧ x ∈ p.support ∧ y ∈ p.support := by
  induction p with
  | nil x => trivial
  | cons h p ih =>
    rename_i u v w
    by_cases h_v_in_S : v ∈ S
    · refine ⟨u, hu, v, h_v_in_S, h, ?_, ?_⟩
      · simp [Walk.support]
      · have v_in_psupport := Walk.start_in_support p
        simp [Walk.support]
        grind
    · let ⟨x, xnotS, y, yinS, xtoy, xins, yins⟩ := ih h_v_in_S hv
      refine ⟨x, xnotS, y, yinS, xtoy, ?_, ?_⟩
      · simp [Walk.support]
        grind
      · simp [Walk.support]
        grind

end VirtualTree
