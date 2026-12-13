/-!
# Defining Colorability

For this project, we assume that all graphs are simple graphs.
However, for undirected multigraphs, these colorability results should still
apply (as long as they are loopless), although they are not proven separately
for multigraphs.

A k-colorable graph (also known as k-vertex colorable) $G$ is a graph that can
be colored with at most $k$ colors, such that every edge has ends of different
colors. The least possible value of $k$ is known as the chromatic number of $G$,
represented as $χ(G)$. For example, the following graph $P_3$ has chromatic
number 2, since we need at least two colors to satisfy colorability.
O----O----O

Source: Princeton MATH 375 / COS 342 Spring 2025 LECTURE NOTES 13: #17. Vertex-Colorings
-/

namespace colorability

/-!
# Defining a Graph in Lean

I used the SimpleGraph implementation in Lean's Matlib library as a reference
and starting point. However, I will be trying to implement as much of the
structure as possible from scratch.

A simple graph requires three things: An adjacency list to keep track of edges
between vertices (and counting each connection exactly once), undirectedness
(if A and B are adjacent so are B and A), and no loops (so a vertex cannot be
adjacent to itself). I used the structure type since that is what Mathlib's
SimpleGraph does.

Sources:
https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/SimpleGraph/Basic.html
https://lean-lang.org/functional_programming_in_lean/Getting-to-Know-Lean/Structures/
-/
structure SimpleGraph (V : Type u) where
  Adj : V -> V -> Prop
  symm : ∀ {a b : V}, Adj a b -> Adj b a
  loopless : ∀ a, ¬Adj a a

-- Define colorability in Lean
def isKColorable {V : Type u} {G : SimpleGraph V} {}

-- Define $K_2$
