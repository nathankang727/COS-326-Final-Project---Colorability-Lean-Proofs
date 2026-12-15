namespace colorability

/-!
# What is Colorability?

For this project, we assume that all graphs are simple graphs.
However, for undirected multigraphs, these colorability results should still
apply (as long as they are loopless), although they are not proven separately
for multigraphs.

A k-colorable graph (also known as k-vertex colorable) G is a graph that can
be colored with at most k colors, such that every edge has ends of different
colors. The least possible value of k is known as the chromatic number of G,
represented as χ(G). For example, the following graph P₃ has chromatic
number 2, since we need at least two colors to satisfy colorability.
O----O----O

Sources:
* Princeton MATH 375 / COS 342 Spring 2025 LECTURE NOTES 13: #17. Vertex-Colorings
-/

/-!
# Defining a Simple Graph in Lean

I used the SimpleGraph implementation in Lean's Matlib library as a reference
and starting point. However, I will be trying to implement as much of the
structure as possible from scratch.

A simple graph requires three things: An adjacency list to keep track of edges
between vertices (and counting each connection exactly once), undirectedness
(if A and B are adjacent so are B and A), and no loops (so a vertex cannot be
adjacent to itself). I used the structure type since that is what Mathlib's
SimpleGraph does.

Sources:
* https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/SimpleGraph/Basic.html
* https://lean-lang.org/functional_programming_in_lean/Getting-to-Know-Lean/Structures/
-/
structure SimpleGraph (V : Type u) where
  Adj : V -> V -> Prop
  symm : ∀ {a b : V}, Adj a b -> Adj b a
  loopless : ∀ a, ¬Adj a a

/-!
# Defining colorability in Lean

The next step is to define coloring and colorability in Lean. I took some
inspiration from the Mathlib library for this part too, but the implementations
may be different as I will not need all of the Matlib functionality, so it'll be
more tailored to the goals of this project.

First, we will define coloring and colorable. A coloring is essentially a map
of vertices to colors, such that no edge has ends of the same color.
Colorability (typically expressed as k-colorable) is a notion of whether a
graph can be colored in k colors. Both definitions are defined below.

Since we need these to be logical expressions, we can write them as follows:

-Coloring(G, α) = {c: V → α | ∀u,w ∈ V, (u, w) ∈ E(G) → c(u) ≠ c(w)}
In plain English, c is a function from vertices to colors such that for all
pairs of vertices (u, w), an edge between u and w implies different colors for u
and w.

-k-colorable: ∃ c : Coloring G (Fin k)
In plain English, there exists a coloring using the natural numbers strictly
less than k. I decided to use natural numbers for coloring because they're easy
to work with and seem to be well-supported in Lean.

Sources:
* https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/SimpleGraph/Coloring/Vertex.html
* https://lean-lang.org/doc/reference/latest/Basic-Types/Subtypes/
* https://lean-lang.org/doc/reference/latest/Terms/Functions/
* https://lean-lang.org/doc/reference/latest/Basic-Types/Finite-Natural-Numbers/
-/
def Coloring {V : Type u} (G : SimpleGraph V) (α : Type v) :=
  {c : V → α // ∀ ⦃u w : V⦄, G.Adj u w → c u ≠ c w}

def Colorable {V : Type u} (G : SimpleGraph V) (k : Nat) : Prop :=
  ∃ _ : Coloring G (Fin k), True

/-!
# Defining complete graphs in Lean
A complete graph is a graph where there is an edge between every pair of
vertices. We can then use this to define complete graphs of n vertices,
represented as Kₙ (e.g. K₄ is the complete graph of 4 vertices).

Sources:
* https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/SimpleGraph/Basic.html
* https://lean-lang.org/doc/reference/latest/Basic-Propositions/Propositional-Equality/
-/
def CompleteGraph (V : Type u) : SimpleGraph V :=
-- Need to have an Adj function & proofs of symm and loopless
  {
    Adj := fun a b => a ≠ b   -- always return true if a and b are different
    symm := by
      intro a b h
      intro hba               -- assume b = a
      apply h                 -- a ≠ b
      exact Eq.symm hba       --contradiction
    loopless := by
      intro a h
      apply h
      rfl
  }
def K2 := CompleteGraph (Fin 2)
def K4 := CompleteGraph (Fin 4)
def K37 := CompleteGraph (Fin 37)
def K66 := CompleteGraph (Fin 66)

/-!
# Basic Theorems about Colorability
Now that we have our basic definitions set up, we would like to prove some basic
theorems about colorability.

We will list some below (these will also be proven (or at least attempted)
in order in the Lean code):
· If G is k-colorable, it is also (k + 1)-colorable (and k + 2, k + 3, etc.).
· Kₙ is n-colorable.
· Kₙ is NOT (n - 1)-colorable, assuming n > 0.
· All graphs with maximum degree d are (d + 1)-colorable.
-/
-- If G is k-colorable, it is also (k + 1)-colorable (and k + 2, k + 3, etc.).
-- Sources:
-- * https://lean-lang.org/doc/reference/latest/Basic-Types/Finite-Natural-Numbers/
-- * https://lean-lang.org/theorem_proving_in_lean4/Quantifiers-and-Equality/
theorem colorability_extension {V : Type u} (G : SimpleGraph V) (k : Nat) :
    Colorable G k → Colorable G (k + 1) := by
  intro h
  obtain ⟨C, hC⟩ := h       -- ∃ elim from COS326Tactics.lean

  -- We can reuse the same coloring, but expand the bounds of Fin to include 1
  -- more color that is unused. We can also split C into C.1 (coloring) and
  -- C.2 (proof C.1 is valid). C.2 is just true because C.1 was already valid.
  refine ⟨⟨fun v => Fin.castSucc (C.1 v), ?_⟩, True.intro⟩
  -- Need to prove that for all edges no ends are the same color.
  intro u w huw heq
  apply C.2 huw             -- coloring of u ≠ coloring of w
  change (C.val u).castSucc = (C.val w).castSucc at heq   -- rewrite heq
  -- This was suggested by apply? and seems to combine several things:
  -- Fin.castSucc is injective, so if outputs are equal then input is equal
  -- Modus ponens from heq
  exact Fin.castSucc_inj.mp heq

-- Kₙ is n-colorable.
-- Big Picture: the vertices are elements of Fin n, so just give each vertex its
-- own value.
theorem complete_graph_n_colorable (n : Nat) :
    Colorable (CompleteGraph (Fin n)) n := by
  refine ⟨⟨fun v => v, ?_⟩, True.intro⟩
  intro u w huw heq
  exact huw heq

-- Kₙ is NOT (n - 1)-colorable, assuming n > 0.
-- Big Picture: Prove that underlying Adj function in CompleteGraph is injective
-- Then, pigeonhole principle shows that mapping from n to n - 1 without overlap
-- is impossible. (shown in separate theorem)
-- Sources:
-- * https://lean-lang.org/doc/reference/latest/The-Type-System/Functions/
-- theorem pigeonhole_principle (n : Nat) :
--     ¬ ∃ f : Fin (n + 1) → Fin n, Function.Injective f := by
--   induction n with
--   | zero =>
--   | succ k ih =>
--   sorry
-- I was not able to prove the pigeonhole_principle as shown above, so I
-- incorporated it as a hypothesis in the theorem below.
theorem complete_graph_not_less_n_colorable (n : Nat)
    (hpp : ¬ ∃ f : Fin n → Fin (n - 1), Function.Injective f):
    ¬ Colorable (CompleteGraph (Fin n)) (n - 1) := by
  intro h
  obtain ⟨C, hC⟩ := h
  -- Proof that Adj is injective for CompleteGraph
  have hinj : Function.Injective C.1 := by
    intro u w huw
    -- Split based on u = w, u = w is trivial, u ≠ w is shown by using C.2
    -- (proof given Coloring is valid) and getting contradiction from h and huw
    by_cases h : u = w
    · exact h
    · exact False.elim (C.2 h huw)
  -- Now show that injection from Fin n to Fin (n - 1) is impossible, a.k.a.
  -- Pigeonhole Principle!
  exact hpp ⟨C.1, hinj⟩

-- All graphs with maximum degree d are (d + 1)-colorable.
-- We observe that for this theorem, we need to define some notion of MaxDegree
-- in Lean. Since adjacencies are defined as a function, I think it would make
-- sense to also think about this in terms of functions.
-- In order for a graph to have maximum degree d, we can say that the set of
-- neighbors for every vertex can be injected into the set Fin d.
-- This means we have to define neighbors in Lean. To do this, I used Lean's
-- subtypes, so Neighbors is a subtype of V. This is because sets are apparently
-- not in base Lean, so this is a workaround.
-- Sources:
-- * https://lean-lang.org/doc/reference/latest/Basic-Types/Subtypes/
--
def Neighbors {V : Type u} (G : SimpleGraph V) (u : V) :=
  {w : V // G.Adj u w}
def MaxDegree {V : Type u} (G : SimpleGraph V) (d : Nat) : Prop :=
  ∀ v : V, ∃ f : Neighbors G v → Fin d, Function.Injective f

-- I wasn't able to prove this theorem. Please see report for details behind my
-- thought process for this theorem.
-- theorem all_graphs_d_plus_1_colorable {V : Type u} (G : SimpleGraph V)
--     (d : Nat) (hd : MaxDegree G d) : Colorable G (d + 1) := by
--   induction d with
--   | zero =>
--     refine ⟨⟨fun _ => 0, ?_⟩, True.intro⟩
--     intro u w huw heq
--   | succ k ih =>


/-!
# Why I cannot prove the six-color theorem in Lean (yet).

The last theorem we will prove for this project is the six-color theorem. This
states that for any (finite) planar graph, we can color the graph with at most 6
colors. Note that there are better bounds achieved (namely the 5 and 4 color
theorems which improve the bounds to 5 and 4 colors, respectively), but since
those are more difficult to prove (even without Lean), I will focus on the
simpler case of the six-color theorem.

For reference, a planar graph is a graph that can be drawn in the plane (i.e.,
flat on a sheet of paper in 2D) such that no two edges intersect each other. Due
to time constraints for this project, I do not believe I will have time to
construct definitions for planarity in Lean, since generalizing them requires
defining minor graphs (namely Kuratowski's theorem, which states that a graph
is planar if and only if it has no K_5 or K_{3, 3} minors).

My first workaround was to assume some theorems regarding planar graphs as
hypotheses (similar to the pigeonhole principle in proving
complete_graph_not_less_n_colorable), and use those to prove the six-color
theorem, instead of building everything from scratch. Namely, we will assume
these proven results:
1. If G is a simple, finite, and planar graph with |V(G)| ≥ 3, then
|E(G)| ≤ 3|V(G)| - 6.
2. Handshaking lemma: For any graph G, the sum of the degrees is twice the
number of edges.

Sources:
Princeton MATH 375 / COS 342 Spring 2025 LECTURE NOTES 9: #13. Planar Graphs
Princeton MATH 375 / COS 342 Spring 2025 LECTURE NOTES 10: #14. Kuratowski's Theorem
Princeton MATH 375 / COS 342 Spring 2025 LECTURE NOTES 13: #17. Vertex-Colorings

However, I observed that because the six-color theorem requires deleting
edges as part of the proof (please see appendix of the report for proof), this
would be tricky to implement in Lean (or at least in base Lean). Since the proof
needs to assume the graph is finite, we need some kind of finite type. The
problem is that none of the finite types in Lean match our criteria:
* Fin (for natural numbers): This works up until deleting vertices, since we
need to delete an *arbitrary* vertex. So if I have {0, 1, 2} and delete 1,
the new set {0, 2} is not the same as Fin 2, which is {0, 1}. This could be
resolved by doing a remap each time I delete a vertex or add a vertex or some
kind of equivalence, but would be complicated to keep track of.
* Lists: Lists allow duplicates, so this would also be difficult since each
vertex must be distinct. We would need theorems proving that each element
of a list is distinct and that certain operations preserve the uniqueness of
elements.

Please see the report for further details/thoughts. Thank you for
reading this project up until this point!
-/
-- theorem six_color_theorem {V : Type u} (G : SimpleGraph V): Colorable G 6 := by
