module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.Real.Basic

/-!
# Written on the Wall II, Conjecture 380

**Verbatim statement (WOWII #380, status O, Feb. 18, 2009):**
> If T is a tree on n>2 vertices, then γ_T(T) ≥ |D_even(T)|/(ecc(C) - 1), where C is the center
> of T and D_even(T) is the set of vertices whose degree is an even number.

**Source:** E. DeLaViña, *Written on the Wall II (Conjectures of Graffiti.pc)*,
http://cms.uhd.edu/faculty/delavinae/research/wowII/all.html (conjecture 380).

Definitions, following the WOWII glossary (the conjecture's row links definitions 94 and 52):
* `γ_T(T)` (definition 94, "total domination number"): the least size of a set `D` of vertices
  such that every vertex is adjacent to a vertex of `D`.
* the center `C` (definition 64): the set of vertices of minimum eccentricity; here Mathlib's
  `SimpleGraph.center`.
* `ecc(S)` (definition 52, "eccentricity of a set of vertices"): "By the distance from a vertex, v,
  to a set we mean the smallest distance from v to any of the vertices of S. Then ecc(S) is the
  maximum of distances from vertices of V-S to the set S."
* `D_even(T)`: the set of vertices of even degree.

When `ecc(C) ≤ 1` the denominator `ecc(C) - 1` is `0` or negative (this happens exactly for stars
and double stars); then the right-hand side is `0` (Lean's convention `x / 0 = 0`) or negative, so the
statement is trivially true there. The substantive content is the case `ecc(C) ≥ 2`.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture380

open SimpleGraph Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The total domination number `γ_t(G)`: the least size of a set `D` such that every vertex is
adjacent to some vertex of `D` (and `0` if no such set exists). -/
noncomputable def totalDominationNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ D : Finset V, D.card = k ∧ ∀ v, ∃ u ∈ D, G.Adj v u}

/-- The distance from a vertex `v` to a set `S`: the smallest `dist v s` with `s ∈ S`. -/
noncomputable def setDist (G : SimpleGraph V) (S : Set V) (v : V) : ℕ :=
  sInf {d | ∃ s ∈ S, G.dist v s = d}

/-- WOWII definition 52: the eccentricity of a set `S`, the maximum of the distances from the
vertices outside `S` to the set `S`. -/
noncomputable def setEcc (G : SimpleGraph V) (S : Set V) : ℕ :=
  sSup {d | ∃ v ∉ S, setDist G S v = d}

/-- The set `D_even` of vertices of even degree. -/
def evenDegreeVertices (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  univ.filter fun v => Even (G.degree v)

/-- **WOWII Conjecture 380.** For every tree `T` on `n > 2` vertices,
`γ_t(T) ≥ |D_even(T)| / (ecc(C) - 1)`, where `C` is the center of `T`. -/
theorem conjecture380 (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (hn : 2 < Fintype.card V) :
    ((evenDegreeVertices T).card : ℝ) / ((setEcc T T.center : ℝ) - 1) ≤
      totalDominationNumber T := by
  sorry

end WrittenOnTheWallII.GraphConjecture380
