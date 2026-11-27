module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.Real.Basic
import W380.Tree
import Mathlib.Tactic

/-!
# Written on the Wall II, Conjecture 380 — proof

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

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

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


/-! ### Facts about `setDist` and `setEcc` -/

lemma setDist_le {G : SimpleGraph V} {S : Set V} {v s : V} (hs : s ∈ S) :
    setDist G S v ≤ G.dist v s :=
  Nat.sInf_le ⟨s, hs, rfl⟩

lemma exists_dist_eq_setDist (G : SimpleGraph V) {S : Set V} (hS : S.Nonempty) (v : V) :
    ∃ s ∈ S, G.dist v s = setDist G S v := by
  obtain ⟨s, hs⟩ := hS
  have hne : {d | ∃ s ∈ S, G.dist v s = d}.Nonempty := ⟨G.dist v s, s, hs, rfl⟩
  exact Nat.sInf_mem hne

lemma setDist_le_setEcc (G : SimpleGraph V) (S : Set V) {v : V} (hv : v ∉ S) :
    setDist G S v ≤ setEcc G S := by
  have hbdd : BddAbove {d | ∃ v ∉ S, setDist G S v = d} := by
    apply Set.Finite.bddAbove
    apply (Set.finite_range (setDist G S)).subset
    rintro d ⟨w, -, rfl⟩
    exact ⟨w, rfl⟩
  exact le_csSup hbdd ⟨v, hv, rfl⟩

lemma setEcc_le (G : SimpleGraph V) (S : Set V) {k : ℕ} (h : ∀ v ∉ S, setDist G S v ≤ k) :
    setEcc G S ≤ k := by
  apply csSup_le'
  rintro d ⟨v, hv, rfl⟩
  exact h v hv

/-- **WOWII Conjecture 380.** For every tree `T` on `n > 2` vertices,
`γ_t(T) ≥ |D_even(T)| / (ecc(C) - 1)`, where `C` is the center of `T`. -/
theorem conjecture380 (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (hn : 2 < Fintype.card V) :
    ((evenDegreeVertices T).card : ℝ) / ((setEcc T T.center : ℝ) - 1) ≤
      totalDominationNumber T := by
  classical
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hc := hT.connected
  set e := setEcc T T.center with he_def
  set γ := totalDominationNumber T with hγ_def
  have hγ0 : (0 : ℝ) ≤ γ := Nat.cast_nonneg _
  by_cases he : e ≤ 1
  · have h1 : (e : ℝ) - 1 ≤ 0 := by
      have : (e : ℝ) ≤ 1 := by exact_mod_cast he
      linarith
    exact (div_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h1).trans hγ0
  push Not at he
  -- `T` is not a star: every support vertex has a non-leaf neighbour
  have H : ∀ s ℓ, T.Adj s ℓ → T.degree ℓ = 1 → ∃ x, T.Adj s x ∧ T.degree x ≠ 1 := by
    intro s ℓ _ _
    by_contra hno
    push Not at hno
    have hd := W380.dist_le_one_of_star hc hno
    have hsC : s ∈ T.center := by
      rw [mem_center_iff]
      apply le_antisymm _ radius_le_eccent
      have h1 : T.eccent s ≤ 1 := by
        rw [eccent_def]
        apply iSup_le
        intro v
        rw [← (hc s v).coe_dist_eq_edist]
        exact_mod_cast hd v
      have h2 : (1 : ℕ∞) ≤ T.radius :=
        Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr radius_ne_zero_of_nontrivial)
      exact h1.trans h2
    have : e ≤ 1 := by
      apply setEcc_le
      intro v _
      exact (setDist_le hsC).trans (by rw [dist_comm]; exact hd v)
    omega
  -- a minimum total dominating set without leaves
  have hU : ∀ v, ∃ u ∈ (Finset.univ : Finset V), T.Adj v u := fun v => by
    obtain ⟨u, hu⟩ := W380.exists_adj_of_connected hc v
    exact ⟨u, Finset.mem_univ _, hu⟩
  have hmem : γ ∈ {k | ∃ D : Finset V, D.card = k ∧ ∀ v, ∃ u ∈ D, T.Adj v u} :=
    Nat.sInf_mem ⟨_, Finset.univ, rfl, hU⟩
  obtain ⟨D₀, hD₀c, hD₀⟩ := hmem
  obtain ⟨D, hDc, hD, hDl⟩ := W380.exists_tds_no_leaf H _ D₀ rfl hD₀
  have hγD : γ ≤ D.card := Nat.sInf_le ⟨D, rfl, hD⟩
  have hDγ : D.card = γ := le_antisymm (hDc.trans hD₀c.le) hγD
  set I := Finset.univ.filter fun v => T.degree v ≠ 1 with hI
  have hEvI : (evenDegreeVertices T).card ≤ I.card := by
    apply Finset.card_le_card
    intro v hv
    simp only [evenDegreeVertices, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [hI, Finset.mem_filter, Finset.mem_univ, true_and]
    intro h
    rw [h] at hv
    exact absurd hv (by decide)
  -- the key inequality `|I| ≤ γ (e - 1)`, in the form `|I| + γ ≤ γ e`
  have key : I.card + γ ≤ γ * e := by
    rcases (show e = 2 ∨ 3 ≤ e by omega) with h2 | h3
    · have hcov : ∀ x, ∃ c ∈ T.center, T.dist x c ≤ 2 := by
        intro x
        by_cases hx : x ∈ T.center
        · exact ⟨x, hx, by simp⟩
        · obtain ⟨s, hs, hds⟩ := exists_dist_eq_setDist T center_nonempty x
          have := setDist_le_setEcc T T.center hx
          exact ⟨s, hs, by omega⟩
      have hsub : I ⊆ D := by
        intro u hu
        simp only [hI, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        have := W380.one_le_degree hc u
        exact W380.mem_of_cover_two hT T.center (fun c hc => hc) hcov D hD hDl u (by omega)
      have := Finset.card_le_card hsub
      rw [h2]
      omega
    · have hcb : I.card + 2 ≤ 2 * D.card := by
        convert W380.counting_bound hT hn D hD hDl using 3
      have : γ * 3 ≤ γ * e := Nat.mul_le_mul_left _ h3
      omega
  have hpos : (0 : ℝ) < (e : ℝ) - 1 := by
    have : (2 : ℝ) ≤ e := by exact_mod_cast he
    linarith
  rw [div_le_iff₀ hpos]
  have h1 : ((evenDegreeVertices T).card : ℝ) ≤ I.card := by exact_mod_cast hEvI
  have h2 : (I.card : ℝ) + γ ≤ γ * e := by exact_mod_cast key
  nlinarith

end WrittenOnTheWallII.GraphConjecture380
