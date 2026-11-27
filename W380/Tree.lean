module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-!
# Auxiliary lemmas on trees, distances and total domination

These lemmas are used in `Solution.lean` to prove Written on the Wall II Conjecture 380.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace W380

open SimpleGraph Finset

variable {V : Type} {G : SimpleGraph V}

/-! ### Distances in trees -/

/-- In an acyclic graph every path is a shortest walk. -/
lemma length_eq_dist_of_isPath (hG : G.IsAcyclic) {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    p.length = G.dist u v := by
  obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
  have hqp : q.IsPath := q.isPath_of_length_eq_dist hq
  have h := (hG.subsingleton_path u v).elim ⟨p, hp⟩ ⟨q, hqp⟩
  have h2 : p = q := congrArg Subtype.val h
  rw [h2, hq]

/-- A walk through `w` is at least as long as the two distances through `w`. -/
lemma dist_add_dist_le_length [DecidableEq V] {u v w : V} (p : G.Walk u v)
    (hw : w ∈ p.support) : G.dist u w + G.dist w v ≤ p.length := by
  have h := congrArg Walk.length (p.take_spec hw)
  rw [Walk.length_append] at h
  have h1 := dist_le (p.takeUntil w hw)
  have h2 := dist_le (p.dropUntil w hw)
  omega

/-- In a tree, adjacent vertices are at different distances from any vertex. -/
lemma dist_ne_of_adj (hG : G.IsTree) {x y : V} (h : G.Adj x y) (z : V) :
    G.dist x z ≠ G.dist y z := by
  classical
  intro heq
  obtain ⟨P, hP⟩ := hG.connected.exists_walk_length_eq_dist x z
  have hPp : P.IsPath := P.isPath_of_length_eq_dist hP
  by_cases hyP : y ∈ P.support
  · have := dist_add_dist_le_length P hyP
    rw [dist_eq_one_iff_adj.mpr h] at this
    omega
  · have hpath : (Walk.cons h.symm P).IsPath := by
      rw [Walk.cons_isPath_iff]
      exact ⟨hPp, hyP⟩
    have := length_eq_dist_of_isPath hG.isAcyclic hpath
    simp only [Walk.length_cons] at this
    omega

/-- In a tree, of two adjacent vertices exactly one is closer to any given vertex. -/
lemma dist_adj_cases (hG : G.IsTree) {x y : V} (h : G.Adj x y) (z : V) :
    G.dist y z = G.dist x z + 1 ∨ G.dist x z = G.dist y z + 1 := by
  have h1 : G.dist y z ≤ G.dist y x + G.dist x z := hG.connected.dist_triangle
  have h2 : G.dist x z ≤ G.dist x y + G.dist y z := hG.connected.dist_triangle
  have hxy : G.dist x y = 1 := dist_eq_one_iff_adj.mpr h
  have hyx : G.dist y x = 1 := dist_eq_one_iff_adj.mpr h.symm
  have hne := dist_ne_of_adj hG h z
  omega

/-- In a tree, a vertex has at most one neighbour that is closer to a given vertex. -/
lemma eq_of_closer (hG : G.IsTree) {u w₁ w₂ z : V} (h₁ : G.Adj u w₁) (h₂ : G.Adj u w₂)
    (d₁ : G.dist w₁ z + 1 = G.dist u z) (d₂ : G.dist w₂ z + 1 = G.dist u z) : w₁ = w₂ := by
  obtain ⟨P, hP⟩ := hG.connected.exists_walk_length_eq_dist w₁ z
  obtain ⟨Q, hQ⟩ := hG.connected.exists_walk_length_eq_dist w₂ z
  have hc₁ : (Walk.cons h₁ P).IsPath :=
    (Walk.cons h₁ P).isPath_of_length_eq_dist (by simp [hP, d₁])
  have hc₂ : (Walk.cons h₂ Q).IsPath :=
    (Walk.cons h₂ Q).isPath_of_length_eq_dist (by simp [hQ, d₂])
  have h := (hG.isAcyclic.subsingleton_path u z).elim ⟨_, hc₁⟩ ⟨_, hc₂⟩
  have h' := congrArg (fun p : G.Path u z => (p : G.Walk u z).snd) h
  simpa using h'

/-- If `b` is a neighbour of `a` closer to `z`, every other neighbour `c` of `a` is farther. -/
lemma farther (hG : G.IsTree) {a b c z : V} (hb : G.Adj a b) (hc : G.Adj a c) (hbc : b ≠ c)
    (hcl : G.dist b z + 1 = G.dist a z) : G.dist c z = G.dist a z + 1 := by
  rcases dist_adj_cases hG hc z with h | h
  · exact h
  · exact absurd (eq_of_closer hG hb hc hcl h.symm) hbc

/-! ### Degrees and leaves -/

variable [Fintype V] [DecidableRel G.Adj]

/-- A vertex of degree one has a unique neighbour. -/
lemma eq_of_degree_eq_one {v a b : V} (hv : G.degree v = 1) (ha : G.Adj v a) (hb : G.Adj v b) :
    a = b := by
  rw [← card_neighborFinset_eq_degree, Finset.card_eq_one] at hv
  obtain ⟨c, hc⟩ := hv
  have ha' : a ∈ G.neighborFinset v := (mem_neighborFinset _ _ _).mpr ha
  have hb' : b ∈ G.neighborFinset v := (mem_neighborFinset _ _ _).mpr hb
  rw [hc, Finset.mem_singleton] at ha' hb'
  rw [ha', hb']

/-- In a connected graph with at least two vertices every vertex has a neighbour. -/
lemma exists_adj_of_connected [Nontrivial V] (hc : G.Connected) (v : V) : ∃ u, G.Adj v u := by
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p⟩ := hc v w
  cases p with
  | nil => exact absurd rfl hw
  | cons h _ => exact ⟨_, h⟩

lemma one_le_degree [Nontrivial V] (hc : G.Connected) (v : V) : 1 ≤ G.degree v := by
  obtain ⟨u, hu⟩ := exists_adj_of_connected hc v
  rw [← card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨u, (mem_neighborFinset _ _ _).mpr hu⟩

/-- Two adjacent leaves form the whole of a connected graph. -/
lemma eq_or_eq_of_adj_leaves (hc : G.Connected) {a b : V} (ha : G.degree a = 1)
    (hb : G.degree b = 1) (hab : G.Adj a b) (v : V) : v = a ∨ v = b := by
  classical
  obtain ⟨p⟩ := hc a v
  have key : ∀ q : G.Walk a v, q.IsPath → v = a ∨ v = b := by
    intro q hq
    cases q with
    | nil => exact Or.inl rfl
    | cons h q' =>
      rename_i x
      have hx : x = b := eq_of_degree_eq_one ha h hab
      subst hx
      cases q' with
      | nil => exact Or.inr rfl
      | cons h' r =>
        rename_i y
        have hy : y = a := eq_of_degree_eq_one hb h' hab.symm
        subst hy
        rw [Walk.cons_isPath_iff] at hq
        exact absurd (by simp) hq.2
  exact key p.bypass p.bypass_isPath

/-- In a connected graph on at least three vertices, the neighbour of a leaf is not a leaf. -/
lemma degree_ne_one_of_adj_leaf (hc : G.Connected) (hn : 2 < Fintype.card V) {a b : V}
    (ha : G.degree a = 1) (hab : G.Adj a b) : G.degree b ≠ 1 := by
  classical
  intro hb
  have hsub : (Finset.univ : Finset V) ⊆ {a, b} := by
    intro v _
    rcases eq_or_eq_of_adj_leaves hc ha hb hab v with h | h <;> simp [h]
  have := Finset.card_le_card hsub
  rw [Finset.card_univ] at this
  have h2 := Finset.card_le_two (a := a) (b := b)
  omega

/-- If every neighbour of `s` is a leaf, every vertex is within distance one of `s`. -/
lemma dist_le_one_of_star (hc : G.Connected) {s : V} (hs : ∀ x, G.Adj s x → G.degree x = 1)
    (v : V) : G.dist s v ≤ 1 := by
  classical
  obtain ⟨p⟩ := hc s v
  have key : ∀ q : G.Walk s v, q.IsPath → G.dist s v ≤ 1 := by
    intro q hq
    cases q with
    | nil => simp
    | cons h q' =>
      rename_i x
      cases q' with
      | nil => exact (dist_eq_one_iff_adj.mpr h).le
      | cons h' r =>
        rename_i y
        have hy : y = s := eq_of_degree_eq_one (hs x h) h' h.symm
        subst hy
        rw [Walk.cons_isPath_iff] at hq
        exact absurd (by simp) hq.2
  exact key p.bypass p.bypass_isPath

/-! ### Total dominating sets without leaves -/

/-- If every support vertex has a non-leaf neighbour, any total dominating set can be replaced by
one that is no larger and contains no leaf. -/
lemma exists_tds_no_leaf [DecidableEq V]
    (H : ∀ s ℓ, G.Adj s ℓ → G.degree ℓ = 1 → ∃ x, G.Adj s x ∧ G.degree x ≠ 1) :
    ∀ (k : ℕ) (D : Finset V), (D.filter fun v => G.degree v = 1).card = k →
      (∀ v, ∃ u ∈ D, G.Adj v u) →
      ∃ D' : Finset V, D'.card ≤ D.card ∧ (∀ v, ∃ u ∈ D', G.Adj v u) ∧
        ∀ v ∈ D', G.degree v ≠ 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro D hk hD
    by_cases hleaf : ∃ ℓ ∈ D, G.degree ℓ = 1
    · obtain ⟨ℓ, hℓD, hℓ⟩ := hleaf
      obtain ⟨s, -, hℓs⟩ := hD ℓ
      obtain ⟨x, hsx, hx⟩ := H s ℓ hℓs.symm hℓ
      set D₂ := insert x (D.erase ℓ) with hD₂
      have hcard : D₂.card ≤ D.card := by
        calc D₂.card ≤ (D.erase ℓ).card + 1 := Finset.card_insert_le _ _
          _ = D.card := Finset.card_erase_add_one hℓD
      have hD₂tds : ∀ v, ∃ u ∈ D₂, G.Adj v u := by
        intro v
        obtain ⟨u, huD, hvu⟩ := hD v
        by_cases hu : u = ℓ
        · subst hu
          have hvs : v = s := eq_of_degree_eq_one hℓ hvu.symm hℓs
          subst hvs
          exact ⟨x, Finset.mem_insert_self _ _, hsx⟩
        · exact ⟨u, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hu, huD⟩), hvu⟩
      have hsub : (D₂.filter fun v => G.degree v = 1) ⊆
          (D.filter fun v => G.degree v = 1).erase ℓ := by
        intro y hy
        rw [Finset.mem_filter] at hy
        obtain ⟨hyD₂, hy1⟩ := hy
        rw [hD₂, Finset.mem_insert] at hyD₂
        rcases hyD₂ with rfl | hy'
        · exact absurd hy1 hx
        · rw [Finset.mem_erase] at hy' ⊢
          exact ⟨hy'.1, Finset.mem_filter.mpr ⟨hy'.2, hy1⟩⟩
      have hlt : (D₂.filter fun v => G.degree v = 1).card < k := by
        have h1 := Finset.card_le_card hsub
        have h2 : ℓ ∈ D.filter fun v => G.degree v = 1 := Finset.mem_filter.mpr ⟨hℓD, hℓ⟩
        have h3 := Finset.card_erase_of_mem h2
        have h4 : 0 < (D.filter fun v => G.degree v = 1).card := Finset.card_pos.mpr ⟨ℓ, h2⟩
        omega
      obtain ⟨D', h1, h2, h3⟩ := ih _ hlt D₂ rfl hD₂tds
      exact ⟨D', h1.trans hcard, h2, h3⟩
    · push Not at hleaf
      exact ⟨D, le_rfl, hD, hleaf⟩

/-! ### The counting bound -/

/-- Double counting of edges between two vertex sets. -/
lemma sum_card_inter_comm [DecidableEq V] (A B : Finset V) :
    ∑ a ∈ A, (G.neighborFinset a ∩ B).card = ∑ b ∈ B, (G.neighborFinset b ∩ A).card := by
  have h : ∀ (X : Finset V) (x : V),
      (G.neighborFinset x ∩ X).card = ∑ y ∈ X, if G.Adj x y then 1 else 0 := by
    intro X x
    rw [← Finset.card_filter]
    congr 1
    ext y
    simp [mem_neighborFinset, and_comm]
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  simp [G.adj_comm]

lemma card_inter_add_card_inter [DecidableEq V] (N A B : Finset V) (hAB : Disjoint A B) :
    (N ∩ A).card + (N ∩ B).card = (N ∩ (A ∪ B)).card := by
  rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint]
  exact Finset.disjoint_of_subset_left Finset.inter_subset_right
    (Finset.disjoint_of_subset_right Finset.inter_subset_right hAB)

/-- **Counting bound.** Let `T` be a tree on at least three vertices and `D` a total dominating set
containing no leaf. Then `|Int| + 2 ≤ 2|D|`, where `Int` is the set of non-leaves. -/
lemma counting_bound [DecidableEq V] (hT : G.IsTree) (hn : 2 < Fintype.card V) (D : Finset V)
    (hD : ∀ v, ∃ u ∈ D, G.Adj v u) (hDl : ∀ v ∈ D, G.degree v ≠ 1) :
    (Finset.univ.filter fun v => G.degree v ≠ 1).card + 2 ≤ 2 * D.card := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  set I := Finset.univ.filter fun v => G.degree v ≠ 1 with hI
  set L := Finset.univ.filter fun v => G.degree v = 1 with hL
  set N := fun v => G.neighborFinset v
  have hIL : Disjoint I L := by
    rw [Finset.disjoint_filter]; intro v _ h1 h2; exact h1 h2
  have hILu : I ∪ L = Finset.univ := by
    ext v; simp only [hI, hL, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]; tauto
  have hcardIL : I.card + L.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hIL, hILu, Finset.card_univ]
  -- degree sum
  have hsum : ∑ v, G.degree v + 2 = 2 * Fintype.card V := by
    rw [sum_degrees_eq_twice_card_edges, ← hT.card_edgeFinset]; ring
  have hsplit : ∑ v, G.degree v = ∑ v ∈ I, G.degree v + ∑ v ∈ L, G.degree v := by
    rw [← Finset.sum_union hIL, hILu]
  have hdegI : ∀ v, G.degree v = (N v ∩ I).card + (N v ∩ L).card := by
    intro v
    rw [card_inter_add_card_inter _ _ _ hIL, hILu, Finset.inter_univ]
    exact (card_neighborFinset_eq_degree G v).symm
  have hL1 : ∑ v ∈ L, G.degree v = L.card := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun v hv => ?_
    exact (Finset.mem_filter.mp hv).2
  have hLI : ∑ v ∈ L, (N v ∩ I).card = L.card := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv1 : G.degree v = 1 := (Finset.mem_filter.mp hv).2
    have hsubI : N v ⊆ I := by
      intro x hx
      have hx' : G.Adj v x := (mem_neighborFinset _ _ _).mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, degree_ne_one_of_adj_leaf hT.connected hn hv1 hx'⟩
    rw [Finset.inter_eq_left.mpr hsubI]
    exact (card_neighborFinset_eq_degree G v).trans hv1
  have hIL' : ∑ v ∈ I, (N v ∩ L).card = L.card := by
    rw [sum_card_inter_comm I L]; exact hLI
  have hII : ∑ v ∈ I, (N v ∩ I).card + 2 = 2 * I.card := by
    have h1 : ∑ v ∈ I, G.degree v = ∑ v ∈ I, (N v ∩ I).card + ∑ v ∈ I, (N v ∩ L).card := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => hdegI v
    omega
  -- split the internal vertices into D and U
  have hDI : D ⊆ I := fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDl v hv⟩
  set U := I \ D with hU
  have hDU : Disjoint D U := Finset.disjoint_sdiff
  have hDUI : D ∪ U = I := Finset.union_sdiff_of_subset hDI
  have hcardDU : D.card + U.card = I.card := by
    rw [← Finset.card_union_of_disjoint hDU, hDUI]
  have hsumI : ∑ v ∈ I, (N v ∩ I).card = ∑ v ∈ D, (N v ∩ I).card + ∑ v ∈ U, (N v ∩ I).card := by
    rw [← Finset.sum_union hDU, hDUI]
  have hsumD : ∑ v ∈ D, (N v ∩ I).card = ∑ v ∈ D, (N v ∩ D).card + ∑ v ∈ D, (N v ∩ U).card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [card_inter_add_card_inter _ _ _ hDU, hDUI]
  have hDUswap : ∑ v ∈ D, (N v ∩ U).card = ∑ v ∈ U, (N v ∩ D).card := sum_card_inter_comm D U
  -- lower bounds
  have hb1 : D.card ≤ ∑ v ∈ D, (N v ∩ D).card := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun v _ => ?_
    obtain ⟨u, huD, hvu⟩ := hD v
    exact Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hvu, huD⟩⟩
  have hb2 : U.card ≤ ∑ v ∈ U, (N v ∩ D).card := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun v _ => ?_
    obtain ⟨u, huD, hvu⟩ := hD v
    exact Finset.card_pos.mpr ⟨u, Finset.mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr hvu, huD⟩⟩
  have hb3 : 2 * U.card ≤ ∑ v ∈ U, (N v ∩ I).card := by
    rw [Finset.card_eq_sum_ones, Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [hU, Finset.mem_sdiff] at hv
    obtain ⟨hvI, hvD⟩ := hv
    have hv1 : G.degree v ≠ 1 := (Finset.mem_filter.mp hvI).2
    have hv2 : 2 ≤ G.degree v := by have := one_le_degree hT.connected v; omega
    by_contra hlt
    push Not at hlt
    have hLpos : 0 < (N v ∩ L).card := by have := hdegI v; omega
    obtain ⟨ℓ, hℓ⟩ := Finset.card_pos.mp hLpos
    rw [Finset.mem_inter] at hℓ
    have hvℓ : G.Adj v ℓ := (mem_neighborFinset _ _ _).mp hℓ.1
    have hℓ1 : G.degree ℓ = 1 := (Finset.mem_filter.mp hℓ.2).2
    obtain ⟨x, hxD, hℓx⟩ := hD ℓ
    have : x = v := eq_of_degree_eq_one hℓ1 hℓx hvℓ.symm
    exact hvD (this ▸ hxD)
  omega

/-! ### The case of eccentricity two -/

/-- Let `T` be a tree, `C` a set of vertices of eccentricity equal to the radius such that every
vertex is within distance two of `C`, and `D` a total dominating set with no leaf. Then every vertex
of degree at least two lies in `D`. -/
lemma mem_of_cover_two [DecidableEq V] (hT : G.IsTree) (C : Set V)
    (hC : ∀ c ∈ C, G.eccent c = G.radius) (hcov : ∀ x, ∃ c ∈ C, G.dist x c ≤ 2)
    (D : Finset V) (hD : ∀ v, ∃ u ∈ D, G.Adj v u) (hDl : ∀ v ∈ D, G.degree v ≠ 1)
    (u : V) (hu : 2 ≤ G.degree u) : u ∈ D := by
  by_contra huD
  have hc := hT.connected
  -- the neighbours of `u` are not leaves
  have hnl : ∀ w, G.Adj u w → G.degree w ≠ 1 := by
    intro w huw hw1
    obtain ⟨x, hxD, hwx⟩ := hD w
    have : x = u := eq_of_degree_eq_one hw1 hwx huw.symm
    exact huD (this ▸ hxD)
  -- two distinct neighbours
  rw [← card_neighborFinset_eq_degree] at hu
  obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ := Finset.one_lt_card.mp hu
  rw [mem_neighborFinset] at hw₁ hw₂
  -- extension of a neighbour by two more steps
  have ext : ∀ w, G.Adj u w → ∃ z y, G.Adj w z ∧ G.Adj z y ∧ z ≠ u ∧ y ≠ w := by
    intro w huw
    obtain ⟨z, hzD, hwz⟩ := hD w
    have hzu : z ≠ u := fun h => huD (h ▸ hzD)
    have hz2 : 1 < (G.neighborFinset z).card := by
      rw [card_neighborFinset_eq_degree]
      haveI : Nontrivial V := ⟨⟨u, w, huw.ne⟩⟩
      have := one_le_degree hc z
      have := hDl z hzD
      omega
    obtain ⟨y, hy, hyw⟩ := Finset.exists_mem_ne hz2 w
    exact ⟨z, y, hwz, (mem_neighborFinset _ _ _).mp hy, hzu, hyw⟩
  -- a farthest vertex from `u`
  obtain ⟨v₀, hv₀⟩ := exists_edist_eq_eccent_of_finite (G := G) u
  -- a neighbour of `u` farther from `v₀`
  have hw : ∃ w, G.Adj u w ∧ G.dist w v₀ = G.dist u v₀ + 1 := by
    rcases dist_adj_cases hT hw₁ v₀ with h | h
    · exact ⟨w₁, hw₁, h⟩
    · exact ⟨w₂, hw₂, farther hT hw₁ hw₂ hw12 h.symm⟩
  obtain ⟨w, huw, hwd⟩ := hw
  obtain ⟨z, y, hwz, hzy, hzu, hyw⟩ := ext w huw
  have hzd : G.dist z v₀ = G.dist w v₀ + 1 := farther hT huw.symm hwz hzu.symm hwd.symm
  have hyd : G.dist y v₀ = G.dist z v₀ + 1 := farther hT hwz.symm hzy hyw.symm hzd.symm
  obtain ⟨c, hcC, hyc⟩ := hcov y
  have htri : G.dist y v₀ ≤ G.dist y c + G.dist c v₀ := hc.dist_triangle
  have hcv : G.dist c v₀ ≤ G.dist u v₀ := by
    have h1 : G.edist c v₀ ≤ G.eccent c := edist_le_eccent
    have h2 : G.radius ≤ G.eccent u := radius_le_eccent
    rw [hC c hcC] at h1
    have h3 : G.edist c v₀ ≤ G.edist u v₀ := h1.trans (h2.trans hv₀.symm.le)
    rw [← (hc c v₀).coe_dist_eq_edist, ← (hc u v₀).coe_dist_eq_edist] at h3
    exact_mod_cast h3
  omega

end W380
