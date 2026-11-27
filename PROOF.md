# Written on the Wall II, Conjecture 380 — proof

**Conjecture 380** (Graffiti.pc, E. DeLaViña, *Written on the Wall II*, 18 Feb 2009, status O):

> If T is a tree on n > 2 vertices, then γ_t(T) ≥ |D_even(T)| / (ecc(C) − 1), where C is the centre of T and D_even(T) is the set of vertices of even degree.

## Definitions (from the WOWII glossary)

- **γ_t (definition 94):** the total domination number, the least size of a set D such that every vertex has a neighbour in D.
- **C, the centre (definition 64):** the set of vertices of minimum eccentricity. Its common eccentricity is the radius `rad`.
- **ecc(S) (definition 52):** the maximum, over vertices v ∉ S, of dist(v, S) = min_{s∈S} dist(v, s). Write e := ecc(C).
- **Leaves and internal vertices:** a leaf has degree 1, and a support is a vertex adjacent to a leaf. Let L be the number of leaves and I = n − L the number of internal vertices.

When e = 1, the right-hand side has denominator 0 and the statement is degenerate. These are exactly the stars and the double stars. With the usual convention x/0 = 0, it holds trivially. The case e = 0 cannot occur for n ≥ 3.

## Theorem

Let T be a tree on n ≥ 3 vertices with e = ecc(C) ≥ 2. Then γ_t(T)·(e − 1) ≥ I ≥ |D_even(T)|. In particular, Conjecture 380 holds.

The inequality |D_even| ≤ I is immediate: every vertex of even degree has degree at least 2, so it is internal.

## Lemma 1 (a total dominating set with no leaves)

Suppose T has n ≥ 3 vertices and is not a star. Then T has a minimum total dominating set containing no leaf.

**Proof.** Let D be a minimum total dominating set and let ℓ ∈ D be a leaf with support s.

1. The leaf ℓ must be dominated by its only neighbour, so s ∈ D.
2. Because T is not a star, s has a neighbour x that is not a leaf.
3. Put D′ = (D − ℓ) ∪ {x}. Only s could have been dominated by ℓ alone, and s is now dominated by x. So D′ is a total dominating set with |D′| ≤ |D|, and it contains fewer leaves than D.
4. Repeat until no leaf remains. ∎

**Remark.** If e ≥ 2 then T is not a star, since a star has e = 1.

## Lemma 2 (supports)

Every support lies in every total dominating set, because its leaf has no other neighbour.

## Lemma 3 (2γ_t ≥ I + 2)

Let T be a tree that is not a star, with n ≥ 3. Then 2γ_t(T) ≥ I + 2.

This is the Chellali–Haynes bound; here is a short self-contained proof.

**Setup.** Let D be a minimum total dominating set with no leaves (Lemma 1), so D consists of internal vertices. Let U be the set of internal vertices not in D, and m = |U|, so I = |D| + m. Write deg_X(v) for the number of neighbours of v in X, and let Int be the set of internal vertices.

**Step 1: degrees among internal vertices.** T has n − 1 edges. Each leaf lies on exactly one edge, and no edge joins two leaves (n ≥ 3, T connected). So exactly L edges meet a leaf, and the remaining I − 1 edges join two internal vertices. Hence

   Σ_{v internal} deg_Int(v) = 2(I − 1).

**Step 2: split the sum.** Split it over D and U. For v ∈ D, deg_Int(v) = deg_D(v) + deg_U(v). By double counting the D–U edges,

   Σ_{v∈D} deg_U(v) = Σ_{u∈U} deg_D(u).

**Step 3: three lower bounds.**
- **(a)** Each v ∈ D has a neighbour in D, because D is total. So Σ_{v∈D} deg_D(v) ≥ |D|.
- **(b)** Each u ∈ U has a neighbour in D. So Σ_{u∈U} deg_D(u) ≥ m.
- **(c)** Each u ∈ U has at least 2 internal neighbours. Otherwise u, which has degree at least 2, would be adjacent to a leaf. Then u would be a support, and by Lemma 2 it would lie in D. So Σ_{u∈U} deg_Int(u) ≥ 2m.

**Step 4: combine.**

   2(I − 1) = Σ_{v∈D} deg_D(v) + Σ_{u∈U} deg_D(u) + Σ_{u∈U} deg_Int(u) ≥ |D| + m + 2m.

Since I = |D| + m, this gives 2|D| + 2m − 2 ≥ |D| + 3m, that is |D| ≥ m + 2. Therefore 2γ_t = 2|D| ≥ |D| + m + 2 = I + 2. ∎

## Lemma 4 (gate property of trees)

In a tree, suppose u lies on the geodesic between a and b, that is, d(a,u) + d(u,b) = d(a,b). Then every vertex v satisfies

   d(a,v) = d(a,u) + d(u,v)  or  d(b,v) = d(b,u) + d(u,v).

**Proof.** Let P be the unique a–b path. It passes through u. Let Q be the unique v–u path, and let x be the first vertex of Q that lies on P. The v–x part of Q meets P only at x.

- **x lies on the a–u part of P.** Then x ≠ u forces the following: the path consisting of v–x along Q, then x–u along P, is the unique v–u path, so it equals Q. Hence the v–b path (v–x, then x–u–b along P) passes through u, and d(b,v) = d(b,u) + d(u,v).
- **x lies on the u–b part of P.** Symmetrically, d(a,v) = d(a,u) + d(u,v).
- **x = u.** Both conclusions hold. ∎

## Lemma 5 (case e = 2)

Let T be a tree with n ≥ 3 and e = 2. Then every internal vertex lies in every minimum total dominating set without leaves. Hence γ_t ≥ I.

**Proof.** Let D be a minimum total dominating set without leaves (T is not a star). Suppose for contradiction that some internal vertex u is not in D.

1. **u has two internal neighbours.** By Lemma 2, u is not a support. Being internal, u has two neighbours w₁ ≠ w₂, and neither is a leaf.
2. **Find z_i and y_i.** Fix i ∈ {1, 2}.
   - w_i needs a neighbour in D. That neighbour is not u, since u ∉ D. Call it z_i.
   - z_i ∈ D, so z_i is not a leaf. Hence z_i has a neighbour y_i ≠ w_i.
   - Moreover y_i ≠ u, since otherwise u, w_i, z_i would form a triangle.
3. **The long path.** The walk y₁ z₁ w₁ u w₂ z₂ y₂ is a path, since all seven vertices are distinct in a tree. It is therefore the unique y₁–y₂ path. So d(y₁, u) = d(u, y₂) = 3 and u lies on the y₁–y₂ geodesic.
4. **Nearby centres.** Because e = 2, there are centres c₁, c₂ with d(c_i, y_i) ≤ 2.
5. **Bound every distance from u.** Let v be any vertex. By Lemma 4, there is some i with d(y_i, v) = 3 + d(u, v). Hence

   d(u, v) = d(y_i, v) − 3 ≤ d(c_i, v) + 2 − 3 ≤ rad − 1.

6. **Contradiction.** So ecc(u) ≤ rad − 1, which contradicts rad being the minimum eccentricity. ∎

## Proof of the Theorem

Let T be a tree with n ≥ 3 and e ≥ 2.

- **If e = 2:** by Lemma 5, γ_t·(e − 1) = γ_t ≥ I.
- **If e ≥ 3:** by Lemma 3, γ_t·(e − 1) ≥ 2γ_t ≥ I + 2 > I.

In both cases γ_t ≥ I / (e − 1) ≥ |D_even| / (e − 1). ∎

## Remarks

- **Other reading of ecc(C).** If ecc(C) is read as the radius instead, the same argument goes through:
  - rad ≥ 3: use Lemma 3;
  - rad = 2: a single vertex c of eccentricity 2 plays the role of the centre, and Lemma 5's argument (or a direct check) gives γ_t ≥ I.
  - The double stars, where rad = 2 but e = 1, satisfy γ_t = 2 = I.
- **Sharpness.** The bound is sharp, for example for P₅, P₆, and the spiders with legs of length 2 and even central degree.
- **Computer check.** The stronger statement γ_t·(e − 1) ≥ I was checked on all 205,002 trees with at most 18 vertices.
