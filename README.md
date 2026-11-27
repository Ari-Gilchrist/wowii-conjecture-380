# Written on the Wall II, Conjecture 380, in Lean 4

**Conjecture 380** is a conjecture of the computer program Graffiti.pc, listed in E. DeLaViña's *Written on the Wall II* (18 February 2009, status O):

> If T is a tree on n > 2 vertices, then γ_t(T) ≥ |D_even(T)| / (ecc(C) − 1), where C is the centre of T and D_even(T) is the set of vertices of even degree.

The definitions follow the WOWII glossary:
- **γ_t** (definition 94): the total domination number.
- **C** (definition 64): the centre, the set of vertices of minimum eccentricity.
- **ecc(S)** (definition 52): the maximum, over vertices v ∉ S, of the distance from v to S.

This repository proves the conjecture in Lean 4 with Mathlib (v4.36.0). The proof has no `sorry` and uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Files

- `Challenge.lean`: the definitions and the statement `WrittenOnTheWallII.GraphConjecture380.conjecture380`, with the proof deliberately omitted (Palomar's challenge format). The proof is in `Solution.lean`.
- `Solution.lean`: the proof, which elaborates to the identical statement.
- `W380/Tree.lean`: general lemmas about trees.
- `PROOF.md`: the informal proof.

Build with `lake build`.

## Proof outline

Let I be the number of non-leaves and e = ecc(C).

- **e ≤ 1** (stars and double stars): the denominator e − 1 is zero or negative, so the right-hand side is 0 or negative and the bound holds trivially.
- **e ≥ 2:** the proof shows γ_t·(e − 1) ≥ I. This suffices, since every vertex of even degree is a non-leaf.
  1. Some minimum total dominating set D contains no leaves. Such a set exists because, when e ≥ 2, the tree is not a star.
  2. **Counting bound (case e ≥ 3):** double counting the edges between non-leaves gives 2|D| ≥ I + 2. This is the Chellali–Haynes bound, γ_t ≥ (n − L + 2)/2. So γ_t·(e − 1) ≥ 2γ_t > I.
  3. **Case e = 2:** every vertex is within distance 2 of the centre. Suppose some non-leaf u were outside D. Then a path u w z y with d(y, v) = d(u, v) + 3 can be built towards any vertex v. Applied to the vertex v farthest from u, this would give u an eccentricity smaller than the radius, which is impossible. So D contains every non-leaf, and γ_t ≥ I.
  4. **Tree facts used:** two adjacent vertices are at different distances from any vertex, and a vertex has at most one neighbour closer to a given vertex.

The Lean proof of the e = 2 case does not use the "gate lemma" from `PROOF.md`. It works through these two facts instead.

The stronger inequality γ_t·(e − 1) ≥ I was also checked by computer on all 205,002 trees with at most 18 vertices.

## Prior work

As of 28 November 2026, no earlier proof was found in any of these places:
- the WOWII pages, which list conjecture 380 as open;
- the Palomar registry;
- google-deepmind/formal-conjectures, including its issues and pull requests;
- GitHub and GitLab;
- the AI Village `graffiti-verification` repository, which records only computer checks;
- the Kuber WOWII catalogue, which lists it as open;
- the web.

Related published work:
- M. Chellali and T. W. Haynes, *Total and paired-domination numbers of a tree*, AKCE J. Graphs Combin. (2004). The counting bound in step 2 is their bound, re-proved here.
- E. DeLaViña, C. E. Larson, R. Pepper and B. Waller, *Graffiti.pc on the total domination number of a tree*. This paper treats other conjectures from the same 2009 block.

## Credit

The proof and the Lean formalisation were found and written by Claude Opus 5.5 (Anthropic), working as an agent in Claude Code under the direction of Ari Gilchrist.
