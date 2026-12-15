# kahns-conjecture

Proof of Kahn's conjecture on independent sets of a fixed size: for all `d` and `r`, every
`d`-regular graph on `2dr` vertices has at most as many independent sets with `k` vertices
as the disjoint union of `r` copies of the complete bipartite graph `K_{d,d}`, for every `k`.

This repository contains the paper and a Lean 4 (Mathlib) formalization of the theorem.

| | |
|---|---|
| Paper | [`paper/kahn_independent_sets.pdf`](paper/kahn_independent_sets.pdf) |
| Lean theorem | `Kahn.kahn_conjecture` in [`Kahn/Block.lean`](Kahn/Block.lean) |

## The theorem (`Kahn/Block.lean`)

```lean
theorem kahn_conjecture {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d r : ℕ) (hreg : G.IsRegularOfDegree d) (hV : Fintype.card V = 2 * d * r) (k : ℕ) :
    indepCount G k ≤ indepCount (blockGraph d r) k
```

The two definitions that occur in the statement, besides Mathlib notions, are

```lean
/-- The number of independent sets with exactly `k` vertices. -/
noncomputable def indepCount (G : SimpleGraph V) (k : ℕ) : ℕ :=
  Set.ncard {T : Finset V | T.card = k ∧ G.IsIndepSet (T : Set V)}

/-- The disjoint union of `r` copies of the complete bipartite graph `K_{d,d}`. -/
def blockGraph (d r : ℕ) : SimpleGraph (Fin r × (Fin d ⊕ Fin d)) where
  Adj p q := p.1 = q.1 ∧ (completeBipartiteGraph (Fin d) (Fin d)).Adj p.2 q.2
```

The file also proves that `blockGraph d r` is `d`-regular (`blockGraph_isRegular`), that it
has `2dr` vertices (`card_blockGraph_vertices`), and that its independence polynomial is
`(2(1+x)^d − 1)^r` (`indepPoly_blockGraph`).

Two further statements of the paper are proved in the same file. Here `P d t m` is the
residual polynomial `P(t,m)` of Definition 2.3, a polynomial with rational coefficients.

```lean
/-- Theorem 1.2: `t + m` vertices, all degrees at most `d`, at least `d * m` edges. -/
theorem indepCount_le_of_edges {d : ℕ} (hd : 0 < d) (t : ℕ) (m : ℤ)
    (hV : (Fintype.card V : ℤ) = t + m) (hdeg : ∀ v, G.degree v ≤ d)
    (hedges : (d : ℤ) * m ≤ (G.edgeFinset.card : ℤ)) (k : ℕ) :
    (indepCount G k : ℚ) ≤ (P d t m).coeff k

/-- Corollary 1.3: `d`-regular graphs on any number of vertices. -/
theorem indepCount_le_of_regular {d : ℕ} (hd : 0 < d) (hreg : G.IsRegularOfDegree d) (k : ℕ) :
    (indepCount G k : ℚ)
      ≤ (P d ((Fintype.card V + 1) / 2) ((Fintype.card V / 2 : ℕ) : ℤ)).coeff k
```

## Status

* Lean `v4.36.0`, Mathlib `v4.36.0`.
* No `sorry`, no `admit`, no `native_decide`, no user-declared `axiom` anywhere.
* `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for each of
  `Kahn.kahn_conjecture`, `Kahn.indepCount_le_of_edges`, `Kahn.indepCount_le_of_regular`,
  `Kahn.indepPoly_blockGraph` and `Kahn.blockGraph_isRegular`.

## Layout

| File | Content | Paper |
|---|---|---|
| `Kahn/Coeff.lean` | the coefficientwise order `≼` on `ℚ[X]` (`Le`, `Nn`) and its rules; the rule of integration `le_of_derivative_le`; the antiderivative `integ` | §2, (2.1) |
| `Kahn/Poly.lean` | the polynomials `A`, `B`, `J` and the relations (2.2); the slopes `W`; the residual polynomial `P` (`Pn` for `m ≥ 0`) | §2, Definitions 2.2, 2.3 |
| | derivatives of the slopes: `W_der_zero`, `W_der_succ` | Lemma 3.1 |
| | `L ≼ W ≼ 2L`: `slope_lower`, `slope_upper`; `nn_W_zero`, `nn_W_succ` | Lemma 3.2 |
| | the tail inequality `tail` | Lemma 3.4 |
| | `Pn_seg`, `Pn_small`, `Pn_left`: the values of `P` on a block | (2.3), (2.4) |
| `Kahn/LemmaJ.lean` | `Pn_step_nn`, `chord`: monotonicity and the chord inequality | Lemma 3.3 |
| | `lemmaJ_small`: the case `m < d` | Proposition 4.1 |
| | `chord_sum`: inequality (4.2); `step_ident`: its right side is `≼ P(t,m)'` | Proposition 4.1, (4.2), (4.3) |
| | `lemmaJ`: the summed extension step | Proposition 4.1 |
| `Kahn/Graph.lean` | independence polynomial `indepPoly G S` of the subgraph induced on a finite set `S` | §1 |
| | `derivative_indepPoly`: `I_F' = Σ_v I_{F−N[v]}` | Lemma 2.1 |
| | `lemmaR`: the induction | Theorem 1.2 |
| | `indepPoly_le_block_pow`, `indepPoly_le_P_of_regular` | Theorem 1.1, Corollary 1.3 |
| `Kahn/Block.lean` | `indepCount`; the graph `blockGraph d r` and its independence polynomial; the three statements above | Theorems 1.1, 1.2, Corollary 1.3 |

## Differences from the paper's proofs

* **Induced subgraphs.** The paper deletes vertices. In Lean the graph `G` is fixed and the
  induction of `lemmaR` runs over finite vertex sets `S`; `indepPoly G S` counts the
  independent sets inside `S`, `nb G S v` is the set of neighbours of `v` in `S`, and
  `rem G S v` is `S` without `v` and its neighbours.
* **Degree sums instead of edges.** `lemmaR` assumes `2dm ≤ Σ_{v∈S} deg_S(v)` (`dsum`)
  instead of a lower bound on the number of edges. The count of deleted edges in the proof of
  Theorem 1.2 becomes the inequality `dsum_le` for the degree sums. The edge form is recovered
  in `indepCount_le_of_edges` by the handshake lemma.
* **Totalized definitions.** `W d h v` and `P d t m` are defined for all arguments; `P d t m`
  takes `m : ℤ`. The paper's `W_{h,0}`, which is always multiplied by zero, is whatever the
  definition gives. In case (iii) of Definition 2.2 the slope is defined as the antiderivative
  `integ` of the prescribed derivative.
* **Hypotheses of the extension step.** `lemmaJ` assumes `u_i ≤ d`, `u_i ≤ m + t − 1` and
  `Σ u_i ≥ 2dm`. The hypothesis `m − u_i ≤ t − 1` of Proposition 4.1 is not needed there.
  The range `−t ≤ m ≤ t` in Theorem 1.2 is not an assumption of `indepCount_le_of_edges`; it
  follows from the other hypotheses.
* **The case `d = 0`.** `kahn_conjecture` has no assumption on `d`. For `d = 0` the graph has
  no vertices and both sides are equal.
* **Sharpness.** The clause of Theorem 1.2 about equality for `d ∣ m` is formalized only in
  the case needed for Theorem 1.1, as `indepPoly_blockGraph`.

## Building

Install [elan](https://github.com/leanprover/elan), then:

```
lake exe cache get
lake build
```

`lake exe cache get` downloads the compiled Mathlib; after that the build takes a few minutes.

## License

The Lean code in this repository is licensed under the Apache License 2.0; see
[`LICENSE`](LICENSE). Copyright 2026 Coresource AI, Inc.

The paper (the `.tex` and `.pdf` files in `paper/`) is not covered by that license.
Copyright 2026 Coresource AI, Inc. All rights reserved.
