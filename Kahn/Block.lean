import Kahn.Graph

/-!
# The extremal graph `r · K_{d,d}` and Kahn's conjecture
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Polynomial Finset

open scoped Classical

namespace Kahn

section General

variable {V : Type*} (G : SimpleGraph V)

lemma sum_powerset_X_pow (S : Finset V) : ∑ T ∈ S.powerset, (X : ℚ[X]) ^ T.card = A ^ S.card := by
  have := Finset.sum_pow_mul_eq_add_pow (X : ℚ[X]) 1 S
  simp only [one_pow, mul_one] at this
  rw [this, A, add_comm]

lemma indepPoly_empty : indepPoly G ∅ = 1 := by
  have h : indepFam G ∅ = {∅} := by
    ext T
    rw [mem_indepFam, Finset.mem_singleton, Finset.subset_empty]
    exact ⟨fun h => h.1, fun h => ⟨h, by simp [h]⟩⟩
  rw [indepPoly, h]; simp

/-- The independence polynomial is multiplicative over parts with no edges between them. -/
lemma indepPoly_union [DecidableEq V] {S S' : Finset V} (hdisj : Disjoint S S')
    (hno : ∀ a ∈ S, ∀ b ∈ S', ¬G.Adj a b) :
    indepPoly G (S ∪ S') = indepPoly G S * indepPoly G S' := by
  rw [indepPoly, indepPoly, indepPoly, Finset.sum_mul_sum, ← Finset.sum_product']
  have hd' : ∀ {T1 T2 : Finset V}, T1 ⊆ S → T2 ⊆ S' → Disjoint T1 T2 :=
    fun h1 h2 => hdisj.mono h1 h2
  refine Finset.sum_nbij' (fun T => (T ∩ S, T ∩ S')) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    rw [mem_indepFam] at hT
    rw [Finset.mem_product, mem_indepFam, mem_indepFam]
    exact ⟨⟨Finset.inter_subset_right, hT.2.mono (by simp)⟩,
      ⟨Finset.inter_subset_right, hT.2.mono (by simp)⟩⟩
  · rintro ⟨T1, T2⟩ hp
    rw [Finset.mem_product, mem_indepFam, mem_indepFam] at hp
    obtain ⟨⟨h1, i1⟩, ⟨h2, i2⟩⟩ := hp
    rw [mem_indepFam]
    refine ⟨Finset.union_subset_union h1 h2, ?_⟩
    intro a ha b hb hab
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact i1 ha hb hab
    · exact hno a (h1 ha) b (h2 hb)
    · exact fun h => hno b (h1 hb) a (h2 ha) h.symm
    · exact i2 ha hb hab
  · intro T hT
    rw [mem_indepFam] at hT
    show T ∩ S ∪ T ∩ S' = T
    rw [← Finset.inter_union_distrib_left]
    exact Finset.inter_eq_left.mpr hT.1
  · rintro ⟨T1, T2⟩ hp
    rw [Finset.mem_product, mem_indepFam, mem_indepFam] at hp
    obtain ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ := hp
    have e1 : T2 ∩ S = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono h2 le_rfl)
    have e2 : T1 ∩ S' = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono h1 le_rfl)
    show ((T1 ∪ T2) ∩ S, (T1 ∪ T2) ∩ S') = (T1, T2)
    rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right, e1, e2,
      Finset.inter_eq_left.mpr h1, Finset.inter_eq_left.mpr h2, Finset.union_empty,
      Finset.empty_union]
  · intro T hT
    rw [mem_indepFam] at hT
    show X ^ T.card = X ^ (T ∩ S).card * X ^ (T ∩ S').card
    rw [← pow_add, ← Finset.card_union_of_disjoint
      (hd' Finset.inter_subset_right Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hT.1]

/-- The number of independent sets with exactly `k` vertices. -/
noncomputable def indepCount (G : SimpleGraph V) (k : ℕ) : ℕ :=
  Set.ncard {T : Finset V | T.card = k ∧ G.IsIndepSet (T : Set V)}

lemma indepPoly_coeff [Fintype V] (k : ℕ) :
    (indepPoly G Finset.univ).coeff k = indepCount G k := by
  rw [indepPoly, finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [Finset.sum_boole]
  unfold indepCount
  rw [← Set.ncard_coe_finset]
  congr 2
  ext T
  simp [mem_indepFam, eq_comm, and_comm]

end General

/-! ### The graph `r · K_{d,d}` -/

/-- The disjoint union of `r` copies of the complete bipartite graph `K_{d,d}`. -/
def blockGraph (d r : ℕ) : SimpleGraph (Fin r × (Fin d ⊕ Fin d)) where
  Adj p q := p.1 = q.1 ∧ (completeBipartiteGraph (Fin d) (Fin d)).Adj p.2 q.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.ne rfl⟩

variable {d r : ℕ}

/-- Left side of block `i`. -/
def sideL (i : Fin r) : Finset (Fin r × (Fin d ⊕ Fin d)) :=
  Finset.univ.map ⟨fun x => (i, Sum.inl x), fun _ _ h => by simpa using h⟩

/-- Right side of block `i`. -/
def sideR (i : Fin r) : Finset (Fin r × (Fin d ⊕ Fin d)) :=
  Finset.univ.map ⟨fun x => (i, Sum.inr x), fun _ _ h => by simpa using h⟩

lemma mem_sideL {i : Fin r} {p : Fin r × (Fin d ⊕ Fin d)} :
    p ∈ sideL i ↔ p.1 = i ∧ p.2.isLeft = true := by
  unfold sideL
  rw [Finset.mem_map]
  constructor
  · rintro ⟨x, -, rfl⟩; exact ⟨rfl, rfl⟩
  · rcases p with ⟨j, x | y⟩
    · rintro ⟨rfl, -⟩; exact ⟨x, Finset.mem_univ _, rfl⟩
    · rintro ⟨-, h⟩; simp at h

lemma mem_sideR {i : Fin r} {p : Fin r × (Fin d ⊕ Fin d)} :
    p ∈ sideR i ↔ p.1 = i ∧ p.2.isRight = true := by
  unfold sideR
  rw [Finset.mem_map]
  constructor
  · rintro ⟨x, -, rfl⟩; exact ⟨rfl, rfl⟩
  · rcases p with ⟨j, x | y⟩
    · rintro ⟨-, h⟩; simp at h
    · rintro ⟨rfl, -⟩; exact ⟨y, Finset.mem_univ _, rfl⟩

lemma card_sideL (i : Fin r) : (sideL (d := d) i).card = d := by simp [sideL]

lemma card_sideR (i : Fin r) : (sideR (d := d) i).card = d := by simp [sideR]

lemma mem_block {i : Fin r} {p : Fin r × (Fin d ⊕ Fin d)} :
    p ∈ sideL i ∪ sideR i ↔ p.1 = i := by
  rw [Finset.mem_union, mem_sideL, mem_sideR]
  rcases p with ⟨j, x | y⟩ <;> simp

lemma blockGraph_adj {p q : Fin r × (Fin d ⊕ Fin d)} :
    (blockGraph d r).Adj p q ↔
      p.1 = q.1 ∧ (p.2.isLeft = true ∧ q.2.isRight = true ∨ p.2.isRight = true ∧ q.2.isLeft = true) :=
  Iff.rfl

lemma indepFam_block (i : Fin r) :
    indepFam (blockGraph d r) (sideL i ∪ sideR i) = (sideL i).powerset ∪ (sideR i).powerset := by
  ext T
  rw [mem_indepFam, Finset.mem_union, Finset.mem_powerset, Finset.mem_powerset]
  constructor
  · rintro ⟨hT, hI⟩
    by_cases h : ∀ p ∈ T, p.2.isLeft = true
    · exact Or.inl fun p hp => mem_sideL.mpr ⟨mem_block.mp (hT hp), h p hp⟩
    · push Not at h
      obtain ⟨p, hp, hpl⟩ := h
      have hpr : p.2.isRight = true := by
        rcases p with ⟨j, x | y⟩ <;> simp_all
      refine Or.inr fun q hq => mem_sideR.mpr ⟨mem_block.mp (hT hq), ?_⟩
      by_contra hqr
      have hql : q.2.isLeft = true := by
        rcases q with ⟨j, x | y⟩ <;> simp_all
      have hne : p ≠ q := by
        rintro rfl
        rw [hql] at hpl; exact hpl rfl
      refine hI (by simpa using hp) (by simpa using hq) hne ?_
      rw [blockGraph_adj]
      exact ⟨(mem_block.mp (hT hp)).trans (mem_block.mp (hT hq)).symm, Or.inr ⟨hpr, hql⟩⟩
  · rintro (h | h)
    · refine ⟨h.trans Finset.subset_union_left, ?_⟩
      intro a ha b hb _ hadj
      rw [blockGraph_adj] at hadj
      have ha' := (mem_sideL.mp (h (by simpa using ha))).2
      have hb' := (mem_sideL.mp (h (by simpa using hb))).2
      rcases a with ⟨j, x | y⟩ <;> rcases b with ⟨j', x' | y'⟩ <;> simp_all
    · refine ⟨h.trans Finset.subset_union_right, ?_⟩
      intro a ha b hb _ hadj
      rw [blockGraph_adj] at hadj
      have ha' := (mem_sideR.mp (h (by simpa using ha))).2
      have hb' := (mem_sideR.mp (h (by simpa using hb))).2
      rcases a with ⟨j, x | y⟩ <;> rcases b with ⟨j', x' | y'⟩ <;> simp_all

/-- One block `K_{d,d}` has independence polynomial `2(1+x)^d - 1`. -/
lemma indepPoly_block (i : Fin r) :
    indepPoly (blockGraph d r) (sideL i ∪ sideR i) = B d := by
  rw [indepPoly, indepFam_block]
  have hinter : (sideL (d := d) i).powerset ∩ (sideR i).powerset = {∅} := by
    ext T
    simp only [Finset.mem_inter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · rintro ⟨hl, hr⟩
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have h1 := (mem_sideL.mp (hl hp)).2
      have h2 := (mem_sideR.mp (hr hp)).2
      rcases p with ⟨j, x | y⟩ <;> simp_all
    · rintro rfl; simp
  have h := Finset.sum_union_inter (s₁ := (sideL (d := d) i).powerset) (s₂ := (sideR i).powerset)
    (f := fun T : Finset (Fin r × (Fin d ⊕ Fin d)) => (X : ℚ[X]) ^ T.card)
  rw [hinter, sum_powerset_X_pow, sum_powerset_X_pow] at h
  simp only [Finset.sum_singleton, Finset.card_empty, pow_zero, card_sideL, card_sideR] at h
  rw [B, eq_sub_of_add_eq h]; ring

lemma indepPoly_blocks (I : Finset (Fin r)) :
    indepPoly (blockGraph d r) (I.biUnion fun i => sideL i ∪ sideR i) = B d ^ I.card := by
  induction I using Finset.induction_on with
  | empty => simp [indepPoly_empty]
  | insert i I hi ih =>
    rw [Finset.biUnion_insert, indepPoly_union, indepPoly_block, ih,
      Finset.card_insert_of_notMem hi, pow_succ, mul_comm]
    · rw [Finset.disjoint_left]
      intro p hp hp'
      rw [Finset.mem_biUnion] at hp'
      obtain ⟨j, hj, hpj⟩ := hp'
      rw [mem_block] at hp hpj
      exact hi (by rw [← hp, hpj]; exact hj)
    · intro a ha b hb hadj
      rw [Finset.mem_biUnion] at hb
      obtain ⟨j, hj, hbj⟩ := hb
      rw [mem_block] at ha hbj
      rw [blockGraph_adj] at hadj
      exact hi (by rw [← ha, hadj.1, hbj]; exact hj)

/-- The independence polynomial of `r · K_{d,d}` is `(2(1+x)^d - 1)^r`. -/
theorem indepPoly_blockGraph (d r : ℕ) :
    indepPoly (blockGraph d r) Finset.univ = B d ^ r := by
  have h := indepPoly_blocks (d := d) (Finset.univ : Finset (Fin r))
  have hu : (Finset.univ : Finset (Fin r)).biUnion (fun i => sideL (d := d) i ∪ sideR i)
      = Finset.univ := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨p.1, mem_block.mpr rfl⟩
  rw [hu] at h
  simpa using h

theorem card_blockGraph_vertices (d r : ℕ) :
    Fintype.card (Fin r × (Fin d ⊕ Fin d)) = 2 * d * r := by
  simp; ring

/-- `r · K_{d,d}` is itself `d`-regular, so the bound in `kahn_conjecture` is attained. -/
theorem blockGraph_isRegular (d r : ℕ) : (blockGraph d r).IsRegularOfDegree d := by
  intro p
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rcases p with ⟨i, x | y⟩
  · have : (blockGraph d r).neighborFinset (i, Sum.inl x) = sideR i := by
      ext q
      rw [SimpleGraph.mem_neighborFinset, blockGraph_adj, mem_sideR]
      rcases q with ⟨j, x' | y'⟩ <;> simp [eq_comm]
    rw [this, card_sideR]
  · have : (blockGraph d r).neighborFinset (i, Sum.inr y) = sideL i := by
      ext q
      rw [SimpleGraph.mem_neighborFinset, blockGraph_adj, mem_sideL]
      rcases q with ⟨j, x' | y'⟩ <;> simp [eq_comm]
    rw [this, card_sideL]

section Statements

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma nb_univ_card (v : V) : (nb G Finset.univ v).card = G.degree v := by
  have : nb G Finset.univ v = G.neighborFinset v := by
    ext w; simp [nb]
  rw [this, SimpleGraph.card_neighborFinset_eq_degree]

/-- **Theorem 1.2** (edge-budget form).  A graph with `t + m` vertices, all degrees at most `d`
and at least `d m` edges has at most `[x^k] P(t,m)` independent sets with `k` vertices. -/
theorem indepCount_le_of_edges {d : ℕ} (hd : 0 < d) (t : ℕ) (m : ℤ)
    (hV : (Fintype.card V : ℤ) = t + m) (hdeg : ∀ v, G.degree v ≤ d)
    (hedges : (d : ℤ) * m ≤ (G.edgeFinset.card : ℤ)) (k : ℕ) :
    (indepCount G k : ℚ) ≤ (P d t m).coeff k := by
  have h := lemmaR G hd t Finset.univ m (by rw [Finset.card_univ]; exact hV)
    (fun v _ => by rw [nb_univ_card]; exact hdeg v)
    (by
      have h1 : dsum G Finset.univ = 2 * G.edgeFinset.card := by
        rw [dsum, Finset.sum_congr rfl (fun v _ => nb_univ_card G v)]
        exact G.sum_degrees_eq_twice_card_edges
      rw [h1]; push_cast; linarith) k
  rwa [indepPoly_coeff] at h

/-- **Corollary 1.3.**  A `d`-regular graph on `n` vertices has at most
`[x^k] P(⌈n/2⌉, ⌊n/2⌋)` independent sets with `k` vertices. -/
theorem indepCount_le_of_regular {d : ℕ} (hd : 0 < d) (hreg : G.IsRegularOfDegree d) (k : ℕ) :
    (indepCount G k : ℚ)
      ≤ (P d ((Fintype.card V + 1) / 2) ((Fintype.card V / 2 : ℕ) : ℤ)).coeff k := by
  have h := indepPoly_le_P_of_regular G hd
    (fun v => by rw [nb_univ_card]; exact hreg.degree_eq v) k
  rwa [indepPoly_coeff] at h

end Statements

/-- **Kahn's conjecture** (independent sets of each fixed size).
A `d`-regular graph on `2dr` vertices has at most as many independent sets with `k` vertices
as the disjoint union of `r` copies of `K_{d,d}`, for every `k`. -/
theorem kahn_conjecture {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d r : ℕ) (hreg : G.IsRegularOfDegree d) (hV : Fintype.card V = 2 * d * r) (k : ℕ) :
    indepCount G k ≤ indepCount (blockGraph d r) k := by
  have hreg' : ∀ v, (nb G Finset.univ v).card = d := fun v => by
    rw [nb_univ_card]; exact hreg.degree_eq v
  have h := indepPoly_le_block_pow G d r hreg' hV k
  rw [← indepPoly_blockGraph, indepPoly_coeff, indepPoly_coeff] at h
  exact_mod_cast h

end Kahn
