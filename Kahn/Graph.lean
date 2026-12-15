import Kahn.LemmaJ

/-!
# The graph comparison (Lemma R of the proof)

We fix a graph `G` on a vertex type `V` and work with induced subgraphs on finsets `S ⊆ V`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Polynomial Finset

open scoped Classical

namespace Kahn

variable {V : Type*} (G : SimpleGraph V) {d : ℕ}

/-- The independent subsets of `S`. -/
noncomputable def indepFam (S : Finset V) : Finset (Finset V) :=
  S.powerset.filter fun T => G.IsIndepSet (T : Set V)

/-- The independence polynomial of the subgraph induced on `S`. -/
noncomputable def indepPoly (S : Finset V) : ℚ[X] := ∑ T ∈ indepFam G S, X ^ T.card

/-- Neighbours of `v` inside `S`. -/
noncomputable def nb (S : Finset V) (v : V) : Finset V := S.filter (G.Adj v)

/-- `S` with `v` and its neighbours removed. -/
noncomputable def rem (S : Finset V) (v : V) : Finset V := S.filter fun w => w ≠ v ∧ ¬G.Adj v w

/-- Sum of degrees in the subgraph induced on `S` (twice its number of edges). -/
noncomputable def dsum (S : Finset V) : ℕ := ∑ w ∈ S, (nb G S w).card

variable {G}

lemma mem_indepFam {S T : Finset V} : T ∈ indepFam G S ↔ T ⊆ S ∧ G.IsIndepSet (T : Set V) := by
  simp [indepFam]

lemma mem_rem {S : Finset V} {v w : V} : w ∈ rem G S v ↔ w ∈ S ∧ w ≠ v ∧ ¬G.Adj v w := by
  simp [rem]

lemma mem_nb {S : Finset V} {v w : V} : w ∈ nb G S v ↔ w ∈ S ∧ G.Adj v w := by
  simp [nb]

variable (G)

lemma indepPoly_le_pow (S : Finset V) : indepPoly G S ≼ A ^ S.card := by
  have h : A ^ S.card = ∑ T ∈ S.powerset, (X : ℚ[X]) ^ T.card := by
    have := Finset.sum_pow_mul_eq_add_pow (X : ℚ[X]) 1 S
    simp only [one_pow, mul_one] at this
    rw [this, A, add_comm]
  rw [h]
  intro k
  rw [indepPoly, finsetSum_coeff, finsetSum_coeff]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  intro T _ _
  rw [coeff_X_pow]; split_ifs <;> norm_num

lemma indepPoly_coeff_zero (S : Finset V) : (indepPoly G S).coeff 0 = 1 := by
  rw [indepPoly, finsetSum_coeff]
  rw [Finset.sum_eq_single (∅ : Finset V)]
  · simp
  · intro T _ hT
    rw [coeff_X_pow]
    split_ifs with h
    · exact absurd (Finset.card_eq_zero.mp h.symm) hT
    · rfl
  · intro h
    exact absurd (mem_indepFam.mpr ⟨Finset.empty_subset _, by simp⟩) h

/-- Marking a vertex of an independent set: `I_S' = ∑_{v ∈ S} I_{S - N[v]}`. -/
lemma derivative_indepPoly (S : Finset V) :
    derivative (indepPoly G S) = ∑ v ∈ S, indepPoly G (rem G S v) := by
  have h1 : derivative (indepPoly G S)
      = ∑ T ∈ indepFam G S, ∑ _v ∈ T, (X : ℚ[X]) ^ (T.card - 1) := by
    rw [indepPoly, map_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [derivative_X_pow, Finset.sum_const, nsmul_eq_mul, C_eq_natCast]
  have h2 : ∑ T ∈ indepFam G S, ∑ _v ∈ T, (X : ℚ[X]) ^ (T.card - 1)
      = ∑ v ∈ S, ∑ T ∈ (indepFam G S).filter (fun T => v ∈ T), (X : ℚ[X]) ^ (T.card - 1) := by
    apply Finset.sum_comm'
    intro T v
    simp only [Finset.mem_filter, mem_indepFam]
    constructor
    · rintro ⟨⟨hTS, hT⟩, hv⟩
      exact ⟨⟨⟨hTS, hT⟩, hv⟩, hTS hv⟩
    · rintro ⟨⟨⟨hTS, hT⟩, hv⟩, _⟩
      exact ⟨⟨hTS, hT⟩, hv⟩
  rw [h1, h2]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [indepPoly]
  refine Finset.sum_nbij' (fun T => T.erase v) (fun T' => insert v T') ?_ ?_ ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_filter, mem_indepFam] at hT
    obtain ⟨⟨hTS, hTi⟩, hvT⟩ := hT
    rw [mem_indepFam]
    refine ⟨fun w hw => ?_, hTi.mono (by simp)⟩
    rw [Finset.mem_erase] at hw
    exact mem_rem.mpr ⟨hTS hw.2, hw.1, hTi (by simpa using hvT) (by simpa using hw.2) (Ne.symm hw.1)⟩
  · intro T' hT'
    rw [mem_indepFam] at hT'
    obtain ⟨hT'S, hT'i⟩ := hT'
    simp only [Finset.mem_filter, mem_indepFam, Finset.mem_insert, true_or, and_true]
    refine ⟨Finset.insert_subset hv (hT'S.trans (Finset.filter_subset _ _)), ?_⟩
    rw [Finset.coe_insert, SimpleGraph.IsIndepSet, Set.pairwise_insert]
    refine ⟨hT'i, fun b hb _ => ?_⟩
    have hb' := mem_rem.mp (hT'S hb)
    exact ⟨hb'.2.2, fun h => hb'.2.2 h.symm⟩
  · intro T hT
    simp only [Finset.mem_filter] at hT
    exact Finset.insert_erase hT.2
  · intro T' hT'
    rw [mem_indepFam] at hT'
    have : v ∉ T' := fun h => (mem_rem.mp (hT'.1 h)).2.1 rfl
    exact Finset.erase_insert this
  · intro T hT
    simp only [Finset.mem_filter] at hT
    rw [Finset.card_erase_of_mem hT.2]

lemma card_rem {S : Finset V} {v : V} (hv : v ∈ S) :
    (rem G S v).card + (nb G S v).card + 1 = S.card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := S) (G.Adj v)
  have h2 : S.filter (fun w => ¬G.Adj v w) = insert v (rem G S v) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_insert, mem_rem]
    constructor
    · rintro ⟨hw, hadj⟩
      by_cases hwv : w = v
      · exact Or.inl hwv
      · exact Or.inr ⟨hw, hwv, hadj⟩
    · rintro (rfl | ⟨hw, _, hadj⟩)
      · exact ⟨hv, G.irrefl⟩
      · exact ⟨hw, hadj⟩
  have h3 : v ∉ rem G S v := fun h => (mem_rem.mp h).2.1 rfl
  rw [h2, Finset.card_insert_of_notMem h3] at h1
  unfold nb
  omega

lemma nb_rem_le {S : Finset V} {v w : V} : (nb G (rem G S v) w).card ≤ (nb G S w).card :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))

/-- Ordered adjacent pairs in `S × T`. -/
noncomputable def pr (S T : Finset V) : Finset (V × V) :=
  (S ×ˢ T).filter fun p => G.Adj p.1 p.2

lemma card_pr (S T : Finset V) : (pr G S T).card = ∑ a ∈ S, (nb G T a).card := by
  unfold pr nb
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.card_filter]

lemma card_pr_comm (S T : Finset V) : (pr G S T).card = (pr G T S).card := by
  apply Finset.card_nbij' Prod.swap Prod.swap
  · intro p hp
    simp only [pr, Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro p hp
    simp only [pr, Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro p _; simp
  · intro p _; simp

/-- Deleting `v` and its neighbours removes at most `d·deg(v)` edges. -/
lemma dsum_le {S : Finset V} (hdeg : ∀ w ∈ S, (nb G S w).card ≤ d) (v : V) :
    dsum G S ≤ dsum G (rem G S v) + 2 * d * (nb G S v).card := by
  have hsub : pr G S S ⊆ pr G (rem G S v) (rem G S v) ∪ pr G (nb G S v) S ∪ pr G S (nb G S v) := by
    rintro ⟨a, b⟩ hp
    simp only [pr, Finset.mem_filter, Finset.mem_product, Finset.mem_union, mem_rem, mem_nb] at hp ⊢
    obtain ⟨⟨ha, hb⟩, hab⟩ := hp
    by_cases h1 : G.Adj v a
    · exact Or.inl (Or.inr ⟨⟨⟨ha, h1⟩, hb⟩, hab⟩)
    by_cases h2 : G.Adj v b
    · exact Or.inr ⟨⟨ha, hb, h2⟩, hab⟩
    refine Or.inl (Or.inl ⟨⟨⟨ha, ?_, h1⟩, ⟨hb, ?_, h2⟩⟩, hab⟩)
    · rintro rfl; exact h2 hab
    · rintro rfl; exact h1 hab.symm
  have hN : (pr G (nb G S v) S).card ≤ d * (nb G S v).card := by
    rw [card_pr, mul_comm]
    have := Finset.sum_le_card_nsmul (nb G S v) (fun a => (nb G S a).card) d
      (fun a ha => hdeg a (mem_nb.mp ha).1)
    simpa using this
  have hN' : (pr G S (nb G S v)).card ≤ d * (nb G S v).card := by
    rw [card_pr_comm]; exact hN
  have hcard := Finset.card_le_card hsub
  have h1 := Finset.card_union_le (pr G (rem G S v) (rem G S v) ∪ pr G (nb G S v) S)
    (pr G S (nb G S v))
  have h2 := Finset.card_union_le (pr G (rem G S v) (rem G S v)) (pr G (nb G S v) S)
  have e1 : dsum G S = (pr G S S).card := (card_pr G S S).symm
  have e2 : dsum G (rem G S v) = (pr G (rem G S v) (rem G S v)).card := (card_pr G _ _).symm
  rw [e1, e2]
  linarith

lemma dsum_le_card {S : Finset V} (hdeg : ∀ w ∈ S, (nb G S w).card ≤ d) :
    dsum G S ≤ d * S.card := by
  have := Finset.sum_le_card_nsmul S (fun a => (nb G S a).card) d hdeg
  rw [mul_comm]; simpa [dsum] using this

/-- **Lemma R.** A graph on `t + m` vertices with all degrees at most `d` and at least `dm`
edges has independence polynomial coefficientwise at most `P(t,m)`. -/
theorem lemmaR (hd : 0 < d) : ∀ (t : ℕ) (S : Finset V) (m : ℤ), (S.card : ℤ) = t + m →
    (∀ v ∈ S, (nb G S v).card ≤ d) → 2 * (d : ℤ) * m ≤ (dsum G S : ℤ) →
    indepPoly G S ≼ P d t m := by
  have hmt : ∀ (t : ℕ) (S : Finset V) (m : ℤ), (S.card : ℤ) = t + m →
      (∀ v ∈ S, (nb G S v).card ≤ d) → 2 * (d : ℤ) * m ≤ (dsum G S : ℤ) → m ≤ t := by
    intro t S m hcard hdeg hsum
    have h1 : (dsum G S : ℤ) ≤ (d : ℤ) * S.card := by exact_mod_cast dsum_le_card G hdeg
    rw [hcard] at h1
    have hd' : (0 : ℤ) < d := by exact_mod_cast hd
    have : (d : ℤ) * (2 * m) ≤ (d : ℤ) * (t + m) := by linarith
    have := le_of_mul_le_mul_left this hd'
    linarith
  have hnonpos : ∀ (t : ℕ) (S : Finset V) (m : ℤ), (S.card : ℤ) = t + m → m ≤ 0 →
      indepPoly G S ≼ P d t m := by
    intro t S m hcard hm
    have hP : P d t m = A ^ S.card := by
      rcases lt_or_eq_of_le hm with hneg | rfl
      · rw [P_neg _ hneg]; congr 1; omega
      · have : S.card = t := by omega
        rw [this]
        simp [P, Pn]
    rw [hP]; exact indepPoly_le_pow G S
  intro t
  induction t with
  | zero =>
    intro S m hcard hdeg hsum
    exact hnonpos 0 S m hcard (by simpa using hmt 0 S m hcard hdeg hsum)
  | succ t ih =>
    intro S m hcard hdeg hsum
    by_cases hm : m ≤ 0
    · exact hnonpos _ S m hcard hm
    have hm1 : 1 ≤ m := by omega
    have hmt' := hmt _ S m hcard hdeg hsum
    obtain ⟨m', rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
    apply le_of_derivative_le
    · rw [derivative_indepPoly]
      have hchild : ∀ v ∈ S, indepPoly G (rem G S v)
          ≼ P d t ((m' : ℤ) - ((nb G S v).card : ℤ)) := by
        intro v hv
        have hc := card_rem G hv
        refine ih (rem G S v) _ ?_ ?_ ?_
        · push_cast at hcard; omega
        · intro w hw
          exact (nb_rem_le G).trans (hdeg w (mem_rem.mp hw).1)
        · have h := dsum_le G hdeg v
          have h' : (dsum G S : ℤ) ≤ (dsum G (rem G S v) : ℤ) + 2 * d * ((nb G S v).card : ℤ) := by
            exact_mod_cast h
          linarith
      refine (Le.sum hchild).trans ?_
      have hJ := lemmaJ hd (t + 1) m' (by omega) (by omega) S (fun v => (nb G S v).card)
        (by push_cast at hcard; omega) hdeg
        (fun v hv => by have hc := card_rem G hv; push_cast at hcard; omega)
        (by have : (2 * d * m' : ℤ) ≤ (dsum G S : ℤ) := hsum
            exact_mod_cast this)
      simpa using hJ
    · rw [indepPoly_coeff_zero, P_coeff_zero]

/-- The polynomial form of Kahn's conjecture: for a `d`-regular graph on `2dr` vertices the
independence polynomial is coefficientwise at most `(2(1+x)^d - 1)^r`. -/
theorem indepPoly_le_block_pow [Fintype V] (d r : ℕ)
    (hreg : ∀ v, (nb G Finset.univ v).card = d) (hV : Fintype.card V = 2 * d * r) :
    indepPoly G Finset.univ ≼ B d ^ r := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h := indepPoly_le_pow G Finset.univ
    have hc : (Finset.univ : Finset V).card = 0 := by rw [Finset.card_univ, hV]; simp
    rw [hc] at h
    have hB : B 0 = 1 := by simp [B]; norm_num
    simpa [hB] using h
  · have h := lemmaR G hd (d * r) Finset.univ ((d * r : ℕ) : ℤ)
      (by rw [Finset.card_univ, hV]; push_cast; ring)
      (fun v _ => (hreg v).le)
      (by
        have : dsum G Finset.univ = 2 * d * (d * r) := by
          rw [dsum, Finset.sum_congr rfl (fun v _ => hreg v), Finset.sum_const, Finset.card_univ,
            hV, smul_eq_mul]
          ring
        rw [this]; push_cast; ring_nf; exact le_rfl)
    have hP : P d (d * r) ((d * r : ℕ) : ℤ) = B d ^ r := by
      rw [P_natCast, Pn]
      simp [Nat.mul_div_cancel_left r hd]
    rwa [hP] at h

/-- Regular graphs of arbitrary order `n`: the bound `P(⌈n/2⌉, ⌊n/2⌋)`. -/
theorem indepPoly_le_P_of_regular [Fintype V] (hd : 0 < d)
    (hreg : ∀ v, (nb G Finset.univ v).card = d) :
    indepPoly G Finset.univ
      ≼ P d ((Fintype.card V + 1) / 2) ((Fintype.card V / 2 : ℕ) : ℤ) := by
  refine lemmaR G hd _ Finset.univ _ ?_ (fun v _ => (hreg v).le) ?_
  · rw [Finset.card_univ]; push_cast; omega
  · have h1 : dsum G Finset.univ = Fintype.card V * d := by
      rw [dsum, Finset.sum_congr rfl (fun v _ => hreg v), Finset.sum_const, Finset.card_univ,
        smul_eq_mul]
    rw [h1]
    have h2 : 2 * (Fintype.card V / 2) ≤ Fintype.card V := Nat.mul_div_le _ 2
    have h3 : 2 * d * (Fintype.card V / 2) ≤ Fintype.card V * d := by nlinarith
    exact_mod_cast h3

end Kahn
