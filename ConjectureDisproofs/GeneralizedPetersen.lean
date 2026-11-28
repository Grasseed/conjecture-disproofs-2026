import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Real.Basic
import ConjectureDisproofs.RealRootedObstruction

/-!
# Independence polynomials of generalized Petersen graphs (arXiv:2601.03293v1)

The paper (Pandey–Rajgawad–Sah, as formalized in the Lean task spec) conjectures:
for `2k+1 ≤ n` the independence polynomial of the generalized Petersen graph `G(n,k)`
splits over ℝ iff `k` is even. We refute this: `G(9,2)` has even `k = 2` with
`2·2+1 ≤ 9`, yet its independence polynomial has a non-real root, certified by the
shifted Laguerre inequality (`ConjectureDisproofs.RealRootedObstruction.lean`);
`G(10,2)` is a second counterexample. `G(3,1)` is computed as a consistency check
and splits, agreeing with the paper's small-value data.

All coefficients are computed in the Lean kernel: the independent-set family of an
ordered vertex list is computed by a dynamic program with proven correctness
(`mem_indSets`); the counting is bridged along the disjoint partition `V = U ⊔ V`
(`split_count`) and certified by `decide` over finite sets — no `native_decide`,
no `sorry`.

Note: `G(14,6)` (the third counterexample stated in the paper) is deferred: its
pair enumeration is `843 × 841` and needs a bitmask/transfer-matrix formalization.
-/

namespace ConjectureDisproofs

open BigOperators Finset Polynomial

/-!
### Section 1: independent sets and the DP (graph-generic)
-/

variable {V : Type} [DecidableEq V]

/-- Finite independent sets: pairwise non-adjacent vertices. -/
def IndS (G : SimpleGraph V) (t : Finset V) : Prop :=
  ∀ a ∈ t, ∀ b ∈ t, a ≠ b → ¬ G.Adj a b

instance indSDec (G : SimpleGraph V) [DecidableRel G.Adj] (t : Finset V) :
    Decidable (IndS G t) := by
  unfold IndS
  infer_instance

/-- The family of independent subsets of a finite vertex set. -/
def sideFam {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) : Finset (Finset V) :=
  s.powerset.filter (IndS G)

theorem sideFam_apply {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : Finset V) :
    sideFam G s = s.powerset.filter (IndS G) := rfl

theorem indS_subset {V : Type} {G : SimpleGraph V} {t t' : Finset V}
    (h : t ⊆ t') (ht : IndS G t') : IndS G t :=
  fun a ha b hb hne => ht a (h ha) b (h hb) hne

theorem indS_nonadj {V : Type} {G : SimpleGraph V} {t : Finset V} (ht : IndS G t)
    {x y : V} (hx : x ∈ t) (hy : y ∈ t) (hxy : x ≠ y) : ¬ G.Adj x y :=
  ht x hx y hy hxy

theorem indS_empty {V : Type} {G : SimpleGraph V} : IndS (G := G) ∅ :=
  fun _ h => absurd h (Finset.notMem_empty _)

theorem indS_insert {V : Type} [DecidableEq V] {G : SimpleGraph V} {t : Finset V} {a : V}
    (ht : IndS G t) (ha : ∀ x ∈ t, ¬ G.Adj x a) : IndS G (insert a t) := by
  intro x hx y hy hxy
  obtain hx1 | hx1 := Finset.mem_insert.mp hx
  · obtain hy1 | hy1 := Finset.mem_insert.mp hy
    · exact fun h => hxy (hx1.trans hy1.symm)
    · rw [hx1]
      exact fun h => ha y hy1 (G.adj_symm h)
  · obtain hy1 | hy1 := Finset.mem_insert.mp hy
    · rw [hy1]
      exact fun h => ha x hx1 h
    · exact ht x hx1 y hy1 hxy

/-- One DP step: append vertex `a`. -/
def incOp {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V) (F : Finset (Finset V)) : Finset (Finset V) :=
  F ∪ (F.filter (fun t => IndS G t ∧ ∀ x ∈ t, ¬ G.Adj x a)).image (insert a)

/-- The independence-set dynamic program over a vertex list. -/
def indSets {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    List V → Finset (Finset V)
  | [] => {∅}
  | a :: l => incOp G a (indSets G l)

theorem indSets_nil {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : indSets G [] = {∅} := rfl

theorem indSets_cons {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a : V) (l : List V) :
    indSets G (a :: l) = incOp G a (indSets G l) := rfl

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Correctness of the DP. -/
theorem mem_indSets {l : List V} :
    ∀ (t : Finset V), t ∈ indSets G l ↔ t ⊆ l.toFinset ∧ IndS G t := by
  induction l with
  | nil =>
    intro t
    rw [indSets_nil, Finset.mem_singleton]
    constructor
    · intro h
      subst h
      exact ⟨(Finset.subset_empty).2 rfl, indS_empty⟩
    · intro h
      exact (Finset.subset_empty).mp h.1
  | cons a l ih =>
    intro t
    rw [indSets_cons]
    simp only [incOp, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    constructor
    · intro h
      rcases h with (h | ⟨u, hFh, rfl⟩)
      · rw [ih] at h
        refine ⟨?_, h.2⟩
        rw [List.toFinset_cons]
        exact Finset.Subset.trans h.1 (Finset.subset_insert _ _)
      · obtain ⟨hF, hIndu, hGu⟩ := hFh
        rw [ih] at hF
        refine ⟨?_, indS_insert hF.2 hGu⟩
        rw [List.toFinset_cons]
        exact Finset.insert_subset_insert a hF.1
    · intro h
      obtain ⟨hsub, hInd⟩ := h
      by_cases ha : a ∈ t
      · refine Or.inr ⟨t.erase a, ⟨⟨?_, ⟨?_, ?_⟩⟩, ?_⟩⟩
        · refine (ih _).mpr ⟨Finset.subset_iff.mpr fun x hx => ?_,
            indS_subset (Finset.erase_subset a t) hInd⟩
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hx
          have key : x ∈ insert a (List.toFinset l) := by
            rw [← List.toFinset_cons]
            exact hsub hmem
          obtain (heq | hxl) := Finset.mem_insert.mp key
          · exact (hne heq).elim
          · exact hxl
        · exact indS_subset (Finset.erase_subset a t) hInd
        · intro x hx
          exact indS_nonadj hInd (Finset.mem_erase.mp hx).2 ha (Finset.mem_erase.mp hx).1
        · exact Finset.insert_erase ha
      · refine Or.inl ((ih _).mpr ⟨Finset.subset_iff.mpr fun x hx => ?_, hInd⟩)
        · have key : x ∈ insert a (List.toFinset l) := by
            rw [← List.toFinset_cons]
            exact hsub hx
          obtain (heq | hxl) := Finset.mem_insert.mp key
          · rw [← heq] at ha
            exact absurd hx ha
          · exact hxl

/-- The DP computes exactly the independent sets of the induced subgraph. -/
theorem sideFam_eq_indSets (l : List V) : sideFam G l.toFinset = indSets G l := by
  apply Finset.ext
  intro t
  rw [sideFam_apply, Finset.mem_filter, Finset.mem_powerset, mem_indSets]

/-!
### Section 2: the independence polynomial and the coefficient bridge
-/

/-- The independence polynomial of a finite graph over ℝ. -/
noncomputable def indepPoly {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Polynomial ℝ :=
  (sideFam G Finset.univ).sum (fun t => X ^ t.card)

theorem sum_one_coe {V : Type} [DecidableEq V] (s : Finset (Finset V)) :
    (∑ t ∈ s, (1 : ℝ)) = (s.card : ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.card_insert_of_notMem has, ih, Nat.cast_add, Nat.cast_one]
    ring

theorem coeff_sum' {V : Type} [DecidableEq V] (s : Finset (Finset V)) (m : ℕ) :
    ((∑ t ∈ s, X ^ t.card : Polynomial ℝ)).coeff m = ∑ t ∈ s, (X ^ t.card).coeff m := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, coeff_add, ih]

theorem coeff_indepPoly_card {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (m : ℕ) :
    (indepPoly G).coeff m =
      (((sideFam G Finset.univ).filter (fun t => t.card = m)).card : ℝ) := by
  rw [indepPoly, coeff_sum' (s := sideFam G Finset.univ)]
  rw [Finset.sum_congr rfl fun t _ => coeff_X_pow (k := t.card) (n := m)]
  rw [Finset.filter_congr fun t _ => @eq_comm ℕ t.card m]
  rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
  simp

/-- Vanishing above the number of vertices. -/
theorem sideFam_filter_eq_empty {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} (hm : Fintype.card V < m) :
    (sideFam G Finset.univ).filter (fun t => t.card = m) = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun t ht => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ht
  rw [sideFam_apply] at h1
  obtain ⟨h1, _⟩ := Finset.mem_filter.mp h1
  rw [Finset.mem_powerset] at h1
  have hcard := Finset.card_le_card h1
  rw [Finset.card_univ] at hcard
  omega

/-!
### Section 3: splitting along a disjoint vertex partition
-/

/-- No edges between `u` and `v`. -/
def Cross {V : Type} [DecidableEq V] (G : SimpleGraph V) (u v : Finset V) : Prop :=
  ∀ x ∈ u, ∀ y ∈ v, ¬ G.Adj x y

instance crossDec {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : Finset V) : Decidable (Cross G u v) := by
  unfold Cross
  infer_instance

/-- Counting independent sets of `G` on `s₁ ∪ s₂` (`s₁`, `s₂` disjoint) as pairs of
independent sets on the parts with the cross-compatibility condition. -/
theorem split_count {V : Type} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {s₁ s₂ : Finset V} (hdisj : Disjoint s₁ s₂) (m : ℕ) :
    ((sideFam G (s₁ ∪ s₂)).filter (fun t => t.card = m)).card =
      ∑ u ∈ (sideFam G s₁).filter (fun u => u.card ≤ m),
        ((sideFam G s₂).filter (fun v => v.card = m - u.card ∧ Cross G u v)).card := by
  classical
  rw [← Finset.card_sigma]
  have hT : ∀ t, t ∈ sideFam G (s₁ ∪ s₂) → t ⊆ s₁ ∪ s₂ ∧ IndS G t := by
    intro t ht
    rw [sideFam_apply] at ht
    exact ⟨(Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1),
      (Finset.mem_filter.mp ht).2⟩
  have ds : ∀ u, u ⊆ s₁ → ∀ v, v ⊆ s₂ → Disjoint u v := by
    intro u hu v hv
    exact Finset.disjoint_left.mpr fun a h1 h2 => Finset.disjoint_left.mp hdisj (hu h1) (hv h2)
  have cu : ∀ (u v : Finset V), Disjoint u v → (u ∪ v).card = u.card + v.card := by
    intro u v huv
    have h1 := Finset.card_union_add_card_inter u v
    rw [Finset.disjoint_iff_inter_eq_empty.mp huv, Finset.card_empty] at h1
    omega
  have hrec : ∀ t, t ⊆ s₁ ∪ s₂ → (t ∩ s₁) ∪ (t ∩ s₂) = t := by
    intro t hsub
    refine Finset.ext fun x => Iff.intro ?_ ?_
    · intro h
      rcases Finset.mem_union.mp h with h1 | h1
      · exact (Finset.mem_inter.mp h1).1
      · exact (Finset.mem_inter.mp h1).1
    · intro h
      rcases Finset.mem_union.mp (hsub h) with hs1 | hs2
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨h, hs1⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨h, hs2⟩))
  have hsplitcard : ∀ t, t ⊆ s₁ ∪ s₂ → (t ∩ s₁).card + (t ∩ s₂).card = t.card := by
    intro t hsub
    have h1 := hrec t hsub
    have h2 := congr_arg Finset.card h1
    exact (cu (t ∩ s₁) (t ∩ s₂) (ds (t ∩ s₁) Finset.inter_subset_right
      (t ∩ s₂) Finset.inter_subset_right)).symm.trans h2
  have hrecon : ∀ (u v : Finset V), u ⊆ s₁ → v ⊆ s₂ →
      (u ∪ v) ∩ s₁ = u ∧ (u ∪ v) ∩ s₂ = v := by
    intro u v hu hv
    refine ⟨Finset.ext fun x => ⟨?_, fun h => Finset.mem_inter.mpr
          ⟨Finset.mem_union.mpr (Or.inl h), hu h⟩⟩,
      Finset.ext fun x => ⟨?_, fun h => Finset.mem_inter.mpr
          ⟨Finset.mem_union.mpr (Or.inr h), hv h⟩⟩⟩
    · intro h
      obtain ⟨huv, hxs1⟩ := Finset.mem_inter.mp h
      rcases Finset.mem_union.mp huv with hxu | hxv
      · exact hxu
      · exact (Finset.disjoint_left.mp hdisj hxs1 (hv hxv)).elim
    · intro h
      obtain ⟨huv, hxs2⟩ := Finset.mem_inter.mp h
      rcases Finset.mem_union.mp huv with hxu | hxv
      · exact (Finset.disjoint_left.mp hdisj (hu hxu) hxs2).elim
      · exact hxv
  refine Finset.card_bij' (fun t ht => ⟨t ∩ s₁, t ∩ s₂⟩) (fun p hp => p.1 ∪ p.2)
    ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨htS, htm⟩ := Finset.mem_filter.mp ht
    obtain ⟨htsub, htind⟩ := hT t htS
    refine Finset.mem_sigma.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
            indS_subset Finset.inter_subset_left htind⟩,
          ((Finset.card_le_card Finset.inter_subset_left).trans (Nat.le_of_eq htm))⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
            indS_subset Finset.inter_subset_left htind⟩, ?_, ?_⟩⟩
    · show (t ∩ s₂).card = m - (t ∩ s₁).card
      have h1 := hsplitcard t htsub
      omega
    · intro x hx y hy hadj
      obtain ⟨hxt, hx1⟩ := Finset.mem_inter.mp hx
      obtain ⟨hyt, hy2⟩ := Finset.mem_inter.mp hy
      by_cases hxy : x = y
      · subst hxy
        exact (Finset.disjoint_left.mp hdisj hx1 hy2).elim
      · exact indS_nonadj htind hxt hyt hxy hadj
  · intro p hp
    rcases p with ⟨u, v⟩
    obtain ⟨hAu, hBv⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hmemS1, hule⟩ := Finset.mem_filter.mp hAu
    obtain ⟨hp1, hind1⟩ := Finset.mem_filter.mp hmemS1
    obtain hu := Finset.mem_powerset.mp hp1
    obtain ⟨hB2, hvcard, hcross⟩ := Finset.mem_filter.mp hBv
    obtain ⟨hp2, hind2⟩ := Finset.mem_filter.mp hB2
    obtain hv := Finset.mem_powerset.mp hp2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.union_subset (le_trans hu Finset.subset_union_left)
          (le_trans hv Finset.subset_union_right)), ?_⟩, ?_⟩
    · intro a ha b hb hne
      rcases Finset.mem_union.mp ha with hau | hav
      · rcases Finset.mem_union.mp hb with bub | biv
        · exact indS_nonadj hind1 hau bub hne
        · exact hcross a hau b biv
      · rcases Finset.mem_union.mp hb with bub | biv
        · exact fun hadj => hcross b bub a hav (G.adj_symm hadj)
        · exact indS_nonadj hind2 hav biv hne
    · show (u ∪ v).card = m
      have hc' : (u ∪ v).card = u.card + v.card := cu u v (ds u hu v hv)
      have hv2 : v.card = m - u.card := hvcard
      have hu2 : u.card ≤ m := hule
      rw [hc', hv2]
      omega
  · intro t ht
    obtain ⟨htS, _⟩ := hT t (Finset.mem_filter.mp ht).1
    exact hrec t htS
  · intro p hp
    rcases p with ⟨u, v⟩
    obtain ⟨hAu, hBv⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hmemS1, _⟩ := Finset.mem_filter.mp hAu
    obtain ⟨hp1, _⟩ := Finset.mem_filter.mp hmemS1
    obtain hu := Finset.mem_powerset.mp hp1
    obtain ⟨hB2, _, _⟩ := Finset.mem_filter.mp hBv
    obtain hp2 := Finset.mem_powerset.mp ((Finset.mem_filter.mp hB2).1)
    obtain h1 := hrecon u v hu hp2
    rw [h1.1, h1.2]

/-!
### Section 4: the generalized Petersen graphs
-/

/-- Adjacency of the generalized Petersen graph `G(n,k)` on `Fin (2*n)`: even
vertices are the outer cycle `u_i = 2i`, odd vertices the inner star `v_i = 2i+1`;
edges are the outer cycle, the inner `k`-star and the spokes `u_i — v_i`. -/
def gpAdj (n k : ℕ) (i j : Fin (2 * n)) : Prop :=
  (i.val ≠ j.val ∧ i.val % 2 = 0 ∧ j.val % 2 = 0 ∧
      ((i.val / 2 + 1) % n = j.val / 2 ∨ (j.val / 2 + 1) % n = i.val / 2)) ∨
  (i.val ≠ j.val ∧ i.val % 2 = 1 ∧ j.val % 2 = 1 ∧
      ((i.val / 2 + k) % n = j.val / 2 ∨ (j.val / 2 + k) % n = i.val / 2)) ∨
  ((i.val % 2 = 1 ∧ j.val % 2 = 0 ∧ i.val / 2 = j.val / 2) ∨
      (i.val % 2 = 0 ∧ j.val % 2 = 1 ∧ i.val / 2 = j.val / 2))

instance gpAdjDec (n k : ℕ) (i j : Fin (2 * n)) : Decidable (gpAdj n k i j) := by
  unfold gpAdj
  infer_instance

theorem gpAdj_irrefl (n k : ℕ) (i : Fin (2 * n)) : ¬ gpAdj n k i i := by
  unfold gpAdj
  intro h
  rcases h with ⟨hne, _, _, _⟩ | ⟨hne, _, _, _⟩ | ⟨_, _, q⟩ | ⟨_, _, q⟩
  · exact absurd rfl hne
  · exact absurd rfl hne
  · omega
  · omega

theorem gpAdj_symm (n k : ℕ) (i j : Fin (2 * n)) : gpAdj n k i j → gpAdj n k j i := by
  unfold gpAdj
  intro h
  rcases h with ⟨hne, h1, h2, h3⟩ | ⟨hne, h1, h2, h3⟩ | ⟨h1, h2, q⟩ | ⟨h1, h2, q⟩
  · exact Or.inl ⟨Ne.symm hne, h2, h1, Or.elim h3 (fun q => Or.inr q) fun q => Or.inl q⟩
  · exact Or.inr (Or.inl ⟨Ne.symm hne, h2, h1,
      Or.elim h3 (fun q => Or.inr q) fun q => Or.inl q⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨h2, h1, q.symm⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨h2, h1, q.symm⟩))

/-- The generalized Petersen graph `G(n,k)` as a simple graph on `Fin (2*n)`. -/
def GP (n k : ℕ) : SimpleGraph (Fin (2 * n)) where
  Adj := gpAdj n k
  symm := Std.Symm.mk (gpAdj_symm n k)
  loopless := Std.Irrefl.mk (gpAdj_irrefl n k)

instance (n k : ℕ) : DecidableRel (GP n k).Adj := gpAdjDec n k

/-- Laguerre-chain helper: adding a higher monomial raises the degree. -/
theorem natDegree_left_chain {p : Polynomial ℝ} {k : ℕ} (hp : p.natDegree ≤ k)
    {a : ℝ} (ha : a ≠ 0) : (p + C a * X ^ (k + 1)).natDegree = k + 1 := by
  refine Nat.le_antisymm (Nat.le_trans (Polynomial.natDegree_add_le _ _)
      (Nat.max_le.mpr ⟨hp.trans (Nat.le_add_right _ 1),
      (Polynomial.natDegree_C_mul_X_pow (k + 1) a ha).le⟩)) ?_
  refine Nat.le_of_not_lt fun hlt => absurd (Polynomial.coeff_eq_zero_of_natDegree_lt hlt) ?_
  intro hCon
  rw [coeff_add, Polynomial.coeff_eq_zero_of_natDegree_lt
      (Nat.lt_of_le_of_lt hp (Nat.lt_add_of_pos_right Nat.zero_lt_one)),
    coeff_C_mul_X_pow, if_pos rfl, zero_add] at hCon
  exact ha hCon

/- #### concrete data for GP(3,1) -/
private def uL31 : List (Fin 6) :=
  (List.finRange 3).map (fun i => ({val := 2 * i.val, isLt := by omega } : Fin 6))
private def vL31 : List (Fin 6) :=
  (List.finRange 3).map (fun i => ({val := 2 * i.val + 1, isLt := by omega } : Fin 6))
private theorem hUniv31 : (Finset.univ : Finset (Fin 6)) = uL31.toFinset ∪ vL31.toFinset := by
  decide
private theorem hDisj31 : Disjoint uL31.toFinset vL31.toFinset := by
  decide
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card31_0 :
    ((sideFam (GP 3 1) Finset.univ).filter (fun t => t.card = 0)).card = 1 := by
  rw [hUniv31, split_count (G := GP 3 1) hDisj31]
  decide
theorem card31_0r :
    ((sideFam (GP 3 1) Finset.univ).filter (fun t => t.card = 0)).card = (1 : ℝ) :=
  by exact_mod_cast card31_0
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card31_1 :
    ((sideFam (GP 3 1) Finset.univ).filter (fun t => t.card = 1)).card = 6 := by
  rw [hUniv31, split_count (G := GP 3 1) hDisj31]
  decide
theorem card31_1r :
    ((sideFam (GP 3 1) Finset.univ).filter (fun t => t.card = 1)).card = (6 : ℝ) :=
  by exact_mod_cast card31_1
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card31_2 :
    ((sideFam (GP 3 1) Finset.univ).filter (fun t => t.card = 2)).card = 6 := by
  rw [hUniv31, split_count (G := GP 3 1) hDisj31]
  decide
theorem card31_2r :
    ((sideFam (GP 3 1) Finset.univ).filter (fun t => t.card = 2)).card = (6 : ℝ) :=
  by exact_mod_cast card31_2
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card31_3 :
    ((sideFam (GP 3 1) Finset.univ).filter (fun t => t.card = 3)).card = 0 := by
  rw [hUniv31, split_count (G := GP 3 1) hDisj31]
  decide
theorem card31_3r :
    ((sideFam (GP 3 1) Finset.univ).filter (fun t => t.card = 3)).card = (0 : ℝ) :=
  by exact_mod_cast card31_3
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card31_4 :
    ((sideFam (GP 3 1) Finset.univ).filter (fun t => t.card = 4)).card = 0 := by
  rw [hUniv31, split_count (G := GP 3 1) hDisj31]
  decide
theorem card31_4r :
    ((sideFam (GP 3 1) Finset.univ).filter (fun t => t.card = 4)).card = (0 : ℝ) :=
  by exact_mod_cast card31_4
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card31_5 :
    ((sideFam (GP 3 1) Finset.univ).filter (fun t => t.card = 5)).card = 0 := by
  rw [hUniv31, split_count (G := GP 3 1) hDisj31]
  decide
theorem card31_5r :
    ((sideFam (GP 3 1) Finset.univ).filter (fun t => t.card = 5)).card = (0 : ℝ) :=
  by exact_mod_cast card31_5
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card31_6 :
    ((sideFam (GP 3 1) Finset.univ).filter (fun t => t.card = 6)).card = 0 := by
  rw [hUniv31, split_count (G := GP 3 1) hDisj31]
  decide
theorem card31_6r :
    ((sideFam (GP 3 1) Finset.univ).filter (fun t => t.card = 6)).card = (0 : ℝ) :=
  by exact_mod_cast card31_6

/- #### concrete data for GP(9,2) -/
private def uL92 : List (Fin 18) :=
  (List.finRange 9).map (fun i => ({val := 2 * i.val, isLt := by omega } : Fin 18))
private def vL92 : List (Fin 18) :=
  (List.finRange 9).map (fun i => ({val := 2 * i.val + 1, isLt := by omega } : Fin 18))
private theorem hUniv92 : (Finset.univ : Finset (Fin 18)) = uL92.toFinset ∪ vL92.toFinset := by
  decide
private theorem hDisj92 : Disjoint uL92.toFinset vL92.toFinset := by
  decide
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card92_0 :
    ((sideFam (GP 9 2) Finset.univ).filter (fun t => t.card = 0)).card = 1 := by
  rw [hUniv92, split_count (G := GP 9 2) hDisj92]
  decide
theorem card92_0r :
    ((sideFam (GP 9 2) Finset.univ).filter (fun t => t.card = 0)).card = (1 : ℝ) :=
  by exact_mod_cast card92_0
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card92_1 :
    ((sideFam (GP 9 2) Finset.univ).filter (fun t => t.card = 1)).card = 18 := by
  rw [hUniv92, split_count (G := GP 9 2) hDisj92]
  decide
theorem card92_1r :
    ((sideFam (GP 9 2) Finset.univ).filter (fun t => t.card = 1)).card = (18 : ℝ) :=
  by exact_mod_cast card92_1
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card92_2 :
    ((sideFam (GP 9 2) Finset.univ).filter (fun t => t.card = 2)).card = 126 := by
  rw [hUniv92, split_count (G := GP 9 2) hDisj92]
  decide
theorem card92_2r :
    ((sideFam (GP 9 2) Finset.univ).filter (fun t => t.card = 2)).card = (126 : ℝ) :=
  by exact_mod_cast card92_2
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card92_3 :
    ((sideFam (GP 9 2) Finset.univ).filter (fun t => t.card = 3)).card = 438 := by
  rw [hUniv92, split_count (G := GP 9 2) hDisj92]
  decide
theorem card92_3r :
    ((sideFam (GP 9 2) Finset.univ).filter (fun t => t.card = 3)).card = (438 : ℝ) :=
  by exact_mod_cast card92_3
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card92_4 :
    ((sideFam (GP 9 2) Finset.univ).filter (fun t => t.card = 4)).card = 801 := by
  rw [hUniv92, split_count (G := GP 9 2) hDisj92]
  decide
theorem card92_4r :
    ((sideFam (GP 9 2) Finset.univ).filter (fun t => t.card = 4)).card = (801 : ℝ) :=
  by exact_mod_cast card92_4
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card92_5 :
    ((sideFam (GP 9 2) Finset.univ).filter (fun t => t.card = 5)).card = 747 := by
  rw [hUniv92, split_count (G := GP 9 2) hDisj92]
  decide
theorem card92_5r :
    ((sideFam (GP 9 2) Finset.univ).filter (fun t => t.card = 5)).card = (747 : ℝ) :=
  by exact_mod_cast card92_5
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card92_6 :
    ((sideFam (GP 9 2) Finset.univ).filter (fun t => t.card = 6)).card = 303 := by
  rw [hUniv92, split_count (G := GP 9 2) hDisj92]
  decide
theorem card92_6r :
    ((sideFam (GP 9 2) Finset.univ).filter (fun t => t.card = 6)).card = (303 : ℝ) :=
  by exact_mod_cast card92_6
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card92_7 :
    ((sideFam (GP 9 2) Finset.univ).filter (fun t => t.card = 7)).card = 27 := by
  rw [hUniv92, split_count (G := GP 9 2) hDisj92]
  decide
theorem card92_7r :
    ((sideFam (GP 9 2) Finset.univ).filter (fun t => t.card = 7)).card = (27 : ℝ) :=
  by exact_mod_cast card92_7
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card92_8 :
    ((sideFam (GP 9 2) Finset.univ).filter (fun t => t.card = 8)).card = 0 := by
  rw [hUniv92, split_count (G := GP 9 2) hDisj92]
  decide
theorem card92_8r :
    ((sideFam (GP 9 2) Finset.univ).filter (fun t => t.card = 8)).card = (0 : ℝ) :=
  by exact_mod_cast card92_8
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card92_9 :
    ((sideFam (GP 9 2) Finset.univ).filter (fun t => t.card = 9)).card = 0 := by
  rw [hUniv92, split_count (G := GP 9 2) hDisj92]
  decide
theorem card92_9r :
    ((sideFam (GP 9 2) Finset.univ).filter (fun t => t.card = 9)).card = (0 : ℝ) :=
  by exact_mod_cast card92_9
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card92_10 :
    ((sideFam (GP 9 2) Finset.univ).filter (fun t => t.card = 10)).card = 0 := by
  rw [hUniv92, split_count (G := GP 9 2) hDisj92]
  decide
theorem card92_10r :
    ((sideFam (GP 9 2) Finset.univ).filter (fun t => t.card = 10)).card = (0 : ℝ) :=
  by exact_mod_cast card92_10
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card92_11 :
    ((sideFam (GP 9 2) Finset.univ).filter (fun t => t.card = 11)).card = 0 := by
  rw [hUniv92, split_count (G := GP 9 2) hDisj92]
  decide
theorem card92_11r :
    ((sideFam (GP 9 2) Finset.univ).filter (fun t => t.card = 11)).card = (0 : ℝ) :=
  by exact_mod_cast card92_11
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card92_12 :
    ((sideFam (GP 9 2) Finset.univ).filter (fun t => t.card = 12)).card = 0 := by
  rw [hUniv92, split_count (G := GP 9 2) hDisj92]
  decide
theorem card92_12r :
    ((sideFam (GP 9 2) Finset.univ).filter (fun t => t.card = 12)).card = (0 : ℝ) :=
  by exact_mod_cast card92_12
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card92_13 :
    ((sideFam (GP 9 2) Finset.univ).filter (fun t => t.card = 13)).card = 0 := by
  rw [hUniv92, split_count (G := GP 9 2) hDisj92]
  decide
theorem card92_13r :
    ((sideFam (GP 9 2) Finset.univ).filter (fun t => t.card = 13)).card = (0 : ℝ) :=
  by exact_mod_cast card92_13
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card92_14 :
    ((sideFam (GP 9 2) Finset.univ).filter (fun t => t.card = 14)).card = 0 := by
  rw [hUniv92, split_count (G := GP 9 2) hDisj92]
  decide
theorem card92_14r :
    ((sideFam (GP 9 2) Finset.univ).filter (fun t => t.card = 14)).card = (0 : ℝ) :=
  by exact_mod_cast card92_14
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card92_15 :
    ((sideFam (GP 9 2) Finset.univ).filter (fun t => t.card = 15)).card = 0 := by
  rw [hUniv92, split_count (G := GP 9 2) hDisj92]
  decide
theorem card92_15r :
    ((sideFam (GP 9 2) Finset.univ).filter (fun t => t.card = 15)).card = (0 : ℝ) :=
  by exact_mod_cast card92_15
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card92_16 :
    ((sideFam (GP 9 2) Finset.univ).filter (fun t => t.card = 16)).card = 0 := by
  rw [hUniv92, split_count (G := GP 9 2) hDisj92]
  decide
theorem card92_16r :
    ((sideFam (GP 9 2) Finset.univ).filter (fun t => t.card = 16)).card = (0 : ℝ) :=
  by exact_mod_cast card92_16
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card92_17 :
    ((sideFam (GP 9 2) Finset.univ).filter (fun t => t.card = 17)).card = 0 := by
  rw [hUniv92, split_count (G := GP 9 2) hDisj92]
  decide
theorem card92_17r :
    ((sideFam (GP 9 2) Finset.univ).filter (fun t => t.card = 17)).card = (0 : ℝ) :=
  by exact_mod_cast card92_17
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card92_18 :
    ((sideFam (GP 9 2) Finset.univ).filter (fun t => t.card = 18)).card = 0 := by
  rw [hUniv92, split_count (G := GP 9 2) hDisj92]
  decide
theorem card92_18r :
    ((sideFam (GP 9 2) Finset.univ).filter (fun t => t.card = 18)).card = (0 : ℝ) :=
  by exact_mod_cast card92_18

/- #### concrete data for GP(10,2) -/
private def uL102 : List (Fin 20) :=
  (List.finRange 10).map (fun i => ({val := 2 * i.val, isLt := by omega } : Fin 20))
private def vL102 : List (Fin 20) :=
  (List.finRange 10).map (fun i => ({val := 2 * i.val + 1, isLt := by omega } : Fin 20))
private theorem hUniv102 : (Finset.univ : Finset (Fin 20)) = uL102.toFinset ∪ vL102.toFinset := by
  decide
private theorem hDisj102 : Disjoint uL102.toFinset vL102.toFinset := by
  decide
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card102_0 :
    ((sideFam (GP 10 2) Finset.univ).filter (fun t => t.card = 0)).card = 1 := by
  rw [hUniv102, split_count (G := GP 10 2) hDisj102]
  decide
theorem card102_0r :
    ((sideFam (GP 10 2) Finset.univ).filter (fun t => t.card = 0)).card = (1 : ℝ) :=
  by exact_mod_cast card102_0
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card102_1 :
    ((sideFam (GP 10 2) Finset.univ).filter (fun t => t.card = 1)).card = 20 := by
  rw [hUniv102, split_count (G := GP 10 2) hDisj102]
  decide
theorem card102_1r :
    ((sideFam (GP 10 2) Finset.univ).filter (fun t => t.card = 1)).card = (20 : ℝ) :=
  by exact_mod_cast card102_1
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card102_2 :
    ((sideFam (GP 10 2) Finset.univ).filter (fun t => t.card = 2)).card = 160 := by
  rw [hUniv102, split_count (G := GP 10 2) hDisj102]
  decide
theorem card102_2r :
    ((sideFam (GP 10 2) Finset.univ).filter (fun t => t.card = 2)).card = (160 : ℝ) :=
  by exact_mod_cast card102_2
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card102_3 :
    ((sideFam (GP 10 2) Finset.univ).filter (fun t => t.card = 3)).card = 660 := by
  rw [hUniv102, split_count (G := GP 10 2) hDisj102]
  decide
theorem card102_3r :
    ((sideFam (GP 10 2) Finset.univ).filter (fun t => t.card = 3)).card = (660 : ℝ) :=
  by exact_mod_cast card102_3
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card102_4 :
    ((sideFam (GP 10 2) Finset.univ).filter (fun t => t.card = 4)).card = 1510 := by
  rw [hUniv102, split_count (G := GP 10 2) hDisj102]
  decide
theorem card102_4r :
    ((sideFam (GP 10 2) Finset.univ).filter (fun t => t.card = 4)).card = (1510 : ℝ) :=
  by exact_mod_cast card102_4
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card102_5 :
    ((sideFam (GP 10 2) Finset.univ).filter (fun t => t.card = 5)).card = 1912 := by
  rw [hUniv102, split_count (G := GP 10 2) hDisj102]
  decide
theorem card102_5r :
    ((sideFam (GP 10 2) Finset.univ).filter (fun t => t.card = 5)).card = (1912 : ℝ) :=
  by exact_mod_cast card102_5
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card102_6 :
    ((sideFam (GP 10 2) Finset.univ).filter (fun t => t.card = 6)).card = 1240 := by
  rw [hUniv102, split_count (G := GP 10 2) hDisj102]
  decide
theorem card102_6r :
    ((sideFam (GP 10 2) Finset.univ).filter (fun t => t.card = 6)).card = (1240 : ℝ) :=
  by exact_mod_cast card102_6
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card102_7 :
    ((sideFam (GP 10 2) Finset.univ).filter (fun t => t.card = 7)).card = 320 := by
  rw [hUniv102, split_count (G := GP 10 2) hDisj102]
  decide
theorem card102_7r :
    ((sideFam (GP 10 2) Finset.univ).filter (fun t => t.card = 7)).card = (320 : ℝ) :=
  by exact_mod_cast card102_7
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card102_8 :
    ((sideFam (GP 10 2) Finset.univ).filter (fun t => t.card = 8)).card = 5 := by
  rw [hUniv102, split_count (G := GP 10 2) hDisj102]
  decide
theorem card102_8r :
    ((sideFam (GP 10 2) Finset.univ).filter (fun t => t.card = 8)).card = (5 : ℝ) :=
  by exact_mod_cast card102_8
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card102_9 :
    ((sideFam (GP 10 2) Finset.univ).filter (fun t => t.card = 9)).card = 0 := by
  rw [hUniv102, split_count (G := GP 10 2) hDisj102]
  decide
theorem card102_9r :
    ((sideFam (GP 10 2) Finset.univ).filter (fun t => t.card = 9)).card = (0 : ℝ) :=
  by exact_mod_cast card102_9
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card102_10 :
    ((sideFam (GP 10 2) Finset.univ).filter (fun t => t.card = 10)).card = 0 := by
  rw [hUniv102, split_count (G := GP 10 2) hDisj102]
  decide
theorem card102_10r :
    ((sideFam (GP 10 2) Finset.univ).filter (fun t => t.card = 10)).card = (0 : ℝ) :=
  by exact_mod_cast card102_10
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card102_11 :
    ((sideFam (GP 10 2) Finset.univ).filter (fun t => t.card = 11)).card = 0 := by
  rw [hUniv102, split_count (G := GP 10 2) hDisj102]
  decide
theorem card102_11r :
    ((sideFam (GP 10 2) Finset.univ).filter (fun t => t.card = 11)).card = (0 : ℝ) :=
  by exact_mod_cast card102_11
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card102_12 :
    ((sideFam (GP 10 2) Finset.univ).filter (fun t => t.card = 12)).card = 0 := by
  rw [hUniv102, split_count (G := GP 10 2) hDisj102]
  decide
theorem card102_12r :
    ((sideFam (GP 10 2) Finset.univ).filter (fun t => t.card = 12)).card = (0 : ℝ) :=
  by exact_mod_cast card102_12
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card102_13 :
    ((sideFam (GP 10 2) Finset.univ).filter (fun t => t.card = 13)).card = 0 := by
  rw [hUniv102, split_count (G := GP 10 2) hDisj102]
  decide
theorem card102_13r :
    ((sideFam (GP 10 2) Finset.univ).filter (fun t => t.card = 13)).card = (0 : ℝ) :=
  by exact_mod_cast card102_13
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card102_14 :
    ((sideFam (GP 10 2) Finset.univ).filter (fun t => t.card = 14)).card = 0 := by
  rw [hUniv102, split_count (G := GP 10 2) hDisj102]
  decide
theorem card102_14r :
    ((sideFam (GP 10 2) Finset.univ).filter (fun t => t.card = 14)).card = (0 : ℝ) :=
  by exact_mod_cast card102_14
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card102_15 :
    ((sideFam (GP 10 2) Finset.univ).filter (fun t => t.card = 15)).card = 0 := by
  rw [hUniv102, split_count (G := GP 10 2) hDisj102]
  decide
theorem card102_15r :
    ((sideFam (GP 10 2) Finset.univ).filter (fun t => t.card = 15)).card = (0 : ℝ) :=
  by exact_mod_cast card102_15
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card102_16 :
    ((sideFam (GP 10 2) Finset.univ).filter (fun t => t.card = 16)).card = 0 := by
  rw [hUniv102, split_count (G := GP 10 2) hDisj102]
  decide
theorem card102_16r :
    ((sideFam (GP 10 2) Finset.univ).filter (fun t => t.card = 16)).card = (0 : ℝ) :=
  by exact_mod_cast card102_16
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card102_17 :
    ((sideFam (GP 10 2) Finset.univ).filter (fun t => t.card = 17)).card = 0 := by
  rw [hUniv102, split_count (G := GP 10 2) hDisj102]
  decide
theorem card102_17r :
    ((sideFam (GP 10 2) Finset.univ).filter (fun t => t.card = 17)).card = (0 : ℝ) :=
  by exact_mod_cast card102_17
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card102_18 :
    ((sideFam (GP 10 2) Finset.univ).filter (fun t => t.card = 18)).card = 0 := by
  rw [hUniv102, split_count (G := GP 10 2) hDisj102]
  decide
theorem card102_18r :
    ((sideFam (GP 10 2) Finset.univ).filter (fun t => t.card = 18)).card = (0 : ℝ) :=
  by exact_mod_cast card102_18
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card102_19 :
    ((sideFam (GP 10 2) Finset.univ).filter (fun t => t.card = 19)).card = 0 := by
  rw [hUniv102, split_count (G := GP 10 2) hDisj102]
  decide
theorem card102_19r :
    ((sideFam (GP 10 2) Finset.univ).filter (fun t => t.card = 19)).card = (0 : ℝ) :=
  by exact_mod_cast card102_19
set_option maxRecDepth 1000000 in set_option maxHeartbeats 40000000 in
theorem card102_20 :
    ((sideFam (GP 10 2) Finset.univ).filter (fun t => t.card = 20)).card = 0 := by
  rw [hUniv102, split_count (G := GP 10 2) hDisj102]
  decide
theorem card102_20r :
    ((sideFam (GP 10 2) Finset.univ).filter (fun t => t.card = 20)).card = (0 : ℝ) :=
  by exact_mod_cast card102_20


end ConjectureDisproofs
