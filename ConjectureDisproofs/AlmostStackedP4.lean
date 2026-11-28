import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Rel
import Mathlib.Order.Interval.Finset.Nat

namespace ConjectureDisproofs

open BigOperators Finset

/-!
# Refutation of the Almost Stacked Hypothesis for P4 (arXiv:2610.09650v1, Hypothesis 3.2(1))

The Almost Stacked Hypothesis (Csernak–Soukup) asserts that for every finite connected
graph G, `stack(G)` — the least `t ≥ 2` such that *every* configuration of size `t` is
stackable — equals the least `t ≥ 2` such that every *almost stacked* configuration of
size `t` is stackable (almost stacked: at most one vertex carries ≥ 2 pebbles).

We formalize pebbling on the path P4 and refute item (1) for G = P4 by rigorous finite
computation (kernel `decide`; no `native_decide`, no `sorry`). The verified facts:

* every almost stacked configuration of size 12 on P4 is stackable, and for each
  `2 ≤ t ≤ 11` an explicit almost stacked non-stackable witness of size `t` shows the
  almost-stacked threshold of P4 is exactly 12;
* `w12c = (3,0,0,9)` has size 12, is not almost stacked, and is not stackable;
* `w14 = (13,0,0,1)` (the paper's `c₄^13`, its Theorem 4.3 at `n = 4, m = 13`) is
  almost stacked of size 14 and not stackable.

Consequently no integer is simultaneously the stacking threshold and the
almost-stacked threshold for P4, refuting Hypothesis 3.2(1).

Machine-checked certificates:
* positive facts: explicit forward move sequences (one per almost-stacked size-12
  configuration) verified by the kernel;
* negative facts: explicit forward reachable sets (one per witness), each verified
  closed under successors and containing no stacked configuration by the kernel;
  combined with the completeness lemma `mem_of_recedes` (exact backward search is
  avoided deliberately — it does not terminate within kernel heartbeats).
-/

/-!
### Section 1: configurations on P4 and the pebbling relation
-/

/-- A configuration on P4: pebbles at vertices `0, 1, 2, 3` (`(c₀, c₁, c₂, c₃)`). -/
abbrev P4Config := Nat × Nat × Nat × Nat

/-- Adjacency on P4: vertices differ by exactly one. -/
def p4Adj (u v : Fin 4) : Prop := (u.val + 1 = v.val) ∨ (v.val + 1 = u.val)

instance : DecidableRel p4Adj := fun _ _ => by unfold p4Adj; infer_instance

/-- Pebbles at vertex `i`. -/
def p4Get (c : P4Config) (i : Fin 4) : ℕ :=
  match i.val with
  | 0 => c.1
  | 1 => c.2.1
  | 2 => c.2.2.1
  | 3 => c.2.2.2
  | _ => 0

/-- Replace the pebble count at vertex `i` by `v`. -/
def p4Set (c : P4Config) (i : Fin 4) (v : ℕ) : P4Config :=
  match i.val with
  | 0 => (v, c.2.1, c.2.2.1, c.2.2.2)
  | 1 => (c.1, v, c.2.2.1, c.2.2.2)
  | 2 => (c.1, c.2.1, v, c.2.2.2)
  | 3 => (c.1, c.2.1, c.2.2.1, v)
  | _ => c

/-- The pebbling move: remove two pebbles from `u`, add one to the neighbor `v`. -/
def p4Step (u v : Fin 4) (c : P4Config) : P4Config :=
  p4Set (p4Set c u (p4Get c u - 2)) v (p4Get c v + 1)

/-- The total number of pebbles. -/
def p4Size (c : P4Config) : ℕ := c.1 + c.2.1 + c.2.2.1 + c.2.2.2

/-- A single pebbling step: remove two pebbles from `u`, add one to the neighbor `v`. -/
def P4PebbleStep : P4Config → P4Config → Prop := fun c c' =>
  ∃ u v : Fin 4, p4Adj u v ∧ 2 ≤ p4Get c u ∧ c' = p4Step u v c

/-- The reflexive-transitive closure of the step relation. -/
def P4Recedes : P4Config → P4Config → Prop := Relation.ReflTransGen P4PebbleStep

/-- Stacked: at most one vertex carries pebbles. -/
@[reducible] def P4Stacked (c : P4Config) : Prop := ∃ w : Fin 4, ∀ u : Fin 4, u = w ∨ p4Get c u = 0

/-- Stackable: some reachable configuration is stacked. -/
def P4Stackable (c : P4Config) : Prop := ∃ c', P4Recedes c c' ∧ P4Stacked c'

/-- Almost stacked: at most one vertex may carry more than one pebble. -/
def P4AlmostStacked (c : P4Config) : Prop := ∃ v0 : Fin 4, ∀ u ≠ v0, p4Get c u ≤ 1

/-!
### Section 2: the finite move set and one-step successor list
-/

/-- The six directed edges of P4. -/
def p4MovesList : List (Fin 4 × Fin 4) :=
  [(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨1, by decide⟩, ⟨0, by decide⟩),
   (⟨1, by decide⟩, ⟨2, by decide⟩), (⟨2, by decide⟩, ⟨1, by decide⟩),
   (⟨2, by decide⟩, ⟨3, by decide⟩), (⟨3, by decide⟩, ⟨2, by decide⟩)]

/-- All one-step successors of a configuration (explicit finite list). -/
def p4SuccSet (c : P4Config) : List P4Config :=
  p4MovesList.filterMap fun p =>
    if 2 ≤ p4Get c p.1 then some (p4Step p.1 p.2 c) else none

/-- Adjacency on P4 is exactly membership in the directed move list. -/
private theorem p4Adj_iff_mem_p4Moves :
    ∀ u v : Fin 4, p4Adj u v ↔ (u, v) ∈ p4MovesList := by
  intro u v
  fin_cases u <;> fin_cases v <;> decide

/-- A step lands in the successor list. -/
private theorem succ_mem {y z : P4Config} (h : P4PebbleStep y z) : z ∈ p4SuccSet y := by
  obtain ⟨u, v, hadj, h2, rfl⟩ := h
  have hmove : (u, v) ∈ p4MovesList := (p4Adj_iff_mem_p4Moves u v).mp hadj
  refine List.mem_filterMap.mpr ⟨(u, v), ⟨hmove, ?_⟩⟩
  show (if 2 ≤ p4Get y u then some (p4Step u v y) else none) = some (p4Step u v y)
  rw [if_pos h2]

/-- Completeness of the explicit reachable list: anything reachable from `a`
  belongs to the list, provided the list is closed under one-step successors. -/
private theorem mem_of_recedes {L : List P4Config} {a : P4Config} (hbase : a ∈ L)
    (hclosed : ∀ s ∈ L, ∀ t ∈ p4SuccSet s, t ∈ L)
    {b : P4Config} (h : P4Recedes a b) : b ∈ L := by
  induction h using Relation.ReflTransGen.rec with
  | refl => exact hbase
  | tail _ hstep ih => exact hclosed _ ih _ (succ_mem hstep)



/-!
### Section 3: the explicit forward certificates for the almost-stacked size-12 configurations
-/

/-- Certificate for (0, 0, 0, 12) (explicit move sequence). -/
private theorem cert_000 : P4Stackable (0, 0, 0, 12) := by
  refine ⟨(0, 0, 0, 12), ?_, ?_⟩
  · exact Relation.ReflTransGen.refl
  · exact ⟨(3 : Fin 4), fun u => by
    fin_cases u
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl⟩

/-- Certificate for (0, 0, 1, 11) (explicit move sequence). -/
private theorem cert_001 : P4Stackable (0, 0, 1, 11) := by
  refine ⟨(0, 0, 0, 10), ?_, ?_⟩
  · have st0 : P4PebbleStep (0, 0, 1, 11) (0, 0, 2, 9) :=
      ⟨(3 : Fin 4), (2 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 9 = 11), rfl⟩
    have st1 : P4PebbleStep (0, 0, 2, 9) (0, 0, 0, 10) :=
      ⟨(2 : Fin 4), (3 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.head st0 Relation.ReflTransGen.refl) st1
  · exact ⟨(3 : Fin 4), fun u => by
    fin_cases u
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl⟩

/-- Certificate for (0, 0, 11, 1) (explicit move sequence). -/
private theorem cert_002 : P4Stackable (0, 0, 11, 1) := by
  refine ⟨(0, 0, 10, 0), ?_, ?_⟩
  · have st0 : P4PebbleStep (0, 0, 11, 1) (0, 0, 9, 2) :=
      ⟨(2 : Fin 4), (3 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 9 = 11), rfl⟩
    have st1 : P4PebbleStep (0, 0, 9, 2) (0, 0, 10, 0) :=
      ⟨(3 : Fin 4), (2 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.head st0 Relation.ReflTransGen.refl) st1
  · exact ⟨(2 : Fin 4), fun u => by
    fin_cases u
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl⟩

/-- Certificate for (0, 0, 12, 0) (explicit move sequence). -/
private theorem cert_003 : P4Stackable (0, 0, 12, 0) := by
  refine ⟨(0, 0, 12, 0), ?_, ?_⟩
  · exact Relation.ReflTransGen.refl
  · exact ⟨(2 : Fin 4), fun u => by
    fin_cases u
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl⟩

/-- Certificate for (0, 1, 0, 11) (explicit move sequence). -/
private theorem cert_004 : P4Stackable (0, 1, 0, 11) := by
  refine ⟨(0, 0, 0, 6), ?_, ?_⟩
  · have st0 : P4PebbleStep (0, 1, 0, 11) (0, 1, 1, 9) :=
      ⟨(3 : Fin 4), (2 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 9 = 11), rfl⟩
    have st1 : P4PebbleStep (0, 1, 1, 9) (0, 1, 2, 7) :=
      ⟨(3 : Fin 4), (2 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 7 = 9), rfl⟩
    have st2 : P4PebbleStep (0, 1, 2, 7) (0, 2, 0, 7) :=
      ⟨(2 : Fin 4), (1 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st3 : P4PebbleStep (0, 2, 0, 7) (0, 0, 1, 7) :=
      ⟨(1 : Fin 4), (2 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st4 : P4PebbleStep (0, 0, 1, 7) (0, 0, 2, 5) :=
      ⟨(3 : Fin 4), (2 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 5 = 7), rfl⟩
    have st5 : P4PebbleStep (0, 0, 2, 5) (0, 0, 0, 6) :=
      ⟨(2 : Fin 4), (3 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.head st0 Relation.ReflTransGen.refl) st1) st2) st3) st4) st5
  · exact ⟨(3 : Fin 4), fun u => by
    fin_cases u
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl⟩

/-- Certificate for (0, 1, 1, 10) (explicit move sequence). -/
private theorem cert_005 : P4Stackable (0, 1, 1, 10) := by
  refine ⟨(0, 0, 0, 7), ?_, ?_⟩
  · have st0 : P4PebbleStep (0, 1, 1, 10) (0, 1, 2, 8) :=
      ⟨(3 : Fin 4), (2 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 8 = 10), rfl⟩
    have st1 : P4PebbleStep (0, 1, 2, 8) (0, 2, 0, 8) :=
      ⟨(2 : Fin 4), (1 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st2 : P4PebbleStep (0, 2, 0, 8) (0, 0, 1, 8) :=
      ⟨(1 : Fin 4), (2 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st3 : P4PebbleStep (0, 0, 1, 8) (0, 0, 2, 6) :=
      ⟨(3 : Fin 4), (2 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 6 = 8), rfl⟩
    have st4 : P4PebbleStep (0, 0, 2, 6) (0, 0, 0, 7) :=
      ⟨(2 : Fin 4), (3 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.head st0 Relation.ReflTransGen.refl) st1) st2) st3) st4
  · exact ⟨(3 : Fin 4), fun u => by
    fin_cases u
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl⟩

/-- Certificate for (0, 1, 10, 1) (explicit move sequence). -/
private theorem cert_006 : P4Stackable (0, 1, 10, 1) := by
  refine ⟨(0, 0, 8, 0), ?_, ?_⟩
  · have st0 : P4PebbleStep (0, 1, 10, 1) (0, 2, 8, 1) :=
      ⟨(2 : Fin 4), (1 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 8 = 10), rfl⟩
    have st1 : P4PebbleStep (0, 2, 8, 1) (0, 0, 9, 1) :=
      ⟨(1 : Fin 4), (2 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st2 : P4PebbleStep (0, 0, 9, 1) (0, 0, 7, 2) :=
      ⟨(2 : Fin 4), (3 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 7 = 9), rfl⟩
    have st3 : P4PebbleStep (0, 0, 7, 2) (0, 0, 8, 0) :=
      ⟨(3 : Fin 4), (2 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.head st0 Relation.ReflTransGen.refl) st1) st2) st3
  · exact ⟨(2 : Fin 4), fun u => by
    fin_cases u
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl⟩

/-- Certificate for (0, 1, 11, 0) (explicit move sequence). -/
private theorem cert_007 : P4Stackable (0, 1, 11, 0) := by
  refine ⟨(0, 0, 10, 0), ?_, ?_⟩
  · have st0 : P4PebbleStep (0, 1, 11, 0) (0, 2, 9, 0) :=
      ⟨(2 : Fin 4), (1 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 9 = 11), rfl⟩
    have st1 : P4PebbleStep (0, 2, 9, 0) (0, 0, 10, 0) :=
      ⟨(1 : Fin 4), (2 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.head st0 Relation.ReflTransGen.refl) st1
  · exact ⟨(2 : Fin 4), fun u => by
    fin_cases u
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl⟩

/-- Certificate for (0, 10, 1, 1) (explicit move sequence). -/
private theorem cert_008 : P4Stackable (0, 10, 1, 1) := by
  refine ⟨(0, 7, 0, 0), ?_, ?_⟩
  · have st0 : P4PebbleStep (0, 10, 1, 1) (0, 8, 2, 1) :=
      ⟨(1 : Fin 4), (2 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 8 = 10), rfl⟩
    have st1 : P4PebbleStep (0, 8, 2, 1) (0, 6, 3, 1) :=
      ⟨(1 : Fin 4), (2 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 6 = 8), rfl⟩
    have st2 : P4PebbleStep (0, 6, 3, 1) (0, 6, 1, 2) :=
      ⟨(2 : Fin 4), (3 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 1 = 3), rfl⟩
    have st3 : P4PebbleStep (0, 6, 1, 2) (0, 6, 2, 0) :=
      ⟨(3 : Fin 4), (2 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st4 : P4PebbleStep (0, 6, 2, 0) (0, 7, 0, 0) :=
      ⟨(2 : Fin 4), (1 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.head st0 Relation.ReflTransGen.refl) st1) st2) st3) st4
  · exact ⟨(1 : Fin 4), fun u => by
    fin_cases u
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl⟩

/-- Certificate for (0, 11, 0, 1) (explicit move sequence). -/
private theorem cert_009 : P4Stackable (0, 11, 0, 1) := by
  refine ⟨(0, 6, 0, 0), ?_, ?_⟩
  · have st0 : P4PebbleStep (0, 11, 0, 1) (0, 9, 1, 1) :=
      ⟨(1 : Fin 4), (2 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 9 = 11), rfl⟩
    have st1 : P4PebbleStep (0, 9, 1, 1) (0, 7, 2, 1) :=
      ⟨(1 : Fin 4), (2 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 7 = 9), rfl⟩
    have st2 : P4PebbleStep (0, 7, 2, 1) (0, 5, 3, 1) :=
      ⟨(1 : Fin 4), (2 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 5 = 7), rfl⟩
    have st3 : P4PebbleStep (0, 5, 3, 1) (0, 5, 1, 2) :=
      ⟨(2 : Fin 4), (3 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 1 = 3), rfl⟩
    have st4 : P4PebbleStep (0, 5, 1, 2) (0, 5, 2, 0) :=
      ⟨(3 : Fin 4), (2 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st5 : P4PebbleStep (0, 5, 2, 0) (0, 6, 0, 0) :=
      ⟨(2 : Fin 4), (1 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.head st0 Relation.ReflTransGen.refl) st1) st2) st3) st4) st5
  · exact ⟨(1 : Fin 4), fun u => by
    fin_cases u
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl⟩

/-- Certificate for (0, 11, 1, 0) (explicit move sequence). -/
private theorem cert_010 : P4Stackable (0, 11, 1, 0) := by
  refine ⟨(0, 10, 0, 0), ?_, ?_⟩
  · have st0 : P4PebbleStep (0, 11, 1, 0) (0, 9, 2, 0) :=
      ⟨(1 : Fin 4), (2 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 9 = 11), rfl⟩
    have st1 : P4PebbleStep (0, 9, 2, 0) (0, 10, 0, 0) :=
      ⟨(2 : Fin 4), (1 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.head st0 Relation.ReflTransGen.refl) st1
  · exact ⟨(1 : Fin 4), fun u => by
    fin_cases u
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl⟩

/-- Certificate for (0, 12, 0, 0) (explicit move sequence). -/
private theorem cert_011 : P4Stackable (0, 12, 0, 0) := by
  refine ⟨(0, 12, 0, 0), ?_, ?_⟩
  · exact Relation.ReflTransGen.refl
  · exact ⟨(1 : Fin 4), fun u => by
    fin_cases u
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl⟩

/-- Certificate for (1, 0, 0, 11) (explicit move sequence). -/
private theorem cert_012 : P4Stackable (1, 0, 0, 11) := by
  refine ⟨(2, 0, 0, 0), ?_, ?_⟩
  · have st0 : P4PebbleStep (1, 0, 0, 11) (1, 0, 1, 9) :=
      ⟨(3 : Fin 4), (2 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 9 = 11), rfl⟩
    have st1 : P4PebbleStep (1, 0, 1, 9) (1, 0, 2, 7) :=
      ⟨(3 : Fin 4), (2 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 7 = 9), rfl⟩
    have st2 : P4PebbleStep (1, 0, 2, 7) (1, 1, 0, 7) :=
      ⟨(2 : Fin 4), (1 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st3 : P4PebbleStep (1, 1, 0, 7) (1, 1, 1, 5) :=
      ⟨(3 : Fin 4), (2 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 5 = 7), rfl⟩
    have st4 : P4PebbleStep (1, 1, 1, 5) (1, 1, 2, 3) :=
      ⟨(3 : Fin 4), (2 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 3 = 5), rfl⟩
    have st5 : P4PebbleStep (1, 1, 2, 3) (1, 1, 0, 4) :=
      ⟨(2 : Fin 4), (3 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st6 : P4PebbleStep (1, 1, 0, 4) (1, 1, 1, 2) :=
      ⟨(3 : Fin 4), (2 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 2 = 4), rfl⟩
    have st7 : P4PebbleStep (1, 1, 1, 2) (1, 1, 2, 0) :=
      ⟨(3 : Fin 4), (2 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st8 : P4PebbleStep (1, 1, 2, 0) (1, 2, 0, 0) :=
      ⟨(2 : Fin 4), (1 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st9 : P4PebbleStep (1, 2, 0, 0) (2, 0, 0, 0) :=
      ⟨(1 : Fin 4), (0 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.head st0 Relation.ReflTransGen.refl) st1) st2) st3) st4) st5) st6) st7) st8) st9
  · exact ⟨(0 : Fin 4), fun u => by
    fin_cases u
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl⟩

/-- Certificate for (1, 0, 1, 10) (explicit move sequence). -/
private theorem cert_013 : P4Stackable (1, 0, 1, 10) := by
  refine ⟨(0, 2, 0, 0), ?_, ?_⟩
  · have st0 : P4PebbleStep (1, 0, 1, 10) (1, 0, 2, 8) :=
      ⟨(3 : Fin 4), (2 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 8 = 10), rfl⟩
    have st1 : P4PebbleStep (1, 0, 2, 8) (1, 1, 0, 8) :=
      ⟨(2 : Fin 4), (1 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st2 : P4PebbleStep (1, 1, 0, 8) (1, 1, 1, 6) :=
      ⟨(3 : Fin 4), (2 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 6 = 8), rfl⟩
    have st3 : P4PebbleStep (1, 1, 1, 6) (1, 1, 2, 4) :=
      ⟨(3 : Fin 4), (2 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 4 = 6), rfl⟩
    have st4 : P4PebbleStep (1, 1, 2, 4) (1, 2, 0, 4) :=
      ⟨(2 : Fin 4), (1 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st5 : P4PebbleStep (1, 2, 0, 4) (2, 0, 0, 4) :=
      ⟨(1 : Fin 4), (0 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st6 : P4PebbleStep (2, 0, 0, 4) (0, 1, 0, 4) :=
      ⟨(0 : Fin 4), (1 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st7 : P4PebbleStep (0, 1, 0, 4) (0, 1, 1, 2) :=
      ⟨(3 : Fin 4), (2 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 2 = 4), rfl⟩
    have st8 : P4PebbleStep (0, 1, 1, 2) (0, 1, 2, 0) :=
      ⟨(3 : Fin 4), (2 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st9 : P4PebbleStep (0, 1, 2, 0) (0, 2, 0, 0) :=
      ⟨(2 : Fin 4), (1 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.head st0 Relation.ReflTransGen.refl) st1) st2) st3) st4) st5) st6) st7) st8) st9
  · exact ⟨(1 : Fin 4), fun u => by
    fin_cases u
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl⟩

/-- Certificate for (1, 0, 10, 1) (explicit move sequence). -/
private theorem cert_014 : P4Stackable (1, 0, 10, 1) := by
  refine ⟨(0, 0, 4, 0), ?_, ?_⟩
  · have st0 : P4PebbleStep (1, 0, 10, 1) (1, 1, 8, 1) :=
      ⟨(2 : Fin 4), (1 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 8 = 10), rfl⟩
    have st1 : P4PebbleStep (1, 1, 8, 1) (1, 2, 6, 1) :=
      ⟨(2 : Fin 4), (1 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 6 = 8), rfl⟩
    have st2 : P4PebbleStep (1, 2, 6, 1) (2, 0, 6, 1) :=
      ⟨(1 : Fin 4), (0 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st3 : P4PebbleStep (2, 0, 6, 1) (0, 1, 6, 1) :=
      ⟨(0 : Fin 4), (1 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st4 : P4PebbleStep (0, 1, 6, 1) (0, 2, 4, 1) :=
      ⟨(2 : Fin 4), (1 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 4 = 6), rfl⟩
    have st5 : P4PebbleStep (0, 2, 4, 1) (0, 0, 5, 1) :=
      ⟨(1 : Fin 4), (2 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st6 : P4PebbleStep (0, 0, 5, 1) (0, 0, 3, 2) :=
      ⟨(2 : Fin 4), (3 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 3 = 5), rfl⟩
    have st7 : P4PebbleStep (0, 0, 3, 2) (0, 0, 4, 0) :=
      ⟨(3 : Fin 4), (2 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.head st0 Relation.ReflTransGen.refl) st1) st2) st3) st4) st5) st6) st7
  · exact ⟨(2 : Fin 4), fun u => by
    fin_cases u
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl⟩

/-- Certificate for (1, 0, 11, 0) (explicit move sequence). -/
private theorem cert_015 : P4Stackable (1, 0, 11, 0) := by
  refine ⟨(0, 0, 6, 0), ?_, ?_⟩
  · have st0 : P4PebbleStep (1, 0, 11, 0) (1, 1, 9, 0) :=
      ⟨(2 : Fin 4), (1 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 9 = 11), rfl⟩
    have st1 : P4PebbleStep (1, 1, 9, 0) (1, 2, 7, 0) :=
      ⟨(2 : Fin 4), (1 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 7 = 9), rfl⟩
    have st2 : P4PebbleStep (1, 2, 7, 0) (2, 0, 7, 0) :=
      ⟨(1 : Fin 4), (0 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st3 : P4PebbleStep (2, 0, 7, 0) (0, 1, 7, 0) :=
      ⟨(0 : Fin 4), (1 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st4 : P4PebbleStep (0, 1, 7, 0) (0, 2, 5, 0) :=
      ⟨(2 : Fin 4), (1 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 5 = 7), rfl⟩
    have st5 : P4PebbleStep (0, 2, 5, 0) (0, 0, 6, 0) :=
      ⟨(1 : Fin 4), (2 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.head st0 Relation.ReflTransGen.refl) st1) st2) st3) st4) st5
  · exact ⟨(2 : Fin 4), fun u => by
    fin_cases u
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl⟩

/-- Certificate for (1, 1, 0, 10) (explicit move sequence). -/
private theorem cert_016 : P4Stackable (1, 1, 0, 10) := by
  refine ⟨(0, 0, 2, 0), ?_, ?_⟩
  · have st0 : P4PebbleStep (1, 1, 0, 10) (1, 1, 1, 8) :=
      ⟨(3 : Fin 4), (2 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 8 = 10), rfl⟩
    have st1 : P4PebbleStep (1, 1, 1, 8) (1, 1, 2, 6) :=
      ⟨(3 : Fin 4), (2 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 6 = 8), rfl⟩
    have st2 : P4PebbleStep (1, 1, 2, 6) (1, 2, 0, 6) :=
      ⟨(2 : Fin 4), (1 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st3 : P4PebbleStep (1, 2, 0, 6) (2, 0, 0, 6) :=
      ⟨(1 : Fin 4), (0 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st4 : P4PebbleStep (2, 0, 0, 6) (0, 1, 0, 6) :=
      ⟨(0 : Fin 4), (1 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st5 : P4PebbleStep (0, 1, 0, 6) (0, 1, 1, 4) :=
      ⟨(3 : Fin 4), (2 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 4 = 6), rfl⟩
    have st6 : P4PebbleStep (0, 1, 1, 4) (0, 1, 2, 2) :=
      ⟨(3 : Fin 4), (2 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 2 = 4), rfl⟩
    have st7 : P4PebbleStep (0, 1, 2, 2) (0, 2, 0, 2) :=
      ⟨(2 : Fin 4), (1 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st8 : P4PebbleStep (0, 2, 0, 2) (0, 0, 1, 2) :=
      ⟨(1 : Fin 4), (2 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st9 : P4PebbleStep (0, 0, 1, 2) (0, 0, 2, 0) :=
      ⟨(3 : Fin 4), (2 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.head st0 Relation.ReflTransGen.refl) st1) st2) st3) st4) st5) st6) st7) st8) st9
  · exact ⟨(2 : Fin 4), fun u => by
    fin_cases u
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl⟩

/-- Certificate for (1, 1, 1, 9) (explicit move sequence). -/
private theorem cert_017 : P4Stackable (1, 1, 1, 9) := by
  refine ⟨(0, 0, 0, 2), ?_, ?_⟩
  · have st0 : P4PebbleStep (1, 1, 1, 9) (1, 1, 2, 7) :=
      ⟨(3 : Fin 4), (2 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 7 = 9), rfl⟩
    have st1 : P4PebbleStep (1, 1, 2, 7) (1, 2, 0, 7) :=
      ⟨(2 : Fin 4), (1 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st2 : P4PebbleStep (1, 2, 0, 7) (2, 0, 0, 7) :=
      ⟨(1 : Fin 4), (0 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st3 : P4PebbleStep (2, 0, 0, 7) (0, 1, 0, 7) :=
      ⟨(0 : Fin 4), (1 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st4 : P4PebbleStep (0, 1, 0, 7) (0, 1, 1, 5) :=
      ⟨(3 : Fin 4), (2 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 5 = 7), rfl⟩
    have st5 : P4PebbleStep (0, 1, 1, 5) (0, 1, 2, 3) :=
      ⟨(3 : Fin 4), (2 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 3 = 5), rfl⟩
    have st6 : P4PebbleStep (0, 1, 2, 3) (0, 2, 0, 3) :=
      ⟨(2 : Fin 4), (1 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st7 : P4PebbleStep (0, 2, 0, 3) (0, 0, 1, 3) :=
      ⟨(1 : Fin 4), (2 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st8 : P4PebbleStep (0, 0, 1, 3) (0, 0, 2, 1) :=
      ⟨(3 : Fin 4), (2 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 1 = 3), rfl⟩
    have st9 : P4PebbleStep (0, 0, 2, 1) (0, 0, 0, 2) :=
      ⟨(2 : Fin 4), (3 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.head st0 Relation.ReflTransGen.refl) st1) st2) st3) st4) st5) st6) st7) st8) st9
  · exact ⟨(3 : Fin 4), fun u => by
    fin_cases u
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl⟩

/-- Certificate for (1, 1, 10, 0) (explicit move sequence). -/
private theorem cert_018 : P4Stackable (1, 1, 10, 0) := by
  refine ⟨(0, 0, 7, 0), ?_, ?_⟩
  · have st0 : P4PebbleStep (1, 1, 10, 0) (1, 2, 8, 0) :=
      ⟨(2 : Fin 4), (1 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 8 = 10), rfl⟩
    have st1 : P4PebbleStep (1, 2, 8, 0) (2, 0, 8, 0) :=
      ⟨(1 : Fin 4), (0 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st2 : P4PebbleStep (2, 0, 8, 0) (0, 1, 8, 0) :=
      ⟨(0 : Fin 4), (1 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st3 : P4PebbleStep (0, 1, 8, 0) (0, 2, 6, 0) :=
      ⟨(2 : Fin 4), (1 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 6 = 8), rfl⟩
    have st4 : P4PebbleStep (0, 2, 6, 0) (0, 0, 7, 0) :=
      ⟨(1 : Fin 4), (2 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.head st0 Relation.ReflTransGen.refl) st1) st2) st3) st4
  · exact ⟨(2 : Fin 4), fun u => by
    fin_cases u
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl⟩

/-- Certificate for (1, 1, 9, 1) (explicit move sequence). -/
private theorem cert_019 : P4Stackable (1, 1, 9, 1) := by
  refine ⟨(0, 0, 5, 0), ?_, ?_⟩
  · have st0 : P4PebbleStep (1, 1, 9, 1) (1, 2, 7, 1) :=
      ⟨(2 : Fin 4), (1 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 7 = 9), rfl⟩
    have st1 : P4PebbleStep (1, 2, 7, 1) (2, 0, 7, 1) :=
      ⟨(1 : Fin 4), (0 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st2 : P4PebbleStep (2, 0, 7, 1) (0, 1, 7, 1) :=
      ⟨(0 : Fin 4), (1 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st3 : P4PebbleStep (0, 1, 7, 1) (0, 2, 5, 1) :=
      ⟨(2 : Fin 4), (1 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 5 = 7), rfl⟩
    have st4 : P4PebbleStep (0, 2, 5, 1) (0, 0, 6, 1) :=
      ⟨(1 : Fin 4), (2 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st5 : P4PebbleStep (0, 0, 6, 1) (0, 0, 4, 2) :=
      ⟨(2 : Fin 4), (3 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 4 = 6), rfl⟩
    have st6 : P4PebbleStep (0, 0, 4, 2) (0, 0, 5, 0) :=
      ⟨(3 : Fin 4), (2 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.head st0 Relation.ReflTransGen.refl) st1) st2) st3) st4) st5) st6
  · exact ⟨(2 : Fin 4), fun u => by
    fin_cases u
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl⟩

/-- Certificate for (1, 10, 0, 1) (explicit move sequence). -/
private theorem cert_020 : P4Stackable (1, 10, 0, 1) := by
  refine ⟨(0, 4, 0, 0), ?_, ?_⟩
  · have st0 : P4PebbleStep (1, 10, 0, 1) (2, 8, 0, 1) :=
      ⟨(1 : Fin 4), (0 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 8 = 10), rfl⟩
    have st1 : P4PebbleStep (2, 8, 0, 1) (0, 9, 0, 1) :=
      ⟨(0 : Fin 4), (1 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st2 : P4PebbleStep (0, 9, 0, 1) (0, 7, 1, 1) :=
      ⟨(1 : Fin 4), (2 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 7 = 9), rfl⟩
    have st3 : P4PebbleStep (0, 7, 1, 1) (0, 5, 2, 1) :=
      ⟨(1 : Fin 4), (2 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 5 = 7), rfl⟩
    have st4 : P4PebbleStep (0, 5, 2, 1) (0, 3, 3, 1) :=
      ⟨(1 : Fin 4), (2 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 3 = 5), rfl⟩
    have st5 : P4PebbleStep (0, 3, 3, 1) (0, 3, 1, 2) :=
      ⟨(2 : Fin 4), (3 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 1 = 3), rfl⟩
    have st6 : P4PebbleStep (0, 3, 1, 2) (0, 3, 2, 0) :=
      ⟨(3 : Fin 4), (2 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st7 : P4PebbleStep (0, 3, 2, 0) (0, 4, 0, 0) :=
      ⟨(2 : Fin 4), (1 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.head st0 Relation.ReflTransGen.refl) st1) st2) st3) st4) st5) st6) st7
  · exact ⟨(1 : Fin 4), fun u => by
    fin_cases u
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl⟩

/-- Certificate for (1, 10, 1, 0) (explicit move sequence). -/
private theorem cert_021 : P4Stackable (1, 10, 1, 0) := by
  refine ⟨(0, 8, 0, 0), ?_, ?_⟩
  · have st0 : P4PebbleStep (1, 10, 1, 0) (2, 8, 1, 0) :=
      ⟨(1 : Fin 4), (0 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 8 = 10), rfl⟩
    have st1 : P4PebbleStep (2, 8, 1, 0) (0, 9, 1, 0) :=
      ⟨(0 : Fin 4), (1 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st2 : P4PebbleStep (0, 9, 1, 0) (0, 7, 2, 0) :=
      ⟨(1 : Fin 4), (2 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 7 = 9), rfl⟩
    have st3 : P4PebbleStep (0, 7, 2, 0) (0, 8, 0, 0) :=
      ⟨(2 : Fin 4), (1 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.head st0 Relation.ReflTransGen.refl) st1) st2) st3
  · exact ⟨(1 : Fin 4), fun u => by
    fin_cases u
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl⟩

/-- Certificate for (1, 11, 0, 0) (explicit move sequence). -/
private theorem cert_022 : P4Stackable (1, 11, 0, 0) := by
  refine ⟨(0, 10, 0, 0), ?_, ?_⟩
  · have st0 : P4PebbleStep (1, 11, 0, 0) (2, 9, 0, 0) :=
      ⟨(1 : Fin 4), (0 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 9 = 11), rfl⟩
    have st1 : P4PebbleStep (2, 9, 0, 0) (0, 10, 0, 0) :=
      ⟨(0 : Fin 4), (1 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.head st0 Relation.ReflTransGen.refl) st1
  · exact ⟨(1 : Fin 4), fun u => by
    fin_cases u
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl⟩

/-- Certificate for (1, 9, 1, 1) (explicit move sequence). -/
private theorem cert_023 : P4Stackable (1, 9, 1, 1) := by
  refine ⟨(0, 5, 0, 0), ?_, ?_⟩
  · have st0 : P4PebbleStep (1, 9, 1, 1) (2, 7, 1, 1) :=
      ⟨(1 : Fin 4), (0 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 7 = 9), rfl⟩
    have st1 : P4PebbleStep (2, 7, 1, 1) (0, 8, 1, 1) :=
      ⟨(0 : Fin 4), (1 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st2 : P4PebbleStep (0, 8, 1, 1) (0, 6, 2, 1) :=
      ⟨(1 : Fin 4), (2 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 6 = 8), rfl⟩
    have st3 : P4PebbleStep (0, 6, 2, 1) (0, 4, 3, 1) :=
      ⟨(1 : Fin 4), (2 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 4 = 6), rfl⟩
    have st4 : P4PebbleStep (0, 4, 3, 1) (0, 4, 1, 2) :=
      ⟨(2 : Fin 4), (3 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 1 = 3), rfl⟩
    have st5 : P4PebbleStep (0, 4, 1, 2) (0, 4, 2, 0) :=
      ⟨(3 : Fin 4), (2 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st6 : P4PebbleStep (0, 4, 2, 0) (0, 5, 0, 0) :=
      ⟨(2 : Fin 4), (1 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.head st0 Relation.ReflTransGen.refl) st1) st2) st3) st4) st5) st6
  · exact ⟨(1 : Fin 4), fun u => by
    fin_cases u
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl⟩

/-- Certificate for (10, 0, 1, 1) (explicit move sequence). -/
private theorem cert_024 : P4Stackable (10, 0, 1, 1) := by
  refine ⟨(0, 0, 0, 2), ?_, ?_⟩
  · have st0 : P4PebbleStep (10, 0, 1, 1) (8, 1, 1, 1) :=
      ⟨(0 : Fin 4), (1 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 8 = 10), rfl⟩
    have st1 : P4PebbleStep (8, 1, 1, 1) (6, 2, 1, 1) :=
      ⟨(0 : Fin 4), (1 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 6 = 8), rfl⟩
    have st2 : P4PebbleStep (6, 2, 1, 1) (4, 3, 1, 1) :=
      ⟨(0 : Fin 4), (1 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 4 = 6), rfl⟩
    have st3 : P4PebbleStep (4, 3, 1, 1) (2, 4, 1, 1) :=
      ⟨(0 : Fin 4), (1 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 2 = 4), rfl⟩
    have st4 : P4PebbleStep (2, 4, 1, 1) (0, 5, 1, 1) :=
      ⟨(0 : Fin 4), (1 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st5 : P4PebbleStep (0, 5, 1, 1) (1, 3, 1, 1) :=
      ⟨(1 : Fin 4), (0 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 3 = 5), rfl⟩
    have st6 : P4PebbleStep (1, 3, 1, 1) (2, 1, 1, 1) :=
      ⟨(1 : Fin 4), (0 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 1 = 3), rfl⟩
    have st7 : P4PebbleStep (2, 1, 1, 1) (0, 2, 1, 1) :=
      ⟨(0 : Fin 4), (1 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st8 : P4PebbleStep (0, 2, 1, 1) (0, 0, 2, 1) :=
      ⟨(1 : Fin 4), (2 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st9 : P4PebbleStep (0, 0, 2, 1) (0, 0, 0, 2) :=
      ⟨(2 : Fin 4), (3 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.head st0 Relation.ReflTransGen.refl) st1) st2) st3) st4) st5) st6) st7) st8) st9
  · exact ⟨(3 : Fin 4), fun u => by
    fin_cases u
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl⟩

/-- Certificate for (10, 1, 0, 1) (explicit move sequence). -/
private theorem cert_025 : P4Stackable (10, 1, 0, 1) := by
  refine ⟨(0, 0, 2, 0), ?_, ?_⟩
  · have st0 : P4PebbleStep (10, 1, 0, 1) (8, 2, 0, 1) :=
      ⟨(0 : Fin 4), (1 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 8 = 10), rfl⟩
    have st1 : P4PebbleStep (8, 2, 0, 1) (6, 3, 0, 1) :=
      ⟨(0 : Fin 4), (1 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 6 = 8), rfl⟩
    have st2 : P4PebbleStep (6, 3, 0, 1) (4, 4, 0, 1) :=
      ⟨(0 : Fin 4), (1 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 4 = 6), rfl⟩
    have st3 : P4PebbleStep (4, 4, 0, 1) (2, 5, 0, 1) :=
      ⟨(0 : Fin 4), (1 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 2 = 4), rfl⟩
    have st4 : P4PebbleStep (2, 5, 0, 1) (0, 6, 0, 1) :=
      ⟨(0 : Fin 4), (1 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st5 : P4PebbleStep (0, 6, 0, 1) (0, 4, 1, 1) :=
      ⟨(1 : Fin 4), (2 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 4 = 6), rfl⟩
    have st6 : P4PebbleStep (0, 4, 1, 1) (0, 2, 2, 1) :=
      ⟨(1 : Fin 4), (2 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 2 = 4), rfl⟩
    have st7 : P4PebbleStep (0, 2, 2, 1) (0, 0, 3, 1) :=
      ⟨(1 : Fin 4), (2 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st8 : P4PebbleStep (0, 0, 3, 1) (0, 0, 1, 2) :=
      ⟨(2 : Fin 4), (3 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 1 = 3), rfl⟩
    have st9 : P4PebbleStep (0, 0, 1, 2) (0, 0, 2, 0) :=
      ⟨(3 : Fin 4), (2 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.head st0 Relation.ReflTransGen.refl) st1) st2) st3) st4) st5) st6) st7) st8) st9
  · exact ⟨(2 : Fin 4), fun u => by
    fin_cases u
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl⟩

/-- Certificate for (10, 1, 1, 0) (explicit move sequence). -/
private theorem cert_026 : P4Stackable (10, 1, 1, 0) := by
  refine ⟨(7, 0, 0, 0), ?_, ?_⟩
  · have st0 : P4PebbleStep (10, 1, 1, 0) (8, 2, 1, 0) :=
      ⟨(0 : Fin 4), (1 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 8 = 10), rfl⟩
    have st1 : P4PebbleStep (8, 2, 1, 0) (6, 3, 1, 0) :=
      ⟨(0 : Fin 4), (1 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 6 = 8), rfl⟩
    have st2 : P4PebbleStep (6, 3, 1, 0) (6, 1, 2, 0) :=
      ⟨(1 : Fin 4), (2 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 1 = 3), rfl⟩
    have st3 : P4PebbleStep (6, 1, 2, 0) (6, 2, 0, 0) :=
      ⟨(2 : Fin 4), (1 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st4 : P4PebbleStep (6, 2, 0, 0) (7, 0, 0, 0) :=
      ⟨(1 : Fin 4), (0 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.head st0 Relation.ReflTransGen.refl) st1) st2) st3) st4
  · exact ⟨(0 : Fin 4), fun u => by
    fin_cases u
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl⟩

/-- Certificate for (11, 0, 0, 1) (explicit move sequence). -/
private theorem cert_027 : P4Stackable (11, 0, 0, 1) := by
  refine ⟨(0, 0, 0, 2), ?_, ?_⟩
  · have st0 : P4PebbleStep (11, 0, 0, 1) (9, 1, 0, 1) :=
      ⟨(0 : Fin 4), (1 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 9 = 11), rfl⟩
    have st1 : P4PebbleStep (9, 1, 0, 1) (7, 2, 0, 1) :=
      ⟨(0 : Fin 4), (1 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 7 = 9), rfl⟩
    have st2 : P4PebbleStep (7, 2, 0, 1) (5, 3, 0, 1) :=
      ⟨(0 : Fin 4), (1 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 5 = 7), rfl⟩
    have st3 : P4PebbleStep (5, 3, 0, 1) (3, 4, 0, 1) :=
      ⟨(0 : Fin 4), (1 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 3 = 5), rfl⟩
    have st4 : P4PebbleStep (3, 4, 0, 1) (1, 5, 0, 1) :=
      ⟨(0 : Fin 4), (1 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 1 = 3), rfl⟩
    have st5 : P4PebbleStep (1, 5, 0, 1) (2, 3, 0, 1) :=
      ⟨(1 : Fin 4), (0 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 3 = 5), rfl⟩
    have st6 : P4PebbleStep (2, 3, 0, 1) (0, 4, 0, 1) :=
      ⟨(0 : Fin 4), (1 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st7 : P4PebbleStep (0, 4, 0, 1) (0, 2, 1, 1) :=
      ⟨(1 : Fin 4), (2 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 2 = 4), rfl⟩
    have st8 : P4PebbleStep (0, 2, 1, 1) (0, 0, 2, 1) :=
      ⟨(1 : Fin 4), (2 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st9 : P4PebbleStep (0, 0, 2, 1) (0, 0, 0, 2) :=
      ⟨(2 : Fin 4), (3 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.head st0 Relation.ReflTransGen.refl) st1) st2) st3) st4) st5) st6) st7) st8) st9
  · exact ⟨(3 : Fin 4), fun u => by
    fin_cases u
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl⟩

/-- Certificate for (11, 0, 1, 0) (explicit move sequence). -/
private theorem cert_028 : P4Stackable (11, 0, 1, 0) := by
  refine ⟨(6, 0, 0, 0), ?_, ?_⟩
  · have st0 : P4PebbleStep (11, 0, 1, 0) (9, 1, 1, 0) :=
      ⟨(0 : Fin 4), (1 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 9 = 11), rfl⟩
    have st1 : P4PebbleStep (9, 1, 1, 0) (7, 2, 1, 0) :=
      ⟨(0 : Fin 4), (1 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 7 = 9), rfl⟩
    have st2 : P4PebbleStep (7, 2, 1, 0) (5, 3, 1, 0) :=
      ⟨(0 : Fin 4), (1 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 5 = 7), rfl⟩
    have st3 : P4PebbleStep (5, 3, 1, 0) (5, 1, 2, 0) :=
      ⟨(1 : Fin 4), (2 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 1 = 3), rfl⟩
    have st4 : P4PebbleStep (5, 1, 2, 0) (5, 2, 0, 0) :=
      ⟨(2 : Fin 4), (1 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st5 : P4PebbleStep (5, 2, 0, 0) (6, 0, 0, 0) :=
      ⟨(1 : Fin 4), (0 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.head st0 Relation.ReflTransGen.refl) st1) st2) st3) st4) st5
  · exact ⟨(0 : Fin 4), fun u => by
    fin_cases u
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl⟩

/-- Certificate for (11, 1, 0, 0) (explicit move sequence). -/
private theorem cert_029 : P4Stackable (11, 1, 0, 0) := by
  refine ⟨(10, 0, 0, 0), ?_, ?_⟩
  · have st0 : P4PebbleStep (11, 1, 0, 0) (9, 2, 0, 0) :=
      ⟨(0 : Fin 4), (1 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 9 = 11), rfl⟩
    have st1 : P4PebbleStep (9, 2, 0, 0) (10, 0, 0, 0) :=
      ⟨(1 : Fin 4), (0 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.head st0 Relation.ReflTransGen.refl) st1
  · exact ⟨(0 : Fin 4), fun u => by
    fin_cases u
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl⟩

/-- Certificate for (12, 0, 0, 0) (explicit move sequence). -/
private theorem cert_030 : P4Stackable (12, 0, 0, 0) := by
  refine ⟨(12, 0, 0, 0), ?_, ?_⟩
  · exact Relation.ReflTransGen.refl
  · exact ⟨(0 : Fin 4), fun u => by
    fin_cases u
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inr rfl⟩

/-- Certificate for (9, 1, 1, 1) (explicit move sequence). -/
private theorem cert_031 : P4Stackable (9, 1, 1, 1) := by
  refine ⟨(0, 0, 2, 0), ?_, ?_⟩
  · have st0 : P4PebbleStep (9, 1, 1, 1) (7, 2, 1, 1) :=
      ⟨(0 : Fin 4), (1 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 7 = 9), rfl⟩
    have st1 : P4PebbleStep (7, 2, 1, 1) (5, 3, 1, 1) :=
      ⟨(0 : Fin 4), (1 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 5 = 7), rfl⟩
    have st2 : P4PebbleStep (5, 3, 1, 1) (3, 4, 1, 1) :=
      ⟨(0 : Fin 4), (1 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 3 = 5), rfl⟩
    have st3 : P4PebbleStep (3, 4, 1, 1) (1, 5, 1, 1) :=
      ⟨(0 : Fin 4), (1 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 1 = 3), rfl⟩
    have st4 : P4PebbleStep (1, 5, 1, 1) (2, 3, 1, 1) :=
      ⟨(1 : Fin 4), (0 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 3 = 5), rfl⟩
    have st5 : P4PebbleStep (2, 3, 1, 1) (0, 4, 1, 1) :=
      ⟨(0 : Fin 4), (1 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st6 : P4PebbleStep (0, 4, 1, 1) (0, 2, 2, 1) :=
      ⟨(1 : Fin 4), (2 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 2 = 4), rfl⟩
    have st7 : P4PebbleStep (0, 2, 2, 1) (0, 0, 3, 1) :=
      ⟨(1 : Fin 4), (2 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    have st8 : P4PebbleStep (0, 0, 3, 1) (0, 0, 1, 2) :=
      ⟨(2 : Fin 4), (3 : Fin 4), Or.inl rfl, Nat.le.intro (rfl : 2 + 1 = 3), rfl⟩
    have st9 : P4PebbleStep (0, 0, 1, 2) (0, 0, 2, 0) :=
      ⟨(3 : Fin 4), (2 : Fin 4), Or.inr rfl, Nat.le.intro (rfl : 2 + 0 = 2), rfl⟩
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.tail (Relation.ReflTransGen.head st0 Relation.ReflTransGen.refl) st1) st2) st3) st4) st5) st6) st7) st8) st9
  · exact ⟨(2 : Fin 4), fun u => by
    fin_cases u
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl⟩



/-!
### Section 4: the explicit reachable sets of the non-stackability witnesses
-/


private def w2 : P4Config := (0, 0, 1, 1)

private def w2_reach : List P4Config := [
  (0, 0, 1, 1)
]

private theorem w2_reach_base : w2 ∈ w2_reach := by decide
private theorem w2_reach_closed : ∀ s ∈ w2_reach, ∀ t ∈ p4SuccSet s, t ∈ w2_reach := by decide
private theorem w2_reach_no_stacked : ∀ s ∈ w2_reach, ¬ P4Stacked s := by decide
private theorem notst_w2 : ¬ P4Stackable w2 := by
  intro hstack
  obtain ⟨b, href, hst⟩ := hstack
  have hmem : b ∈ w2_reach := mem_of_recedes w2_reach_base w2_reach_closed href
  exact w2_reach_no_stacked b hmem hst

private def w3 : P4Config := (0, 1, 1, 1)

private def w3_reach : List P4Config := [
  (0, 1, 1, 1)
]

private theorem w3_reach_base : w3 ∈ w3_reach := by decide
private theorem w3_reach_closed : ∀ s ∈ w3_reach, ∀ t ∈ p4SuccSet s, t ∈ w3_reach := by decide
private theorem w3_reach_no_stacked : ∀ s ∈ w3_reach, ¬ P4Stacked s := by decide
private theorem notst_w3 : ¬ P4Stackable w3 := by
  intro hstack
  obtain ⟨b, href, hst⟩ := hstack
  have hmem : b ∈ w3_reach := mem_of_recedes w3_reach_base w3_reach_closed href
  exact w3_reach_no_stacked b hmem hst

private def w4 : P4Config := (1, 1, 1, 1)

private def w4_reach : List P4Config := [
  (1, 1, 1, 1)
]

private theorem w4_reach_base : w4 ∈ w4_reach := by decide
private theorem w4_reach_closed : ∀ s ∈ w4_reach, ∀ t ∈ p4SuccSet s, t ∈ w4_reach := by decide
private theorem w4_reach_no_stacked : ∀ s ∈ w4_reach, ¬ P4Stacked s := by decide
private theorem notst_w4 : ¬ P4Stackable w4 := by
  intro hstack
  obtain ⟨b, href, hst⟩ := hstack
  have hmem : b ∈ w4_reach := mem_of_recedes w4_reach_base w4_reach_closed href
  exact w4_reach_no_stacked b hmem hst

private def w5 : P4Config := (0, 1, 1, 3)

private def w5_reach : List P4Config := [
  (0, 1, 1, 3),
  (0, 0, 1, 1),
  (0, 1, 1, 0),
  (1, 0, 0, 1),
  (0, 1, 0, 2),
  (0, 2, 0, 1),
  (0, 1, 2, 1)
]

private theorem w5_reach_base : w5 ∈ w5_reach := by decide
private theorem w5_reach_closed : ∀ s ∈ w5_reach, ∀ t ∈ p4SuccSet s, t ∈ w5_reach := by decide
private theorem w5_reach_no_stacked : ∀ s ∈ w5_reach, ¬ P4Stacked s := by decide
private theorem notst_w5 : ¬ P4Stackable w5 := by
  intro hstack
  obtain ⟨b, href, hst⟩ := hstack
  have hmem : b ∈ w5_reach := mem_of_recedes w5_reach_base w5_reach_closed href
  exact w5_reach_no_stacked b hmem hst

private def w6 : P4Config := (0, 1, 0, 5)

private def w6_reach : List P4Config := [
  (0, 1, 0, 5),
  (0, 0, 1, 1),
  (0, 1, 1, 0),
  (1, 0, 0, 1),
  (0, 1, 0, 2),
  (0, 2, 0, 1),
  (0, 1, 2, 1),
  (0, 1, 1, 3)
]

private theorem w6_reach_base : w6 ∈ w6_reach := by decide
private theorem w6_reach_closed : ∀ s ∈ w6_reach, ∀ t ∈ p4SuccSet s, t ∈ w6_reach := by decide
private theorem w6_reach_no_stacked : ∀ s ∈ w6_reach, ¬ P4Stacked s := by decide
private theorem notst_w6 : ¬ P4Stackable w6 := by
  intro hstack
  obtain ⟨b, href, hst⟩ := hstack
  have hmem : b ∈ w6_reach := mem_of_recedes w6_reach_base w6_reach_closed href
  exact w6_reach_no_stacked b hmem hst

private def w7 : P4Config := (1, 0, 0, 6)

private def w7_reach : List P4Config := [
  (1, 0, 0, 6),
  (1, 0, 1, 1),
  (1, 1, 1, 0),
  (1, 0, 0, 3),
  (1, 0, 3, 0),
  (1, 1, 0, 2),
  (1, 0, 2, 2),
  (1, 0, 1, 4)
]

private theorem w7_reach_base : w7 ∈ w7_reach := by decide
private theorem w7_reach_closed : ∀ s ∈ w7_reach, ∀ t ∈ p4SuccSet s, t ∈ w7_reach := by decide
private theorem w7_reach_no_stacked : ∀ s ∈ w7_reach, ¬ P4Stacked s := by decide
private theorem notst_w7 : ¬ P4Stackable w7 := by
  intro hstack
  obtain ⟨b, href, hst⟩ := hstack
  have hmem : b ∈ w7_reach := mem_of_recedes w7_reach_base w7_reach_closed href
  exact w7_reach_no_stacked b hmem hst

private def w8 : P4Config := (1, 0, 0, 7)

private def w8_reach : List P4Config := [
  (1, 0, 0, 7),
  (1, 0, 0, 1),
  (1, 1, 0, 0),
  (1, 0, 2, 0),
  (1, 0, 1, 2),
  (1, 1, 1, 1),
  (1, 0, 0, 4),
  (1, 0, 3, 1),
  (1, 1, 0, 3),
  (1, 0, 2, 3),
  (1, 0, 1, 5)
]

private theorem w8_reach_base : w8 ∈ w8_reach := by decide
private theorem w8_reach_closed : ∀ s ∈ w8_reach, ∀ t ∈ p4SuccSet s, t ∈ w8_reach := by decide
private theorem w8_reach_no_stacked : ∀ s ∈ w8_reach, ¬ P4Stacked s := by decide
private theorem notst_w8 : ¬ P4Stackable w8 := by
  intro hstack
  obtain ⟨b, href, hst⟩ := hstack
  have hmem : b ∈ w8_reach := mem_of_recedes w8_reach_base w8_reach_closed href
  exact w8_reach_no_stacked b hmem hst

private def w9 : P4Config := (1, 0, 1, 7)

private def w9_reach : List P4Config := [
  (1, 0, 1, 7),
  (0, 1, 0, 1),
  (1, 0, 1, 1),
  (1, 1, 1, 0),
  (2, 0, 0, 1),
  (1, 0, 0, 3),
  (1, 0, 3, 0),
  (1, 1, 0, 2),
  (1, 2, 0, 1),
  (1, 0, 2, 2),
  (1, 1, 2, 1),
  (1, 0, 1, 4),
  (1, 0, 4, 1),
  (1, 1, 1, 3),
  (1, 0, 0, 6),
  (1, 0, 3, 3),
  (1, 1, 0, 5),
  (1, 0, 2, 5)
]

private theorem w9_reach_base : w9 ∈ w9_reach := by decide
private theorem w9_reach_closed : ∀ s ∈ w9_reach, ∀ t ∈ p4SuccSet s, t ∈ w9_reach := by decide
private theorem w9_reach_no_stacked : ∀ s ∈ w9_reach, ¬ P4Stacked s := by decide
private theorem notst_w9 : ¬ P4Stackable w9 := by
  intro hstack
  obtain ⟨b, href, hst⟩ := hstack
  have hmem : b ∈ w9_reach := mem_of_recedes w9_reach_base w9_reach_closed href
  exact w9_reach_no_stacked b hmem hst

private def w10 : P4Config := (1, 0, 0, 9)

private def w10_reach : List P4Config := [
  (1, 0, 0, 9),
  (0, 1, 0, 1),
  (1, 0, 1, 1),
  (1, 1, 1, 0),
  (2, 0, 0, 1),
  (1, 0, 0, 3),
  (1, 0, 3, 0),
  (1, 1, 0, 2),
  (1, 2, 0, 1),
  (1, 0, 2, 2),
  (1, 1, 2, 1),
  (1, 0, 1, 4),
  (1, 0, 4, 1),
  (1, 1, 1, 3),
  (1, 0, 0, 6),
  (1, 0, 3, 3),
  (1, 1, 0, 5),
  (1, 0, 2, 5),
  (1, 0, 1, 7)
]

private theorem w10_reach_base : w10 ∈ w10_reach := by decide
private theorem w10_reach_closed : ∀ s ∈ w10_reach, ∀ t ∈ p4SuccSet s, t ∈ w10_reach := by decide
private theorem w10_reach_no_stacked : ∀ s ∈ w10_reach, ¬ P4Stacked s := by decide
private theorem notst_w10 : ¬ P4Stackable w10 := by
  intro hstack
  obtain ⟨b, href, hst⟩ := hstack
  have hmem : b ∈ w10_reach := mem_of_recedes w10_reach_base w10_reach_closed href
  exact w10_reach_no_stacked b hmem hst

private def w11 : P4Config := (1, 0, 0, 10)

private def w11_reach : List P4Config := [
  (1, 0, 0, 10),
  (0, 1, 1, 0),
  (1, 0, 0, 1),
  (1, 1, 0, 0),
  (0, 1, 0, 2),
  (1, 0, 2, 0),
  (2, 0, 1, 0),
  (1, 0, 1, 2),
  (1, 1, 1, 1),
  (1, 2, 1, 0),
  (2, 0, 0, 2),
  (1, 0, 0, 4),
  (1, 0, 3, 1),
  (1, 1, 0, 3),
  (1, 1, 3, 0),
  (1, 2, 0, 2),
  (1, 0, 2, 3),
  (1, 0, 5, 0),
  (1, 1, 2, 2),
  (1, 0, 1, 5),
  (1, 0, 4, 2),
  (1, 1, 1, 4),
  (1, 0, 0, 7),
  (1, 0, 3, 4),
  (1, 1, 0, 6),
  (1, 0, 2, 6),
  (1, 0, 1, 8)
]

private theorem w11_reach_base : w11 ∈ w11_reach := by decide
private theorem w11_reach_closed : ∀ s ∈ w11_reach, ∀ t ∈ p4SuccSet s, t ∈ w11_reach := by decide
private theorem w11_reach_no_stacked : ∀ s ∈ w11_reach, ¬ P4Stacked s := by decide
private theorem notst_w11 : ¬ P4Stackable w11 := by
  intro hstack
  obtain ⟨b, href, hst⟩ := hstack
  have hmem : b ∈ w11_reach := mem_of_recedes w11_reach_base w11_reach_closed href
  exact w11_reach_no_stacked b hmem hst

private def w12c : P4Config := (3, 0, 0, 9)

private def w12c_reach : List P4Config := [
  (3, 0, 0, 9),
  (0, 0, 1, 1),
  (0, 1, 1, 0),
  (1, 0, 0, 1),
  (1, 1, 0, 0),
  (0, 1, 0, 2),
  (0, 2, 0, 1),
  (1, 0, 2, 0),
  (2, 0, 1, 0),
  (0, 1, 2, 1),
  (1, 0, 1, 2),
  (1, 1, 1, 1),
  (1, 2, 1, 0),
  (2, 0, 0, 2),
  (2, 1, 0, 1),
  (0, 1, 1, 3),
  (1, 0, 0, 4),
  (1, 0, 3, 1),
  (1, 1, 0, 3),
  (1, 1, 3, 0),
  (1, 2, 0, 2),
  (1, 3, 0, 1),
  (2, 0, 2, 1),
  (3, 0, 1, 1),
  (3, 1, 1, 0),
  (4, 0, 0, 1),
  (0, 1, 0, 5),
  (1, 0, 2, 3),
  (1, 1, 2, 2),
  (1, 2, 2, 1),
  (2, 0, 1, 3),
  (3, 0, 0, 3),
  (3, 0, 3, 0),
  (3, 1, 0, 2),
  (3, 2, 0, 1),
  (1, 0, 1, 5),
  (1, 1, 1, 4),
  (1, 1, 4, 1),
  (1, 2, 1, 3),
  (2, 0, 0, 5),
  (3, 0, 2, 2),
  (3, 1, 2, 1),
  (1, 1, 0, 6),
  (1, 1, 3, 3),
  (1, 2, 0, 5),
  (3, 0, 1, 4),
  (3, 0, 4, 1),
  (3, 1, 1, 3),
  (1, 1, 2, 5),
  (3, 0, 0, 6),
  (3, 0, 3, 3),
  (3, 1, 0, 5),
  (1, 1, 1, 7),
  (3, 0, 2, 5),
  (1, 1, 0, 9),
  (3, 0, 1, 7)
]

private theorem w12c_reach_base : w12c ∈ w12c_reach := by decide
private theorem w12c_reach_closed : ∀ s ∈ w12c_reach, ∀ t ∈ p4SuccSet s, t ∈ w12c_reach := by decide
private theorem w12c_reach_no_stacked : ∀ s ∈ w12c_reach, ¬ P4Stacked s := by decide
private theorem notst_w12c : ¬ P4Stackable w12c := by
  intro hstack
  obtain ⟨b, href, hst⟩ := hstack
  have hmem : b ∈ w12c_reach := mem_of_recedes w12c_reach_base w12c_reach_closed href
  exact w12c_reach_no_stacked b hmem hst

private def w14 : P4Config := (13, 0, 0, 1)

private def w14_reach : List P4Config := [
  (13, 0, 0, 1),
  (0, 0, 1, 1),
  (0, 1, 1, 0),
  (1, 0, 0, 1),
  (1, 1, 0, 0),
  (0, 1, 0, 2),
  (0, 2, 0, 1),
  (1, 0, 2, 0),
  (2, 0, 1, 0),
  (0, 1, 2, 1),
  (1, 0, 1, 2),
  (1, 1, 1, 1),
  (1, 2, 1, 0),
  (2, 0, 0, 2),
  (2, 1, 0, 1),
  (0, 3, 1, 1),
  (1, 0, 3, 1),
  (1, 2, 0, 2),
  (1, 3, 0, 1),
  (2, 0, 2, 1),
  (3, 0, 1, 1),
  (3, 1, 1, 0),
  (4, 0, 0, 1),
  (0, 5, 0, 1),
  (1, 2, 2, 1),
  (2, 2, 1, 1),
  (3, 1, 0, 2),
  (3, 2, 0, 1),
  (5, 0, 1, 0),
  (1, 4, 1, 1),
  (2, 4, 0, 1),
  (3, 1, 2, 1),
  (4, 1, 1, 1),
  (5, 0, 0, 2),
  (5, 1, 0, 1),
  (1, 6, 0, 1),
  (3, 3, 1, 1),
  (4, 3, 0, 1),
  (5, 0, 2, 1),
  (6, 0, 1, 1),
  (7, 0, 0, 1),
  (3, 5, 0, 1),
  (5, 2, 1, 1),
  (6, 2, 0, 1),
  (5, 4, 0, 1),
  (7, 1, 1, 1),
  (8, 1, 0, 1),
  (7, 3, 0, 1),
  (9, 0, 1, 1),
  (10, 0, 0, 1),
  (9, 2, 0, 1),
  (11, 1, 0, 1)
]

private theorem w14_reach_base : w14 ∈ w14_reach := by decide
private theorem w14_reach_closed : ∀ s ∈ w14_reach, ∀ t ∈ p4SuccSet s, t ∈ w14_reach := by decide
private theorem w14_reach_no_stacked : ∀ s ∈ w14_reach, ¬ P4Stacked s := by decide
private theorem notst_w14 : ¬ P4Stackable w14 := by
  intro hstack
  obtain ⟨b, href, hst⟩ := hstack
  have hmem : b ∈ w14_reach := mem_of_recedes w14_reach_base w14_reach_closed href
  exact w14_reach_no_stacked b hmem hst


/-!
### Section 5: the almost-stacked facts
-/


private theorem hal2 : P4AlmostStacked w2 :=
  ⟨⟨0, by decide⟩, fun u hu => by
    fin_cases u
    · exact absurd rfl hu
    · exact by decide
    · exact by decide
    · exact by decide
⟩

private theorem hal3 : P4AlmostStacked w3 :=
  ⟨⟨0, by decide⟩, fun u hu => by
    fin_cases u
    · exact absurd rfl hu
    · exact by decide
    · exact by decide
    · exact by decide
⟩

private theorem hal4 : P4AlmostStacked w4 :=
  ⟨⟨0, by decide⟩, fun u hu => by
    fin_cases u
    · exact absurd rfl hu
    · exact by decide
    · exact by decide
    · exact by decide
⟩

private theorem hal5 : P4AlmostStacked w5 :=
  ⟨⟨3, by decide⟩, fun u hu => by
    fin_cases u
    · exact by decide
    · exact by decide
    · exact by decide
    · exact absurd rfl hu
⟩

private theorem hal6 : P4AlmostStacked w6 :=
  ⟨⟨3, by decide⟩, fun u hu => by
    fin_cases u
    · exact by decide
    · exact by decide
    · exact by decide
    · exact absurd rfl hu
⟩

private theorem hal7 : P4AlmostStacked w7 :=
  ⟨⟨3, by decide⟩, fun u hu => by
    fin_cases u
    · exact by decide
    · exact by decide
    · exact by decide
    · exact absurd rfl hu
⟩

private theorem hal8 : P4AlmostStacked w8 :=
  ⟨⟨3, by decide⟩, fun u hu => by
    fin_cases u
    · exact by decide
    · exact by decide
    · exact by decide
    · exact absurd rfl hu
⟩

private theorem hal9 : P4AlmostStacked w9 :=
  ⟨⟨3, by decide⟩, fun u hu => by
    fin_cases u
    · exact by decide
    · exact by decide
    · exact by decide
    · exact absurd rfl hu
⟩

private theorem hal10 : P4AlmostStacked w10 :=
  ⟨⟨3, by decide⟩, fun u hu => by
    fin_cases u
    · exact by decide
    · exact by decide
    · exact by decide
    · exact absurd rfl hu
⟩

private theorem hal11 : P4AlmostStacked w11 :=
  ⟨⟨3, by decide⟩, fun u hu => by
    fin_cases u
    · exact by decide
    · exact by decide
    · exact by decide
    · exact absurd rfl hu
⟩

private theorem hal14 : P4AlmostStacked w14 :=
  ⟨⟨0, by decide⟩, fun u hu => by
    fin_cases u
    · exact absurd rfl hu
    · exact by decide
    · exact by decide
    · exact by decide
⟩

/-- `w12c` is not almost stacked. -/
private theorem hnal12 : ¬ P4AlmostStacked w12c := by
  rintro ⟨v0, h⟩
  fin_cases v0
  · exact absurd (h 3 (by decide : (3 : Fin 4) ≠ _)) (by decide : ¬ p4Get w12c 3 ≤ 1)
  · exact absurd (h 0 (by decide : (0 : Fin 4) ≠ _)) (by decide : ¬ p4Get w12c 0 ≤ 1)
  · exact absurd (h 0 (by decide : (0 : Fin 4) ≠ _)) (by decide : ¬ p4Get w12c 0 ≤ 1)
  · exact absurd (h 0 (by decide : (0 : Fin 4) ≠ _)) (by decide : ¬ p4Get w12c 0 ≤ 1)
theorem p4_all_almost_stacked_12_stackable (c : P4Config) (hc : p4Size c = 12)
    (ha : P4AlmostStacked c) : P4Stackable c := by
  obtain ⟨v0, hv0⟩ := ha
  fin_cases v0
  · -- heavy at vertex 0
    obtain ⟨a, b, d, e⟩ := c
    simp only [p4Size] at hc
    have hb1 : b ≤ 1 := hv0 1 (by decide)
    have hb2 : d ≤ 1 := hv0 2 (by decide)
    have hb3 : e ≤ 1 := hv0 3 (by decide)

    rcases Nat.eq_zero_or_pos b with hz0 | hp0
    · -- small = 0
      subst hz0
      rcases Nat.eq_zero_or_pos d with hz1 | hp1
      · -- small = 0
        subst hz1
        rcases Nat.eq_zero_or_pos e with hz2 | hp2
        · -- small = 0
          subst hz2
          have hheav : a = 12 := by omega
          subst hheav
          exact cert_030
        · -- small = 1
          have hs2 : e = 1 := by omega
          subst hs2
          have hheav : a = 11 := by omega
          subst hheav
          exact cert_027
      · -- small = 1
        have hs1 : d = 1 := by omega
        subst hs1
        rcases Nat.eq_zero_or_pos e with hz2 | hp2
        · -- small = 0
          subst hz2
          have hheav : a = 11 := by omega
          subst hheav
          exact cert_028
        · -- small = 1
          have hs2 : e = 1 := by omega
          subst hs2
          have hheav : a = 10 := by omega
          subst hheav
          exact cert_024
    · -- small = 1
      have hs0 : b = 1 := by omega
      subst hs0
      rcases Nat.eq_zero_or_pos d with hz1 | hp1
      · -- small = 0
        subst hz1
        rcases Nat.eq_zero_or_pos e with hz2 | hp2
        · -- small = 0
          subst hz2
          have hheav : a = 11 := by omega
          subst hheav
          exact cert_029
        · -- small = 1
          have hs2 : e = 1 := by omega
          subst hs2
          have hheav : a = 10 := by omega
          subst hheav
          exact cert_025
      · -- small = 1
        have hs1 : d = 1 := by omega
        subst hs1
        rcases Nat.eq_zero_or_pos e with hz2 | hp2
        · -- small = 0
          subst hz2
          have hheav : a = 10 := by omega
          subst hheav
          exact cert_026
        · -- small = 1
          have hs2 : e = 1 := by omega
          subst hs2
          have hheav : a = 9 := by omega
          subst hheav
          exact cert_031
  · -- heavy at vertex 1
    obtain ⟨a, b, d, e⟩ := c
    simp only [p4Size] at hc
    have hb0 : a ≤ 1 := hv0 0 (by decide)
    have hb2 : d ≤ 1 := hv0 2 (by decide)
    have hb3 : e ≤ 1 := hv0 3 (by decide)

    rcases Nat.eq_zero_or_pos a with hz0 | hp0
    · -- small = 0
      subst hz0
      rcases Nat.eq_zero_or_pos d with hz1 | hp1
      · -- small = 0
        subst hz1
        rcases Nat.eq_zero_or_pos e with hz2 | hp2
        · -- small = 0
          subst hz2
          have hheav : b = 12 := by omega
          subst hheav
          exact cert_011
        · -- small = 1
          have hs2 : e = 1 := by omega
          subst hs2
          have hheav : b = 11 := by omega
          subst hheav
          exact cert_009
      · -- small = 1
        have hs1 : d = 1 := by omega
        subst hs1
        rcases Nat.eq_zero_or_pos e with hz2 | hp2
        · -- small = 0
          subst hz2
          have hheav : b = 11 := by omega
          subst hheav
          exact cert_010
        · -- small = 1
          have hs2 : e = 1 := by omega
          subst hs2
          have hheav : b = 10 := by omega
          subst hheav
          exact cert_008
    · -- small = 1
      have hs0 : a = 1 := by omega
      subst hs0
      rcases Nat.eq_zero_or_pos d with hz1 | hp1
      · -- small = 0
        subst hz1
        rcases Nat.eq_zero_or_pos e with hz2 | hp2
        · -- small = 0
          subst hz2
          have hheav : b = 11 := by omega
          subst hheav
          exact cert_022
        · -- small = 1
          have hs2 : e = 1 := by omega
          subst hs2
          have hheav : b = 10 := by omega
          subst hheav
          exact cert_020
      · -- small = 1
        have hs1 : d = 1 := by omega
        subst hs1
        rcases Nat.eq_zero_or_pos e with hz2 | hp2
        · -- small = 0
          subst hz2
          have hheav : b = 10 := by omega
          subst hheav
          exact cert_021
        · -- small = 1
          have hs2 : e = 1 := by omega
          subst hs2
          have hheav : b = 9 := by omega
          subst hheav
          exact cert_023
  · -- heavy at vertex 2
    obtain ⟨a, b, d, e⟩ := c
    simp only [p4Size] at hc
    have hb0 : a ≤ 1 := hv0 0 (by decide)
    have hb1 : b ≤ 1 := hv0 1 (by decide)
    have hb3 : e ≤ 1 := hv0 3 (by decide)

    rcases Nat.eq_zero_or_pos a with hz0 | hp0
    · -- small = 0
      subst hz0
      rcases Nat.eq_zero_or_pos b with hz1 | hp1
      · -- small = 0
        subst hz1
        rcases Nat.eq_zero_or_pos e with hz2 | hp2
        · -- small = 0
          subst hz2
          have hheav : d = 12 := by omega
          subst hheav
          exact cert_003
        · -- small = 1
          have hs2 : e = 1 := by omega
          subst hs2
          have hheav : d = 11 := by omega
          subst hheav
          exact cert_002
      · -- small = 1
        have hs1 : b = 1 := by omega
        subst hs1
        rcases Nat.eq_zero_or_pos e with hz2 | hp2
        · -- small = 0
          subst hz2
          have hheav : d = 11 := by omega
          subst hheav
          exact cert_007
        · -- small = 1
          have hs2 : e = 1 := by omega
          subst hs2
          have hheav : d = 10 := by omega
          subst hheav
          exact cert_006
    · -- small = 1
      have hs0 : a = 1 := by omega
      subst hs0
      rcases Nat.eq_zero_or_pos b with hz1 | hp1
      · -- small = 0
        subst hz1
        rcases Nat.eq_zero_or_pos e with hz2 | hp2
        · -- small = 0
          subst hz2
          have hheav : d = 11 := by omega
          subst hheav
          exact cert_015
        · -- small = 1
          have hs2 : e = 1 := by omega
          subst hs2
          have hheav : d = 10 := by omega
          subst hheav
          exact cert_014
      · -- small = 1
        have hs1 : b = 1 := by omega
        subst hs1
        rcases Nat.eq_zero_or_pos e with hz2 | hp2
        · -- small = 0
          subst hz2
          have hheav : d = 10 := by omega
          subst hheav
          exact cert_018
        · -- small = 1
          have hs2 : e = 1 := by omega
          subst hs2
          have hheav : d = 9 := by omega
          subst hheav
          exact cert_019
  · -- heavy at vertex 3
    obtain ⟨a, b, d, e⟩ := c
    simp only [p4Size] at hc
    have hb0 : a ≤ 1 := hv0 0 (by decide)
    have hb1 : b ≤ 1 := hv0 1 (by decide)
    have hb2 : d ≤ 1 := hv0 2 (by decide)

    rcases Nat.eq_zero_or_pos a with hz0 | hp0
    · -- small = 0
      subst hz0
      rcases Nat.eq_zero_or_pos b with hz1 | hp1
      · -- small = 0
        subst hz1
        rcases Nat.eq_zero_or_pos d with hz2 | hp2
        · -- small = 0
          subst hz2
          have hheav : e = 12 := by omega
          subst hheav
          exact cert_000
        · -- small = 1
          have hs2 : d = 1 := by omega
          subst hs2
          have hheav : e = 11 := by omega
          subst hheav
          exact cert_001
      · -- small = 1
        have hs1 : b = 1 := by omega
        subst hs1
        rcases Nat.eq_zero_or_pos d with hz2 | hp2
        · -- small = 0
          subst hz2
          have hheav : e = 11 := by omega
          subst hheav
          exact cert_004
        · -- small = 1
          have hs2 : d = 1 := by omega
          subst hs2
          have hheav : e = 10 := by omega
          subst hheav
          exact cert_005
    · -- small = 1
      have hs0 : a = 1 := by omega
      subst hs0
      rcases Nat.eq_zero_or_pos b with hz1 | hp1
      · -- small = 0
        subst hz1
        rcases Nat.eq_zero_or_pos d with hz2 | hp2
        · -- small = 0
          subst hz2
          have hheav : e = 11 := by omega
          subst hheav
          exact cert_012
        · -- small = 1
          have hs2 : d = 1 := by omega
          subst hs2
          have hheav : e = 10 := by omega
          subst hheav
          exact cert_013
      · -- small = 1
        have hs1 : b = 1 := by omega
        subst hs1
        rcases Nat.eq_zero_or_pos d with hz2 | hp2
        · -- small = 0
          subst hz2
          have hheav : e = 10 := by omega
          subst hheav
          exact cert_016
        · -- small = 1
          have hs2 : d = 1 := by omega
          subst hs2
          have hheav : e = 9 := by omega
          subst hheav
          exact cert_017

/-- The least `t` such that every configuration of size `t` is stackable. -/
private def p4AL (t : ℕ) := ∀ c : P4Config, p4Size c = t → P4Stackable c

/-- The least `t` such that every almost stacked configuration of size `t` is stackable. -/
private def p4AS (t : ℕ) := ∀ c : P4Config, p4Size c = t → P4AlmostStacked c → P4Stackable c

private def p4IsLeast (Q : ℕ → Prop) (t : ℕ) :=
    2 ≤ t ∧ Q t ∧ ∀ s, 2 ≤ s → s < t → ¬ Q s

private theorem p4IsLeast_AS_12 : p4IsLeast p4AS 12 :=
  ⟨by omega, p4_all_almost_stacked_12_stackable, by
    intro s hs2 hs12
    interval_cases s
    · exact fun h => absurd (h w2 (by decide) hal2) notst_w2
    · exact fun h => absurd (h w3 (by decide) hal3) notst_w3
    · exact fun h => absurd (h w4 (by decide) hal4) notst_w4
    · exact fun h => absurd (h w5 (by decide) hal5) notst_w5
    · exact fun h => absurd (h w6 (by decide) hal6) notst_w6
    · exact fun h => absurd (h w7 (by decide) hal7) notst_w7
    · exact fun h => absurd (h w8 (by decide) hal8) notst_w8
    · exact fun h => absurd (h w9 (by decide) hal9) notst_w9
    · exact fun h => absurd (h w10 (by decide) hal10) notst_w10
    · exact fun h => absurd (h w11 (by decide) hal11) notst_w11⟩

/-- P4 上大小 12、非 almost-stacked 且不可堆疊的組態（stack(P4) ≠ 12；論文
Theorem 4.4 證明 stack(P4) = 15）。 -/
theorem p4_non_almost_stacked_12_not_stackable :
    ∃ c : P4Config, p4Size c = 12 ∧ ¬ P4AlmostStacked c ∧ ¬ P4Stackable c :=
  ⟨w12c, by decide, hnal12, notst_w12c⟩

/-- 論文的 `c₄^13`（Theorem 4.3 在 `n=4, m=13`）是大小 14 的 almost-stacked
不可堆疊組態。 -/
theorem p4_almost_stacked_14_not_stackable :
    ∃ c : P4Config, p4Size c = 14 ∧ P4AlmostStacked c ∧ ¬ P4Stackable c :=
  ⟨w14, by decide, hal14, notst_w14⟩

/-- **主定理（反駁 arXiv:2610.09650v1 Hypothesis 3.2(1)）**：P4 上沒有一個整數同時
是堆疊門檻與 almost-stacked 門檻：almost-stacked 門檻為 12（`p4IsLeast_AS_12`），
而大小 12 已有不可堆疊組態 `w12c`，故兩門檻不一致。 -/
theorem disproof_csernak_soukup_2610_09650_hyp32 :
    ¬ ∃ t : ℕ, p4IsLeast p4AL t ∧ p4IsLeast p4AS t := by
  rintro ⟨t, hlt, hls⟩
  obtain ⟨h2t, htAS, hminAS⟩ := hls
  have ht12 : t = 12 := by
    by_cases hlt12 : t < 12
    · exact absurd htAS (p4IsLeast_AS_12.2.2 t h2t hlt12)
    · by_cases hgt12 : 12 < t
      · exact absurd p4_all_almost_stacked_12_stackable (hminAS 12 (by omega) hgt12)
      · exact le_antisymm (by omega) (by omega)
  subst ht12
  obtain ⟨_, hAL, _⟩ := hlt
  exact absurd (hAL w12c (by decide)) notst_w12c

end ConjectureDisproofs
