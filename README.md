# Conjecture Disproofs 2026

Formalized **disproofs of two open conjectures from 2026 arXiv preprints**, fully
checked in Lean 4 (toolchain `leanprover/lean4:v4.33.1`, Mathlib `v4.33.1`).

Everything is proved with **zero `sorry` / `admit` / custom `axiom` / `native_decide`**.
All main theorems depend only on the standard axioms
`[propext, Classical.choice, Quot.sound]` (audited via `#print axioms`, see below).

---

## Result 1 — the Parity Conjecture for generalized Petersen graphs is false

Conjecture (arXiv:2601.03293v1): for generalized Petersen graphs `G(n,k)` with
`2k + 1 ≤ n`, the independence polynomial `I(G(n,k), x)` splits completely over
**ℝ** if and only if `k` is even.

**Disproved in both directions**:
- **Forward direction (`k` even $\not\Rightarrow$ real-rooted)**: explicit minimal counterexample `GP(9,2)` (`k = 2` even, `2·2 + 1 = 5 ≤ 9`, degree 7 with a complex conjugate root pair $\approx -0.8565 \pm 0.0555i$, certified by the shifted Laguerre inequality at `c = -8/9`), together with the dodecahedral graph `GP(10,2)` (degree 8, complex roots $\approx -0.6997 \pm 0.0758i$, certified at `c = -3/4`).
- **Converse direction (real-rooted $\not\Rightarrow$ `k` even)**: `GP(3,1)` (`k = 1` odd, `2·1 + 1 = 3 ≤ 3`) has independence polynomial `1 + 6X + 6X²` ($\Delta = 12 > 0$), which splits completely over **ℝ**.
- **Root cause in the original preprint's numerics**: the author's `transfer_matrix_solver.py` computes the roots accurately, but the plotting window `ylim(-8, 8)` visually masks small imaginary parts of magnitude $\approx 0.05\text{–}0.08$.

### Modules

| File | Content |
|---|---|
| `ConjectureDisproofs/RealRootedObstruction.lean` | Two obstruction tools for real-rooted polynomials: `top_newton_of_splits` (Newton/Maclaurin inequality for the top two coefficients) and `laguerre_of_splits` (shifted Laguerre inequality `(d-1)·(g₁)² ≥ 2d·g₀g₂` for `g = P∘(X+c)`). |
| `ConjectureDisproofs/GeneralizedPetersen.lean` | Definition `GP (n k : ℕ) : SimpleGraph (Fin (2·n))` (outer cycle, inner star, spokes), `indepPoly`, side-family (`sideFam`) counting machinery, the DP decomposition `split_count`, and **verified coefficient-count cards** `card31_m`, `card92_m`, `card102_m` (kernel `decide` over `Finset.powerset` filters). |
| `ConjectureDisproofs/GeneralizedPetersenPoly.lean` | Polynomial identities `indepPoly (GP 3 1) = 1 + 6X + 6X²`, `indepPoly (GP 9 2) = 1 + 18X + 126X² + 438X³ + 801X⁴ + 747X⁵ + 303X⁶ + 27X⁷` (degree 7), `indepPoly (GP 10 2) = 1 + 20X + 160X² + 660X³ + 1510X⁴ + 1912X⁵ + 1240X⁶ + 320X⁷ + 5X⁸` (degree 8), with `natDegree` computations. |
| `ConjectureDisproofs/GeneralizedPetersenLaguerre.lean` | The obstruction proofs: `gp_9_2_not_real_rooted`, `gp_10_2_not_real_rooted`, converse counterexample `gp_3_1_real_rooted` (explicit `Splits` factorization over `ℝ`), and the main theorem `disproof_pandey_2601_03293`. |

### Key statements

```lean
theorem disproof_pandey_2601_03293 :
    ¬ ∀ (n k : ℕ), 2 * k + 1 ≤ n → (Splits (indepPoly (GP n k)) ↔ Even k)

theorem gp_9_2_not_real_rooted : ¬ Splits (indepPoly (GP 9 2))   -- forward counterexample (k = 2 even)
theorem gp_10_2_not_real_rooted : ¬ Splits (indepPoly (GP 10 2)) -- dodecahedron counterexample (k = 2 even)
theorem gp_3_1_real_rooted : Splits (indepPoly (GP 3 1))         -- converse counterexample (k = 1 odd)
```

The obstruction at `c = -8/9` reduces to exact rational arithmetic:
`g₀ = 5017/59049`, `g₁ = -38186/19683`, `g₂ = 23102/729` give
`(7-1)·g₁² < 2·7·g₀g₂`, contradicting `laguerre_of_splits`; for `G(10,2)` the
same works at `c = -3/4` with `g₀ = 5797/65536`, `g₁ = -3575/2048`, `g₂ = 20875/1024`.

> Note: `GP(14,6)` (independence polynomial `1 + 28X + … + 70X¹²`, top coefficients
`i₁₀ = 5054, i₁₁ = 840, i₁₂ = 70`) is also a counterexample (cross-checked by
independent exact enumeration in Python) but is **not yet formalized**: the direct
`Finset`-powerset method is too large for `decide` at n = 14. A `Nat` bitmask or
transition-matrix formalization is the planned route.

---

## Result 2 — Hypothesis 3.2(1) of the Almost-Stacked paper fails for `P₄`

Conjecture (arXiv:2610.09650v1, Csernák & Soukup): the pebbling parameter `stack(G)`
would be characterized two ways by almost-stacked configurations; Hypothesis 3.2(1)
asserts coincidence of the two thresholds ("almost-stacked" vs. unrestricted) for every
graph.

**Disproved for `P₄` (literal statement)**: the least `t` for which every
almost-stacked configuration of size `t` is stackable is `t = 12` (all 32
almost-stacked configurations of size 12 are stackable, with size-2…11 boundary
witnesses), yet there exists a size-12 non-almost-stacked configuration that is
*not* stackable (`(9, 2, 0, 1)` up to symmetry), and an almost-stacked
configuration of size 14, `(13, 0, 0, 1)`, is also *not* stackable (hence
`stack(P₄) = 15 ≠ 12`). Thus the literal statement of Hypothesis 3.2(1) and the
single-size check at `t` fail.

> Scope note: this refutes the literal printed statement of Hypothesis 3.2(1).
> A stronger formulation tested in the authors' companion code (requiring the
> maximal non-stackable witness set to contain an almost-stacked configuration)
> remains consistent across all 1,342 connected graphs on $n \le 8$ vertices.

### Module

`ConjectureDisproofs/AlmostStackedP4.lean` (1685 lines): pebbling move system on
`P₄`, `P4Stackable`, `P4AlmostStacked`, explicit forward-move certificates
`cert_000 … cert_031` for the 32 stackable size-12 almost-stacked configurations, and
11+1 explicit non-stackable reach-set witnesses `w₂ … w₁₁`, `w₁₂c`, `w₁₄` (closed
reach sets verified by kernel `decide`).

### Key statements

```lean
theorem p4_all_almost_stacked_12_stackable (c) (hc : p4Size c = 12)
    (ha : P4AlmostStacked c) : P4Stackable c
theorem p4_non_almost_stacked_12_not_stackable :
    ∃ c, p4Size c = 12 ∧ ¬ P4AlmostStacked c ∧ ¬ P4Stackable c
theorem p4_almost_stacked_14_not_stackable :
    P4AlmostStacked (13, 0, 0, 1) ∧ ¬ P4Stackable (13, 0, 0, 1)
theorem disproof_csernak_soukup_2610_09650_hyp32 :
    ¬ ∃ t : ℕ, p4IsLeast p4AL t ∧ p4IsLeast p4AS t
```

---

## Build & audit

```sh
# toolchain: leanprover/lean4:v4.33.1 ; Mathlib pinned v4.33.1
elan use .            # already pinned in lean-toolchain
lake build            # 0 errors; ~30 s incremental, full rebuild from cache ≈ 30 min

# per-module standalone checks (must exit 0, no output):
lake env lean ConjectureDisproofs/GeneralizedPetersenLaguerre.lean
lake env lean ConjectureDisproofs/AlmostStackedP4.lean
```

### Axiom audit (main theorems; all output `[propext, Classical.choice, Quot.sound]` only)

- `ConjectureDisproofs.gp_9_2_not_real_rooted`
- `ConjectureDisproofs.gp_10_2_not_real_rooted`
- `ConjectureDisproofs.gp_3_1_real_rooted`
- `ConjectureDisproofs.disproof_pandey_2601_03293`
- `ConjectureDisproofs.p4_all_almost_stacked_12_stackable`
- `ConjectureDisproofs.p4_non_almost_stacked_12_not_stackable`
- `ConjectureDisproofs.p4_almost_stacked_14_not_stackable`
- `ConjectureDisproofs.disproof_csernak_soukup_2610_09650_hyp32`

To reproduce a complete independent audit of all 8 main theorems in one command:

```sh
lake env lean --stdin <<'EOF'
import ConjectureDisproofs
#print axioms ConjectureDisproofs.gp_3_1_real_rooted
#print axioms ConjectureDisproofs.gp_9_2_not_real_rooted
#print axioms ConjectureDisproofs.gp_10_2_not_real_rooted
#print axioms ConjectureDisproofs.disproof_pandey_2601_03293
#print axioms ConjectureDisproofs.p4_all_almost_stacked_12_stackable
#print axioms ConjectureDisproofs.p4_non_almost_stacked_12_not_stackable
#print axioms ConjectureDisproofs.p4_almost_stacked_14_not_stackable
#print axioms ConjectureDisproofs.disproof_csernak_soukup_2610_09650_hyp32
EOF
```

---

## AI-Assisted Formalization Disclosure

All mathematical statements in this repository are independently verified by the
Lean 4 kernel (`v4.33.1`) with zero `sorry`, zero `native_decide`, and only the
standard axioms `[propext, Classical.choice, Quot.sound]`.

- **Human Author**: research direction, task orchestration, review, and final approval.
- **Local Open-Weight Model — `Qwen3.8 Flash Next (IQ3_S, 3-bit quantized)`**: full Lean 4 formalization of Result 1 (`GeneralizedPetersen.lean`, `GeneralizedPetersenPoly.lean`, `GeneralizedPetersenLaguerre.lean`, 1,476 lines).
- **Local Open-Weight Model — `Inkling 2 Mini (SQ-20)`**: full Lean 4 formalization of Result 2 (`AlmostStackedP4.lean`, 1,685 lines, compiled in ~20s via explicit move certificates and closed reach-set witnesses).
- **Cloud Model (Gemini)**: literature survey and novelty verification, exact symbolic/numerical counterexample computation, general algebraic obstruction lemmas (`RealRootedObstruction.lean`, 266 lines), and final independent axiom/definition audit.
