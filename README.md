# Quantum Tensor Horizons (`QTH`): Finite-Dimensional Quantum Entropy, 4D Semiclassical Raychaudhuri Focusing, Schwarzschild Page Turnover, and Dynamical Tensor Networks

**Author:** Edwin Jongsma  
**Stack:** 100% standalone Lean 4 (`v4.35.0-rc2`) + Mathlib (`0 sorry` in `Solution.lean`, zero external Lean imports beyond Mathlib, standard axioms `[propext, Quot.sound, Classical.choice]` only).  
**Series:** Stage II + II-B sequel to Stage I ([`dionyziuz/quantum-tensor-entropy-palomar`](https://github.com/dionyziuz/quantum-tensor-entropy-palomar)).

## Overview

This repository provides a self-contained Lean 4 + Mathlib formalization of **8 theorems** under `namespace QTH` connecting **general finite-dimensional quantum information theory**, **discrete and continuum 4D semiclassical horizon focusing**, **4D Schwarzschild Page-curve turnover**, and **graph-theoretic dynamical tensor networks**.

Built directly on Mathlib's Hermitian matrix spectrum (`Matrix.IsHermitian.eigenvalues`), single-variable real calculus (`HasDerivAt`, `Filter.Tendsto`), and finite-graph Ryu–Takayanagi min-cuts (`TensorNetwork`, `homologousCuts`, `rtMinCutArea`), the formalization transitions from Stage I's static tensor-geometry bounds to dynamical horizons and evaporating black holes.

## Formalized Theorems (`namespace QTH`)

All 8 public theorems in [Challenge.lean](Challenge.lean) are proved in [Solution.lean](Solution.lean) and listed in [comparator.json](comparator.json).

### Part I — Discrete Horizon Foundation (`Theorems 1.1–1.4`)

| Manuscript Ref | Lean 4 Identifier (`QTH.*`) | Summary & Hypotheses |
|---|---|---|
| **Theorem 1.1** | `QTH.discrete_qfc_gsl_and_ssa_witness` | For every `DiscreteHorizon H`: `DiscreteQFC H ↔ ∀ k, secondDiff (genEntropy H) k ≤ 0`; under `DiscreteQFC H`, asymptotic non-negative expansion `∃ L ≥ 0, Tendsto (quantumExpansion H) atTop (nhds L)` is equivalent to the discrete GSL `∀ k, genEntropy H k ≤ genEntropy H (k + 1)`; plus an explicit normalized 3-qubit state `ψ` with `S(B) > 0` witnessing strict von Neumann strong subadditivity `S(ABC) + S(B) < S(AB) + S(BC)`. |
| **Theorem 1.2** | `QTH.discrete_raychaudhuri_qnec_and_nec_violation` | Along any `DiscreteHorizon H` obeying `DiscreteQFC H` and discrete null Raychaudhuri `Δ² A(k) = -α(k) θ(k)² - 8π G_N T_vv(k)`, proves the discrete QNEC `T_vv(k) ≥ Δ² S_out(k)/(2π) - α(k) θ(k)²/(8π G_N)`, plus a concrete non-vacuous horizon witness (`α(k) ≥ 0`, `S_out(k) ≥ 0`) obeying Raychaudhuri, `DiscreteQFC`, and strict QNEC while strictly violating the classical NEC (`T_vv(k) < 0` for all `k`). |
| **Theorem 1.3** | `QTH.discrete_qfc_species_bound_and_sharpness` | On any discrete QFC light-sheet (`A_0, l_UV, s_0 > 0`, `H.A 0 = A_0`, `H.S_out 0 = 0`, `Θ(0) ≤ 0`) with `∃ K, N_sp * s_0 * (A_0 / l_UV²) ≤ H.S_out K`, proves the species bound `N_sp ≤ l_UV² / (4 G_N s_0)` via exact area cancellation, plus exact sharpness witnesses for all `N_sp ≥ 1` and `G_N, A_0, s_0 > 0`. |
| **Theorem 1.4** | `QTH.layered_tn_focusing_and_ringdown` | For any `LayeredHorizonTN TN`, RT-area + bulk-entropy focusing implies `DiscreteQFC TN.toHorizon`; isometric layers preserving `cutEdges` and `S_bulk` saturate QFC with `Θ = 0`; plus a concrete qubit (`χ = 2`) ringdown witness strictly focusing at `k = 0` (`Θ(1) < Θ(0)`) and saturating for all `k ≥ 2`. |

### Part II — General QIT, Continuum 4D Gravity, Page Turnover & Dynamical Tensor Networks (`Theorems 2.1–2.4`)

| Manuscript Ref | Lean 4 Identifier (`QTH.*`) | Summary & Hypotheses |
|---|---|---|
| **Theorem 2.1** | `QTH.klein_inequality_and_bipartite_subadditivity` | For any finite type `n` and density matrices `ρ, σ` with strictly positive `σ` eigenvalues (`∀ j, 0 < hσ.eigenvalues j`), proves Klein's inequality `0 ≤ qRelEntropy ρ σ hρ hσ` with equality iff `ρ = σ`; and for any finite types `m, n` and bipartite density matrix `ρ` on `m × n` with strictly positive marginal spectra, proves general bipartite subadditivity `vnEntropy ρ hρ ≤ vnEntropy (partialTraceB ρ) hA + vnEntropy (partialTraceA ρ) hB`. |
| **Theorem 2.2** | `QTH.continuum_raychaudhuri_casimir_and_species_bound` | Proves: (1) the exact continuum 4D `HasDerivAt` quantum Raychaudhuri identity for `θ(u) + 4 G S_d(u) / A(u)` given `G > 0`, `A(U) = A_val > 0`, and classical Raychaudhuri; (2) for `E, C > 0`, `U_b : ℝ`, positivity, `HasDerivAt`, energy conservation, and strict negative null stress-energy `T_kk < 0` for the Casimir Ermakov–Pinney bounce `A(U) = 2E(U - U_b)² + C/(4E)`; (3) 4D conformal-QNEC species-bound equivalence (`S' ≠ 0`), extensive area cancellation (`A > 0`), and sub-species defocusing `0 < 2 β² x (x - 1)` (`β ≠ 0`, `1 < x`). |
| **Theorem 2.3** | `QTH.page_curve_sandwich_and_greybody_table` | Proves: (1) for all `κ > 0`, `tPageFrac κ = 1 - (κ / (1 + κ))^(3/2) ∈ (0, 1)`, balances `κ(1 - (1 - τ)^(2/3)) = (1 - τ)^(2/3)`, and is strictly decreasing in `κ`; (2) for `S_BH0, κ > 0`, `0 ≤ δ < P(tPageFrac κ)`, and any `S_rad` sandwiched in `[max 0 (P τ - δ), P τ]` on `[0, 1]`, proves `S_rad 0 = S_rad 1 = 0`, strict interior turnover, and maximizer trapping `P(tPageFrac κ) - δ ≤ P(τ*)`; (3) certified rational interval bounds on `tPageFrac κ` across `κ ∈ {1, 4/3, 1.35, 1.484, 3/2, 1.623}`. |
| **Theorem 2.4** | `QTH.tn_dynamical_page_turnover_and_continuum_limit` | Proves: (1) existence of an explicit evaporating family `TN : ℕ → TensorNetwork (Fin 5) (Fin 4) (fun _ => 2)` with injective boundary maps whose Stage I RT min-cut area `S_TN(k) = rtMinCutArea (TN k) {0, 1}` exhibits a strict Page-curve turnover (`S_TN 0 < S_TN 2` and `S_TN 4 < S_TN 2`) and discrete concavity `secondDiff S_TN k ≤ 0` on the evaporation window `k ≤ 2`; (2) for `G_N > 0`, `u_0 : ℝ`, and twice-differentiable `A, S_out`, rescaled discrete generalized entropy second differences converge (`Filter.Tendsto` as `h → 0⁺`) to `A''/(4 G_N) + S''`, so eventual discrete QFC for sufficiently small `h > 0` (`∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), S_gen (u_0 + 2*h) - 2*S_gen (u_0 + h) + S_gen u_0 ≤ 0`) implies continuum QFC `A''/(4 G_N) + S'' ≤ 0`. |

## Honest Scope & Literature Attribution

- **Classical / adapted mathematical physics formalized here:** Klein's inequality (Klein 1931), bipartite subadditivity (Araki & Lieb 1970), quantum focusing & QNEC (Bousso, Fisher, Leichenauer & Wall 2016), gravitational species bound (Dvali 2007), 4D Schwarzschild Page curve & greybody factors (Page 1976, 1993), and tensor-network RT min-cut bounds (Pastawski et al. 2015, Hayden et al. 2016).
- **Program-specific formalization contributions:** Standalone Mathlib Hermitian-spectrum proof of general finite-dimensional Klein's inequality and bipartite subadditivity, the `Filter.Tendsto` discrete-to-continuum QFC limit, and the explicit evaporating family of Stage I `TensorNetwork` graphs exhibiting a kernel-verified RT min-cut Page-curve turnover.
- **Explicit boundaries (not claimed):** Theorem 2.1 assumes strictly positive eigenvalues of `σ` (and marginal spectra for subadditivity); Theorem 2.4 Part 1 proves concavity on the evaporation window `k ≤ 2` (`0..4`); infinite-dimensional Type $\mathrm{III}_1$ AQFT, Tomita–Takesaki modular theory, and general interacting 4D QFC are out of scope.
- **Review status:** Self-assessed by the author with mechanical Lean 4 kernel verification and automated local audit tools; no independent human peer refereeing has occurred.

## Verification

Pinned toolchain: `leanprover/lean4:v4.35.0-rc2` with Mathlib `v4.35.0-rc2`.

- `Challenge.lean` compiles cleanly (only the 8 deliberate `sorry` placeholders in the theorem bodies; `sorry_in_definitions: 0`).
- `Solution.lean` (publicly importing `Solution/Defs.lean` and privately importing `Solution/Part1.lean` and `Solution/Part2.lean`) compiles with `-DwarningAsError=true` (`0` errors, `0` warnings, `0` `sorry`, with six stylistic warning linters disabled in `Solution/Part1.lean` and `Solution/Part2.lean`).
- All 8 compared theorems depend only on Lean's three standard axioms (`[propext, Quot.sound, Classical.choice]`).

## License

MIT License — Copyright (c) 2026 Edwin Jongsma. See [LICENSE](LICENSE).
