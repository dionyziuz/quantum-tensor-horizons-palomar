# Quantum Tensor Horizons and Modular QEC (`QTH`): Finite-Dimensional Relative Entropy, First-Order Blindness of Relative-Entropy Gravity Laws, Graph-Capacity Noise Thresholds, and 4D Semiclassical Horizons

**Author:** Edwin Jongsma  
**Stack:** 100% standalone Lean 4 (`v4.35.0-rc2`) + Mathlib (`0 sorry` in `Solution.lean`, 8 deliberate theorem-body `sorry` stubs in `Challenge.lean`, zero external Lean imports beyond Mathlib, standard axioms `[propext, Quot.sound, Classical.choice]` only).  
**Series:** Companion formalization suite continuing the static graph-theoretic tensor-network definitions of [`dionyziuz/quantum-tensor-entropy-palomar`](https://github.com/dionyziuz/quantum-tensor-entropy-palomar) (commit `de163f2593325ae6d62fc316086f943b9d69679f`).

## Overview

This repository provides a self-contained Lean 4 + Mathlib formalization suite of **8 theorems** under `namespace QTH` organized into three modular components:
1. **Part I (Theorems 1.1–1.2):** Finite-dimensional Klein's inequality (for full-rank $\sigma > 0$), **rank-unrestricted** bipartite subadditivity (covering rank-deficient marginals), and the master modular relative-entropy decomposition $D(\rho\|\sigma) = \Delta\langle K_\sigma\rangle - \Delta S(\rho)$ (proved directly via Theorem 1.1(1) in `Solution/ModularQEC.lean`).
2. **Part II (Theorems 2.1–2.3):** Modular scalar-calculus and graph-cut companions: local-neighborhood First Law of Entanglement ($S' = K'$) and strict first-order blindness of relative entropy ($D'(0) = 0$) from Klein's inequality on `nhds 0`, witnessed on a scalar mixed thermal qubit with kernel-certified `HasDerivAt D (D' s) s` and $D''(0) = 9/2$; linear rewriting of Law 2 under $\delta D = \delta K - \delta S$ paired with a 5-vertex `TensorNetwork` base-2 graph min-cut noise threshold; and strictly decreasing depolarizing-channel scalar relative entropy with certified rational brackets.
3. **Part III (Theorems 3.1–3.3):** Continuum 4D `HasDerivAt` Quantum Raychaudhuri identity & Casimir Ermakov–Pinney bounce (with kernel-certified `HasDerivAt θ` and $T_{kk} < 0$ for $G_N > 0$), 4D Schwarzschild Page-curve sandwich & certified 6-point greybody $\kappa$ turnover table, and existence of an evaporating 5-vertex `TensorNetwork` family exhibiting base-2 graph min-cut Page turnover with a `Filter.Tendsto` generalized-entropy concavity limit under eventual discrete concavity.

## Formalized Theorems (`namespace QTH`)

All 8 public theorems in [Challenge.lean](Challenge.lean) are proved in [Solution.lean](Solution.lean) and listed in [comparator.json](comparator.json).

### Part I — Finite-Dimensional QIT & Modular Decomposition (`Theorems 1.1–1.2`)

| Manuscript Ref | Lean 4 Identifier (`QTH.*`) | Summary & Hypotheses |
|---|---|---|
| **Theorem 1.1** | `QTH.klein_inequality_and_bipartite_subadditivity` | For any finite type `n` and density matrices `ρ, σ` with strictly positive `σ` eigenvalues (`∀ j, 0 < hσ.eigenvalues j`), proves Klein's inequality `0 ≤ qRelEntropy ρ σ hρ hσ` with equality iff `ρ = σ`; and for any finite types `m, n` and any bipartite density matrix `ρ` on `m × n` (without full-rank marginal restrictions, covering rank-deficient marginals), proves general bipartite subadditivity `vnEntropy ρ hρ ≤ vnEntropy (partialTraceB ρ) hA + vnEntropy (partialTraceA ρ) hB`. |
| **Theorem 1.2** | `QTH.modular_relative_entropy_decomposition` | Proves: (1)–(2) for arbitrary Hermitian matrices (via Mathlib totalized `Real.log`), `modEnergy σ σ = vnEntropy σ` and `qRelEntropy ρ σ = (modEnergy ρ σ - modEnergy σ σ) - (vnEntropy ρ - vnEntropy σ)`; (3) for density matrices `ρ, σ` with `∀ j, 0 < hσ.eigenvalues j` (invoking Theorem 1.1(1)), `ΔS ≤ ΔK` with equality iff `ρ = σ`, and `vnEntropy ρ = vnEntropy σ → qRelEntropy ρ σ = ΔK`. |

### Part II — First-Order Blindness, Graph-Cut Noise Thresholds & State-Class Benchmarks (`Theorems 2.1–2.3`)

| Manuscript Ref | Lean 4 Identifier (`QTH.*`) | Summary & Hypotheses |
|---|---|---|
| **Theorem 2.1** | `QTH.first_law_and_law3_blindness_witness` | Proves: (1) for any `S, K : ℝ → ℝ` with `HasDerivAt S S' 0` and `HasDerivAt K K' 0` obeying `S(s) - S(0) ≤ K(s) - K(0)` eventually on `nhds 0`, `S' = K'` and `HasDerivAt (fun s => (K s - K 0) - (S s - S 0)) 0 0`; (2) explicit scalar mixed-qubit witness modeling `σ = diag(1/3, 2/3)` with `S'(0) = K'(0) = log 2 > 0`, `D'(0) = 0`, `∀ s ∈ (-1/3, 2/3), HasDerivAt D (D' s) s`, `HasDerivAt D' (9/2) 0`, and `D(s) > 0` for `s ∈ (-1/3, 2/3) \ {0}`. |
| **Theorem 2.2** | `QTH.law2_noisy_qec_equivalence_and_tn_threshold` | Proves: (1) for any `G_N > 0` and real variations `δA, δS, δK, δD` obeying `δD = δK - δS`, `(δA/(4G_N) + δS = 0) ↔ (δA/(4G_N) = δD - δK)` and `δK = δS → δS ≠ 0 → δD = 0 ∧ (δA/(4G_N) + δS = 0 → δA ≠ 0)`; (2) existence of `N : TensorNetwork (Fin 5) (Fin 4) (fun _ => 2)` with `Function.Injective N.bdry` and `rtMinCutArea N {0, 1} = 2` bits such that `C_eff(k, p) := rtMinCutArea N {0, 1} - k * (binEntropy p / Real.log 2)` obeys `0 < C_eff(k, p) ↔ k * binEntropy p < 2 log 2` for all `k : ℕ, p : ℝ`, surviving for `k = 1` on `p ∈ (0, 1)` and breaking for `k = 3` at `p = 1/2`. |
| **Theorem 2.3** | `QTH.state_class_depolarizing_benchmark_table` | Proves `0 < log 2 - binEntropy(p/2) < log 2` and strictly decreasing monotonicity on `p ∈ (0, 1)`, plus certified rational brackets for `log 2 ∈ (0.6931, 0.6932)` and `log 2 - binEntropy(p/2)` at `p = 1/5 ∈ (0.366, 0.369)`, `p = 1/2 ∈ (0.130, 0.132)`, and `p = 4/5 ∈ (0.016, 0.022)`. |

### Part III — 4D Semiclassical Horizons, Schwarzschild Page Turnover & Graph Min-Cuts (`Theorems 3.1–3.3`)

| Manuscript Ref | Lean 4 Identifier (`QTH.*`) | Summary & Hypotheses |
|---|---|---|
| **Theorem 3.1** | `QTH.continuum_raychaudhuri_and_casimir_bounce` | Proves: (1) exact 4D `HasDerivAt` quantum Raychaudhuri identity for `θ(u) + 4 G S_d(u) / A(u)` at `U` given `G > 0`, `A(U) = A_val > 0`, `θ(U) = A'/A_val`, `S_d(U) = S'`, `HasDerivAt` hypotheses for `A, θ, S_d` at `U`, and classical Raychaudhuri `θ' = -(A'/A_val)²/2 - σ_val² - 8π G T_kk`; (2) for `E, C > 0` and `U_b : ℝ`, the Casimir Ermakov–Pinney bounce `A(U) = 2E(U - U_b)² + C/(4E)` stays strictly positive, `L = √A` satisfies `HasDerivAt` and conserves `E`, `θ(U) = 4E(U - U_b)/A(U)` satisfies `HasDerivAt θ (4E/A(U) - θ(U)²) U`, and `T_kk < 0` for all `G > 0` and `U : ℝ`. |
| **Theorem 3.2** | `QTH.page_curve_sandwich_and_greybody_table` | Proves: (1) for all `κ > 0`, `tPageFrac κ = 1 - (κ/(1+κ))^(3/2) ∈ (0, 1)`, balances `κ(1 - (1 - τ)^(2/3)) = (1 - τ)^(2/3)`, and is strictly decreasing in `κ`; (2) for `S_BH0, κ > 0`, `0 ≤ δ < pageCurve S_BH0 κ (tPageFrac κ)`, and any `S_rad` obeying `max 0 (P τ - δ) ≤ S_rad τ ≤ P τ` on `[0, 1]`, proves `S_rad 0 = S_rad 1 = 0`, `S_rad 0, S_rad 1 < S_rad (tPageFrac κ)`, and `P(tPageFrac κ) - δ ≤ P(τ*)` for every maximizer `τ* ∈ [0, 1]`; (3) certified rational interval bounds on `tPageFrac κ` across `κ ∈ {1, 4/3, 1.35, 1.484, 3/2, 1.623}` (`1.484` is the 3-decimal truncation of Page 2013's `1.4847`). |
| **Theorem 3.3** | `QTH.tn_dynamical_page_turnover_and_continuum_limit` | Proves: (1) existence of `TN : ℕ → TensorNetwork (Fin 5) (Fin 4) (fun _ => 2)` with `∀ k, Function.Injective (TN k).bdry` whose base-2 graph min-cut capacity on `{0, 1}` satisfies `S_TN 0 < S_TN 2`, `S_TN 4 < S_TN 2`, and `secondDiff S_TN k ≤ 0` for `k ≤ 2` (witnessed in `Solution` by a 5-vertex star graph with `vertex := fun _ _ _ => 0` and bit profile `(0, 2, 4, 2, 0)`); (2) for `G_N > 0`, `u₀ : ℝ`, everywhere-differentiable `A, S_out` with derivatives `A_d, S_d` differentiable at `u₀` (`A'', S''`), and `S_gen(u) = A(u)/(4G_N) + S_out(u)`, `Filter.Tendsto` convergence of `(S_gen(u₀ + 2h) - 2 S_gen(u₀ + h) + S_gen(u₀)) / h²` as `h → 0⁺` to `A''/(4G_N) + S''`, and if `S_gen(u₀ + 2h) - 2 S_gen(u₀ + h) + S_gen(u₀) ≤ 0` eventually as `h → 0⁺`, then `A''/(4G_N) + S'' ≤ 0` (matching 4D QFC `Θ' ≤ 0` when `θ * Θ = 0`). |

## Honest Scope, Provenance Calibration & AI Disclosure

- **Classical mathematical physics & standard calculus formalized in Lean 4:** Theorems 1.1 (Klein 1931; Araki & Lieb 1970), 1.2 (Casini 2008), 2.1(1) (Blanco, Casini, Hung & Myers 2013), 2.3(1) (standard qubit depolarizing monotonicity), 3.1(1) (Bousso, Fisher, Leichenauer & Wall 2016), 3.2(1) (Page 2013), and 3.3(2) (standard single-variable forward second-difference limit). Motivating / background literature includes Bekenstein (1973), Lieb & Ruskai (1973), Page (1976, 1983, 1993), Zurek (1982), Pinney (1950), Jacobson (1995, 2016), Ryu & Takayanagi (2006), Wall (2012), Pastawski et al. (2015), Lashkari & Van Raamsdonk (2016), Hayden et al. (2016), Harlow (2017), and Dorau & Much (2026, *Phys. Rev. Lett.* **136**, 091602, `arXiv:2510.24491`). Independent Lean 4 QIT libraries include `Lean-QuantumInfo` (`github.com/Timeroot/Lean-QuantumInfo`, `arXiv:2510.08672`) and `QICLean` (`github.com/LionSR/QICLean`, Sirui Lu et al.).
- **Program-specific finite witnesses, algebraic syntheses, and certified rational brackets:** Theorems 2.1(2), 2.2, 2.3(2), 3.1(2), 3.2(2)–(3), and 3.3(1). **Wider literature priority for these finite witnesses, algebraic syntheses, and numerical brackets beyond the cited references is unknown and not claimed.**
- **Explicit boundaries (not claimed):** Within Lean, only `Theorem 1.1(1) → Theorem 1.2(3)` is formally connected across theorems; Parts II–III are modular scalar-calculus and graph-cut companions. Theorem 1.1(1) and Theorem 1.2(3) assume strictly positive eigenvalues of `σ` (while Theorem 1.1(2) holds for arbitrary rank-deficient marginals, and Theorem 1.2(1)–(2) rely on Mathlib's totalized `Real.log`); Theorem 2.2(2) and Theorem 3.3(1) evaluate purely graph-theoretic base-2 edge-capacity min-cuts without formal QEC encoding/recovery maps (witnessed with `vertex := fun _ _ _ => 0`, and in Theorem 3.3(1) the 4-bit graph min-cut peak exceeds 2-qubit boundary Hilbert-space capacity `log_2(4) = 2` bits); Theorem 3.3(2) proves generalized-entropy concavity `S_gen'' ≤ 0` under eventual discrete concavity; infinite-dimensional Type $\mathrm{III}_1$ AQFT, Tomita–Takesaki modular theory, and general interacting 4D QFC are out of scope.
- **Verification boundary & AI-assistance disclosure:** LLM tools were used under human supervision for exploratory Lean 4 proof engineering and local automated self-auditing (cf. Tsoukalas et al. 2026, `arXiv:2605.22763v1`). The Lean 4 kernel machine-checks exclusively the 8 formal theorem statements in `Challenge.lean` / `Solution.lean`; informal proof sketches, literature comparisons, and remarks were author-reviewed and are not kernel-checked. No independent human peer refereeing has occurred.

## Verification

Pinned toolchain: `leanprover/lean4:v4.35.0-rc2` with Mathlib `v4.35.0-rc2`.

- `Challenge.lean` compiles cleanly (only the 8 deliberate theorem-body `sorry` placeholders; `sorry_in_definitions: 0`).
- `Solution.lean` (publicly importing `Solution/Defs.lean` and privately importing `Solution/Horizons.lean` and `Solution/ModularQEC.lean`) compiles with `-DwarningAsError=true` (`0` errors, `0` warnings, `0` `sorry`, silent stdout, with 6 warning linters disabled in `Solution/Horizons.lean` and 7 in `Solution/ModularQEC.lean`, including `linter.deprecated` and `linter.unreachableTactic`).
- All 8 compared theorems depend only on Lean's three standard axioms (`[propext, Quot.sound, Classical.choice]`).

## License

MIT License — Copyright (c) 2026 Edwin Jongsma. See [LICENSE](LICENSE).
