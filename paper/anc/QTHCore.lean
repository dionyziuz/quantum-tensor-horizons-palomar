module

public import Solution.Defs

import Solution.Part1
import Solution.Part2

@[expose] public section

/-!
# Self-Contained Solution: Quantum Tensor Horizons (QTH)

Author: Edwin Jongsma

Proves all 8 public theorems under `namespace QTH` with zero `sorry`, zero `admit`,
zero `native_decide`, zero warnings under `-DwarningAsError=true`, and only Lean's three
standard axioms (`[propext, Quot.sound, Classical.choice]`). All internal proof helpers live
in privately imported `Solution.Part1` and `Solution.Part2` submodules, and every public
definition and theorem statement matches `Challenge.lean` character-for-character.
-/

namespace QTH

/-- **Theorem 1.1 (Discrete Generalized Entropy, GSL Equivalence & 3-Party von Neumann SSA Witness)** -/
theorem discrete_qfc_gsl_and_ssa_witness :
    (∀ H : DiscreteHorizon,
      DiscreteQFC H ↔ (∀ k, secondDiff (genEntropy H) k ≤ 0)) ∧
    (∀ H : DiscreteHorizon,
      DiscreteQFC H →
        ((∃ L : ℝ, 0 ≤ L ∧ Filter.Tendsto (quantumExpansion H) Filter.atTop (nhds L)) ↔
         (∀ k, genEntropy H k ≤ genEntropy H (k + 1)))) ∧
    (∃ ψ : Fin 2 → Fin 2 → Fin 2 → ℂ,
      (∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ‖ψ a b c‖ ^ 2 = 1) ∧
      0 < vnEntropy (rhoB ψ) (rhoB_isHermitian ψ) ∧
      vnEntropy (rhoABC ψ) (rhoABC_isHermitian ψ) + vnEntropy (rhoB ψ) (rhoB_isHermitian ψ) <
        vnEntropy (rhoAB ψ) (rhoAB_isHermitian ψ) + vnEntropy (rhoBC ψ) (rhoBC_isHermitian ψ)) :=
  qth_p1_target_1

/-- **Theorem 1.2 (Discrete Raychaudhuri + QFC ⟹ Discrete QNEC & Classical NEC Violation Witness)** -/
theorem discrete_raychaudhuri_qnec_and_nec_violation :
    (∀ (H : DiscreteHorizon) (α θ T_vv : ℕ → ℝ),
      DiscreteQFC H →
      (∀ k, secondDiff H.A k = -α k * (θ k) ^ 2 - 8 * Real.pi * H.G_N * T_vv k) →
      ∀ k, T_vv k ≥
        secondDiff H.S_out k / (2 * Real.pi) - α k * (θ k) ^ 2 / (8 * Real.pi * H.G_N)) ∧
    (∃ (H : DiscreteHorizon) (α θ T_vv : ℕ → ℝ),
      (∀ k, 0 ≤ α k) ∧
      (∀ k, 0 ≤ H.S_out k) ∧
      (∀ k, secondDiff H.A k = -α k * (θ k) ^ 2 - 8 * Real.pi * H.G_N * T_vv k) ∧
      DiscreteQFC H ∧
      (∀ k, T_vv k < 0) ∧
      (∀ k, T_vv k >
        secondDiff H.S_out k / (2 * Real.pi) - α k * (θ k) ^ 2 / (8 * Real.pi * H.G_N))) :=
  qth_p1_target_2

/-- **Theorem 1.3 (Discrete Species Bound from QFC & Exact Sharpness Witness)** -/
theorem discrete_qfc_species_bound_and_sharpness :
    (∀ (H : DiscreteHorizon) (N_sp : ℕ) (A_0 l_UV s_0 : ℝ),
      0 < A_0 → 0 < l_UV → 0 < s_0 →
      H.A 0 = A_0 → H.S_out 0 = 0 →
      quantumExpansion H 0 ≤ 0 →
      DiscreteQFC H →
      (∃ K : ℕ, (N_sp : ℝ) * s_0 * (A_0 / l_UV ^ 2) ≤ H.S_out K) →
      (N_sp : ℝ) ≤ l_UV ^ 2 / (4 * H.G_N * s_0)) ∧
    (∀ (N_sp : ℕ) (G_N A_0 s_0 : ℝ),
      1 ≤ N_sp → 0 < G_N → 0 < A_0 → 0 < s_0 →
      ∃ (H : DiscreteHorizon) (l_UV : ℝ),
        H.G_N = G_N ∧ 0 < l_UV ∧
        H.A 0 = A_0 ∧ H.S_out 0 = 0 ∧
        quantumExpansion H 0 ≤ 0 ∧ DiscreteQFC H ∧
        (N_sp : ℝ) * s_0 * (A_0 / l_UV ^ 2) = H.S_out 1 ∧
        (N_sp : ℝ) = l_UV ^ 2 / (4 * G_N * s_0)) :=
  qth_p1_target_3

/-- **Theorem 1.4 (Layered Horizon Tensor-Network QFC, Isometric Saturation & Qubit Ringdown)** -/
theorem layered_tn_focusing_and_ringdown :
    (∀ (TN : LayeredHorizonTN),
      (∀ k, ((TN.cutEdges (k + 2) : ℝ) - 2 * (TN.cutEdges (k + 1) : ℝ) + (TN.cutEdges k : ℝ)) *
            Real.log (TN.χ : ℝ) + 4 * TN.G_N * secondDiff TN.S_bulk k ≤ 0) →
      DiscreteQFC TN.toHorizon) ∧
    (∀ (TN : LayeredHorizonTN) (k : ℕ),
      TN.cutEdges (k + 1) = TN.cutEdges k →
      TN.cutEdges (k + 2) = TN.cutEdges (k + 1) →
      TN.S_bulk (k + 1) = TN.S_bulk k →
      TN.S_bulk (k + 2) = TN.S_bulk (k + 1) →
      quantumExpansion TN.toHorizon (k + 1) = quantumExpansion TN.toHorizon k ∧
      quantumExpansion TN.toHorizon k = 0) ∧
    (∃ (TN : LayeredHorizonTN),
      TN.χ = 2 ∧
      DiscreteQFC TN.toHorizon ∧
      quantumExpansion TN.toHorizon 1 < quantumExpansion TN.toHorizon 0 ∧
      (∀ k, 2 ≤ k →
        quantumExpansion TN.toHorizon (k + 1) = quantumExpansion TN.toHorizon k ∧
        quantumExpansion TN.toHorizon k = 0)) :=
  qth_p1_target_4

/-- **Theorem 2.1 (General Finite-Dimensional Klein's Inequality & Bipartite Subadditivity)** -/
theorem klein_inequality_and_bipartite_subadditivity :
    (∀ (n : Type) [Fintype n] [DecidableEq n]
      (ρ σ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian),
      IsDensityMatrix ρ → IsDensityMatrix σ →
      (∀ j, 0 < hσ.eigenvalues j) →
      0 ≤ qRelEntropy ρ σ hρ hσ ∧ (qRelEntropy ρ σ hρ hσ = 0 ↔ ρ = σ)) ∧
    (∀ (m n : Type) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
      (ρ : Matrix (m × n) (m × n) ℂ)
      (hρ : ρ.IsHermitian)
      (hA : (partialTraceB ρ).IsHermitian)
      (hB : (partialTraceA ρ).IsHermitian),
      IsDensityMatrix ρ →
      (∀ i, 0 < hA.eigenvalues i) →
      (∀ j, 0 < hB.eigenvalues j) →
      vnEntropy ρ hρ ≤ vnEntropy (partialTraceB ρ) hA + vnEntropy (partialTraceA ρ) hB) :=
  qth_p2_target_5

/-- **Theorem 2.2 (Continuum 4D HasDerivAt Quantum Raychaudhuri, Casimir Bounce & Species Bound)** -/
theorem continuum_raychaudhuri_casimir_and_species_bound :
    (∀ (G U A_val A' θ' σ_val T_kk S' S'' : ℝ)
      (A θ S_d : ℝ → ℝ),
      0 < G → 0 < A_val → A U = A_val →
      HasDerivAt A A' U →
      (∀ u, θ u = (if u = U then A' / A_val else θ u)) →
      HasDerivAt θ θ' U →
      HasDerivAt S_d S'' U →
      S_d U = S' →
      θ' = -(A' / A_val) ^ 2 / 2 - σ_val ^ 2 - 8 * Real.pi * G * T_kk →
      HasDerivAt (fun u => θ u + 4 * G * S_d u / A u)
        (-(A' / A_val + 4 * G * S' / A_val) ^ 2 / 2 - σ_val ^ 2 -
          (4 * G / A_val) * (2 * Real.pi * A_val * T_kk - S'' - 2 * G / A_val * S' ^ 2)) U) ∧
    (∀ (E C U_b : ℝ), 0 < E → 0 < C →
      let A : ℝ → ℝ := fun U => 2 * E * (U - U_b) ^ 2 + C / (4 * E)
      let L : ℝ → ℝ := fun U => Real.sqrt (A U)
      (∀ U, 0 < A U) ∧
      (∀ U, HasDerivAt L (2 * E * (U - U_b) / L U) U) ∧
      (∀ U, (1 / 2 : ℝ) * (2 * E * (U - U_b) / L U) ^ 2 + C / (4 * (L U) ^ 2) = E) ∧
      (∀ (G U : ℝ), 0 < G →
        -(1 / (8 * Real.pi * G)) *
          ((4 * E / A U - (4 * E * (U - U_b) / A U) ^ 2) +
           (4 * E * (U - U_b) / A U) ^ 2 / 2) < 0)) ∧
    ((∀ (A₀ G N_c S' : ℝ), S' ≠ 0 →
        (A₀ ≥ 2 * G * N_c ↔ (A₀ - 2 * G * N_c) * S' ^ 2 ≥ 0)) ∧
     (∀ (A ε G c : ℝ), 0 < A → (3 * A * ε ^ 2 ≥ G * c * A ↔ 3 * ε ^ 2 ≥ G * c)) ∧
     (∀ (β x : ℝ), β ≠ 0 → 1 < x → 0 < 2 * β ^ 2 * x * (x - 1))) :=
  qth_p2_target_6

/-- **Theorem 2.3 (Two-Sided 4D Schwarzschild Page-Curve Sandwich, Exact Page Time & Greybody κ Table)** -/
theorem page_curve_sandwich_and_greybody_table :
    (∀ κ : ℝ, 0 < κ →
      0 < tPageFrac κ ∧ tPageFrac κ < 1 ∧
      κ * (1 - (1 - tPageFrac κ) ^ ((2 : ℝ) / 3)) = (1 - tPageFrac κ) ^ ((2 : ℝ) / 3) ∧
      ∀ κ' : ℝ, κ < κ' → tPageFrac κ' < tPageFrac κ) ∧
    (∀ (S_BH0 κ δ : ℝ) (S_rad : ℝ → ℝ),
      0 < S_BH0 → 0 < κ → 0 ≤ δ → δ < pageCurve S_BH0 κ (tPageFrac κ) →
      (∀ τ, 0 ≤ τ → τ ≤ 1 →
        max 0 (pageCurve S_BH0 κ τ - δ) ≤ S_rad τ ∧ S_rad τ ≤ pageCurve S_BH0 κ τ) →
      S_rad 0 = 0 ∧ S_rad 1 = 0 ∧
      S_rad 0 < S_rad (tPageFrac κ) ∧ S_rad 1 < S_rad (tPageFrac κ) ∧
      ∀ τ_star, 0 ≤ τ_star → τ_star ≤ 1 →
        (∀ τ, 0 ≤ τ → τ ≤ 1 → S_rad τ ≤ S_rad τ_star) →
        pageCurve S_BH0 κ (tPageFrac κ) - δ ≤ pageCurve S_BH0 κ τ_star) ∧
    ((646 / 1000 : ℝ) < tPageFrac 1 ∧ tPageFrac 1 < 647 / 1000 ∧
     (567 / 1000 : ℝ) < tPageFrac (4 / 3) ∧ tPageFrac (4 / 3) < 569 / 1000 ∧
     (564 / 1000 : ℝ) < tPageFrac (135 / 100) ∧ tPageFrac (135 / 100) < 566 / 1000 ∧
     (537 / 1000 : ℝ) < tPageFrac (1484 / 1000) ∧ tPageFrac (1484 / 1000) < 539 / 1000 ∧
     (534 / 1000 : ℝ) < tPageFrac (3 / 2) ∧ tPageFrac (3 / 2) < 536 / 1000 ∧
     (512 / 1000 : ℝ) < tPageFrac (1623 / 1000) ∧ tPageFrac (1623 / 1000) < 514 / 1000) :=
  qth_p2_target_7

/-- **Theorem 2.4 (Direct Stage I TensorNetwork Dynamical Page Turnover & Continuum QFC Limit)** -/
theorem tn_dynamical_page_turnover_and_continuum_limit :
    (∃ TN : ℕ → TensorNetwork (Fin 5) (Fin 4) (fun _ => 2),
      (∀ k, Function.Injective (TN k).bdry) ∧
      rtMinCutArea (TN 0) ({0, 1} : Finset (Fin 4)) <
        rtMinCutArea (TN 2) ({0, 1} : Finset (Fin 4)) ∧
      rtMinCutArea (TN 4) ({0, 1} : Finset (Fin 4)) <
        rtMinCutArea (TN 2) ({0, 1} : Finset (Fin 4)) ∧
      (∀ k ≤ 2, secondDiff (fun j => rtMinCutArea (TN j) ({0, 1} : Finset (Fin 4))) k ≤ 0)) ∧
    (∀ (G_N u₀ A' A'' S' S'' : ℝ) (A A_d S_out S_d : ℝ → ℝ),
      0 < G_N →
      (∀ u, HasDerivAt A (A_d u) u) → HasDerivAt A_d A'' u₀ → A_d u₀ = A' →
      (∀ u, HasDerivAt S_out (S_d u) u) → HasDerivAt S_d S'' u₀ → S_d u₀ = S' →
      let S_gen : ℝ → ℝ := fun u => A u / (4 * G_N) + S_out u
      Filter.Tendsto
        (fun h : ℝ => (S_gen (u₀ + 2 * h) - 2 * S_gen (u₀ + h) + S_gen u₀) / h ^ 2)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (A'' / (4 * G_N) + S'')) ∧
      ((∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
          S_gen (u₀ + 2 * h) - 2 * S_gen (u₀ + h) + S_gen u₀ ≤ 0) →
        A'' / (4 * G_N) + S'' ≤ 0)) :=
  qth_p2_target_8

end QTH
