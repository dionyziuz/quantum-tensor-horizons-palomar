module

public import Mathlib

@[expose] public section

namespace QTH

/-!
# Quantum Tensor Horizons & Modular QEC (`QTH`) — Core Definitions

Pure term-mode definitions shared across `Challenge.lean` and `Solution.lean`.
Note on Mathlib totalization: `vnEntropy`, `qRelEntropy`, and `modEnergy` use Mathlib's
totalized `Real.log` (`Real.log 0 = 0`, `Real.log (-x) = Real.log |x|`); physical QIT
semantics apply on density matrices (`IsDensityMatrix`) with strictly positive reference
spectrum (`∀ j, 0 < hσ.eigenvalues j`).

Provenance summary:
- Classical mathematical physics & standard calculus formalized in Lean 4:
  Theorems 1.1 (Klein 1931; Araki–Lieb 1970), 1.2 (Casini 2008), 2.1(1) (Blanco–Casini–Hung–Myers 2013),
  2.3(1) (standard qubit depolarizing monotonicity), 3.1(1) (BFLW 2016), 3.2(1) (Page 2013), and
  3.3(2) (standard single-variable forward second-difference limit).
- Program-specific finite witnesses, algebraic syntheses, and certified rational brackets:
  Theorems 2.1(2), 2.2, 2.3(2), 3.1(2), 3.2(2)–(3), and 3.3(1).
- Wider literature priority beyond the cited references is unknown and not claimed. -/

/-- Finite-dimensional density matrix: Hermitian, positive semidefinite, unit trace. -/
def IsDensityMatrix {n : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) : Prop :=
  ρ.IsHermitian ∧ (∀ v : n → ℂ, 0 ≤ (dotProduct (star v) (ρ.mulVec v)).re) ∧ ρ.trace = 1

/-- Exact finite-dimensional von Neumann entropy (in nats) via Hermitian eigenvalues. -/
noncomputable def vnEntropy {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.IsHermitian) : ℝ :=
  -∑ i, hρ.eigenvalues i * Real.log (hρ.eigenvalues i)

/-- Quantum relative entropy `D(ρ ‖ σ) = Tr(ρ (log ρ - log σ))` (in nats) via spectral overlaps
    (using Mathlib's totalized `Real.log`; physical QIT semantics require `σ > 0`). -/
noncomputable def qRelEntropy {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) : ℝ :=
  ∑ i, ∑ j, hρ.eigenvalues i *
    (‖∑ k, star (hσ.eigenvectorBasis j k) * hρ.eigenvectorBasis i k‖ ^ 2) *
    (Real.log (hρ.eigenvalues i) - Real.log (hσ.eigenvalues j))

/-- Partial trace over subsystem `B` (`n`), returning the reduced density matrix on `A` (`m`). -/
def partialTraceB {m n : Type*} [Fintype n]
    (ρ : Matrix (m × n) (m × n) ℂ) : Matrix m m ℂ :=
  Matrix.of fun i i' => ∑ j : n, ρ (i, j) (i', j)

/-- Partial trace over subsystem `A` (`m`), returning the reduced density matrix on `B` (`n`). -/
def partialTraceA {m n : Type*} [Fintype m]
    (ρ : Matrix (m × n) (m × n) ℂ) : Matrix n n ℂ :=
  Matrix.of fun j j' => ∑ i : m, ρ (i, j) (i, j')

/-- Modular Hamiltonian expectation `⟨K_σ⟩_ρ = -Tr(ρ log σ)` (in nats) via spectral overlaps
    (using Mathlib's totalized `Real.log`; physical QIT semantics require `σ > 0`). -/
noncomputable def modEnergy {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) : ℝ :=
  -∑ i, ∑ j, hρ.eigenvalues i *
    (‖∑ k, star (hσ.eigenvectorBasis j k) * hρ.eigenvectorBasis i k‖ ^ 2) *
    Real.log (hσ.eigenvalues j)

/-- Binary Shannon / von Neumann entropy `h(p) = -p log p - (1 - p) log (1 - p)` (in nats). -/
noncomputable def binEntropy (p : ℝ) : ℝ :=
  -(p * Real.log p + (1 - p) * Real.log (1 - p))

/-- Discrete second difference `Δ² f(k) = f(k + 2) - 2 f(k + 1) + f(k)`. -/
def secondDiff (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  f (k + 2) - 2 * f (k + 1) + f k

/-- Exact 4D Schwarzschild Page-time fraction `t_Page(κ) = 1 - (κ / (1 + κ))^(3/2)`. -/
noncomputable def tPageFrac (κ : ℝ) : ℝ :=
  1 - (κ / (1 + κ)) ^ ((3 : ℝ) / 2)

/-- Exact 4D Schwarzschild piecewise Page curve `P(S_BH0, κ, τ)` for `τ ∈ [0, 1]`. -/
noncomputable def pageCurve (S_BH0 κ τ : ℝ) : ℝ :=
  S_BH0 * min (κ * (1 - (1 - τ) ^ ((2 : ℝ) / 3))) ((1 - τ) ^ ((2 : ℝ) / 3))

/-- Graph-theoretic finite 4-boundary holographic tensor network (from Stage I `QTE`). -/
structure TensorNetwork (V E : Type*) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (d : Fin 4 → ℕ) where
  src : E → V
  dst : E → V
  bondDim : E → ℕ
  bondDim_pos : ∀ e, 0 < bondDim e
  bdry : Fin 4 → V
  vertex : (v : V) → ((e : E) → Fin (bondDim e)) → ((s : Fin 4) → Fin (d s)) → ℂ
  vertex_local : ∀ (v : V) (α α' : (e : E) → Fin (bondDim e)) (x x' : (s : Fin 4) → Fin (d s)),
    (∀ e, src e = v ∨ dst e = v → α e = α' e) →
    (∀ s, bdry s = v → x s = x' s) →
    vertex v α x = vertex v α' x'

/-- Edges crossing a vertex cut `C ⊆ V`. -/
def tnCutEdges {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {d : Fin 4 → ℕ} (N : TensorNetwork V E d) (C : Finset V) : Finset E :=
  Finset.univ.filter fun e => (N.src e ∈ C ∧ N.dst e ∉ C) ∨ (N.src e ∉ C ∧ N.dst e ∈ C)

/-- Product of bond dimensions across cut `C`. -/
def rtCutBond {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {d : Fin 4 → ℕ} (N : TensorNetwork V E d) (C : Finset V) : ℕ :=
  ∏ e ∈ tnCutEdges N C, N.bondDim e

/-- Cuts homologous to boundary region `A ⊆ Fin 4`. -/
def homologousCuts {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {d : Fin 4 → ℕ} (N : TensorNetwork V E d) (A : Finset (Fin 4)) : Finset (Finset V) :=
  Finset.univ.filter fun C => ∀ a : Fin 4, N.bdry a ∈ C ↔ a ∈ A

/-- Ryu–Takayanagi min-cut edge capacity (in base-2 bits) over homologous cuts. -/
noncomputable def rtMinCutArea {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {d : Fin 4 → ℕ} (N : TensorNetwork V E d) (L : Finset (Fin 4)) : ℝ :=
  sInf ((homologousCuts N L : Set (Finset V)).image
    (fun A => Real.log (rtCutBond N A : ℝ) / Real.log 2))

/-- **Theorem 1.1 (General Finite-Dimensional Klein's Inequality & Rank-Unrestricted Bipartite Subadditivity)** -/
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
      vnEntropy ρ hρ ≤ vnEntropy (partialTraceB ρ) hA + vnEntropy (partialTraceA ρ) hB) := by
  sorry

/-- **Theorem 1.2 (Master Modular Relative-Entropy Decomposition & Iso-Entropic Collapse — Casini 2008)**
    Parts (1)–(2) hold as totalized spectral-sum identities on arbitrary Hermitian matrices;
    Part (3) applies physical QIT semantics on density matrices with strictly positive `σ` spectrum. -/
theorem modular_relative_entropy_decomposition :
    (∀ (n : Type) [Fintype n] [DecidableEq n] (σ : Matrix n n ℂ) (hσ : σ.IsHermitian),
      modEnergy σ σ hσ hσ = vnEntropy σ hσ) ∧
    (∀ (n : Type) [Fintype n] [DecidableEq n]
      (ρ σ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian),
      qRelEntropy ρ σ hρ hσ =
        (modEnergy ρ σ hρ hσ - modEnergy σ σ hσ hσ) - (vnEntropy ρ hρ - vnEntropy σ hσ)) ∧
    (∀ (n : Type) [Fintype n] [DecidableEq n]
      (ρ σ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian),
      IsDensityMatrix ρ → IsDensityMatrix σ →
      (∀ j, 0 < hσ.eigenvalues j) →
      (vnEntropy ρ hρ - vnEntropy σ hσ ≤ modEnergy ρ σ hρ hσ - modEnergy σ σ hσ hσ) ∧
      ((vnEntropy ρ hρ - vnEntropy σ hσ = modEnergy ρ σ hρ hσ - modEnergy σ σ hσ hσ) ↔ ρ = σ) ∧
      (vnEntropy ρ hρ = vnEntropy σ hσ →
        qRelEntropy ρ σ hρ hσ = modEnergy ρ σ hρ hσ - modEnergy σ σ hσ hσ)) := by
  sorry

/-- **Theorem 2.1 (First Law of Entanglement & First-Order Blindness — BCHM 2013;
    Matrix-Instantiated Mixed-Qubit Witness with `D''(0) = 9/2`)** -/
theorem first_law_and_law3_blindness_witness :
    (∀ (S K : ℝ → ℝ) (S' K' : ℝ),
      HasDerivAt S S' 0 → HasDerivAt K K' 0 →
      (∀ᶠ s in nhds 0, S s - S 0 ≤ K s - K 0) →
      S' = K' ∧ HasDerivAt (fun s => (K s - K 0) - (S s - S 0)) 0 0) ∧
    (let S : ℝ → ℝ := fun s => binEntropy (1 / 3 + s)
     let K : ℝ → ℝ := fun s => -((1 / 3 + s) * Real.log (1 / 3) + (2 / 3 - s) * Real.log (2 / 3))
     let D : ℝ → ℝ := fun s => (K s - K 0) - (S s - S 0)
     let D' : ℝ → ℝ := fun s => Real.log ((1 / 3 + s) / (1 / 3)) - Real.log ((2 / 3 - s) / (2 / 3))
     let σ : Matrix (Fin 2) (Fin 2) ℂ :=
       Matrix.diagonal (fun k : Fin 2 => if k = 0 then ((1 / 3 : ℝ) : ℂ) else ((2 / 3 : ℝ) : ℂ))
     let ρ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun s =>
       Matrix.diagonal (fun k : Fin 2 => if k = 0 then ((1 / 3 + s : ℝ) : ℂ) else ((2 / 3 - s : ℝ) : ℂ))
     HasDerivAt S (Real.log 2) 0 ∧
     HasDerivAt K (Real.log 2) 0 ∧
     HasDerivAt D 0 0 ∧
     0 < Real.log 2 ∧
     (∀ s, -(1 / 3 : ℝ) < s → s < 2 / 3 → HasDerivAt D (D' s) s) ∧
     HasDerivAt D' (9 / 2) 0 ∧
     (∀ s, -(1 / 3 : ℝ) < s → s < 2 / 3 → s ≠ 0 → 0 < D s) ∧
     (∃ hσ : σ.IsHermitian,
       IsDensityMatrix σ ∧
       (∀ j, 0 < hσ.eigenvalues j) ∧
       ∀ s, -(1 / 3 : ℝ) < s → s < 2 / 3 →
         ∃ hρ : (ρ s).IsHermitian,
           IsDensityMatrix (ρ s) ∧
           vnEntropy (ρ s) hρ = S s ∧
           modEnergy (ρ s) σ hρ hσ = K s ∧
           qRelEntropy (ρ s) σ hρ hσ = D s)) := by
  sorry

/-- **Theorem 2.2 (Law 2 ↔ Noisy Holographic QEC Capacity Equivalence & Tensor-Network Threshold)** -/
theorem law2_noisy_qec_equivalence_and_tn_threshold :
    (∀ (G_N δA δS δK δD : ℝ), 0 < G_N → δD = δK - δS →
      ((δA / (4 * G_N) + δS = 0) ↔ (δA / (4 * G_N) = δD - δK)) ∧
      (δK = δS → δS ≠ 0 →
        δD = 0 ∧ (δA / (4 * G_N) + δS = 0 → δA ≠ 0))) ∧
    (∃ N : TensorNetwork (Fin 5) (Fin 4) (fun _ => 2),
      Function.Injective N.bdry ∧
      rtMinCutArea N ({0, 1} : Finset (Fin 4)) = 2 ∧
      (∀ (k : ℕ) (p : ℝ),
        0 < rtMinCutArea N ({0, 1} : Finset (Fin 4)) - (k : ℝ) * (binEntropy p / Real.log 2) ↔
        (k : ℝ) * binEntropy p < 2 * Real.log 2) ∧
      (∀ p : ℝ, 0 < p → p < 1 →
        0 < rtMinCutArea N ({0, 1} : Finset (Fin 4)) - (1 : ℝ) * (binEntropy p / Real.log 2)) ∧
      rtMinCutArea N ({0, 1} : Finset (Fin 4)) - (3 : ℝ) * (binEntropy (1 / 2) / Real.log 2) < 0) := by
  sorry

/-- **Theorem 2.3 (Matrix-Instantiated Depolarizing-Channel Monotonicity & State-Class Benchmark Table)** -/
theorem state_class_depolarizing_benchmark_table :
    (∀ p : ℝ, 0 < p → p < 1 →
      0 < Real.log 2 - binEntropy (p / 2) ∧
      Real.log 2 - binEntropy (p / 2) < Real.log 2) ∧
    (∀ p₁ p₂ : ℝ, 0 < p₁ → p₁ < p₂ → p₂ < 1 →
      Real.log 2 - binEntropy (p₂ / 2) < Real.log 2 - binEntropy (p₁ / 2)) ∧
    ((6931 / 10000 : ℝ) < Real.log 2 ∧ Real.log 2 < 6932 / 10000 ∧
     (130 / 1000 : ℝ) < Real.log 2 - binEntropy (1 / 4) ∧
       Real.log 2 - binEntropy (1 / 4) < 132 / 1000 ∧
     (366 / 1000 : ℝ) < Real.log 2 - binEntropy (1 / 10) ∧
       Real.log 2 - binEntropy (1 / 10) < 369 / 1000 ∧
     (16 / 1000 : ℝ) < Real.log 2 - binEntropy (2 / 5) ∧
       Real.log 2 - binEntropy (2 / 5) < 22 / 1000) ∧
    (let σ : Matrix (Fin 2) (Fin 2) ℂ :=
       Matrix.diagonal (fun _ : Fin 2 => ((1 / 2 : ℝ) : ℂ))
     let ρ_dep : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun p =>
       Matrix.diagonal (fun k : Fin 2 => if k = 0 then ((1 - p / 2 : ℝ) : ℂ) else ((p / 2 : ℝ) : ℂ))
     ∃ hσ : σ.IsHermitian,
       IsDensityMatrix σ ∧
       (∀ j, 0 < hσ.eigenvalues j) ∧
       ∀ p : ℝ, 0 < p → p < 1 →
         ∃ hρ : (ρ_dep p).IsHermitian,
           IsDensityMatrix (ρ_dep p) ∧
           vnEntropy (ρ_dep p) hρ = binEntropy (p / 2) ∧
           modEnergy (ρ_dep p) σ hρ hσ = Real.log 2 ∧
           qRelEntropy (ρ_dep p) σ hρ hσ = Real.log 2 - binEntropy (p / 2)) := by
  sorry

/-- **Theorem 3.1 (Continuum 4D HasDerivAt Quantum Raychaudhuri Identity & Casimir Ermakov–Pinney Bounce — BFLW 2016)** -/
theorem continuum_raychaudhuri_and_casimir_bounce :
    (∀ (G U A_val A' θ' σ_val T_kk S' S'' : ℝ)
      (A θ S_d : ℝ → ℝ),
      0 < G → 0 < A_val → A U = A_val →
      HasDerivAt A A' U →
      θ U = A' / A_val →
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
      let θ : ℝ → ℝ := fun U => 4 * E * (U - U_b) / A U
      (∀ U, 0 < A U) ∧
      (∀ U, HasDerivAt L (2 * E * (U - U_b) / L U) U) ∧
      (∀ U, (1 / 2 : ℝ) * (2 * E * (U - U_b) / L U) ^ 2 + C / (4 * (L U) ^ 2) = E) ∧
      (∀ U, HasDerivAt θ (4 * E / A U - (θ U) ^ 2) U) ∧
      (∀ (G U : ℝ), 0 < G →
        -(1 / (8 * Real.pi * G)) *
          ((4 * E / A U - (θ U) ^ 2) + (θ U) ^ 2 / 2) < 0)) := by
  sorry

/-- **Theorem 3.2 (Two-Sided 4D Schwarzschild Page-Curve Sandwich, Exact Page Time & Greybody κ Table)** -/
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
     (512 / 1000 : ℝ) < tPageFrac (1623 / 1000) ∧ tPageFrac (1623 / 1000) < 514 / 1000) := by
  sorry

/-- **Theorem 3.3 (Graph-Theoretic Tensor-Network Min-Cut Page Turnover & Generalized-Entropy Concavity Limit)** -/
theorem tn_dynamical_page_turnover_and_continuum_limit :
    (∃ TN : ℕ → TensorNetwork (Fin 5) (Fin 4) (fun _ => 2),
      (∀ k, Function.Injective (TN k).bdry) ∧
      rtMinCutArea (TN 0) ({0, 1} : Finset (Fin 4)) <
        rtMinCutArea (TN 2) ({0, 1} : Finset (Fin 4)) ∧
      rtMinCutArea (TN 4) ({0, 1} : Finset (Fin 4)) <
        rtMinCutArea (TN 2) ({0, 1} : Finset (Fin 4)) ∧
      (∀ k ≤ 2, secondDiff (fun j => rtMinCutArea (TN j) ({0, 1} : Finset (Fin 4))) k ≤ 0)) ∧
    (∀ (G_N u₀ A'' S'' : ℝ) (A A_d S_out S_d : ℝ → ℝ),
      0 < G_N →
      (∀ u, HasDerivAt A (A_d u) u) → HasDerivAt A_d A'' u₀ →
      (∀ u, HasDerivAt S_out (S_d u) u) → HasDerivAt S_d S'' u₀ →
      let S_gen : ℝ → ℝ := fun u => A u / (4 * G_N) + S_out u
      Filter.Tendsto
        (fun h : ℝ => (S_gen (u₀ + 2 * h) - 2 * S_gen (u₀ + h) + S_gen u₀) / h ^ 2)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (A'' / (4 * G_N) + S'')) ∧
      ((∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
          S_gen (u₀ + 2 * h) - 2 * S_gen (u₀ + h) + S_gen u₀ ≤ 0) →
        A'' / (4 * G_N) + S'' ≤ 0)) := by
  sorry

end QTH
