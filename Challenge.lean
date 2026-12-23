module

public import Mathlib

@[expose] public section

/-!
# Quantum Tensor Horizons (QTH): General Finite-Dimensional Quantum Entropy,
  4D Semiclassical Raychaudhuri Focusing, Schwarzschild Page Turnover, and Dynamical Tensor Networks

Author: Edwin Jongsma

Standalone Lean 4 + Mathlib specification of 8 theorems organized into two parts:
- **Part I — Discrete Horizon Foundation (Theorems 1.1–1.4):** Discrete QFC ↔ concavity of
  generalized entropy, and (under Discrete QFC) asymptotic non-negative expansion ↔ discrete GSL,
  plus a normalized 3-qubit von Neumann SSA witness; discrete Raychaudhuri + QFC ⟹ QNEC +
  classical NEC-violation witness; sharp covariant species bound; layered horizon tensor-network
  focusing & ringdown.
- **Part II — General QIT, Continuum 4D Gravity & Dynamical Tensor Networks (Theorems 2.1–2.4):**
  General finite-dimensional Klein's inequality & bipartite subadditivity; 4D `HasDerivAt`
  Quantum Raychaudhuri identity, Casimir Ermakov–Pinney bounce & species-bound equivalence;
  two-sided 4D Schwarzschild Page-curve sandwich, exact Page-time formula & certified 6-point
  greybody κ table; direct Stage I `TensorNetwork` dynamical Page-curve turnover &
  `Filter.Tendsto` continuum QFC limit.
-/

namespace QTH

/-- A discrete null-sheet / horizon cross-section sequence indexed by `k : ℕ`:
positive Newton constant `G_N > 0`, non-negative cross-sectional area `A(k) ≥ 0`,
and exterior matter entropy `S_out(k)`. -/
structure DiscreteHorizon where
  G_N : ℝ
  hG : 0 < G_N
  A : ℕ → ℝ
  hA : ∀ k, 0 ≤ A k
  S_out : ℕ → ℝ

/-- Bekenstein-Hawking generalized entropy on discrete slice `k`:
`S_gen(k) = A(k) / (4 G_N) + S_out(k)`. -/
noncomputable def genEntropy (H : DiscreteHorizon) (k : ℕ) : ℝ :=
  H.A k / (4 * H.G_N) + H.S_out k

/-- Discrete quantum expansion (forward difference of generalized entropy):
`Θ(k) = S_gen(k + 1) - S_gen(k)`. -/
noncomputable def quantumExpansion (H : DiscreteHorizon) (k : ℕ) : ℝ :=
  genEntropy H (k + 1) - genEntropy H k

/-- Discrete second forward difference `Δ² f(k) = f(k + 2) - 2 f(k + 1) + f(k)`. -/
def secondDiff (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  f (k + 2) - 2 * f (k + 1) + f k

/-- Discrete Quantum Focusing Conjecture (QFC): non-increasing quantum expansion
`Θ(k + 1) ≤ Θ(k)` along every discrete null step. -/
def DiscreteQFC (H : DiscreteHorizon) : Prop :=
  ∀ k, quantumExpansion H (k + 1) ≤ quantumExpansion H k

/-- A finite-dimensional complex matrix `ρ` is a density matrix if it is Hermitian,
positive semidefinite, and has unit trace. -/
def IsDensityMatrix {n : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) : Prop :=
  ρ.IsHermitian ∧ (∀ v : n → ℂ, 0 ≤ (dotProduct (star v) (ρ.mulVec v)).re) ∧ ρ.trace = 1

/-- Exact finite-dimensional von Neumann entropy (in nats) of a Hermitian matrix `ρ`
via its Mathlib spectral eigenvalues: `-∑ i, λ_i * log λ_i`. -/
noncomputable def vnEntropy {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.IsHermitian) : ℝ :=
  -∑ i, hρ.eigenvalues i * Real.log (hρ.eigenvalues i)

/-- Quantum relative entropy `D(ρ ‖ σ) = Tr(ρ (log ρ - log σ))` in nats, expressed directly
in the eigenbases of `ρ` and `σ` via spectral overlaps `|⟨v_j | u_i⟩|²`. -/
noncomputable def qRelEntropy {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) : ℝ :=
  ∑ i, ∑ j, hρ.eigenvalues i *
    (‖∑ k, star (hσ.eigenvectorBasis j k) * hρ.eigenvectorBasis i k‖ ^ 2) *
    (Real.log (hρ.eigenvalues i) - Real.log (hσ.eigenvalues j))

/-- Partial trace over subsystem `B` (`Tr_B : Matrix (m × n) → Matrix m`). -/
def partialTraceB {m n : Type*} [Fintype n]
    (ρ : Matrix (m × n) (m × n) ℂ) : Matrix m m ℂ :=
  fun i j => ∑ k : n, ρ (i, k) (j, k)

/-- Partial trace over subsystem `A` (`Tr_A : Matrix (m × n) → Matrix n`). -/
def partialTraceA {m n : Type*} [Fintype m]
    (ρ : Matrix (m × n) (m × n) ℂ) : Matrix n n ℂ :=
  fun i j => ∑ k : m, ρ (k, i) (k, j)

/-- Full 3-party density matrix `ρ_ABC = |ψ⟩⟨ψ|` for a 3-qubit horizon slice state `ψ`. -/
def rhoABC (ψ : Fin 2 → Fin 2 → Fin 2 → ℂ) :
    Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ :=
  fun i j => ψ i.1 i.2.1 i.2.2 * star (ψ j.1 j.2.1 j.2.2)

lemma rhoABC_isHermitian (ψ : Fin 2 → Fin 2 → Fin 2 → ℂ) :
    (rhoABC ψ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, rhoABC, star_mul', star_star, mul_comm]

/-- Reduced density matrix `ρ_AB = Tr_C(|ψ⟩⟨ψ|)` on horizon slices `A ∪ B`. -/
def rhoAB (ψ : Fin 2 → Fin 2 → Fin 2 → ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun i j => ∑ c : Fin 2, ψ i.1 i.2 c * star (ψ j.1 j.2 c)

lemma rhoAB_isHermitian (ψ : Fin 2 → Fin 2 → Fin 2 → ℂ) :
    (rhoAB ψ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, rhoAB, star_sum, star_mul', star_star, mul_comm]

/-- Reduced density matrix `ρ_BC = Tr_A(|ψ⟩⟨ψ|)` on horizon slices `B ∪ C`. -/
def rhoBC (ψ : Fin 2 → Fin 2 → Fin 2 → ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun i j => ∑ a : Fin 2, ψ a i.1 i.2 * star (ψ a j.1 j.2)

lemma rhoBC_isHermitian (ψ : Fin 2 → Fin 2 → Fin 2 → ℂ) :
    (rhoBC ψ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, rhoBC, star_sum, star_mul', star_star, mul_comm]

/-- Reduced density matrix `ρ_B = Tr_{AC}(|ψ⟩⟨ψ|)` on middle horizon slice `B`. -/
def rhoB (ψ : Fin 2 → Fin 2 → Fin 2 → ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => ∑ a : Fin 2, ∑ c : Fin 2, ψ a i c * star (ψ a j c)

lemma rhoB_isHermitian (ψ : Fin 2 → Fin 2 → Fin 2 → ℂ) :
    (rhoB ψ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, rhoB, star_sum, star_mul', star_star, mul_comm]

/-- Discrete Ryu-Takayanagi / Crofton min-cut area on a layered tensor network of
bond dimension `χ`: `A_RT(k) = cutEdges(k) * log χ`. -/
noncomputable def rtArea (χ : ℕ) (cutEdges : ℕ → ℕ) (k : ℕ) : ℝ :=
  (cutEdges k : ℝ) * Real.log (χ : ℝ)

/-- A discrete layered causal / horizon tensor network with Newton constant `G_N > 0`,
bond dimension `χ ≥ 2`, layer-by-layer RT min-cut edge count `cutEdges(k)`,
and bulk entanglement entropy `S_bulk(k)`. -/
structure LayeredHorizonTN where
  G_N : ℝ
  hG : 0 < G_N
  χ : ℕ
  hχ : 2 ≤ χ
  cutEdges : ℕ → ℕ
  S_bulk : ℕ → ℝ

/-- Canonical discrete horizon induced by a layered tensor network via `A = A_RT` and `S_out = S_bulk`. -/
noncomputable def LayeredHorizonTN.toHorizon (TN : LayeredHorizonTN) : DiscreteHorizon where
  G_N := TN.G_N
  hG := TN.hG
  A := rtArea TN.χ TN.cutEdges
  hA := fun k =>
    mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by exact_mod_cast (le_trans (by decide : 1 ≤ 2) TN.hχ)))
  S_out := TN.S_bulk

/-- Exact Page-time fraction `t_Page(κ) / t_evap = 1 - (κ / (1 + κ))^(3/2)` for 4D
Schwarzschild evaporation with greybody entropy-production ratio `κ > 0`. -/
noncomputable def tPageFrac (κ : ℝ) : ℝ :=
  1 - (κ / (1 + κ)) ^ ((3 : ℝ) / 2)

/-- Normalized 4D Schwarzschild Page curve `P(τ)` on `τ ∈ [0, 1]` with initial
Bekenstein-Hawking entropy `S_BH0 > 0` and greybody ratio `κ > 0`. -/
noncomputable def pageCurve (S_BH0 κ τ : ℝ) : ℝ :=
  S_BH0 * min (κ * (1 - (1 - τ) ^ ((2 : ℝ) / 3))) ((1 - τ) ^ ((2 : ℝ) / 3))

/-- Graph-theoretic 4-boundary tensor network (continuing Stage I `quantum-tensor-entropy-palomar`). -/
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

/-- Edges crossing a bulk vertex subset `A ⊆ V`. -/
def tnCutEdges {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {d : Fin 4 → ℕ} (N : TensorNetwork V E d) (A : Finset V) : Finset E :=
  Finset.univ.filter (fun e => (N.src e ∈ A ∧ N.dst e ∉ A) ∨ (N.src e ∉ A ∧ N.dst e ∈ A))

/-- Product of bond dimensions across a cut `A ⊆ V`. -/
def rtCutBond {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {d : Fin 4 → ℕ} (N : TensorNetwork V E d) (A : Finset V) : ℕ :=
  ∏ e ∈ tnCutEdges N A, N.bondDim e

/-- Bulk vertex subsets homologous to boundary subset `L ⊆ Fin 4`. -/
def homologousCuts {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {d : Fin 4 → ℕ} (N : TensorNetwork V E d) (L : Finset (Fin 4)) : Finset (Finset V) :=
  Finset.univ.filter (fun A => ∀ s : Fin 4, N.bdry s ∈ A ↔ s ∈ L)

/-- Minimal cut RT area (in bits) over all homologous bulk cuts. -/
noncomputable def rtMinCutArea {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {d : Fin 4 → ℕ} (N : TensorNetwork V E d) (L : Finset (Fin 4)) : ℝ :=
  sInf ((homologousCuts N L : Set (Finset V)).image
    (fun A => Real.log (rtCutBond N A : ℝ) / Real.log 2))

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
        vnEntropy (rhoAB ψ) (rhoAB_isHermitian ψ) + vnEntropy (rhoBC ψ) (rhoBC_isHermitian ψ)) := by
  sorry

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
        secondDiff H.S_out k / (2 * Real.pi) - α k * (θ k) ^ 2 / (8 * Real.pi * H.G_N))) := by
  sorry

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
        (N_sp : ℝ) = l_UV ^ 2 / (4 * G_N * s_0)) := by
  sorry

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
        quantumExpansion TN.toHorizon k = 0)) := by
  sorry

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
      vnEntropy ρ hρ ≤ vnEntropy (partialTraceB ρ) hA + vnEntropy (partialTraceA ρ) hB) := by
  sorry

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
     (∀ (β x : ℝ), β ≠ 0 → 1 < x → 0 < 2 * β ^ 2 * x * (x - 1))) := by
  sorry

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
     (512 / 1000 : ℝ) < tPageFrac (1623 / 1000) ∧ tPageFrac (1623 / 1000) < 514 / 1000) := by
  sorry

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
        A'' / (4 * G_N) + S'' ≤ 0)) := by
  sorry

end QTH
