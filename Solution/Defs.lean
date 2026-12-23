module

public import Mathlib

@[expose] public section

namespace QTH

/-!
# Quantum Tensor Horizons & Modular Entropy (`QTH`) — Core Definitions

Pure term-mode definitions shared across `Challenge.lean` and `Solution.lean`.
Note on Mathlib totalization: `vnEntropy`, `qRelEntropy`, and `modEnergy` use Mathlib's
totalized `Real.log` (`Real.log 0 = 0`, `Real.log (-x) = Real.log |x|`); physical QIT
semantics apply on density matrices (`IsDensityMatrix`) with strictly positive reference
spectrum (`∀ j, 0 < hσ.eigenvalues j`). -/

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

end QTH
