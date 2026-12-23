module

public import Mathlib

@[expose] public section

/-!
# Shared Public Definitions: Quantum Tensor Horizons (QTH)

Author: Edwin Jongsma

Pure-Mathlib public definitions shared verbatim between `Challenge.lean` and `Solution.lean`.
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

end QTH
