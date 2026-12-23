module

public import Solution.Defs

set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

@[expose] public section

namespace QTH

lemma c1_probe_sd (f : ℕ → ℝ) (k : ℕ) : secondDiff f k = f (k + 2) - 2 * f (k + 1) + f k := rfl


noncomputable def c1_ghz3 : Fin 2 → Fin 2 → Fin 2 → ℂ :=
  fun a b c => if a = b ∧ b = c then ((Real.sqrt 2)⁻¹ : ℂ) else 0

-- M1 helpers


lemma c4_ge_of_antitone_tendsto {f : ℕ → ℝ} (hf : Antitone f) {L : ℝ}
    (hL : Filter.Tendsto f Filter.atTop (nhds L)) (k : ℕ) : L ≤ f k := by
  by_contra hcon
  simp only [not_le] at hcon
  have hmem : ∀ᶠ m in Filter.atTop, dist (f m) L < L - f k :=
    Filter.eventually_atTop.mpr ((Metric.tendsto_atTop.mp hL) (L - f k) (by linarith))
  rcases Filter.eventually_atTop.mp hmem with ⟨N, hN⟩
  have hle : f (max k N) ≤ f k := hf (Nat.le_max_left k N)
  have hlt := hN (max k N) (Nat.le_max_right k N)
  rw [Real.dist_eq, abs_of_nonpos (by linarith : f (max k N) - L ≤ 0)] at hlt
  linarith


lemma c7_sd_affine_pow (k : ℕ) :
    secondDiff (fun j : ℕ => (1 : ℝ) + (1 / 2 : ℝ) ^ j) k = (1 / 2 : ℝ) ^ k / 4 := by
  simp only [c1_probe_sd, pow_add, pow_one, pow_two]
  ring


lemma c7_sd_const_sub_pow (k : ℕ) :
    secondDiff (fun j : ℕ => (10 : ℝ) - (1 / 2 : ℝ) ^ j) k = -((1 / 2 : ℝ) ^ k / 4) := by
  simp only [c1_probe_sd, pow_add, pow_one, pow_two]
  ring


lemma c7_rhoB_ghz : rhoB c1_ghz3 =
    Matrix.diagonal (fun _ : Fin 2 => (1 / 2 : ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rhoB, c1_ghz3, Matrix.diagonal] <;>
    ring_nf <;>
    norm_num <;>
    simp only [inv_pow, ← Complex.ofReal_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;>
    simp


lemma c7_rhoAB_ghz : rhoAB c1_ghz3 =
    Matrix.diagonal (fun i : Fin 2 × Fin 2 =>
      if i.1 = i.2 then (1 / 2 : ℂ) else 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rhoAB, c1_ghz3, Matrix.diagonal] <;>
    ring_nf <;>
    norm_num <;>
    simp only [inv_pow, ← Complex.ofReal_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;>
    simp


lemma c7_rhoBC_ghz : rhoBC c1_ghz3 =
    Matrix.diagonal (fun i : Fin 2 × Fin 2 =>
      if i.1 = i.2 then (1 / 2 : ℂ) else 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rhoBC, c1_ghz3, Matrix.diagonal] <;>
    ring_nf <;>
    norm_num <;>
    simp only [inv_pow, ← Complex.ofReal_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;>
    simp


lemma c9_ghz3_val (a b c : Fin 2) :
    c1_ghz3 a b c = if a = b ∧ b = c then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
  simp only [c1_ghz3, ← Complex.ofReal_inv]


lemma c9_sqrt2_sq : ((Real.sqrt 2 : ℝ)⁻¹ * (Real.sqrt 2 : ℝ)⁻¹) = 1/2 := by
  rw [← mul_inv, Real.mul_self_sqrt] <;> norm_num


lemma c10_ghz3_norm : ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ‖c1_ghz3 a b c‖ ^ 2 = 1 := by
  have hnorm : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  simp only [Fin.sum_univ_two, c9_ghz3_val]
  simp only [hnorm, Fin.isValue, Fin.zero_ne_one, and_self, and_false, false_and,
    ↓reduceIte, norm_zero, add_zero]
  norm_num


lemma c13_vnEntropy_eigen_sum {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) (hρ : ρ.IsHermitian) :
    vnEntropy ρ hρ = -∑ i, hρ.eigenvalues i * Real.log (hρ.eigenvalues i) := by
  rfl


lemma c16_ghz3_sum : ∑ k : Fin 2 × Fin 2 × Fin 2,
    star (c1_ghz3 k.1 k.2.1 k.2.2) * c1_ghz3 k.1 k.2.1 k.2.2 = 1 := by
  have hkey : ∀ a b c : Fin 2,
      star (c1_ghz3 a b c) * c1_ghz3 a b c
        = (if a = b ∧ b = c then ((1 / 2 : ℝ) : ℂ) else 0) := by
    intro a b c
    rw [c9_ghz3_val]
    split
    · have hz : star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
        simp
      rw [hz, ← Complex.ofReal_mul, c9_sqrt2_sq]
    · simp
  have h3 : ∀ k : Fin 2 × Fin 2 × Fin 2,
      star (c1_ghz3 k.1 k.2.1 k.2.2) * c1_ghz3 k.1 k.2.1 k.2.2
        = (if k.1 = k.2.1 ∧ k.2.1 = k.2.2 then ((1 / 2 : ℝ) : ℂ) else 0) := by
    intro k
    exact hkey k.1 k.2.1 k.2.2
  rw [Finset.sum_congr rfl (fun k _ => h3 k)]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num


lemma c24_qnec_alg (G S T a2 : ℝ) (hG : 0 < G) (hpi : 0 < Real.pi)
    (h6 : -a2 - 8 * Real.pi * G * T + 4 * G * S ≤ 0) :
    T ≥ S / (2 * Real.pi) - a2 / (8 * Real.pi * G) := by
  have h2 : (0 : ℝ) < 2 * Real.pi := by positivity
  have h8 : (0 : ℝ) < 8 * Real.pi * G := by positivity
  have hD : (0 : ℝ) < (2 * Real.pi) * (8 * Real.pi * G) := by positivity
  rw [ge_iff_le, ← sub_nonneg]
  have hEq : T - (S / (2 * Real.pi) - a2 / (8 * Real.pi * G))
      = (-2 * Real.pi) * (-a2 - 8 * Real.pi * G * T + 4 * G * S)
          / ((2 * Real.pi) * (8 * Real.pi * G)) := by
    field_simp
    ring
  rw [hEq]
  refine div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) h6) (le_of_lt hD)

-- secondDiff of the quadratic profile j ↦ j^2


lemma qfc_iff_secondDiff_nonpos (H : DiscreteHorizon) :
    DiscreteQFC H ↔ ∀ k, secondDiff (genEntropy H) k ≤ 0 := by
  constructor
  · intro h k
    have hsd : secondDiff (genEntropy H) k =
        genEntropy H (k + 2) - 2 * genEntropy H (k + 1) + genEntropy H k :=
      c1_probe_sd (genEntropy H) k
    have hqf1 : quantumExpansion H (k + 1) = genEntropy H (k + 2) - genEntropy H (k + 1) := rfl
    have hqf0 : quantumExpansion H k = genEntropy H (k + 1) - genEntropy H k := rfl
    have hk : quantumExpansion H (k + 1) ≤ quantumExpansion H k := h k
    linarith
  · intro h k
    have hsd : secondDiff (genEntropy H) k =
        genEntropy H (k + 2) - 2 * genEntropy H (k + 1) + genEntropy H k :=
      c1_probe_sd (genEntropy H) k
    have hqf1 : quantumExpansion H (k + 1) = genEntropy H (k + 2) - genEntropy H (k + 1) := rfl
    have hqf0 : quantumExpansion H k = genEntropy H (k + 1) - genEntropy H k := rfl
    have hk : secondDiff (genEntropy H) k ≤ 0 := h k
    linarith


lemma quantumExpansion_antitone_of_qfc (H : DiscreteHorizon) (hqfc : DiscreteQFC H) :
    Antitone (quantumExpansion H) := by
  exact antitone_nat_of_succ_le hqfc


theorem discrete_gsl_iff_asymptotic_nonneg (H : DiscreteHorizon) (hqfc : DiscreteQFC H) :
    (∃ L : ℝ, 0 ≤ L ∧ Filter.Tendsto (quantumExpansion H) Filter.atTop (nhds L)) ↔
      (∀ k, genEntropy H k ≤ genEntropy H (k + 1)) := by
  have hant : Antitone (quantumExpansion H) := quantumExpansion_antitone_of_qfc H hqfc
  constructor
  · rintro ⟨L, _hL0, hLim⟩ k
    have hge : L ≤ quantumExpansion H k := c4_ge_of_antitone_tendsto hant hLim k
    have hqf : quantumExpansion H k = genEntropy H (k + 1) - genEntropy H k := rfl
    linarith
  · intro hnonneg
    have hqe_nonneg : ∀ k, 0 ≤ quantumExpansion H k := by
      intro k
      have hk : genEntropy H k ≤ genEntropy H (k + 1) := hnonneg k
      have hqf : quantumExpansion H k = genEntropy H (k + 1) - genEntropy H k := rfl
      linarith
    have hbdd : BddBelow (Set.range (quantumExpansion H)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact hqe_nonneg k
    refine ⟨⨅ k, quantumExpansion H k, le_ciInf hqe_nonneg,
      tendsto_atTop_ciInf hant hbdd⟩

-- sd of genEntropy splits as (1/(4 G_N)) * sd A + sd S_out


lemma c24_sd_genEntropy (H : DiscreteHorizon) (k : ℕ) :
    secondDiff (genEntropy H) k =
      (1 / (4 * H.G_N)) * secondDiff H.A k + secondDiff H.S_out k := by
  have hG : H.G_N ≠ 0 := ne_of_gt H.hG
  rw [c1_probe_sd (genEntropy H) k, c1_probe_sd H.A k, c1_probe_sd H.S_out k]
  simp only [genEntropy]
  field_simp
  ring

-- Pure algebraic QNEC step: from Raychaudhuri + QFC focusing inequality.


lemma c25_t1_qfc (H : DiscreteHorizon) :
    DiscreteQFC H ↔ ∀ k, secondDiff (genEntropy H) k ≤ 0 :=
  qfc_iff_secondDiff_nonpos H


lemma c25_qe_antitone (H : DiscreteHorizon) (hqfc : DiscreteQFC H) :
    Antitone (quantumExpansion H) := by
  exact antitone_nat_of_succ_le hqfc


lemma c28_vn_idem {n : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ)
    (hρ : ρ.IsHermitian) (c : ℝ) (hc : 0 < c)
    (hidem : (c : ℂ) • (ρ * ρ) = ρ) (htr : (Matrix.trace ρ).re = 1) :
    vnEntropy ρ hρ = Real.log c := by
  have hc0 : (c : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt hc
  have hkey : ∀ i : n, hρ.eigenvalues i * Real.log (hρ.eigenvalues i)
      = hρ.eigenvalues i * -Real.log c := by
    intro i
    have h1 : ρ.mulVec (hρ.eigenvectorBasis i).ofLp
        = (hρ.eigenvalues i : ℂ) • (hρ.eigenvectorBasis i).ofLp :=
      hρ.mulVec_eigenvectorBasis i
    have h2 : (ρ * ρ).mulVec (hρ.eigenvectorBasis i).ofLp
        = ((hρ.eigenvalues i : ℂ) * (hρ.eigenvalues i : ℂ))
          • (hρ.eigenvectorBasis i).ofLp := by
      rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, h1, smul_smul]
    have hv : (hρ.eigenvectorBasis i).ofLp ≠ 0 := by
      have h := (hρ.eigenvectorBasis.orthonormal).ne_zero i
      exact fun hh => h (by simpa using hh)
    have e1 : ((c : ℂ) * ((hρ.eigenvalues i : ℂ) * (hρ.eigenvalues i : ℂ)))
        • (hρ.eigenvectorBasis i).ofLp
        = (hρ.eigenvalues i : ℂ) • (hρ.eigenvectorBasis i).ofLp := by
      rw [← smul_smul, ← h2, ← Matrix.smul_mulVec, hidem, h1]
    have e3 : (((c : ℂ) * ((hρ.eigenvalues i : ℂ) * (hρ.eigenvalues i : ℂ)))
        - (hρ.eigenvalues i : ℂ)) • (hρ.eigenvectorBasis i).ofLp = 0 := by
      rw [sub_smul]
      exact sub_eq_zero.mpr e1
    have h4 : (c : ℝ) * (hρ.eigenvalues i * hρ.eigenvalues i) = hρ.eigenvalues i := by
      rcases smul_eq_zero.mp e3 with h | h
      · exact_mod_cast sub_eq_zero.mp h
      · exact absurd h hv
    have h5 : hρ.eigenvalues i = 0 ∨ hρ.eigenvalues i = c⁻¹ := by
      by_cases hz : hρ.eigenvalues i = 0
      · exact Or.inl hz
      · have h6 : hρ.eigenvalues i * (c * hρ.eigenvalues i - 1) = 0 := by
          have h7 : c * (hρ.eigenvalues i * hρ.eigenvalues i)
              - hρ.eigenvalues i = 0 := by linarith
          linarith
        have h8 : c * hρ.eigenvalues i - 1 = 0 := by
          rcases mul_eq_zero.mp h6 with h | h
          · exact absurd h hz
          · exact h
        have h9 : c ≠ 0 := ne_of_gt hc
        have h10 : hρ.eigenvalues i = c⁻¹ := by
          apply mul_left_cancel₀ h9
          rw [mul_inv_cancel₀ h9]
          linarith
        exact Or.inr h10
    rcases h5 with h | h
    · rw [h]
      simp
    · rw [h, Real.log_inv]
  have hsum : ∑ i : n, hρ.eigenvalues i = 1 := by
    have h := hρ.trace_eq_sum_eigenvalues
    rw [h] at htr
    simpa using htr
  rw [c13_vnEntropy_eigen_sum]
  have hstep : ∑ i : n, hρ.eigenvalues i * Real.log (hρ.eigenvalues i)
      = ∑ i : n, hρ.eigenvalues i * -Real.log c := by
    refine Finset.sum_congr rfl (fun i _ => hkey i)
  rw [hstep, ← Finset.sum_mul, hsum]
  ring


lemma c28_rhoB_vn : vnEntropy (rhoB c1_ghz3) (rhoB_isHermitian c1_ghz3) = Real.log 2 := by
  have hidem : ((2 : ℝ) : ℂ) • (rhoB c1_ghz3 * rhoB c1_ghz3) = rhoB c1_ghz3 := by
    rw [c7_rhoB_ghz, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.smul_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij]
  have htr : (Matrix.trace (rhoB c1_ghz3)).re = 1 := by
    rw [c7_rhoB_ghz, Matrix.trace_diagonal]
    simp
  exact c28_vn_idem (rhoB c1_ghz3) (rhoB_isHermitian c1_ghz3) 2 (by norm_num) hidem htr


lemma c28_rhoAB_vn : vnEntropy (rhoAB c1_ghz3) (rhoAB_isHermitian c1_ghz3) = Real.log 2 := by
  have hidem : ((2 : ℝ) : ℂ) • (rhoAB c1_ghz3 * rhoAB c1_ghz3) = rhoAB c1_ghz3 := by
    rw [c7_rhoAB_ghz, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.smul_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij]
  have htr : (Matrix.trace (rhoAB c1_ghz3)).re = 1 := by
    have hsum : (∑ i : Fin 2 × Fin 2, if i.1 = i.2 then (1 / 2 : ℂ) else 0) = 1 := by
      rw [← Finset.univ_product_univ, Finset.sum_product]
      dsimp only
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num
    rw [c7_rhoAB_ghz, Matrix.trace_diagonal, hsum]
    simp
  exact c28_vn_idem (rhoAB c1_ghz3) (rhoAB_isHermitian c1_ghz3) 2 (by norm_num) hidem htr


lemma c28_rhoBC_vn : vnEntropy (rhoBC c1_ghz3) (rhoBC_isHermitian c1_ghz3) = Real.log 2 := by
  have hidem : ((2 : ℝ) : ℂ) • (rhoBC c1_ghz3 * rhoBC c1_ghz3) = rhoBC c1_ghz3 := by
    rw [c7_rhoBC_ghz, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.smul_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij]
  have htr : (Matrix.trace (rhoBC c1_ghz3)).re = 1 := by
    have hsum : (∑ i : Fin 2 × Fin 2, if i.1 = i.2 then (1 / 2 : ℂ) else 0) = 1 := by
      rw [← Finset.univ_product_univ, Finset.sum_product]
      dsimp only
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num
    rw [c7_rhoBC_ghz, Matrix.trace_diagonal, hsum]
    simp
  exact c28_vn_idem (rhoBC c1_ghz3) (rhoBC_isHermitian c1_ghz3) 2 (by norm_num) hidem htr


lemma c28_rhoABC_vn : vnEntropy (rhoABC c1_ghz3) (rhoABC_isHermitian c1_ghz3) = 0 := by
  have hidem : ((1 : ℝ) : ℂ) • (rhoABC c1_ghz3 * rhoABC c1_ghz3) = rhoABC c1_ghz3 := by
    have hdiag : rhoABC c1_ghz3 * rhoABC c1_ghz3 = rhoABC c1_ghz3 := by
      ext i j
      simp only [rhoABC, Matrix.mul_apply]
      have h1 : ∑ j_1 : Fin 2 × Fin 2 × Fin 2,
          c1_ghz3 i.1 i.2.1 i.2.2 * star (c1_ghz3 j_1.1 j_1.2.1 j_1.2.2) *
            (c1_ghz3 j_1.1 j_1.2.1 j_1.2.2 * star (c1_ghz3 j.1 j.2.1 j.2.2))
          = c1_ghz3 i.1 i.2.1 i.2.2 * star (c1_ghz3 j.1 j.2.1 j.2.2) *
            ∑ j_1 : Fin 2 × Fin 2 × Fin 2,
              star (c1_ghz3 j_1.1 j_1.2.1 j_1.2.2) * c1_ghz3 j_1.1 j_1.2.1 j_1.2.2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j_1 _ => ?_)
        ring
      rw [h1, c16_ghz3_sum]
      ring
    rw [hdiag]
    simp
  have htr : (Matrix.trace (rhoABC c1_ghz3)).re = 1 := by
    have h : Matrix.trace (rhoABC c1_ghz3) = 1 := by
      rw [Matrix.trace]
      have h1 : ∑ i : Fin 2 × Fin 2 × Fin 2, (rhoABC c1_ghz3).diag i =
          ∑ i : Fin 2 × Fin 2 × Fin 2,
            star (c1_ghz3 i.1 i.2.1 i.2.2) * c1_ghz3 i.1 i.2.1 i.2.2 := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [Matrix.diag, rhoABC]
        ring
      rw [h1, c16_ghz3_sum]
    rw [h]
    simp
  have hres := c28_vn_idem (rhoABC c1_ghz3) (rhoABC_isHermitian c1_ghz3) 1
    (by norm_num) hidem htr
  simpa using hres


noncomputable def c28_H : DiscreteHorizon :=
  { G_N := 1
    hG := by norm_num
    A := fun k : ℕ => (1 : ℝ) + (1 / 2 : ℝ) ^ k
    hA := by intro k; positivity
    S_out := fun k : ℕ => (10 : ℝ) - (1 / 2 : ℝ) ^ k }


lemma c28_H_sd_gen (k : ℕ) : secondDiff (genEntropy c28_H) k = -(3 / 16 : ℝ) * (1 / 2 : ℝ) ^ k := by
  have hA : c28_H.A = fun j : ℕ => (1 : ℝ) + (1 / 2 : ℝ) ^ j := rfl
  have hS : c28_H.S_out = fun j : ℕ => (10 : ℝ) - (1 / 2 : ℝ) ^ j := rfl
  have hG : c28_H.G_N = 1 := rfl
  rw [c24_sd_genEntropy c28_H k, hA, hS, hG, c7_sd_affine_pow k, c7_sd_const_sub_pow k]
  ring


lemma c28_H_qfc : DiscreteQFC c28_H := by
  rw [qfc_iff_secondDiff_nonpos]
  intro k
  rw [c28_H_sd_gen k]
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
  nlinarith


theorem c29_t1_qfc_iff :
    (∀ H : DiscreteHorizon, DiscreteQFC H ↔ ∀ k, secondDiff (genEntropy H) k ≤ 0) ∧
    (∀ H : DiscreteHorizon, DiscreteQFC H →
      ((∃ L : ℝ, 0 ≤ L ∧ Filter.Tendsto (quantumExpansion H) Filter.atTop (nhds L)) ↔
        (∀ k, genEntropy H k ≤ genEntropy H (k + 1)))) := by
  refine ⟨?_, ?_⟩
  · intro H
    exact qfc_iff_secondDiff_nonpos H
  · intro H hqfc
    exact discrete_gsl_iff_asymptotic_nonneg H hqfc


theorem c29_t1_ghz3_ssa :
    ∃ ψ : Fin 2 → Fin 2 → Fin 2 → ℂ,
      ∑ a, ∑ b, ∑ c, ‖ψ a b c‖ ^ 2 = 1 ∧
      0 < vnEntropy (rhoB ψ) (rhoB_isHermitian ψ) ∧
      vnEntropy (rhoABC ψ) (rhoABC_isHermitian ψ) + vnEntropy (rhoB ψ) (rhoB_isHermitian ψ) <
        vnEntropy (rhoAB ψ) (rhoAB_isHermitian ψ) + vnEntropy (rhoBC ψ) (rhoBC_isHermitian ψ) := by
  refine ⟨c1_ghz3, c10_ghz3_norm, ?_, ?_⟩
  · rw [c28_rhoB_vn]
    exact Real.log_pos (by norm_num)
  · rw [c28_rhoABC_vn, c28_rhoB_vn, c28_rhoAB_vn, c28_rhoBC_vn]
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]


theorem c29_t2_qnec_alg :
    ∀ (G S T a2 : ℝ), 0 < G →
      -a2 - 8 * Real.pi * G * T + 4 * G * S ≤ 0 →
      T ≥ S / (2 * Real.pi) - a2 / (8 * Real.pi * G) := by
  intro G S T a2 hG h6
  exact c24_qnec_alg G S T a2 hG Real.pi_pos h6


lemma c31_horizon_sd_genEntropy (H : DiscreteHorizon) (k : ℕ) :
    secondDiff (genEntropy H) k =
      secondDiff H.A k / (4 * H.G_N) + secondDiff H.S_out k := by
  have h4G : (4 : ℝ) * H.G_N ≠ 0 := by linarith [H.hG]
  simp only [genEntropy, c1_probe_sd]
  field_simp
  ring


lemma c31_t2_A_sd (k : ℕ) : secondDiff c28_H.A k = (1 / 2 : ℝ) ^ k / 4 := by
  have h : c28_H.A = fun j : ℕ => (1 : ℝ) + (1 / 2 : ℝ) ^ j := rfl
  rw [h]
  exact c7_sd_affine_pow k


lemma c31_t2_Sout_sd (k : ℕ) : secondDiff c28_H.S_out k = -((1 / 2 : ℝ) ^ k / 4) := by
  have h : c28_H.S_out = fun j : ℕ => (10 : ℝ) - (1 / 2 : ℝ) ^ j := rfl
  rw [h]
  exact c7_sd_const_sub_pow k


theorem c31_target_1 :
    (∀ H : DiscreteHorizon, DiscreteQFC H ↔ ∀ k, secondDiff (genEntropy H) k ≤ 0) ∧
    (∀ H : DiscreteHorizon, DiscreteQFC H →
      ((∃ L : ℝ, 0 ≤ L ∧ Filter.Tendsto (quantumExpansion H) Filter.atTop (nhds L)) ↔
        (∀ k, genEntropy H k ≤ genEntropy H (k + 1)))) ∧
    (∃ ψ : Fin 2 → Fin 2 → Fin 2 → ℂ,
      ∑ a, ∑ b, ∑ c, ‖ψ a b c‖ ^ 2 = 1 ∧
        0 < vnEntropy (rhoB ψ) (rhoB_isHermitian ψ) ∧
          vnEntropy (rhoABC ψ) (rhoABC_isHermitian ψ) + vnEntropy (rhoB ψ) (rhoB_isHermitian ψ) <
            vnEntropy (rhoAB ψ) (rhoAB_isHermitian ψ) + vnEntropy (rhoBC ψ) (rhoBC_isHermitian ψ)) := by
  refine ⟨c29_t1_qfc_iff.1, c29_t1_qfc_iff.2, c29_t1_ghz3_ssa⟩


theorem c38_t2_alg :
    ∀ (G S T a2 : ℝ), 0 < G →
      -a2 - 8 * Real.pi * G * T + 4 * G * S ≤ 0 →
      T ≥ S / (2 * Real.pi) - a2 / (8 * Real.pi * G) := by
  exact c29_t2_qnec_alg


theorem c38_t2_witness :
    ∃ (H : DiscreteHorizon) (α θ T_vv : ℕ → ℝ),
      (∀ (k : ℕ), 0 ≤ α k) ∧
        (∀ (k : ℕ), 0 ≤ H.S_out k) ∧
          (∀ (k : ℕ), secondDiff H.A k = -α k * θ k ^ 2 - 8 * Real.pi * H.G_N * T_vv k) ∧
            DiscreteQFC H ∧
              (∀ (k : ℕ), T_vv k < 0) ∧
                ∀ (k : ℕ), T_vv k > secondDiff H.S_out k / (2 * Real.pi) - α k * θ k ^ 2 / (8 * Real.pi * H.G_N) := by
  refine ⟨c28_H, fun _ => 0, fun _ => 0,
    fun k => -((1 / 2 : ℝ) ^ k) / (32 * Real.pi * c28_H.G_N), ?_, ?_, ?_, c28_H_qfc, ?_, ?_⟩
  · intro k
    exact le_refl 0
  · intro k
    have hS : c28_H.S_out k = 10 - (1 / 2 : ℝ) ^ k := by
      simp only [c28_H]
    rw [hS]
    have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    have hle : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  · intro k
    have hA : secondDiff c28_H.A k = (1 / 2 : ℝ) ^ k / 4 := c31_t2_A_sd k
    have hG : 0 < c28_H.G_N := c28_H.hG
    have hpi : 0 < Real.pi := Real.pi_pos
    have hden : (0 : ℝ) < 32 * Real.pi * c28_H.G_N := by positivity
    rw [hA]
    field_simp
    ring
  · intro k
    have hG : 0 < c28_H.G_N := c28_H.hG
    have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    have hpi : 0 < Real.pi := Real.pi_pos
    have hden : (0 : ℝ) < 32 * Real.pi * c28_H.G_N := by positivity
    exact div_neg_of_neg_of_pos (by linarith) hden
  · intro k
    have hG1 : c28_H.G_N = 1 := by simp only [c28_H]
    have hSout : secondDiff c28_H.S_out k = -((1 / 2 : ℝ) ^ k / 4) := c31_t2_Sout_sd k
    have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    rw [hSout, hG1]
    have hR : -((1 / 2 : ℝ) ^ k / 4) / (2 * Real.pi) - (0 : ℝ) * (0 : ℝ) ^ 2 / (8 * Real.pi * 1) = -((1 / 2 : ℝ) ^ k) / (8 * Real.pi) := by ring
    rw [hR]
    show -((1 / 2 : ℝ) ^ k) / (32 * Real.pi * 1) > -((1 / 2 : ℝ) ^ k) / (8 * Real.pi)
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi
    have h3 : -((1 / 2 : ℝ) ^ k) / (32 * Real.pi * 1) - -((1 / 2 : ℝ) ^ k) / (8 * Real.pi)
        = (1 / 2 : ℝ) ^ k * (3 / (32 * Real.pi)) := by
      field_simp
      ring
    have h4 : (0 : ℝ) < (1 / 2 : ℝ) ^ k * (3 / (32 * Real.pi)) := by positivity
    linarith


theorem c38_t3_bound :
    ∀ (H : DiscreteHorizon) (N_sp : ℕ) (A_0 l_UV s_0 : ℝ),
      0 < A_0 →
        0 < l_UV →
          0 < s_0 →
            H.A 0 = A_0 →
              H.S_out 0 = 0 →
                quantumExpansion H 0 ≤ 0 →
                  DiscreteQFC H →
                    (∃ K, ↑N_sp * s_0 * (A_0 / l_UV ^ 2) ≤ H.S_out K) →
                      ↑N_sp ≤ l_UV ^ 2 / (4 * H.G_N * s_0) := by
  intro H N_sp A_0 l_UV s_0 hA0 hlUV hs0 hA0val hS0val hqe0 hqfc hex
  have hG : 0 < H.G_N := H.hG
  rcases hex with ⟨K, hK⟩
  have hqe : quantumExpansion H K ≤ 0 := by
    have hanti : Antitone (quantumExpansion H) := c25_qe_antitone H hqfc
    have hle : quantumExpansion H K ≤ quantumExpansion H 0 := hanti (Nat.zero_le K)
    linarith
  have hgen : ∀ k, genEntropy H k ≤ genEntropy H 0 := by
    intro k
    induction k with
    | zero => linarith
    | succ n ih =>
      have hqe_n : quantumExpansion H n ≤ 0 := by
        have hanti : Antitone (quantumExpansion H) := c25_qe_antitone H hqfc
        have hle : quantumExpansion H n ≤ quantumExpansion H 0 := hanti (Nat.zero_le n)
        linarith
      have hqe_n_def : quantumExpansion H n = genEntropy H (n + 1) - genEntropy H n := by
        simp only [quantumExpansion]
      linarith
  have hSoutK : H.S_out K ≤ A_0 / (4 * H.G_N) := by
    have hgenK : genEntropy H K ≤ genEntropy H 0 := hgen K
    have hgen0 : genEntropy H 0 = A_0 / (4 * H.G_N) := by
      simp only [genEntropy, hA0val, hS0val]
      <;> ring
    have hgenK_def : genEntropy H K = H.A K / (4 * H.G_N) + H.S_out K := by
      simp only [genEntropy]
    rw [hgenK_def] at hgenK
    rw [hgen0] at hgenK
    have hAK : 0 ≤ H.A K := H.hA K
    have hG4 : (0 : ℝ) < 4 * H.G_N := by positivity
    have hdiv : 0 ≤ H.A K / (4 * H.G_N) := div_nonneg hAK (le_of_lt hG4)
    linarith
  have hP : 0 < s_0 * (A_0 / l_UV ^ 2) := by positivity
  have hkey : ↑N_sp * (s_0 * (A_0 / l_UV ^ 2)) ≤ (s_0 * (A_0 / l_UV ^ 2)) * (l_UV ^ 2 / (4 * H.G_N * s_0)) := by
    have h1 : ↑N_sp * (s_0 * (A_0 / l_UV ^ 2)) ≤ H.S_out K := by
      have h_assoc : ↑N_sp * s_0 * (A_0 / l_UV ^ 2) = ↑N_sp * (s_0 * (A_0 / l_UV ^ 2)) := by ring
      linarith
    have h2 : H.S_out K ≤ A_0 / (4 * H.G_N) := hSoutK
    have h3 : A_0 / (4 * H.G_N) = (s_0 * (A_0 / l_UV ^ 2)) * (l_UV ^ 2 / (4 * H.G_N * s_0)) := by
      field_simp
      <;> ring
    linarith
  calc
    ↑N_sp = (↑N_sp * (s_0 * (A_0 / l_UV ^ 2))) / (s_0 * (A_0 / l_UV ^ 2)) := by field_simp
    _ ≤ ((s_0 * (A_0 / l_UV ^ 2)) * (l_UV ^ 2 / (4 * H.G_N * s_0))) / (s_0 * (A_0 / l_UV ^ 2)) := by gcongr
    _ = l_UV ^ 2 / (4 * H.G_N * s_0) := by field_simp


theorem c40_t2 :
    (∀ (H : DiscreteHorizon) (α θ T_vv : ℕ → ℝ),
      DiscreteQFC H →
        (∀ (k : ℕ), secondDiff H.A k = -α k * θ k ^ 2 - 8 * Real.pi * H.G_N * T_vv k) →
          ∀ (k : ℕ), T_vv k ≥ secondDiff H.S_out k / (2 * Real.pi) - α k * θ k ^ 2 / (8 * Real.pi * H.G_N)) ∧
    (∃ (H : DiscreteHorizon) (α θ T_vv : ℕ → ℝ),
      (∀ (k : ℕ), 0 ≤ α k) ∧
        (∀ (k : ℕ), 0 ≤ H.S_out k) ∧
          (∀ (k : ℕ), secondDiff H.A k = -α k * θ k ^ 2 - 8 * Real.pi * H.G_N * T_vv k) ∧
            DiscreteQFC H ∧
              (∀ (k : ℕ), T_vv k < 0) ∧
                ∀ (k : ℕ), T_vv k > secondDiff H.S_out k / (2 * Real.pi) - α k * θ k ^ 2 / (8 * Real.pi * H.G_N)) := by
  constructor
  · intro H α θ T_vv hqfc hRay k
    have hG : 0 < H.G_N := H.hG
    have hG4 : (0 : ℝ) < 4 * H.G_N := by positivity
    have hsd : secondDiff (genEntropy H) k ≤ 0 := (c25_t1_qfc H).mp hqfc k
    rw [c31_horizon_sd_genEntropy H k] at hsd
    have hclear : secondDiff H.A k + 4 * H.G_N * secondDiff H.S_out k ≤ 0 := by
      have h1 : (secondDiff H.A k / (4 * H.G_N) + secondDiff H.S_out k) * (4 * H.G_N) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hsd (le_of_lt hG4)
      field_simp at h1
      linarith
    have hRk := hRay k
    have h_ineq : -(α k * θ k ^ 2) - 8 * Real.pi * H.G_N * T_vv k + 4 * H.G_N * secondDiff H.S_out k ≤ 0 := by
      rw [hRk] at hclear
      linarith
    exact c38_t2_alg H.G_N (secondDiff H.S_out k) (T_vv k) (α k * θ k ^ 2) hG h_ineq
  · exact c38_t2_witness


theorem c41_target_2 :
    (∀ (H : DiscreteHorizon) (α θ T_vv : ℕ → ℝ),
      DiscreteQFC H →
        (∀ (k : ℕ), secondDiff H.A k = -α k * θ k ^ 2 - 8 * Real.pi * H.G_N * T_vv k) →
          ∀ (k : ℕ), T_vv k ≥ secondDiff H.S_out k / (2 * Real.pi) - α k * θ k ^ 2 / (8 * Real.pi * H.G_N)) ∧
    (∃ (H : DiscreteHorizon) (α θ T_vv : ℕ → ℝ),
      (∀ (k : ℕ), 0 ≤ α k) ∧
        (∀ (k : ℕ), 0 ≤ H.S_out k) ∧
          (∀ (k : ℕ), secondDiff H.A k = -α k * θ k ^ 2 - 8 * Real.pi * H.G_N * T_vv k) ∧
            DiscreteQFC H ∧
              (∀ (k : ℕ), T_vv k < 0) ∧
                ∀ (k : ℕ), T_vv k > secondDiff H.S_out k / (2 * Real.pi) - α k * θ k ^ 2 / (8 * Real.pi * H.G_N)) :=
  c40_t2


theorem c42_target_2 :
    (∀ (H : DiscreteHorizon) (α θ T_vv : ℕ → ℝ),
      DiscreteQFC H →
        (∀ (k : ℕ), secondDiff H.A k = -α k * θ k ^ 2 - 8 * Real.pi * H.G_N * T_vv k) →
          ∀ (k : ℕ), T_vv k ≥ secondDiff H.S_out k / (2 * Real.pi) - α k * θ k ^ 2 / (8 * Real.pi * H.G_N)) ∧
    (∃ (H : DiscreteHorizon) (α θ T_vv : ℕ → ℝ),
      (∀ (k : ℕ), 0 ≤ α k) ∧
        (∀ (k : ℕ), 0 ≤ H.S_out k) ∧
          (∀ (k : ℕ), secondDiff H.A k = -α k * θ k ^ 2 - 8 * Real.pi * H.G_N * T_vv k) ∧
            DiscreteQFC H ∧
              (∀ (k : ℕ), T_vv k < 0) ∧
                ∀ (k : ℕ), T_vv k > secondDiff H.S_out k / (2 * Real.pi) - α k * θ k ^ 2 / (8 * Real.pi * H.G_N)) :=
  c41_target_2


lemma c52_t4_sd_gen (TN : LayeredHorizonTN) (k : ℕ) :
    secondDiff (genEntropy TN.toHorizon) k =
      ((TN.cutEdges (k + 2) : ℝ) - 2 * (TN.cutEdges (k + 1) : ℝ) + (TN.cutEdges k : ℝ))
        * Real.log (TN.χ : ℝ) / (4 * TN.G_N) + secondDiff TN.S_bulk k := by
  simp only [genEntropy, LayeredHorizonTN.toHorizon, rtArea, c1_probe_sd]
  ring


theorem c52_t4_partA :
    ∀ (TN : LayeredHorizonTN),
      (∀ k, secondDiff (fun j => (TN.cutEdges j : ℝ)) k ≤ 0) →
      (∀ k, secondDiff TN.S_bulk k ≤ 0) →
      DiscreteQFC TN.toHorizon := by
  intro TN hcut hS k
  have hχ : 2 ≤ TN.χ := TN.hχ
  have h1χ : 1 ≤ TN.χ := by omega
  have hlog : 0 ≤ Real.log (TN.χ : ℝ) := Real.log_nonneg (by exact_mod_cast h1χ)
  have h1 : ((TN.cutEdges (k + 2) : ℝ) - 2 * (TN.cutEdges (k + 1) : ℝ) + (TN.cutEdges k : ℝ)) ≤ 0 := by
    have h := hcut k
    rw [c1_probe_sd] at h
    exact_mod_cast h
  have hA : ((TN.cutEdges (k + 2) : ℝ) - 2 * (TN.cutEdges (k + 1) : ℝ) + (TN.cutEdges k : ℝ))
      * Real.log (TN.χ : ℝ) / (4 * TN.G_N) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h1 hlog)
      (mul_nonneg (by norm_num) (le_of_lt TN.hG))
  have h3 : secondDiff (genEntropy TN.toHorizon) k ≤ 0 := by
    rw [c52_t4_sd_gen]
    linarith [hA, hS k]
  have hq : quantumExpansion TN.toHorizon (k + 1) - quantumExpansion TN.toHorizon k
      = secondDiff (genEntropy TN.toHorizon) k := by
    simp only [quantumExpansion, genEntropy, c1_probe_sd]
    ring
  linarith


theorem qth_p1_target_1 :
    (∀ H : DiscreteHorizon, DiscreteQFC H ↔ ∀ k, secondDiff (genEntropy H) k ≤ 0) ∧
    (∀ H : DiscreteHorizon, DiscreteQFC H →
      ((∃ L : ℝ, 0 ≤ L ∧ Filter.Tendsto (quantumExpansion H) Filter.atTop (nhds L)) ↔
        (∀ k, genEntropy H k ≤ genEntropy H (k + 1)))) ∧
    (∃ ψ : Fin 2 → Fin 2 → Fin 2 → ℂ,
      ∑ a, ∑ b, ∑ c, ‖ψ a b c‖ ^ 2 = 1 ∧
        0 < vnEntropy (rhoB ψ) (rhoB_isHermitian ψ) ∧
          vnEntropy (rhoABC ψ) (rhoABC_isHermitian ψ) + vnEntropy (rhoB ψ) (rhoB_isHermitian ψ) <
            vnEntropy (rhoAB ψ) (rhoAB_isHermitian ψ) + vnEntropy (rhoBC ψ) (rhoBC_isHermitian ψ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro H
    exact c25_t1_qfc H
  · intro H hqfc
    exact c31_target_1.2.1 H hqfc
  · exact c31_target_1.2.2


theorem qth_p1_target_2 :
    (∀ (H : DiscreteHorizon) (α θ T_vv : ℕ → ℝ),
      DiscreteQFC H →
        (∀ (k : ℕ), secondDiff H.A k = -α k * θ k ^ 2 - 8 * Real.pi * H.G_N * T_vv k) →
          ∀ (k : ℕ), T_vv k ≥ secondDiff H.S_out k / (2 * Real.pi) - α k * θ k ^ 2 / (8 * Real.pi * H.G_N)) ∧
    (∃ (H : DiscreteHorizon) (α θ T_vv : ℕ → ℝ),
      (∀ (k : ℕ), 0 ≤ α k) ∧
        (∀ (k : ℕ), 0 ≤ H.S_out k) ∧
          (∀ (k : ℕ), secondDiff H.A k = -α k * θ k ^ 2 - 8 * Real.pi * H.G_N * T_vv k) ∧
            DiscreteQFC H ∧
              (∀ (k : ℕ), T_vv k < 0) ∧
                ∀ (k : ℕ), T_vv k > secondDiff H.S_out k / (2 * Real.pi) - α k * θ k ^ 2 / (8 * Real.pi * H.G_N)) := by
  refine ⟨?_, ?_⟩
  · intro H α θ T_vv hqfc hR k
    exact c42_target_2.1 H α θ T_vv hqfc hR k
  · rcases c42_target_2.2 with ⟨H, α, θ, T_vv, hα, hS, hR, hq, hneg, hgt⟩
    exact ⟨H, α, θ, T_vv, hα, hS, hR, hq, hneg, hgt⟩


theorem qth_p1_target_3 :
    (∀ (H : DiscreteHorizon) (N_sp : ℕ) (A_0 l_UV s_0 : ℝ),
      0 < A_0 → 0 < l_UV → 0 < s_0 →
      H.A 0 = A_0 → H.S_out 0 = 0 →
      quantumExpansion H 0 ≤ 0 → DiscreteQFC H →
      (∃ K, (N_sp : ℝ) * s_0 * (A_0 / l_UV ^ 2) ≤ H.S_out K) →
      (N_sp : ℝ) ≤ l_UV ^ 2 / (4 * H.G_N * s_0)) ∧
    (∀ (N_sp : ℕ) (G_N A_0 s_0 : ℝ), 1 ≤ N_sp → 0 < G_N → 0 < A_0 → 0 < s_0 →
      ∃ (H : DiscreteHorizon) (l_UV : ℝ),
        H.G_N = G_N ∧ 0 < l_UV ∧ H.A 0 = A_0 ∧ H.S_out 0 = 0 ∧
        quantumExpansion H 0 ≤ 0 ∧ DiscreteQFC H ∧
        (N_sp : ℝ) * s_0 * (A_0 / l_UV ^ 2) = H.S_out 1 ∧
        (N_sp : ℝ) = l_UV ^ 2 / (4 * G_N * s_0)) := by
  refine ⟨?_, ?_⟩
  · intro H N_sp A_0 l_UV s_0 hA0 hlUV hs0 hA hS hq hqfc hK
    exact c38_t3_bound H N_sp A_0 l_UV s_0 hA0 hlUV hs0 hA hS hq hqfc hK
  · intro N_sp G_N A_0 s_0 hN hG hA0 hs0
    let l_UV : ℝ := Real.sqrt (4 * G_N * s_0 * (N_sp : ℝ))
    have hNpos : (0 : ℝ) < (N_sp : ℝ) := by exact_mod_cast (by omega : 0 < N_sp)
    have hrad : (0 : ℝ) < 4 * G_N * s_0 * (N_sp : ℝ) := by positivity
    have hlUV : 0 < l_UV := Real.sqrt_pos.mpr hrad
    have hlUV_sq : l_UV ^ 2 = 4 * G_N * s_0 * (N_sp : ℝ) := Real.sq_sqrt (le_of_lt hrad)
    let H : DiscreteHorizon :=
      { G_N := G_N
        hG := hG
        A := fun k => if k = 0 then A_0 else 0
        hA := fun k => by split_ifs <;> linarith
        S_out := fun k => if k = 0 then 0 else A_0 / (4 * G_N) }
    have hgen : ∀ k, genEntropy H k = A_0 / (4 * G_N) := by
      intro k
      simp only [genEntropy, H]
      split_ifs <;> ring
    have hq : ∀ k, quantumExpansion H k = 0 := by
      intro k
      simp only [quantumExpansion, hgen]
      ring
    refine ⟨H, l_UV, rfl, hlUV, by simp [H], by simp [H], ?_, ?_, ?_, ?_⟩
    · linarith [hq 0]
    · rw [c25_t1_qfc]
      intro k
      rw [c1_probe_sd, hgen, hgen, hgen]
      linarith
    · simp only [H, if_neg (by omega : (1 : ℕ) ≠ 0)]
      rw [hlUV_sq, ← mul_div_assoc, div_eq_div_iff (ne_of_gt hrad) (ne_of_gt (by positivity))]
      ring
    · rw [hlUV_sq, eq_div_iff (ne_of_gt (by positivity : (0 : ℝ) < 4 * G_N * s_0))]
      ring


theorem qth_p1_target_4 :
    (∀ (TN : LayeredHorizonTN),
      (∀ (k : ℕ),
          (↑(TN.cutEdges (k + 2)) - 2 * ↑(TN.cutEdges (k + 1)) + ↑(TN.cutEdges k)) *
              Real.log ↑TN.χ + 4 * TN.G_N * secondDiff TN.S_bulk k ≤ 0) →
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
              ∀ (k : ℕ),
                2 ≤ k →
                  quantumExpansion TN.toHorizon (k + 1) = quantumExpansion TN.toHorizon k ∧
                    quantumExpansion TN.toHorizon k = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro TN hcut
    rw [c25_t1_qfc]
    intro k
    have hG' : (0 : ℝ) < 4 * TN.G_N := mul_pos (by norm_num) TN.hG
    have hkey : ((TN.cutEdges (k + 2) : ℝ) - 2 * (TN.cutEdges (k + 1) : ℝ) + (TN.cutEdges k : ℝ))
        * Real.log (TN.χ : ℝ) / (4 * TN.G_N) + secondDiff TN.S_bulk k
        = (((TN.cutEdges (k + 2) : ℝ) - 2 * (TN.cutEdges (k + 1) : ℝ) + (TN.cutEdges k : ℝ))
            * Real.log (TN.χ : ℝ) + 4 * TN.G_N * secondDiff TN.S_bulk k) / (4 * TN.G_N) := by
      rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt hG')]
    rw [c52_t4_sd_gen, hkey]
    exact div_nonpos_of_nonpos_of_nonneg (hcut k) (le_of_lt hG')
  · intro TN k hc1 hc2 hs1 hs2
    have hq1 : quantumExpansion TN.toHorizon (k + 1) = 0 := by
      simp only [quantumExpansion, genEntropy, LayeredHorizonTN.toHorizon, rtArea]
      push_cast
      rw [hc2, hs2]
      ring
    have hq0 : quantumExpansion TN.toHorizon k = 0 := by
      simp only [quantumExpansion, genEntropy, LayeredHorizonTN.toHorizon, rtArea]
      push_cast
      rw [hc1, hs1]
      ring
    exact ⟨hq1.trans hq0.symm, hq0⟩
  · refine ⟨LayeredHorizonTN.mk 1 (by norm_num) 2 (by omega)
      (fun k => if k = 0 then 2 else if k = 1 then 4 else 5) (fun _ => 0), ?_, ?_, ?_, ?_⟩
    · rfl
    · apply c52_t4_partA
      · intro k
        rw [c1_probe_sd]
        rcases k with _ | _ | m <;> simp <;> norm_num
      · intro k
        rw [c1_probe_sd]
        simp
    · have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have hsd0 : secondDiff (genEntropy (LayeredHorizonTN.toHorizon
          (LayeredHorizonTN.mk 1 (by norm_num) 2 (by omega)
            (fun k => if k = 0 then 2 else if k = 1 then 4 else 5) (fun _ => 0)))) 0 < 0 := by
        rw [c52_t4_sd_gen]
        simp only [c1_probe_sd]
        norm_num
        linarith
      have hq : quantumExpansion (LayeredHorizonTN.toHorizon
          (LayeredHorizonTN.mk 1 (by norm_num) 2 (by omega)
            (fun k => if k = 0 then 2 else if k = 1 then 4 else 5) (fun _ => 0))) 1
          - quantumExpansion (LayeredHorizonTN.toHorizon
            (LayeredHorizonTN.mk 1 (by norm_num) 2 (by omega)
              (fun k => if k = 0 then 2 else if k = 1 then 4 else 5) (fun _ => 0))) 0
          = secondDiff (genEntropy (LayeredHorizonTN.toHorizon
            (LayeredHorizonTN.mk 1 (by norm_num) 2 (by omega)
              (fun k => if k = 0 then 2 else if k = 1 then 4 else 5) (fun _ => 0)))) 0 := by
        simp only [quantumExpansion, genEntropy, c1_probe_sd]
        ring
      linarith
    · intro k hk
      have hq_all : ∀ m, 2 ≤ m → quantumExpansion (LayeredHorizonTN.toHorizon
          (LayeredHorizonTN.mk 1 (by norm_num) 2 (by omega)
            (fun k => if k = 0 then 2 else if k = 1 then 4 else 5) (fun _ => 0))) m = 0 := by
        intro m hm
        have hm0 : m ≠ 0 := by omega
        have hm1 : m ≠ 1 := by omega
        have hm2 : m + 1 ≠ 0 := by omega
        have hm3 : m + 1 ≠ 1 := by omega
        simp only [quantumExpansion, genEntropy, LayeredHorizonTN.toHorizon, rtArea,
          ite_eq_right hm0, ite_eq_right hm1, ite_eq_right hm2, ite_eq_right hm3]
        ring
      have hq0 := hq_all k hk
      have hq1 := hq_all (k + 1) (by omega)
      exact ⟨hq1.trans hq0.symm, hq0⟩

end QTH
