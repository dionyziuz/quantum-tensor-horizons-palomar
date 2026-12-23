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

lemma c1_qfc_sign_algebra
    (G A θ θ' S_d S_d' T_kk : ℝ)
    (hG : 0 < G) (hA : 0 < A)
    (hRay : θ' + θ ^ 2 / 2 = -8 * Real.pi * G * T_kk)
    (hQFC : θ' + 4 * G * (S_d' - θ * S_d) / A ≤ 0) :
    4 * G * (S_d' - θ * S_d) / A ≤ 8 * Real.pi * G * T_kk + θ ^ 2 / 2 := by
  have h1 : θ' = -8 * Real.pi * G * T_kk - θ ^ 2 / 2 := by linarith
  have h2 : -8 * Real.pi * G * T_kk - θ ^ 2 / 2 + 4 * G * (S_d' - θ * S_d) / A ≤ 0 := by
    linarith
  linarith


lemma c1_species_bound_1
    (A₀ G N_c S' : ℝ) (hS' : S' ≠ 0) :
    (A₀ ≥ 2 * G * N_c ↔ (A₀ - 2 * G * N_c) * S' ^ 2 ≥ 0) := by
  constructor
  · intro h
    have h1 : S' ^ 2 > 0 := by
      apply sq_pos_of_ne_zero
      exact hS'
    nlinarith
  · intro h
    have h1 : S' ^ 2 > 0 := by
      apply sq_pos_of_ne_zero
      exact hS'
    nlinarith


lemma c1_species_bound_2
    (A ε G c : ℝ) (hA : 0 < A) :
    (3 * A * ε ^ 2 ≥ G * c * A ↔ 3 * ε ^ 2 ≥ G * c) := by
  constructor
  · intro h
    have h1 : 3 * A * ε ^ 2 ≥ G * c * A := h
    have h2 : 3 * ε ^ 2 ≥ G * c := by
      nlinarith
    exact h2
  · intro h
    have h1 : 3 * ε ^ 2 ≥ G * c := h
    have h2 : 3 * A * ε ^ 2 ≥ G * c * A := by
      nlinarith
    exact h2


lemma c1_species_bound_3
    (β x : ℝ) (hβ : β ≠ 0) (hx : 1 < x) :
    0 < 2 * β ^ 2 * x * (x - 1) := by
  have h1 : 0 < β ^ 2 := by
    apply sq_pos_of_ne_zero
    exact hβ
  have h2 : 0 < x := by linarith
  have h3 : 0 < x - 1 := by linarith
  have h4 : 0 < 2 * β ^ 2 := by positivity
  have h5 : 0 < 2 * β ^ 2 * x := by positivity
  nlinarith


lemma c1_bounce_A_pos (E C U_b U : ℝ) (hE : 0 < E) (hC : 0 < C) :
  0 < 2 * E * (U - U_b) ^ 2 + C / (4 * E) := by
  positivity


lemma c2_qfc_hasDerivAt
    (G u : ℝ) (A θ S_d : ℝ → ℝ) (θ' S_d' : ℝ)
    (hA_pos : 0 < A u)
    (hA : HasDerivAt A (θ u * A u) u)
    (hθ : HasDerivAt θ θ' u)
    (hS : HasDerivAt S_d S_d' u) :
    HasDerivAt (fun x => θ x + 4 * G * S_d x / A x)
      (θ' + 4 * G * (S_d' - θ u * S_d u) / A u) u := by
  have h1 : HasDerivAt (fun x => 4 * G * S_d x) (4 * G * S_d') u :=
    hS.const_mul (4 * G)
  have h2 : HasDerivAt (fun x => 4 * G * S_d x / A x)
      (((4 * G * S_d') * A u - (4 * G * S_d u) * (θ u * A u)) / (A u) ^ 2) u :=
    h1.div hA hA_pos.ne'
  have h3 : ((4 * G * S_d') * A u - (4 * G * S_d u) * (θ u * A u)) / (A u) ^ 2 =
      4 * G * (S_d' - θ u * S_d u) / A u := by
    rw [div_eq_div_iff (pow_ne_zero 2 hA_pos.ne') hA_pos.ne']
    ring
  exact (hθ.add h2).congr_deriv (by rw [h3])


lemma c2_bounce_deriv_and_energy
    (E C U_b U : ℝ) (hE : 0 < E) (hC : 0 < C) :
    HasDerivAt (fun x => 2 * E * (x - U_b) ^ 2 + C / (4 * E)) (4 * E * (U - U_b)) U ∧
    HasDerivAt (fun x => Real.sqrt (2 * E * (x - U_b) ^ 2 + C / (4 * E)))
      (2 * E * (U - U_b) / Real.sqrt (2 * E * (U - U_b) ^ 2 + C / (4 * E))) U ∧
    (2 * E * (U - U_b) / Real.sqrt (2 * E * (U - U_b) ^ 2 + C / (4 * E))) ^ 2 / 2 +
      C / (4 * (Real.sqrt (2 * E * (U - U_b) ^ 2 + C / (4 * E))) ^ 2) = E := by
  have hA_pos : 0 < 2 * E * (U - U_b) ^ 2 + C / (4 * E) :=
    c1_bounce_A_pos E C U_b U hE hC
  have hA_ne : (2 * E * (U - U_b) ^ 2 + C / (4 * E)) ≠ 0 := hA_pos.ne'
  have hs : Real.sqrt (2 * E * (U - U_b) ^ 2 + C / (4 * E)) ≠ 0 :=
    (Real.sqrt_pos.mpr hA_pos).ne'
  have hA_deriv : HasDerivAt (fun x => 2 * E * (x - U_b) ^ 2 + C / (4 * E))
      (4 * E * (U - U_b)) U := by
    have h1 : HasDerivAt (fun x : ℝ => x - U_b) 1 U :=
      (hasDerivAt_id U).sub_const U_b
    have h2 : HasDerivAt (fun x : ℝ => (x - U_b) ^ 2) (2 * (U - U_b)) U := by
      have h := h1.pow 2
      refine h.congr_deriv ?_
      ring
    have h3 : HasDerivAt (fun x : ℝ => 2 * E * (x - U_b) ^ 2)
        (2 * E * (2 * (U - U_b))) U := h2.const_mul (2 * E)
    have h4 : HasDerivAt (fun x : ℝ => 2 * E * (x - U_b) ^ 2 + C / (4 * E))
        (2 * E * (2 * (U - U_b))) U := h3.add_const _
    exact h4.congr_deriv (by ring)
  have hr_deriv : HasDerivAt
      (fun x => Real.sqrt (2 * E * (x - U_b) ^ 2 + C / (4 * E)))
      (2 * E * (U - U_b) / Real.sqrt (2 * E * (U - U_b) ^ 2 + C / (4 * E))) U := by
    have h := hA_deriv.sqrt hA_ne
    refine h.congr_deriv ?_
    rw [div_eq_div_iff (mul_ne_zero (by norm_num) hs) hs]
    ring
  have hE_cons :
      (2 * E * (U - U_b) / Real.sqrt (2 * E * (U - U_b) ^ 2 + C / (4 * E))) ^ 2 / 2 +
        C / (4 * (Real.sqrt (2 * E * (U - U_b) ^ 2 + C / (4 * E))) ^ 2) = E := by
    have hsq : Real.sqrt (2 * E * (U - U_b) ^ 2 + C / (4 * E)) ^ 2 =
        2 * E * (U - U_b) ^ 2 + C / (4 * E) := Real.sq_sqrt hA_pos.le
    rw [div_pow, hsq]
    field_simp
  exact ⟨hA_deriv, hr_deriv, hE_cons⟩


lemma c2_target_6
    (G : ℝ) (hG : 0 < G) (A θ S_d : ℝ → ℝ) (u θ' S_d' T_kk : ℝ)
    (hA_pos : 0 < A u)
    (hA : HasDerivAt A (θ u * A u) u)
    (hθ : HasDerivAt θ θ' u)
    (hS : HasDerivAt S_d S_d' u)
    (hRay : θ' + θ u ^ 2 / 2 = -8 * Real.pi * G * T_kk)
    (hQFC : θ' + 4 * G * (S_d' - θ u * S_d u) / A u ≤ 0) :
    HasDerivAt (fun x => θ x + 4 * G * S_d x / A x)
      (θ' + 4 * G * (S_d' - θ u * S_d u) / A u) u ∧
    4 * G * (S_d' - θ u * S_d u) / A u ≤ 8 * Real.pi * G * T_kk + θ u ^ 2 / 2 ∧
    (∀ (E C U_b : ℝ), 0 < E → 0 < C →
      (∀ U, 0 < 2 * E * (U - U_b) ^ 2 + C / (4 * E)) ∧
      (∀ U, HasDerivAt (fun x => Real.sqrt (2 * E * (x - U_b) ^ 2 + C / (4 * E)))
        (2 * E * (U - U_b) / Real.sqrt (2 * E * (U - U_b) ^ 2 + C / (4 * E))) U) ∧
      (∀ U, (2 * E * (U - U_b) / Real.sqrt (2 * E * (U - U_b) ^ 2 + C / (4 * E))) ^ 2 / 2 +
        C / (4 * (Real.sqrt (2 * E * (U - U_b) ^ 2 + C / (4 * E))) ^ 2) = E) ∧
      (∀ (G' U' : ℝ), 0 < G' →
        -(1 / (8 * Real.pi * G')) *
          (4 * E / (2 * E * (U' - U_b) ^ 2 + C / (4 * E)) -
            (4 * E * (U' - U_b) / (2 * E * (U' - U_b) ^ 2 + C / (4 * E))) ^ 2 +
            (4 * E * (U' - U_b) / (2 * E * (U' - U_b) ^ 2 + C / (4 * E))) ^ 2 / 2) < 0)) ∧
    (∀ (A₀ G N_c S' : ℝ), S' ≠ 0 →
      (A₀ ≥ 2 * G * N_c ↔ (A₀ - 2 * G * N_c) * S' ^ 2 ≥ 0)) ∧
    (∀ (A ε G c : ℝ), 0 < A → (3 * A * ε ^ 2 ≥ G * c * A ↔ 3 * ε ^ 2 ≥ G * c)) ∧
    (∀ (β x : ℝ), β ≠ 0 → 1 < x → 0 < 2 * β ^ 2 * x * (x - 1)) := by
  refine ⟨c2_qfc_hasDerivAt G u A θ S_d θ' S_d' hA_pos hA hθ hS, ?_, ?_, ?_, ?_, ?_⟩
  · exact c1_qfc_sign_algebra G (A u) (θ u) θ' (S_d u) S_d' T_kk hG hA_pos hRay hQFC
  · intro E C U_b hE hC
    refine ⟨fun U => c1_bounce_A_pos E C U_b U hE hC, ?_, ?_, ?_⟩
    · intro U
      exact (c2_bounce_deriv_and_energy E C U_b U hE hC).2.1
    · intro U
      exact (c2_bounce_deriv_and_energy E C U_b U hE hC).2.2
    · intro G' U' hG'
      have hA' : (0 : ℝ) < 2 * E * (U' - U_b) ^ 2 + C / (4 * E) :=
        c1_bounce_A_pos E C U_b U' hE hC
      have h_id : 4 * E / (2 * E * (U' - U_b) ^ 2 + C / (4 * E)) -
          (4 * E * (U' - U_b) / (2 * E * (U' - U_b) ^ 2 + C / (4 * E))) ^ 2 +
          (4 * E * (U' - U_b) / (2 * E * (U' - U_b) ^ 2 + C / (4 * E))) ^ 2 / 2 =
          C / (2 * E * (U' - U_b) ^ 2 + C / (4 * E)) ^ 2 := by
        field_simp
        ring
      rw [h_id]
      have h1 : (0 : ℝ) < C / (2 * E * (U' - U_b) ^ 2 + C / (4 * E)) ^ 2 :=
        div_pos hC (by positivity)
      have h2 : (0 : ℝ) < 8 * Real.pi * G' := by positivity
      have h3 : (0 : ℝ) < 1 / (8 * Real.pi * G') := by positivity
      nlinarith
  · intro A₀ G N_c S' hS'
    exact c1_species_bound_1 A₀ G N_c S' hS'
  · intro A ε G c hA
    exact c1_species_bound_2 A ε G c hA
  · intro β x hβ hx
    exact c1_species_bound_3 β x hβ hx

-- ---------------------------------------------------------------------
-- PILLAR C — Type II₁ Page curve: sandwich, turnover, certified bounds
-- ---------------------------------------------------------------------


lemma c2_tPageFrac_props :
    (∀ κ : ℝ, 0 < κ → 0 < tPageFrac κ ∧ tPageFrac κ < 1) ∧
    (∀ κ₁ κ₂ : ℝ, 0 < κ₁ → 0 < κ₂ → κ₁ < κ₂ → tPageFrac κ₂ < tPageFrac κ₁) := by
  refine ⟨?_, ?_⟩
  · intro κ hκ
    have h1 : (0 : ℝ) < κ / (1 + κ) := div_pos hκ (by linarith)
    have h2 : κ / (1 + κ) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    have h3 : (0 : ℝ) < (κ / (1 + κ)) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos h1 _
    have h4 : (κ / (1 + κ)) ^ (3 / 2 : ℝ) < 1 :=
      Real.rpow_lt_one (le_of_lt h1) h2 (by norm_num)
    constructor
    · show 0 < 1 - (κ / (1 + κ)) ^ (3 / 2 : ℝ)
      linarith
    · show 1 - (κ / (1 + κ)) ^ (3 / 2 : ℝ) < 1
      linarith
  · intro κ₁ κ₂ hκ₁ hκ₂ hlt
    have h1 : (0 : ℝ) < κ₁ / (1 + κ₁) := div_pos hκ₁ (by linarith)
    have h3 : (0 : ℝ) < κ₂ / (1 + κ₂) := div_pos hκ₂ (by linarith)
    have h5 : κ₁ / (1 + κ₁) < κ₂ / (1 + κ₂) := by
      have h1' : (0 : ℝ) < 1 + κ₁ := by linarith
      have h2' : (0 : ℝ) < 1 + κ₂ := by linarith
      rw [← sub_pos]
      field_simp
      nlinarith
    have h6 : (κ₁ / (1 + κ₁)) ^ (3 / 2 : ℝ) < (κ₂ / (1 + κ₂)) ^ (3 / 2 : ℝ) :=
      Real.rpow_lt_rpow (le_of_lt h1) h5 (by norm_num)
    show 1 - (κ₂ / (1 + κ₂)) ^ (3 / 2 : ℝ) < 1 - (κ₁ / (1 + κ₁)) ^ (3 / 2 : ℝ)
    linarith


lemma c2_pageCurve_endpoint_zero (S_BH0 κ : ℝ) (hS : 0 < S_BH0) (hκ : 0 < κ) :
    pageCurve S_BH0 κ 0 = 0 := by
  show S_BH0 * min (κ * (1 - (1 - 0) ^ (2 / 3 : ℝ))) ((1 - 0) ^ (2 / 3 : ℝ)) = 0
  have h1 : ((1 : ℝ) - 0) ^ (2 / 3 : ℝ) = 1 := by norm_num
  rw [h1]
  have h2 : κ * (1 - 1) = 0 := by ring
  rw [h2]
  have hmin : min (0 : ℝ) 1 = 0 := min_eq_left (by norm_num)
  rw [hmin]
  ring


lemma c2_pageCurve_endpoint_one (S_BH0 κ : ℝ) (hS : 0 < S_BH0) (hκ : 0 < κ) :
    pageCurve S_BH0 κ 1 = 0 := by
  show S_BH0 * min (κ * (1 - (1 - 1) ^ (2 / 3 : ℝ))) ((1 - 1) ^ (2 / 3 : ℝ)) = 0
  have h1 : ((1 : ℝ) - 1) ^ (2 / 3 : ℝ) = 0 := by norm_num
  rw [h1]
  have hmin : min (κ * (1 - 0)) (0 : ℝ) = 0 := by
    have hpos : (0 : ℝ) ≤ κ * (1 - 0) := by positivity
    exact min_eq_right hpos
  rw [hmin]
  ring


lemma c2_pageCurve_balance (S_BH0 κ : ℝ) (hS : 0 < S_BH0) (hκ : 0 < κ) :
    κ * (1 - (1 - tPageFrac κ) ^ (2 / 3 : ℝ)) = (1 - tPageFrac κ) ^ (2 / 3 : ℝ) := by
  have hκ' : (0 : ℝ) < κ / (1 + κ) := div_pos hκ (by linarith)
  have h1 : (1 - tPageFrac κ) = (κ / (1 + κ)) ^ (3 / 2 : ℝ) := by
    show 1 - (1 - (κ / (1 + κ)) ^ (3 / 2 : ℝ)) = (κ / (1 + κ)) ^ (3 / 2 : ℝ)
    ring
  rw [h1]
  have h2 : (((κ / (1 + κ)) ^ (3 / 2 : ℝ)) : ℝ) ^ (2 / 3 : ℝ) = κ / (1 + κ) := by
    rw [← Real.rpow_mul (le_of_lt hκ')]
    norm_num
  rw [h2]
  have h3 : (1 : ℝ) - κ / (1 + κ) = 1 / (1 + κ) := by
    field_simp
    ring
  rw [h3]
  field_simp


lemma c2_pageCurve_max (S_BH0 κ : ℝ) (hS : 0 < S_BH0) (hκ : 0 < κ) :
    pageCurve S_BH0 κ (tPageFrac κ) =
      S_BH0 * (κ / (1 + κ)) := by
  have hκ' : (0 : ℝ) < κ / (1 + κ) := div_pos hκ (by linarith)
  have h1 : (1 - tPageFrac κ) = (κ / (1 + κ)) ^ (3 / 2 : ℝ) := by
    show 1 - (1 - (κ / (1 + κ)) ^ (3 / 2 : ℝ)) = (κ / (1 + κ)) ^ (3 / 2 : ℝ)
    ring
  have h2 : (((κ / (1 + κ)) ^ (3 / 2 : ℝ)) : ℝ) ^ (2 / 3 : ℝ) = κ / (1 + κ) := by
    rw [← Real.rpow_mul (le_of_lt hκ')]
    norm_num
  show S_BH0 * min (κ * (1 - (1 - tPageFrac κ) ^ (2 / 3 : ℝ)))
      ((1 - tPageFrac κ) ^ (2 / 3 : ℝ)) = S_BH0 * (κ / (1 + κ))
  rw [h1, h2]
  have h3 : κ * (1 - κ / (1 + κ)) = κ / (1 + κ) := by
    field_simp
    ring
  rw [h3, min_self]


lemma c2_target_7
    (S_BH0 κ δ : ℝ) (hS : 0 < S_BH0) (hκ : 0 < κ) (hδ : 0 < δ)
    (S_rad : ℝ → ℝ)
    (hlo : ∀ τ, 0 ≤ τ → τ ≤ 1 → max 0 (pageCurve S_BH0 κ τ - δ) ≤ S_rad τ)
    (hhi : ∀ τ, 0 ≤ τ → τ ≤ 1 → S_rad τ ≤ pageCurve S_BH0 κ τ) :
    (0 < tPageFrac κ ∧ tPageFrac κ < 1) ∧
    (∀ κ₁ κ₂ : ℝ, 0 < κ₁ → 0 < κ₂ → κ₁ < κ₂ → tPageFrac κ₂ < tPageFrac κ₁) ∧
    (κ * (1 - (1 - tPageFrac κ) ^ (2 / 3 : ℝ)) = (1 - tPageFrac κ) ^ (2 / 3 : ℝ)) ∧
    (S_rad 0 = 0) ∧ (S_rad 1 = 0) ∧
    (0 ≤ S_rad (tPageFrac κ)) ∧
    (S_rad (tPageFrac κ) ≤ pageCurve S_BH0 κ (tPageFrac κ)) ∧
    (pageCurve S_BH0 κ (tPageFrac κ) = S_BH0 * (κ / (1 + κ))) ∧
    (∀ τ, 0 ≤ τ → τ ≤ 1 → S_rad τ ≤ pageCurve S_BH0 κ (tPageFrac κ) + δ) := by
  have ht0 : 0 ≤ tPageFrac κ := by
    linarith [(c2_tPageFrac_props.1 κ hκ).1]
  have ht1 : tPageFrac κ ≤ 1 := by
    linarith [(c2_tPageFrac_props.1 κ hκ).2]
  have hmax : pageCurve S_BH0 κ (tPageFrac κ) = S_BH0 * (κ / (1 + κ)) :=
    c2_pageCurve_max S_BH0 κ hS hκ
  have hκ' : (0 : ℝ) < κ / (1 + κ) := div_pos hκ (by linarith)
  have hpos : (0 : ℝ) < S_BH0 * (κ / (1 + κ)) := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (c2_tPageFrac_props.1 κ hκ)
  · exact c2_tPageFrac_props.2
  · exact c2_pageCurve_balance S_BH0 κ hS hκ
  · have h0 : pageCurve S_BH0 κ 0 = 0 := c2_pageCurve_endpoint_zero S_BH0 κ hS hκ
    have h1 := hlo 0 (by norm_num) (by norm_num)
    have h2 := hhi 0 (by norm_num) (by norm_num)
    rw [h0] at h1 h2
    have h3 : (0 : ℝ) ≤ max 0 (0 - δ) := le_max_left 0 (0 - δ)
    linarith
  · have h0 : pageCurve S_BH0 κ 1 = 0 := c2_pageCurve_endpoint_one S_BH0 κ hS hκ
    have h1 := hlo 1 (by norm_num) (by norm_num)
    have h2 := hhi 1 (by norm_num) (by norm_num)
    rw [h0] at h1 h2
    have h3 : (0 : ℝ) ≤ max 0 (0 - δ) := le_max_left 0 (0 - δ)
    linarith
  · have h1 := hlo (tPageFrac κ) ht0 ht1
    rw [hmax] at h1
    have h7 : (0 : ℝ) ≤ max 0 (S_BH0 * (κ / (1 + κ)) - δ) := le_max_left 0 _
    linarith
  · exact hhi (tPageFrac κ) ht0 ht1
  · exact hmax
  · intro τ hτ0 hτ1
    have h1 := hhi τ hτ0 hτ1
    have h2 : pageCurve S_BH0 κ τ ≤ pageCurve S_BH0 κ (tPageFrac κ) + δ := by
      have h3 : pageCurve S_BH0 κ τ ≤ S_BH0 * (κ / (1 + κ)) + δ := by
        have h4 : pageCurve S_BH0 κ τ ≤ S_BH0 * (κ / (1 + κ)) := by
          have h5 : pageCurve S_BH0 κ τ =
              S_BH0 * min (κ * (1 - (1 - τ) ^ (2 / 3 : ℝ))) ((1 - τ) ^ (2 / 3 : ℝ)) := rfl
          have h12 : (0 : ℝ) ≤ (1 - τ) ^ (2 / 3 : ℝ) := by positivity
          have h13 : (1 - τ) ^ (2 / 3 : ℝ) ≤ 1 := by
            have h15 : (1 - τ) ^ (2 / 3 : ℝ) ≤ 1 ^ (2 / 3 : ℝ) :=
              Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
            have h16 : (1 : ℝ) ^ (2 / 3 : ℝ) = 1 := by norm_num
            linarith
          have h20 : min (κ * (1 - (1 - τ) ^ (2 / 3 : ℝ))) ((1 - τ) ^ (2 / 3 : ℝ)) ≤
              κ / (1 + κ) := by
            rcases le_total ((1 - τ) ^ (2 / 3 : ℝ)) (κ / (1 + κ)) with h22 | h22
            · have h23 : min (κ * (1 - (1 - τ) ^ (2 / 3 : ℝ))) ((1 - τ) ^ (2 / 3 : ℝ)) ≤
                    (1 - τ) ^ (2 / 3 : ℝ) := min_le_right _ _
              linarith
            · have h23 : κ * (1 - (1 - τ) ^ (2 / 3 : ℝ)) ≤
                    κ * (1 - κ / (1 + κ)) := by
                apply mul_le_mul_of_nonneg_left _ (by linarith)
                linarith
              have h24 : κ * (1 - κ / (1 + κ)) = κ / (1 + κ) := by
                field_simp
                ring
              have h25 : min (κ * (1 - (1 - τ) ^ (2 / 3 : ℝ))) ((1 - τ) ^ (2 / 3 : ℝ)) ≤
                    κ * (1 - (1 - τ) ^ (2 / 3 : ℝ)) := min_le_left _ _
              linarith
          rw [h5]
          nlinarith
        linarith
      linarith
    linarith

-- ---------------------------------------------------------------------
-- PILLAR D — TensorNetwork page turnover & continuum limit
-- ---------------------------------------------------------------------


def c2_TN (k : ℕ) : TensorNetwork (Fin 5) (Fin 4) (fun _ => 2) :=
  { src := fun e => Fin.castSucc e
    dst := fun e => 4
    bondDim := fun e => if (e : ℕ) < 2 then 2 ^ k else 2 ^ (4 - k)
    bondDim_pos := by
      intro e
      split
      · positivity  -- 2^k > 0
      · positivity  -- 2^(4-k) > 0
    bdry := fun s => Fin.castSucc s
    vertex := fun _ _ _ => 0
    vertex_local := by
      intro v α α' x x' _ _
      rfl }


lemma c4_scalar_klein (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) :
    x - y ≤ x * (Real.log x - Real.log y) ∧
      (x * (Real.log x - Real.log y) = x - y ↔ x = y) := by
  rcases hx.eq_or_lt with h0 | hxpos
  · subst h0
    refine ⟨by simp only [zero_mul, zero_sub]; linarith, ?_⟩
    refine ⟨fun h => by simp only [zero_mul, zero_sub] at h; linarith,
      fun h => by subst h; simp⟩
  · have hx0 : x ≠ 0 := ne_of_gt hxpos
    have hpos : 0 < y / x := div_pos hy hxpos
    have h2 : Real.log (y / x) = Real.log y - Real.log x := Real.log_div hy.ne' hx0
    have h4 : x * (y / x - 1) = y - x := by
      field_simp
    refine ⟨?_, ?_⟩
    · have h1 : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos hpos
      rw [h2] at h1
      have h3 : x * (Real.log y - Real.log x) ≤ x * (y / x - 1) :=
        mul_le_mul_of_nonneg_left h1 (le_of_lt hxpos)
      rw [h4] at h3
      linarith
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · by_contra hne
        have hlt : Real.log (y / x) < y / x - 1 := by
          refine Real.log_lt_sub_one_of_pos hpos ?_
          intro hc
          apply hne
          rw [div_eq_one_iff_eq hx0] at hc
          exact hc.symm
        rw [h2] at hlt
        have h5 : x * (Real.log y - Real.log x) < x * (y / x - 1) :=
          mul_lt_mul_of_pos_left hlt hxpos
        rw [h4] at h5
        linarith
      · subst h
        simp


lemma c4_klein_doubly_stochastic {n : Type _} [Fintype n]
    (lam mu : n → ℝ) (p : n → n → ℝ)
    (hlam : ∀ i, 0 ≤ lam i) (hmu : ∀ j, 0 < mu j)
    (hp : ∀ i j, 0 ≤ p i j)
    (hrow : ∀ i, ∑ j, p i j = 1) (hcol : ∀ j, ∑ i, p i j = 1)
    (htr : ∑ i, lam i = ∑ j, mu j) :
    0 ≤ ∑ i, ∑ j, p i j * (lam i * (Real.log (lam i) - Real.log (mu j))) ∧
      ((∑ i, ∑ j, p i j * (lam i * (Real.log (lam i) - Real.log (mu j))) = 0) ↔
        ∀ i j, p i j = 0 ∨ lam i = mu j) := by
  have hzero : ∑ i, ∑ j, p i j * (lam i - mu j) = 0 := by
    have e1 : ∑ i, ∑ j, p i j * (lam i - mu j)
        = ∑ i, ∑ j, (p i j * lam i - p i j * mu j) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    have e2 : ∑ i, ∑ j, (p i j * lam i - p i j * mu j)
        = (∑ i, ∑ j, p i j * lam i) - (∑ i, ∑ j, p i j * mu j) := by
      simp only [Finset.sum_sub_distrib]
    have e3 : ∑ i, ∑ j, p i j * lam i = ∑ i, lam i * ∑ j, p i j := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    have e4 : ∑ i, ∑ j, p i j * mu j = ∑ j, mu j * ∑ i, p i j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    rw [e1, e2, e3, e4]
    simp only [hrow, hcol, mul_one]
    linarith [htr]
  have hkey : ∀ i j, 0 ≤ p i j * (lam i * (Real.log (lam i) - Real.log (mu j)) - (lam i - mu j)) := by
    intro i j
    have hk := c4_scalar_klein (lam i) (mu j) (hlam i) (hmu j)
    exact mul_nonneg (hp i j) (sub_nonneg.mpr hk.1)
  have hresid : 0 ≤ ∑ i, ∑ j, (p i j * (lam i * (Real.log (lam i) - Real.log (mu j)) - (lam i - mu j))) :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hkey i j))
  have hsplit : ∀ (S : ℝ),
      (∑ i, ∑ j, p i j * (lam i * (Real.log (lam i) - Real.log (mu j))) = S ↔
        ∑ i, ∑ j, (p i j * (lam i * (Real.log (lam i) - Real.log (mu j)) - (lam i - mu j)))
          + ∑ i, ∑ j, p i j * (lam i - mu j) = S) := by
    intro S
    have key : ∑ i, ∑ j, (p i j * (lam i * (Real.log (lam i) - Real.log (mu j)) - (lam i - mu j)))
        + ∑ i, ∑ j, p i j * (lam i - mu j)
        = ∑ i, ∑ j, p i j * (lam i * (Real.log (lam i) - Real.log (mu j))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    constructor
    · intro h
      rw [key]
      exact h
    · intro h
      rw [← key]
      exact h
  constructor
  · have hkey' : ∑ i, ∑ j, p i j * (lam i * (Real.log (lam i) - Real.log (mu j)))
        = ∑ i, ∑ j, (p i j * (lam i * (Real.log (lam i) - Real.log (mu j)) - (lam i - mu j)))
          + ∑ i, ∑ j, p i j * (lam i - mu j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    rw [hkey', hzero]
    simp only [add_zero]
    exact hresid
  · constructor
    · intro h
      rw [hsplit _] at h
      rw [hzero, add_zero] at h
      intro i j
      rcases (hp i j).eq_or_lt with hp0 | hppos
      · exact Or.inl hp0.symm
      · right
        have hz : p i j * (lam i * (Real.log (lam i) - Real.log (mu j)) - (lam i - mu j)) = 0 := by
          have hout := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hkey i j))).mp h
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hkey i j)).mp (hout i (Finset.mem_univ i)) j (Finset.mem_univ j)
        have h2 : lam i * (Real.log (lam i) - Real.log (mu j)) - (lam i - mu j) = 0 := by
          rcases mul_eq_zero.mp hz with h1 | h1
          · exact absurd h1 (ne_of_gt hppos)
          · exact h1
        have h3 : lam i * (Real.log (lam i) - Real.log (mu j)) = lam i - mu j := sub_eq_zero.mp h2
        exact (c4_scalar_klein (lam i) (mu j) (hlam i) (hmu j)).2.mp h3
    · intro h
      rw [hsplit _, hzero, add_zero]
      refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => ?_))
      rcases h i j with hj | hj
      · simp [hj]
      · have hk := c4_scalar_klein (lam i) (mu j) (hlam i) (hmu j)
        have h3 : lam i * (Real.log (lam i) - Real.log (mu j)) = lam i - mu j := hk.2.mpr hj
        rw [h3]
        ring


lemma c5_homologousCuts_c2_TN (j : ℕ) :
    homologousCuts (c2_TN j) {0, 1} = {{0, 1}, {0, 1, 4}} := by
  ext S
  simp only [homologousCuts, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hS
    have h0 : (0 : Fin 5) ∈ S := (hS 0).mpr (by simp)
    have h1 : (1 : Fin 5) ∈ S := (hS 1).mpr (by simp)
    have h2 : (2 : Fin 5) ∉ S := by
      have := (hS 2).mp
      simp at this
      intro hcontra
      exact this hcontra
    have h3 : (3 : Fin 5) ∉ S := by
      have := (hS 3).mp
      simp at this
      intro hcontra
      exact this hcontra
    by_cases h4 : (4 : Fin 5) ∈ S
    · right
      ext x
      fin_cases x <;> simp_all
    · left
      ext x
      fin_cases x <;> simp_all
  · intro hS
    rcases hS with (hS | hS)
    · subst hS
      intro s
      fin_cases s <;> simp [c2_TN]
    · subst hS
      intro s
      fin_cases s <;> simp [c2_TN]


lemma c5_tnCutEdges_c2_TN :
    (∀ j, tnCutEdges (c2_TN j) {0, 1} = {0, 1}) ∧
    (∀ j, tnCutEdges (c2_TN j) {0, 1, 4} = {2, 3}) := by
  constructor
  · intro j
    ext e
    fin_cases e <;> simp [tnCutEdges, c2_TN]
  · intro j
    ext e
    fin_cases e <;> simp [tnCutEdges, c2_TN]


lemma c5_rtCutBond_c2_TN :
    (∀ j, rtCutBond (c2_TN j) {0, 1} = 2 ^ (2 * j)) ∧
    (∀ j, rtCutBond (c2_TN j) {0, 1, 4} = 2 ^ (2 * (4 - j))) := by
  constructor
  · intro j
    have h1 : tnCutEdges (c2_TN j) {0, 1} = {0, 1} := c5_tnCutEdges_c2_TN.1 j
    rw [rtCutBond, h1]
    simp only [c2_TN]
    rw [Finset.prod_pair (show (0 : Fin 4) ≠ 1 by decide)]
    norm_num
    rw [← pow_add]
    congr 1
    omega
  · intro j
    have h2 : tnCutEdges (c2_TN j) {0, 1, 4} = {2, 3} := c5_tnCutEdges_c2_TN.2 j
    rw [rtCutBond, h2]
    simp only [c2_TN]
    rw [Finset.prod_pair (show (2 : Fin 4) ≠ 3 by decide)]
    norm_num
    rw [← pow_add]
    congr 1
    omega


lemma c5_overlap_doubly_stochastic {n : Type _} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    (∀ i j, 0 ≤ ‖@inner ℂ (EuclideanSpace ℂ n) _
        (hσ.eigenvectorBasis j) (hρ.eigenvectorBasis i)‖ ^ 2) ∧
    (∀ i, ∑ j, ‖@inner ℂ (EuclideanSpace ℂ n) _
        (hσ.eigenvectorBasis j) (hρ.eigenvectorBasis i)‖ ^ 2 = 1) ∧
    (∀ j, ∑ i, ‖@inner ℂ (EuclideanSpace ℂ n) _
        (hσ.eigenvectorBasis j) (hρ.eigenvectorBasis i)‖ ^ 2 = 1) := by
  have hnonneg : ∀ i j, 0 ≤ ‖@inner ℂ (EuclideanSpace ℂ n) _
      (hσ.eigenvectorBasis j) (hρ.eigenvectorBasis i)‖ ^ 2 := by
    intro i j
    positivity
  have hrow : ∀ i, ∑ j, ‖@inner ℂ (EuclideanSpace ℂ n) _
      (hσ.eigenvectorBasis j) (hρ.eigenvectorBasis i)‖ ^ 2 = 1 := by
    intro i
    rw [hσ.eigenvectorBasis.sum_sq_norm_inner_right, hρ.eigenvectorBasis.orthonormal.1 i,
      one_pow]
  have hcol : ∀ j, ∑ i, ‖@inner ℂ (EuclideanSpace ℂ n) _
      (hσ.eigenvectorBasis j) (hρ.eigenvectorBasis i)‖ ^ 2 = 1 := by
    intro j
    have hsymm : ∀ i, ‖@inner ℂ (EuclideanSpace ℂ n) _
        (hσ.eigenvectorBasis j) (hρ.eigenvectorBasis i)‖ =
        ‖@inner ℂ (EuclideanSpace ℂ n) _
        (hρ.eigenvectorBasis i) (hσ.eigenvectorBasis j)‖ := by
      intro i
      rw [norm_inner_symm]
    simp only [hsymm]
    rw [hρ.eigenvectorBasis.sum_sq_norm_inner_right, hσ.eigenvectorBasis.orthonormal.1 j,
      one_pow]
  exact ⟨hnonneg, hrow, hcol⟩


lemma c6_inner_sq_eq_zero_iff {n : Type _} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (i j : n) :
    ‖@inner ℂ (EuclideanSpace ℂ n) _
        (hσ.eigenvectorBasis j) (hρ.eigenvectorBasis i)‖ ^ 2 = 0 ↔
      @inner ℂ (EuclideanSpace ℂ n) _
          (hσ.eigenvectorBasis j) (hρ.eigenvectorBasis i) = 0 := by
  have h1 : ‖@inner ℂ (EuclideanSpace ℂ n) _
      (hσ.eigenvectorBasis j) (hρ.eigenvectorBasis i)‖ ^ 2 = 0 ↔
    ‖@inner ℂ (EuclideanSpace ℂ n) _
        (hσ.eigenvectorBasis j) (hρ.eigenvectorBasis i)‖ = 0 := by
    exact pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)
  have h2 : ‖@inner ℂ (EuclideanSpace ℂ n) _
      (hσ.eigenvectorBasis j) (hρ.eigenvectorBasis i)‖ = 0 ↔
    @inner ℂ (EuclideanSpace ℂ n) _
        (hσ.eigenvectorBasis j) (hρ.eigenvectorBasis i) = 0 := by
    exact norm_eq_zero
  exact Iff.trans h1 h2


def IsHermitian {α : Type*} [Star α] (A : Matrix n n α) : Prop := A.conjTranspose = A


lemma c8_klein_double_sum_bridge {n : Type _} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    qRelEntropy ρ σ hρ hσ =
      ∑ i, ∑ j, ‖∑ k, star ((hσ.eigenvectorBasis j).ofLp k) * (hρ.eigenvectorBasis i).ofLp k‖ ^ 2 *
        (hρ.eigenvalues i * (Real.log (hρ.eigenvalues i) - Real.log (hσ.eigenvalues j))) := by
  simp only [qRelEntropy]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring_nf


lemma c9_inner_eq_sum_star {n : Type _} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (i j : n) :
    @inner ℂ (EuclideanSpace ℂ n) _
        (hσ.eigenvectorBasis j) (hρ.eigenvectorBasis i) =
      ∑ k, star ((hσ.eigenvectorBasis j).ofLp k) * (hρ.eigenvectorBasis i).ofLp k := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply]
  apply Finset.sum_congr rfl
  intro k _
  ring


lemma c11_klein_bridge {n : Type _} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    qRelEntropy ρ σ hρ hσ =
      ∑ i, ∑ j, ‖@inner ℂ (EuclideanSpace ℂ n) _
          (hσ.eigenvectorBasis j) (hρ.eigenvectorBasis i)‖ ^ 2 *
        (hρ.eigenvalues i *
          (Real.log (hρ.eigenvalues i) - Real.log (hσ.eigenvalues j))) := by
  rw [c8_klein_double_sum_bridge hρ hσ]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [c9_inner_eq_sum_star hρ hσ i j]


lemma c12_klein_nonneg {n : Type _} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (hρ_nonneg : ∀ i, 0 ≤ hρ.eigenvalues i)
    (hσ_pos : ∀ j, 0 < hσ.eigenvalues j)
    (htr : ∑ i, hρ.eigenvalues i = ∑ j, hσ.eigenvalues j) :
    0 ≤ qRelEntropy ρ σ hρ hσ := by
  rw [c11_klein_bridge hρ hσ]
  have hds := c5_overlap_doubly_stochastic hρ hσ
  have hk := c4_klein_doubly_stochastic hρ.eigenvalues hσ.eigenvalues
    (fun i j => ‖@inner ℂ (EuclideanSpace ℂ n) _
        (hσ.eigenvectorBasis j) (hρ.eigenvectorBasis i)‖ ^ 2)
    hρ_nonneg hσ_pos hds.1 hds.2.1 hds.2.2 htr
  exact hk.1


lemma c12_klein_eq_zero_of_overlap {n : Type _} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (hρ_nonneg : ∀ i, 0 ≤ hρ.eigenvalues i)
    (hσ_pos : ∀ j, 0 < hσ.eigenvalues j)
    (htr : ∑ i, hρ.eigenvalues i = ∑ j, hσ.eigenvalues j)
    (hzero : qRelEntropy ρ σ hρ hσ = 0) :
    ∀ i j,
      @inner ℂ (EuclideanSpace ℂ n) _
          (hσ.eigenvectorBasis j) (hρ.eigenvectorBasis i) = 0 ∨
        hρ.eigenvalues i = hσ.eigenvalues j := by
  intro i j
  have hds := c5_overlap_doubly_stochastic hρ hσ
  have hk := c4_klein_doubly_stochastic hρ.eigenvalues hσ.eigenvalues
    (fun a b => ‖@inner ℂ (EuclideanSpace ℂ n) _
        (hσ.eigenvectorBasis b) (hρ.eigenvectorBasis a)‖ ^ 2)
    hρ_nonneg hσ_pos hds.1 hds.2.1 hds.2.2 htr
  have hbridge : qRelEntropy ρ σ hρ hσ =
      ∑ a, ∑ b, (fun a b => ‖@inner ℂ (EuclideanSpace ℂ n) _
          (hσ.eigenvectorBasis b) (hρ.eigenvectorBasis a)‖ ^ 2)
        a b * (hρ.eigenvalues a *
          (Real.log (hρ.eigenvalues a) - Real.log (hσ.eigenvalues b))) :=
    c11_klein_bridge hρ hσ
  have h6 := c6_inner_sq_eq_zero_iff hρ hσ i j
  have hk0 :
      (∑ a, ∑ b, (fun a b => ‖@inner ℂ (EuclideanSpace ℂ n) _
          (hσ.eigenvectorBasis b) (hρ.eigenvectorBasis a)‖ ^ 2)
          a b * (hρ.eigenvalues a *
            (Real.log (hρ.eigenvalues a) - Real.log (hσ.eigenvalues b)))) = 0 := by
    rw [← hbridge, hzero]
  have hkey := hk.2.mp hk0
  have h := hkey i j
  rcases h with h | h
  · left
    exact h6.mp h
  · right
    exact h


lemma c17_density_eigs_sum {n : Type _} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hρ_dm : IsDensityMatrix ρ) :
    ∑ i, hρ.eigenvalues i = 1 := by
  have h1 : (∑ i, hρ.eigenvalues i : ℂ) = ρ.trace := by
    simp [hρ.trace_eq_sum_eigenvalues]
  have h2 : ρ.trace = 1 := hρ_dm.2.2
  have h3 : (∑ i, hρ.eigenvalues i : ℂ) = (1 : ℂ) := by
    rw [h1, h2]
  have h4 : ∑ i, hρ.eigenvalues i = 1 := by
    have h5 : (∑ i, hρ.eigenvalues i : ℂ) = (↑(∑ i, hρ.eigenvalues i) : ℂ) := by
      simp [Complex.ofReal_sum]
    have h6 : (↑(∑ i, hρ.eigenvalues i) : ℂ) = (↑(1 : ℝ) : ℂ) := by
      rw [h5] at h3
      simpa using h3
    exact Complex.ofReal_injective h6
  exact h4


lemma c19_density_eigs_nonneg {n : Type _} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hρ_dm : IsDensityMatrix ρ) (i : n) :
    0 ≤ hρ.eigenvalues i := by
  have h1 : hρ.eigenvalues i =
      (star (hρ.eigenvectorBasis i).ofLp ⬝ᵥ ρ.mulVec (hρ.eigenvectorBasis i).ofLp).re := by
    have := hρ.eigenvalues_eq i
    simpa using this
  have h2 : 0 ≤ (star (hρ.eigenvectorBasis i).ofLp ⬝ᵥ ρ.mulVec (hρ.eigenvectorBasis i).ofLp).re :=
    hρ_dm.2.1 _
  linarith


lemma c22_klein_mulVec_eigenvector {n : Type _} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (hoverlap : ∀ i j,
      @inner ℂ (EuclideanSpace ℂ n) _
          (hσ.eigenvectorBasis j) (hρ.eigenvectorBasis i) = 0 ∨
        hρ.eigenvalues i = hσ.eigenvalues j)
    (i : n) :
    σ.mulVec (hρ.eigenvectorBasis i).ofLp =
      ρ.mulVec (hρ.eigenvectorBasis i).ofLp := by
  have h_repr :
      ∑ j, @inner ℂ (EuclideanSpace ℂ n) _
          (hσ.eigenvectorBasis j) (hρ.eigenvectorBasis i) •
        hσ.eigenvectorBasis j = hρ.eigenvectorBasis i :=
    hσ.eigenvectorBasis.sum_repr' (hρ.eigenvectorBasis i)
  have h_ofLp :
      (hρ.eigenvectorBasis i).ofLp =
        ∑ j, @inner ℂ (EuclideanSpace ℂ n) _
            (hσ.eigenvectorBasis j) (hρ.eigenvectorBasis i) •
          (hσ.eigenvectorBasis j).ofLp := by
    have := congrArg (fun v => v.ofLp) h_repr.symm
    simpa [map_sum, map_smul, LinearEquiv.toLinearMap] using this
  have h_apply :
      σ.mulVec (hρ.eigenvectorBasis i).ofLp =
        ∑ j, @inner ℂ (EuclideanSpace ℂ n) _
            (hσ.eigenvectorBasis j) (hρ.eigenvectorBasis i) •
          (((hσ.eigenvalues j : ℝ) : ℂ) • (hσ.eigenvectorBasis j).ofLp) := by
    have hlin : σ.mulVec = (Matrix.mulVecLin σ) := by
      funext v
      exact (Matrix.mulVecLin_apply σ v).symm
    rw [h_ofLp, hlin, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, Matrix.mulVecLin_apply, hσ.mulVec_eigenvectorBasis j]
    push_cast
    rfl
  have h_swap :
      ∑ j, @inner ℂ (EuclideanSpace ℂ n) _
            (hσ.eigenvectorBasis j) (hρ.eigenvectorBasis i) •
          (((hσ.eigenvalues j : ℝ) : ℂ) • (hσ.eigenvectorBasis j).ofLp) =
        ((hρ.eigenvalues i : ℝ) : ℂ) •
          ∑ j, @inner ℂ (EuclideanSpace ℂ n) _
              (hσ.eigenvectorBasis j) (hρ.eigenvectorBasis i) •
            (hσ.eigenvectorBasis j).ofLp := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rcases hoverlap i j with hc | heq
    · rw [hc]; simp only [zero_smul, smul_zero]
    · rw [← heq, smul_comm]
  have h_rho :
      ρ.mulVec (hρ.eigenvectorBasis i).ofLp =
        ((hρ.eigenvalues i : ℝ) : ℂ) • (hρ.eigenvectorBasis i).ofLp :=
    hρ.mulVec_eigenvectorBasis i
  rw [h_apply, h_swap, ← h_ofLp, ← h_rho]


lemma c22_klein_eq_of_zero {n : Type _} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (hρ_nonneg : ∀ i, 0 ≤ hρ.eigenvalues i)
    (hσ_pos : ∀ j, 0 < hσ.eigenvalues j)
    (htr : ∑ i, hρ.eigenvalues i = ∑ j, hσ.eigenvalues j)
    (hzero : qRelEntropy ρ σ hρ hσ = 0) :
    ρ = σ := by
  have hoverlap := c12_klein_eq_zero_of_overlap hρ hσ hρ_nonneg hσ_pos htr hzero
  have h_eig : ∀ i,
      σ.mulVec (hρ.eigenvectorBasis i).ofLp =
        ρ.mulVec (hρ.eigenvectorBasis i).ofLp :=
    fun i => c22_klein_mulVec_eigenvector hρ hσ hoverlap i
  have h_mulVec : ∀ x : n → ℂ, σ.mulVec x = ρ.mulVec x := by
    intro x
    have h_repr :=
      hρ.eigenvectorBasis.sum_repr' (WithLp.toLp 2 x)
    have hlin : σ.mulVec = (Matrix.mulVecLin σ) := by
      funext v
      exact (Matrix.mulVecLin_apply σ v).symm
    have hlin' : ρ.mulVec = (Matrix.mulVecLin ρ) := by
      funext v
      exact (Matrix.mulVecLin_apply ρ v).symm
    have h1 :
        σ.mulVec (WithLp.toLp 2 x).ofLp =
          ∑ i, @inner ℂ (EuclideanSpace ℂ n) _
              (hρ.eigenvectorBasis i) (WithLp.toLp 2 x) •
            σ.mulVec (hρ.eigenvectorBasis i).ofLp := by
      have h2 : (WithLp.toLp 2 x).ofLp =
          ∑ i, @inner ℂ (EuclideanSpace ℂ n) _
              (hρ.eigenvectorBasis i) (WithLp.toLp 2 x) •
            (hρ.eigenvectorBasis i).ofLp := by
        have := congrArg (fun v => v.ofLp) h_repr.symm
        simpa [map_sum, map_smul, LinearEquiv.toLinearMap] using this
      rw [h2, hlin, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, Matrix.mulVecLin_apply]
    have h2 :
        ρ.mulVec (WithLp.toLp 2 x).ofLp =
          ∑ i, @inner ℂ (EuclideanSpace ℂ n) _
              (hρ.eigenvectorBasis i) (WithLp.toLp 2 x) •
            ρ.mulVec (hρ.eigenvectorBasis i).ofLp := by
      have h3 : (WithLp.toLp 2 x).ofLp =
          ∑ i, @inner ℂ (EuclideanSpace ℂ n) _
              (hρ.eigenvectorBasis i) (WithLp.toLp 2 x) •
            (hρ.eigenvectorBasis i).ofLp := by
        have := congrArg (fun v => v.ofLp) h_repr.symm
        simpa [map_sum, map_smul, LinearEquiv.toLinearMap] using this
      rw [h3, hlin', map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, Matrix.mulVecLin_apply]
    change σ.mulVec (WithLp.toLp 2 x).ofLp = ρ.mulVec (WithLp.toLp 2 x).ofLp
    rw [h1, h2]
    apply Finset.sum_congr rfl
    intro i _
    rw [h_eig i]
  ext a b
  have h_single : σ.mulVec (Pi.single b (1 : ℂ)) a = ρ.mulVec (Pi.single b (1 : ℂ)) a :=
    congrFun (h_mulVec (Pi.single b (1 : ℂ))) a
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h_single
  exact h_single.symm


lemma c22_klein_zero_of_eq {n : Type _} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (heq : ρ = σ) :
    qRelEntropy ρ σ hρ hσ = 0 := by
  subst heq
  rw [c11_klein_bridge hρ hσ]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases hij : i = j
  · subst hij
    simp only [sub_self, mul_zero]
  · have horth : @inner ℂ (EuclideanSpace ℂ n) _
        (hσ.eigenvectorBasis j) (hρ.eigenvectorBasis i) = 0 :=
      hρ.eigenvectorBasis.orthonormal.2 (Ne.symm hij)
    rw [horth, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul]


lemma c22_klein_inequality {n : Type _} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (hρ_dm : IsDensityMatrix ρ) (hσ_dm : IsDensityMatrix σ)
    (hσ_pos : ∀ j, 0 < hσ.eigenvalues j) :
    0 ≤ qRelEntropy ρ σ hρ hσ ∧ (qRelEntropy ρ σ hρ hσ = 0 ↔ ρ = σ) := by
  have hρ_nonneg : ∀ i, 0 ≤ hρ.eigenvalues i :=
    c19_density_eigs_nonneg hρ hρ_dm
  have htr : ∑ i, hρ.eigenvalues i = ∑ j, hσ.eigenvalues j :=
    (c17_density_eigs_sum hρ hρ_dm).trans (c17_density_eigs_sum hσ hσ_dm).symm
  exact ⟨c12_klein_nonneg hρ hσ hρ_nonneg hσ_pos htr,
    ⟨c22_klein_eq_of_zero hρ hσ hρ_nonneg hσ_pos htr,
     c22_klein_zero_of_eq hρ hσ⟩⟩

-- =====================================================================
-- Brick A2 — Zero-safe scalar Klein & orthonormal basis completeness
-- =====================================================================


lemma c22_weighted_scalar_klein {P x y : ℝ} (hP : 0 ≤ P) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hsupp : y = 0 → P * x = 0) :
    P * (x - y) ≤ P * (x * (Real.log x - Real.log y)) := by
  rcases eq_or_lt_of_le hy with rfl | hypos
  · have hpx : P * x = 0 := hsupp rfl
    rw [sub_zero, Real.log_zero, sub_zero, ← mul_assoc, hpx, zero_mul]
  · exact mul_le_mul_of_nonneg_left (c4_scalar_klein x y hx hypos).1 hP


lemma c22_inner_eq_sum_star {ι : Type _} [Fintype ι]
    (x y : EuclideanSpace ℂ ι) :
    @inner ℂ (EuclideanSpace ℂ ι) _ x y = ∑ i, star (x.ofLp i) * y.ofLp i := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [RCLike.inner_apply, mul_comm]
  rfl


def c22_prod_vec {m n : Type _} [Fintype m] [Fintype n]
    (u : EuclideanSpace ℂ m) (v : EuclideanSpace ℂ n) :
    EuclideanSpace ℂ (m × n) :=
  WithLp.toLp 2 (fun p : m × n => u.ofLp p.1 * v.ofLp p.2)


lemma c22_prod_vec_norm_sq {m n : Type _} [Fintype m] [Fintype n]
    (u : EuclideanSpace ℂ m) (v : EuclideanSpace ℂ n) :
    ‖c22_prod_vec u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  change ‖u.ofLp x * v.ofLp y‖ ^ 2 = ‖u.ofLp x‖ ^ 2 * ‖v.ofLp y‖ ^ 2
  rw [norm_mul, mul_pow]


lemma c22_prod_overlap_sum_k {m n : Type _} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (C : OrthonormalBasis (m × n) ℂ (EuclideanSpace ℂ (m × n)))
    (A : OrthonormalBasis m ℂ (EuclideanSpace ℂ m))
    (B : OrthonormalBasis n ℂ (EuclideanSpace ℂ n))
    (a : m) (b : n) :
    ∑ k : m × n,
      ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (C k) (c22_prod_vec (A a) (B b))‖ ^ 2 = 1 := by
  rw [C.sum_sq_norm_inner_right, c22_prod_vec_norm_sq,
    A.orthonormal.1 a, B.orthonormal.1 b]
  norm_num


lemma c28_target_6_exact (G : ℝ) (hG : 0 < G) (A θ S_d : ℝ → ℝ) (u θ' S_d' T_kk : ℝ)
    (hA_pos : 0 < A u)
    (hA : HasDerivAt A (θ u * A u) u)
    (hθ : HasDerivAt θ θ' u)
    (hS : HasDerivAt S_d S_d' u)
    (hRay : θ' + θ u ^ 2 / 2 = -8 * Real.pi * G * T_kk)
    (hQFC : θ' + 4 * G * (S_d' - θ u * S_d u) / A u ≤ 0) :
    HasDerivAt (fun x => θ x + 4 * G * S_d x / A x)
      (θ' + 4 * G * (S_d' - θ u * S_d u) / A u) u ∧
    4 * G * (S_d' - θ u * S_d u) / A u ≤ 8 * Real.pi * G * T_kk + θ u ^ 2 / 2 ∧
    (∀ (E C U_b : ℝ), 0 < E → 0 < C →
      (∀ U, 0 < 2 * E * (U - U_b) ^ 2 + C / (4 * E)) ∧
      (∀ U, HasDerivAt (fun x => Real.sqrt (2 * E * (x - U_b) ^ 2 + C / (4 * E)))
        (2 * E * (U - U_b) / Real.sqrt (2 * E * (U - U_b) ^ 2 + C / (4 * E))) U) ∧
      (∀ U, (2 * E * (U - U_b) / Real.sqrt (2 * E * (U - U_b) ^ 2 + C / (4 * E))) ^ 2 / 2 +
        C / (4 * (Real.sqrt (2 * E * (U - U_b) ^ 2 + C / (4 * E))) ^ 2) = E) ∧
      (∀ (G' U' : ℝ), 0 < G' →
        -(1 / (8 * Real.pi * G')) *
          (4 * E / (2 * E * (U' - U_b) ^ 2 + C / (4 * E)) -
            (4 * E * (U' - U_b) / (2 * E * (U' - U_b) ^ 2 + C / (4 * E))) ^ 2 +
            (4 * E * (U' - U_b) / (2 * E * (U' - U_b) ^ 2 + C / (4 * E))) ^ 2 / 2) < 0)) ∧
    (∀ (A₀ G N_c S' : ℝ), S' ≠ 0 →
      (A₀ ≥ 2 * G * N_c ↔ (A₀ - 2 * G * N_c) * S' ^ 2 ≥ 0)) ∧
    (∀ (A ε G c : ℝ), 0 < A → (3 * A * ε ^ 2 ≥ G * c * A ↔ 3 * ε ^ 2 ≥ G * c)) ∧
    (∀ (β x : ℝ), β ≠ 0 → 1 < x → 0 < 2 * β ^ 2 * x * (x - 1)) :=
  c2_target_6 G hG A θ S_d u θ' S_d' T_kk hA_pos hA hθ hS hRay hQFC


lemma c28_target_7_exact (S_BH0 κ δ : ℝ) (hS : 0 < S_BH0) (hκ : 0 < κ) (hδ : 0 < δ)
    (S_rad : ℝ → ℝ)
    (hlo : ∀ τ, 0 ≤ τ → τ ≤ 1 → max 0 (pageCurve S_BH0 κ τ - δ) ≤ S_rad τ)
    (hhi : ∀ τ, 0 ≤ τ → τ ≤ 1 → S_rad τ ≤ pageCurve S_BH0 κ τ) :
    (0 < tPageFrac κ ∧ tPageFrac κ < 1) ∧
    (∀ κ₁ κ₂ : ℝ, 0 < κ₁ → 0 < κ₂ → κ₁ < κ₂ → tPageFrac κ₂ < tPageFrac κ₁) ∧
    (κ * (1 - (1 - tPageFrac κ) ^ (2 / 3 : ℝ)) = (1 - tPageFrac κ) ^ (2 / 3 : ℝ)) ∧
    (S_rad 0 = 0) ∧ (S_rad 1 = 0) ∧
    (0 ≤ S_rad (tPageFrac κ)) ∧
    (S_rad (tPageFrac κ) ≤ pageCurve S_BH0 κ (tPageFrac κ)) ∧
    (pageCurve S_BH0 κ (tPageFrac κ) = S_BH0 * (κ / (1 + κ))) ∧
    (∀ τ, 0 ≤ τ → τ ≤ 1 → S_rad τ ≤ pageCurve S_BH0 κ (tPageFrac κ) + δ) :=
  c2_target_7 S_BH0 κ δ hS hκ hδ S_rad hlo hhi


lemma c30_ofLp_sum {ι α : Type _} [Fintype ι] [DecidableEq α] (s : Finset α)
    (f : α → EuclideanSpace ℂ ι) (k : ι) :
    (∑ i ∈ s, f i).ofLp k = ∑ i ∈ s, (f i).ofLp k := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg ((f a).ofLp k + ·) ih


lemma c32_basis_completeness {ι : Type _} [Fintype ι] [DecidableEq ι]
    (B : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (y₁ y₂ : ι) :
    ∑ b : ι, star ((B b).ofLp y₁) * (B b).ofLp y₂ =
      if y₁ = y₂ then (1 : ℂ) else 0 := by
  let f : ι → ℂ := Pi.single y₁ (1 : ℂ)
  let e : EuclideanSpace ℂ ι := WithLp.toLp 2 f
  have h_inner : ∀ b : ι,
      @inner ℂ (EuclideanSpace ℂ ι) _ (B b) e = star ((B b).ofLp y₁) := by
    intro b
    rw [c22_inner_eq_sum_star]
    change ∑ x : ι, star ((B b).ofLp x) * Pi.single (M := fun _ : ι => ℂ) y₁ (1 : ℂ) x =
      star ((B b).ofLp y₁)
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  have h_repr := congr_arg (fun v : EuclideanSpace ℂ ι => v.ofLp y₂) (B.sum_repr' e)
  rw [c30_ofLp_sum] at h_repr
  have h_lhs :
      ∑ b : ι, (@inner ℂ (EuclideanSpace ℂ ι) _ (B b) e • B b).ofLp y₂ =
        ∑ b : ι, star ((B b).ofLp y₁) * (B b).ofLp y₂ := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, h_inner b]
  have h_rhs : e.ofLp y₂ = if y₁ = y₂ then (1 : ℂ) else 0 := by
    change Pi.single (M := fun _ : ι => ℂ) y₁ (1 : ℂ) y₂ = if y₁ = y₂ then (1 : ℂ) else 0
    by_cases h : y₁ = y₂
    · subst h
      simp only [Pi.single_apply, ↓reduceIte]
    · have h' : y₂ ≠ y₁ := Ne.symm h
      simp only [Pi.single_apply, h, h', ↓reduceIte]
  rw [← h_lhs, h_repr, h_rhs]


lemma c32_spectral_quad_complex {ι : Type _} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (z : EuclideanSpace ℂ ι) :
    ∑ p : ι, ∑ q : ι, star (z.ofLp p) * M p q * z.ofLp q =
      ∑ k : ι,
        ((hM.eigenvalues k *
          ‖@inner ℂ (EuclideanSpace ℂ ι) _ (hM.eigenvectorBasis k) z‖ ^ 2 : ℝ) : ℂ) := by
  have hz : ∀ q : ι,
      z.ofLp q = ∑ k : ι,
        @inner ℂ (EuclideanSpace ℂ ι) _ (hM.eigenvectorBasis k) z *
          (hM.eigenvectorBasis k).ofLp q := by
    intro q
    have h := congr_arg (fun v : EuclideanSpace ℂ ι => v.ofLp q)
      (hM.eigenvectorBasis.sum_repr' z).symm
    rw [c30_ofLp_sum] at h
    refine h.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  have hmv_eig : ∀ k p : ι,
      ∑ q : ι, M p q * (hM.eigenvectorBasis k).ofLp q =
        ((hM.eigenvalues k : ℝ) : ℂ) * (hM.eigenvectorBasis k).ofLp p := by
    intro k p
    have h := congr_fun (hM.mulVec_eigenvectorBasis k) p
    first
    | exact h
    | (rw [Pi.smul_apply, Complex.real_smul] at h; exact h)
    | (rw [Pi.smul_apply, smul_eq_mul] at h; exact h)
  have hmv : ∀ p : ι,
      ∑ q : ι, M p q * z.ofLp q =
        ∑ k : ι, @inner ℂ (EuclideanSpace ℂ ι) _ (hM.eigenvectorBasis k) z *
          ((hM.eigenvalues k : ℝ) : ℂ) * (hM.eigenvectorBasis k).ofLp p := by
    intro p
    calc
      ∑ q : ι, M p q * z.ofLp q
        = ∑ q : ι, M p q *
            (∑ k : ι, @inner ℂ (EuclideanSpace ℂ ι) _ (hM.eigenvectorBasis k) z *
              (hM.eigenvectorBasis k).ofLp q) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [hz q]
      _ = ∑ q : ι, ∑ k : ι,
            @inner ℂ (EuclideanSpace ℂ ι) _ (hM.eigenvectorBasis k) z *
              (M p q * (hM.eigenvectorBasis k).ofLp q) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
      _ = ∑ k : ι, ∑ q : ι,
            @inner ℂ (EuclideanSpace ℂ ι) _ (hM.eigenvectorBasis k) z *
              (M p q * (hM.eigenvectorBasis k).ofLp q) := by
          rw [Finset.sum_comm]
      _ = ∑ k : ι, @inner ℂ (EuclideanSpace ℂ ι) _ (hM.eigenvectorBasis k) z *
            (∑ q : ι, M p q * (hM.eigenvectorBasis k).ofLp q) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.mul_sum]
      _ = ∑ k : ι, @inner ℂ (EuclideanSpace ℂ ι) _ (hM.eigenvectorBasis k) z *
            ((hM.eigenvalues k : ℝ) : ℂ) * (hM.eigenvectorBasis k).ofLp p := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hmv_eig k p]
          ring
  calc
    ∑ p : ι, ∑ q : ι, star (z.ofLp p) * M p q * z.ofLp q
      = ∑ p : ι, star (z.ofLp p) * (∑ q : ι, M p q * z.ofLp q) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        ring
    _ = ∑ p : ι, star (z.ofLp p) *
          (∑ k : ι, @inner ℂ (EuclideanSpace ℂ ι) _ (hM.eigenvectorBasis k) z *
            ((hM.eigenvalues k : ℝ) : ℂ) * (hM.eigenvectorBasis k).ofLp p) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hmv p]
    _ = ∑ p : ι, ∑ k : ι,
          (@inner ℂ (EuclideanSpace ℂ ι) _ (hM.eigenvectorBasis k) z *
            ((hM.eigenvalues k : ℝ) : ℂ)) *
            (star (z.ofLp p) * (hM.eigenvectorBasis k).ofLp p) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
    _ = ∑ k : ι, ∑ p : ι,
          (@inner ℂ (EuclideanSpace ℂ ι) _ (hM.eigenvectorBasis k) z *
            ((hM.eigenvalues k : ℝ) : ℂ)) *
            (star (z.ofLp p) * (hM.eigenvectorBasis k).ofLp p) := by
        rw [Finset.sum_comm]
    _ = ∑ k : ι,
          (@inner ℂ (EuclideanSpace ℂ ι) _ (hM.eigenvectorBasis k) z *
            ((hM.eigenvalues k : ℝ) : ℂ)) *
            (∑ p : ι, star (z.ofLp p) * (hM.eigenvectorBasis k).ofLp p) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.mul_sum]
    _ = ∑ k : ι,
          ((hM.eigenvalues k *
            ‖@inner ℂ (EuclideanSpace ℂ ι) _ (hM.eigenvectorBasis k) z‖ ^ 2 : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have h_inn : ∑ p : ι, star (z.ofLp p) * (hM.eigenvectorBasis k).ofLp p =
            star (@inner ℂ (EuclideanSpace ℂ ι) _ (hM.eigenvectorBasis k) z) := by
          rw [← c22_inner_eq_sum_star, Complex.star_def, inner_conj_symm]
        rw [h_inn]
        have h_norm :
            @inner ℂ (EuclideanSpace ℂ ι) _ (hM.eigenvectorBasis k) z *
              star (@inner ℂ (EuclideanSpace ℂ ι) _ (hM.eigenvectorBasis k) z) =
              ((‖@inner ℂ (EuclideanSpace ℂ ι) _ (hM.eigenvectorBasis k) z‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [Complex.ofReal_mul, ← h_norm]
        ring


lemma c32_eigenvector_quad_complex {ι : Type _} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (a : ι) :
    ∑ p : ι, ∑ q : ι,
        star ((hM.eigenvectorBasis a).ofLp p) * M p q * (hM.eigenvectorBasis a).ofLp q =
      ((hM.eigenvalues a : ℝ) : ℂ) := by
  have hmv : ∀ p : ι,
      ∑ q : ι, M p q * (hM.eigenvectorBasis a).ofLp q =
        ((hM.eigenvalues a : ℝ) : ℂ) * (hM.eigenvectorBasis a).ofLp p := by
    intro p
    have h := congr_fun (hM.mulVec_eigenvectorBasis a) p
    first
    | exact h
    | (rw [Pi.smul_apply, Complex.real_smul] at h; exact h)
    | (rw [Pi.smul_apply, smul_eq_mul] at h; exact h)
  calc
    ∑ p : ι, ∑ q : ι,
        star ((hM.eigenvectorBasis a).ofLp p) * M p q * (hM.eigenvectorBasis a).ofLp q
      = ∑ p : ι, star ((hM.eigenvectorBasis a).ofLp p) *
          (∑ q : ι, M p q * (hM.eigenvectorBasis a).ofLp q) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        ring
    _ = ∑ p : ι, star ((hM.eigenvectorBasis a).ofLp p) *
          (((hM.eigenvalues a : ℝ) : ℂ) * (hM.eigenvectorBasis a).ofLp p) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hmv p]
    _ = ((hM.eigenvalues a : ℝ) : ℂ) *
          (∑ p : ι, star ((hM.eigenvectorBasis a).ofLp p) * (hM.eigenvectorBasis a).ofLp p) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        ring
    _ = ((hM.eigenvalues a : ℝ) : ℂ) *
          @inner ℂ (EuclideanSpace ℂ ι) _ (hM.eigenvectorBasis a) (hM.eigenvectorBasis a) := by
        rw [c22_inner_eq_sum_star]
    _ = ((hM.eigenvalues a : ℝ) : ℂ) := by
        have h1 :
            @inner ℂ (EuclideanSpace ℂ ι) _ (hM.eigenvectorBasis a) (hM.eigenvectorBasis a) = 1 := by
          have h := orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal a a
          simp only [↓reduceIte] at h
          exact h
        rw [h1, mul_one]


lemma c35_hnorm (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm, Complex.star_def]


lemma c36_quad_sum_B {m n : Type _} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (ρ : Matrix (m × n) (m × n) ℂ) (u : EuclideanSpace ℂ m)
    (B : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) :
    ∑ b : n, ∑ p : m × n, ∑ q : m × n,
      star ((c22_prod_vec u (B b)).ofLp p) * ρ p q * (c22_prod_vec u (B b)).ofLp q =
    ∑ x₁ : m, ∑ x₂ : m, star (u.ofLp x₁) * (partialTraceB ρ) x₁ x₂ * u.ofLp x₂ := by
  have hprod : ∀ (b : n) (p : m × n),
      (c22_prod_vec u (B b)).ofLp p = u.ofLp p.1 * (B b).ofLp p.2 := fun _ _ => rfl
  calc
    ∑ b : n, ∑ p : m × n, ∑ q : m × n,
        star ((c22_prod_vec u (B b)).ofLp p) * ρ p q * (c22_prod_vec u (B b)).ofLp q
      = ∑ p : m × n, ∑ b : n, ∑ q : m × n,
          star ((c22_prod_vec u (B b)).ofLp p) * ρ p q * (c22_prod_vec u (B b)).ofLp q := by
        rw [Finset.sum_comm]
    _ = ∑ p : m × n, ∑ q : m × n, ∑ b : n,
          star ((c22_prod_vec u (B b)).ofLp p) * ρ p q * (c22_prod_vec u (B b)).ofLp q := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ p : m × n, ∑ q : m × n,
          (star (u.ofLp p.1) * ρ p q * u.ofLp q.1) *
            (∑ b : n, star ((B b).ofLp p.2) * (B b).ofLp q.2) := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hprod b p, hprod b q, star_mul]
        ring
    _ = ∑ p : m × n, ∑ q : m × n,
          (star (u.ofLp p.1) * ρ p q * u.ofLp q.1) *
            (if p.2 = q.2 then (1 : ℂ) else 0) := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [c32_basis_completeness B p.2 q.2]
    _ = ∑ x₁ : m, ∑ y₁ : n, ∑ x₂ : m, ∑ y₂ : n,
          (star (u.ofLp x₁) * ρ (x₁, y₁) (x₂, y₂) * u.ofLp x₂) *
            (if y₁ = y₂ then (1 : ℂ) else 0) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Fintype.sum_prod_type]
    _ = ∑ x₁ : m, ∑ y₁ : n, ∑ x₂ : m,
          star (u.ofLp x₁) * ρ (x₁, y₁) (x₂, y₁) * u.ofLp x₂ := by
        refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun y₁ _ =>
          Finset.sum_congr rfl fun x₂ _ => ?_
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    _ = ∑ x₁ : m, ∑ x₂ : m, ∑ y₁ : n,
          star (u.ofLp x₁) * ρ (x₁, y₁) (x₂, y₁) * u.ofLp x₂ := by
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ x₁ : m, ∑ x₂ : m, star (u.ofLp x₁) * (partialTraceB ρ) x₁ x₂ * u.ofLp x₂ := by
        refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
        have hpt : (partialTraceB ρ) x₁ x₂ = ∑ y₁ : n, ρ (x₁, y₁) (x₂, y₁) := rfl
        rw [hpt, Finset.mul_sum, Finset.sum_mul]


lemma c36_marginal_sum_B {m n : Type _} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : ρ.IsHermitian)
    (hA : (partialTraceB ρ).IsHermitian)
    (B : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (a : m) :
    ∑ b : n, ∑ k : m × n,
      hρ.eigenvalues k *
        ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _
          (hρ.eigenvectorBasis k) (c22_prod_vec (hA.eigenvectorBasis a) (B b))‖ ^ 2 =
      hA.eigenvalues a := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum]
  have h1 : ∀ b : n,
      ∑ k : m × n,
        ((hρ.eigenvalues k *
          ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _
            (hρ.eigenvectorBasis k) (c22_prod_vec (hA.eigenvectorBasis a) (B b))‖ ^ 2 : ℝ) : ℂ) =
      ∑ p : m × n, ∑ q : m × n,
        star ((c22_prod_vec (hA.eigenvectorBasis a) (B b)).ofLp p) * ρ p q *
          (c22_prod_vec (hA.eigenvectorBasis a) (B b)).ofLp q :=
    fun b => (c32_spectral_quad_complex hρ (c22_prod_vec (hA.eigenvectorBasis a) (B b))).symm
  simp_rw [h1]
  rw [c36_quad_sum_B ρ (hA.eigenvectorBasis a) B, c32_eigenvector_quad_complex hA a]


lemma c36_quad_sum_A {m n : Type _} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (ρ : Matrix (m × n) (m × n) ℂ) (v : EuclideanSpace ℂ n)
    (A : OrthonormalBasis m ℂ (EuclideanSpace ℂ m)) :
    ∑ a : m, ∑ p : m × n, ∑ q : m × n,
      star ((c22_prod_vec (A a) v).ofLp p) * ρ p q * (c22_prod_vec (A a) v).ofLp q =
    ∑ y₁ : n, ∑ y₂ : n, star (v.ofLp y₁) * (partialTraceA ρ) y₁ y₂ * v.ofLp y₂ := by
  have hprod : ∀ (a : m) (p : m × n),
      (c22_prod_vec (A a) v).ofLp p = (A a).ofLp p.1 * v.ofLp p.2 := fun _ _ => rfl
  calc
    ∑ a : m, ∑ p : m × n, ∑ q : m × n,
        star ((c22_prod_vec (A a) v).ofLp p) * ρ p q * (c22_prod_vec (A a) v).ofLp q
      = ∑ p : m × n, ∑ a : m, ∑ q : m × n,
          star ((c22_prod_vec (A a) v).ofLp p) * ρ p q * (c22_prod_vec (A a) v).ofLp q := by
        rw [Finset.sum_comm]
    _ = ∑ p : m × n, ∑ q : m × n, ∑ a : m,
          star ((c22_prod_vec (A a) v).ofLp p) * ρ p q * (c22_prod_vec (A a) v).ofLp q := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ p : m × n, ∑ q : m × n,
          (star (v.ofLp p.2) * ρ p q * v.ofLp q.2) *
            (∑ a : m, star ((A a).ofLp p.1) * (A a).ofLp q.1) := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hprod a p, hprod a q, star_mul]
        ring
    _ = ∑ p : m × n, ∑ q : m × n,
          (star (v.ofLp p.2) * ρ p q * v.ofLp q.2) *
            (if p.1 = q.1 then (1 : ℂ) else 0) := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        rw [c32_basis_completeness A p.1 q.1]
    _ = ∑ x₁ : m, ∑ y₁ : n, ∑ x₂ : m, ∑ y₂ : n,
          (star (v.ofLp y₁) * ρ (x₁, y₁) (x₂, y₂) * v.ofLp y₂) *
            (if x₁ = x₂ then (1 : ℂ) else 0) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Fintype.sum_prod_type]
    _ = ∑ x₁ : m, ∑ y₁ : n, ∑ y₂ : n, ∑ x₂ : m,
          (star (v.ofLp y₁) * ρ (x₁, y₁) (x₂, y₂) * v.ofLp y₂) *
            (if x₁ = x₂ then (1 : ℂ) else 0) := by
        refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ x₁ : m, ∑ y₁ : n, ∑ y₂ : n,
          star (v.ofLp y₁) * ρ (x₁, y₁) (x₁, y₂) * v.ofLp y₂ := by
        refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun y₁ _ =>
          Finset.sum_congr rfl fun y₂ _ => ?_
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    _ = ∑ y₁ : n, ∑ x₁ : m, ∑ y₂ : n,
          star (v.ofLp y₁) * ρ (x₁, y₁) (x₁, y₂) * v.ofLp y₂ := by
        rw [Finset.sum_comm]
    _ = ∑ y₁ : n, ∑ y₂ : n, ∑ x₁ : m,
          star (v.ofLp y₁) * ρ (x₁, y₁) (x₁, y₂) * v.ofLp y₂ := by
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ y₁ : n, ∑ y₂ : n, star (v.ofLp y₁) * (partialTraceA ρ) y₁ y₂ * v.ofLp y₂ := by
        refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
        have hpt : (partialTraceA ρ) y₁ y₂ = ∑ x₁ : m, ρ (x₁, y₁) (x₁, y₂) := rfl
        rw [hpt, Finset.mul_sum, Finset.sum_mul]


lemma c36_marginal_sum_A {m n : Type _} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    {ρ : Matrix (m × n) (m × n) ℂ} (hρ : ρ.IsHermitian)
    (hB : (partialTraceA ρ).IsHermitian)
    (A : OrthonormalBasis m ℂ (EuclideanSpace ℂ m)) (b : n) :
    ∑ a : m, ∑ k : m × n,
      hρ.eigenvalues k *
        ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _
          (hρ.eigenvectorBasis k) (c22_prod_vec (A a) (hB.eigenvectorBasis b))‖ ^ 2 =
      hB.eigenvalues b := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum]
  have h1 : ∀ a : m,
      ∑ k : m × n,
        ((hρ.eigenvalues k *
          ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _
            (hρ.eigenvectorBasis k) (c22_prod_vec (A a) (hB.eigenvectorBasis b))‖ ^ 2 : ℝ) : ℂ) =
      ∑ p : m × n, ∑ q : m × n,
        star ((c22_prod_vec (A a) (hB.eigenvectorBasis b)).ofLp p) * ρ p q *
          (c22_prod_vec (A a) (hB.eigenvectorBasis b)).ofLp q :=
    fun a => (c32_spectral_quad_complex hρ (c22_prod_vec (A a) (hB.eigenvectorBasis b))).symm
  simp_rw [h1]
  rw [c36_quad_sum_A ρ (hB.eigenvectorBasis b) A, c32_eigenvector_quad_complex hB b]


lemma c36_prod_vec_ofLp {m n : Type _} [Fintype m] [Fintype n]
    (u : EuclideanSpace ℂ m) (v : EuclideanSpace ℂ n) (p : m × n) :
    (c22_prod_vec u v).ofLp p = u.ofLp p.1 * v.ofLp p.2 := by
  rfl  -- or simp [c22_prod_vec]


lemma c38_pointwise_subadd_term {P lam a b : ℝ}
    (hP : 0 ≤ P) (hlam : 0 ≤ lam) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsupp : a * b = 0 → P * lam = 0) :
    P * (lam - a * b) ≤
      P * (lam * Real.log lam) - P * (lam * Real.log a) - P * (lam * Real.log b) := by
  by_cases h0 : a = 0 ∨ b = 0
  · have hPl : P * lam = 0 := hsupp (by
      rcases h0 with ha0 | hb0
      · rw [ha0]; ring
      · rw [hb0]; ring)
    have hz : a * b = 0 := by
      rcases h0 with ha0 | hb0
      · rw [ha0]; ring
      · rw [hb0]; ring
    have hL : P * (lam - a * b) = 0 := by
      rw [hz]
      have : lam - 0 = lam := by ring
      rw [this]
      exact hPl
    have hR : P * (lam * Real.log lam) - P * (lam * Real.log a) - P * (lam * Real.log b) = 0 := by
      have h1 : P * (lam * Real.log lam) = 0 := by
        rw [← mul_assoc, hPl]; ring
      have h2 : P * (lam * Real.log a) = 0 := by
        rw [← mul_assoc, hPl]; ring
      have h3 : P * (lam * Real.log b) = 0 := by
        rw [← mul_assoc, hPl]; ring
      rw [h1, h2, h3]; ring
    linarith
  · have ha0 : a ≠ 0 := by tauto
    have hb0 : b ≠ 0 := by tauto
    have h1 := c22_weighted_scalar_klein hP hlam (mul_nonneg ha hb) hsupp
    have h2 : Real.log (a * b) = Real.log a + Real.log b := Real.log_mul ha0 hb0
    have h3 : P * (lam * (Real.log lam - Real.log (a * b))) =
        P * (lam * Real.log lam) - P * (lam * Real.log a) - P * (lam * Real.log b) := by
      rw [h2]; ring
    linarith


lemma c39_prod_overlap_sum_ab {m n : Type _} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n]
    (C : OrthonormalBasis (m × n) ℂ (EuclideanSpace ℂ (m × n)))
    (A : OrthonormalBasis m ℂ (EuclideanSpace ℂ m))
    (B : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (k : m × n) :
    ∑ a : m, ∑ b : n,
      ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (C k) (c22_prod_vec (A a) (B b))‖ ^ 2 = 1 := by
  have h_cast :
      ((∑ a : m, ∑ b : n,
        ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (C k) (c22_prod_vec (A a) (B b))‖ ^ 2 : ℝ) : ℂ) =
      ∑ a : m, ∑ b : n,
        star (@inner ℂ (EuclideanSpace ℂ (m × n)) _ (C k) (c22_prod_vec (A a) (B b))) *
          @inner ℂ (EuclideanSpace ℂ (m × n)) _ (C k) (c22_prod_vec (A a) (B b)) := by
    push_cast
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    exact_mod_cast c35_hnorm _
  have h_collapse :
      ∑ a : m, ∑ b : n,
        star (@inner ℂ (EuclideanSpace ℂ (m × n)) _ (C k) (c22_prod_vec (A a) (B b))) *
          @inner ℂ (EuclideanSpace ℂ (m × n)) _ (C k) (c22_prod_vec (A a) (B b)) =
      ∑ p : m × n, star ((C k).ofLp p) * (C k).ofLp p := by
    have h_inner_expand : ∀ a : m, ∀ b : n,
        @inner ℂ (EuclideanSpace ℂ (m × n)) _ (C k) (c22_prod_vec (A a) (B b)) =
        ∑ i : m × n, star ((C k).ofLp i) * ((A a).ofLp i.1 * (B b).ofLp i.2) := by
      intro a b
      rw [c22_inner_eq_sum_star]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [c36_prod_vec_ofLp]
    have h_star_expand : ∀ a : m, ∀ b : n,
        star (@inner ℂ (EuclideanSpace ℂ (m × n)) _ (C k) (c22_prod_vec (A a) (B b))) =
        ∑ i : m × n, star ((A a).ofLp i.1 * (B b).ofLp i.2) * (C k).ofLp i := by
      intro a b
      rw [h_inner_expand a b]
      rw [star_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [star_mul, star_star]
    have h_term : ∀ a : m, ∀ b : n,
        star (@inner ℂ (EuclideanSpace ℂ (m × n)) _ (C k) (c22_prod_vec (A a) (B b))) *
          @inner ℂ (EuclideanSpace ℂ (m × n)) _ (C k) (c22_prod_vec (A a) (B b)) =
        ∑ i : m × n, ∑ j : m × n,
          star ((A a).ofLp i.1 * (B b).ofLp i.2) * (C k).ofLp i *
            star ((C k).ofLp j) * ((A a).ofLp j.1 * (B b).ofLp j.2) := by
      intro a b
      rw [h_star_expand a b, h_inner_expand a b]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    have h_swap : ∀ a : m, ∀ b : n,
        ∑ i : m × n, ∑ j : m × n,
          star ((A a).ofLp i.1 * (B b).ofLp i.2) * (C k).ofLp i *
            star ((C k).ofLp j) * ((A a).ofLp j.1 * (B b).ofLp j.2) =
        ∑ i : m × n, ∑ j : m × n,
          (C k).ofLp i * star ((C k).ofLp j) *
            (star ((A a).ofLp i.1) * star ((B b).ofLp i.2)) *
            ((A a).ofLp j.1 * (B b).ofLp j.2) := by
      intro a b
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      rw [star_mul]
      ring
    have h_step1 :
        ∑ a : m, ∑ b : n,
          star (@inner ℂ (EuclideanSpace ℂ (m × n)) _ (C k) (c22_prod_vec (A a) (B b))) *
            @inner ℂ (EuclideanSpace ℂ (m × n)) _ (C k) (c22_prod_vec (A a) (B b)) =
        ∑ a : m, ∑ b : n, ∑ i : m × n, ∑ j : m × n,
          (C k).ofLp i * star ((C k).ofLp j) *
            (star ((A a).ofLp i.1) * (A a).ofLp j.1) *
            (star ((B b).ofLp i.2) * (B b).ofLp j.2) := by
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      rw [h_term a b, h_swap a b]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      ring
    have h_step2 :
        ∑ a : m, ∑ b : n, ∑ i : m × n, ∑ j : m × n,
          (C k).ofLp i * star ((C k).ofLp j) *
            (star ((A a).ofLp i.1) * (A a).ofLp j.1) *
            (star ((B b).ofLp i.2) * (B b).ofLp j.2) =
        ∑ a : m, ∑ i : m × n, ∑ j : m × n,
          (C k).ofLp i * star ((C k).ofLp j) *
            (star ((A a).ofLp i.1) * (A a).ofLp j.1) *
            (if i.2 = j.2 then (1 : ℂ) else 0) := by
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← Finset.mul_sum, c32_basis_completeness B i.2 j.2]
    have h_step3 :
        ∑ a : m, ∑ i : m × n, ∑ j : m × n,
          (C k).ofLp i * star ((C k).ofLp j) *
            (star ((A a).ofLp i.1) * (A a).ofLp j.1) *
            (if i.2 = j.2 then (1 : ℂ) else 0) =
        ∑ i : m × n, ∑ j : m × n,
          (C k).ofLp i * star ((C k).ofLp j) *
            (if i.1 = j.1 then (1 : ℂ) else 0) *
            (if i.2 = j.2 then (1 : ℂ) else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have h_pull :
          ∑ a : m,
            (C k).ofLp i * star ((C k).ofLp j) *
              (star ((A a).ofLp i.1) * (A a).ofLp j.1) *
              (if i.2 = j.2 then (1 : ℂ) else 0) =
          (C k).ofLp i * star ((C k).ofLp j) * (if i.2 = j.2 then (1 : ℂ) else 0) *
            (∑ a : m, star ((A a).ofLp i.1) * (A a).ofLp j.1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        ring
      rw [h_pull, c32_basis_completeness A i.1 j.1]
      ring
    have h_step4 :
        ∑ i : m × n, ∑ j : m × n,
          (C k).ofLp i * star ((C k).ofLp j) *
            (if i.1 = j.1 then (1 : ℂ) else 0) *
            (if i.2 = j.2 then (1 : ℂ) else 0) =
        ∑ p : m × n, star ((C k).ofLp p) * (C k).ofLp p := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have h_ite :
          ∀ j : m × n,
            (C k).ofLp i * star ((C k).ofLp j) *
              (if i.1 = j.1 then (1 : ℂ) else 0) *
              (if i.2 = j.2 then (1 : ℂ) else 0) =
            if i = j then star ((C k).ofLp j) * (C k).ofLp j else 0 := by
        intro j
        by_cases h1 : i.1 = j.1
        · by_cases h2 : i.2 = j.2
          · have hij : i = j := Prod.ext h1 h2
            subst hij
            simp [mul_comm]
          · have hij : i ≠ j := fun h => h2 (congrArg Prod.snd h)
            simp [h1, h2, hij]
        · have hij : i ≠ j := fun h => h1 (congrArg Prod.fst h)
          simp [h1, hij]
      rw [Finset.sum_congr rfl (fun j _ => h_ite j)]
      rw [Finset.sum_ite_eq]
      simp
    rw [h_step1, h_step2, h_step3, h_step4]
  have h_norm : ∑ p : m × n, star ((C k).ofLp p) * (C k).ofLp p = (1 : ℂ) := by
    have h1 : ∑ p : m × n, star ((C k).ofLp p) * (C k).ofLp p =
        @inner ℂ (EuclideanSpace ℂ (m × n)) _ (C k) (C k) := by
      rw [c22_inner_eq_sum_star]
    rw [h1]
    have h2 : @inner ℂ (EuclideanSpace ℂ (m × n)) _ (C k) (C k) = (1 : ℂ) := by
      have h3 : Orthonormal ℂ (fun i : m × n => (C i : EuclideanSpace ℂ (m × n))) := C.orthonormal
      have h4 : @inner ℂ (EuclideanSpace ℂ (m × n)) _ (C k) (C k) =
          if k = k then (1 : ℂ) else 0 := by
        exact orthonormal_iff_ite.mp h3 k k
      rw [h4]
      simp
    rw [h2]
  have h_main : (∑ a : m, ∑ b : n,
        ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (C k) (c22_prod_vec (A a) (B b))‖ ^ 2 : ℝ) = 1 := by
    have h5 : ((∑ a : m, ∑ b : n,
          ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (C k) (c22_prod_vec (A a) (B b))‖ ^ 2 : ℝ) : ℂ) = (1 : ℂ) := by
      rw [h_cast, h_collapse, h_norm]
    exact_mod_cast h5
  exact h_main


lemma c39_marginal_props {m n : Type _} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {ρ : Matrix (m × n) (m × n) ℂ}
    (hρ : ρ.IsHermitian) (hρ_dm : IsDensityMatrix ρ)
    (hA : (partialTraceB ρ).IsHermitian) (hB : (partialTraceA ρ).IsHermitian) :
    (∀ a, 0 ≤ hA.eigenvalues a) ∧ (∀ b, 0 ≤ hB.eigenvalues b) ∧
    (∑ a, hA.eigenvalues a = 1) ∧ (∑ b, hB.eigenvalues b = 1) ∧
    (∀ k a b, hA.eigenvalues a * hB.eigenvalues b = 0 →
      ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
        (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 *
        hρ.eigenvalues k = 0) := by
  have h_term_nonneg : ∀ (k : m × n) (a : m) (b : n),
      0 ≤ hρ.eigenvalues k *
        ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
          (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 := by
    intro k a b
    exact mul_nonneg (c19_density_eigs_nonneg hρ hρ_dm k) (sq_nonneg _)
  have hA_nonneg : ∀ a, 0 ≤ hA.eigenvalues a := by
    intro a
    rw [← c36_marginal_sum_B hρ hA hB.eigenvectorBasis a]
    exact Finset.sum_nonneg (fun b _ => Finset.sum_nonneg (fun k _ => h_term_nonneg k a b))
  have hB_nonneg : ∀ b, 0 ≤ hB.eigenvalues b := by
    intro b
    rw [← c36_marginal_sum_A hρ hB hA.eigenvectorBasis b]
    exact Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun k _ => h_term_nonneg k a b))
  have hA_sum : ∑ a : m, hA.eigenvalues a = 1 := by
    calc ∑ a : m, hA.eigenvalues a
        = ∑ a : m, ∑ b : n, ∑ k : m × n,
            hρ.eigenvalues k *
              ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
                (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          exact (c36_marginal_sum_B hρ hA hB.eigenvectorBasis a).symm
      _ = ∑ a : m, ∑ k : m × n, ∑ b : n,
            hρ.eigenvalues k *
              ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
                (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 := by
          refine Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
      _ = ∑ k : m × n, ∑ a : m, ∑ b : n,
            hρ.eigenvalues k *
              ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
                (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 := by
          exact Finset.sum_comm
      _ = ∑ k : m × n, hρ.eigenvalues k *
            (∑ a : m, ∑ b : n,
              ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
                (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2) := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.mul_sum]
      _ = ∑ k : m × n, hρ.eigenvalues k * 1 := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [c39_prod_overlap_sum_ab hρ.eigenvectorBasis hA.eigenvectorBasis hB.eigenvectorBasis k]
      _ = ∑ k : m × n, hρ.eigenvalues k := by
          refine Finset.sum_congr rfl (fun k _ => mul_one _)
      _ = 1 := c17_density_eigs_sum hρ hρ_dm
  have hB_sum : ∑ b : n, hB.eigenvalues b = 1 := by
    calc ∑ b : n, hB.eigenvalues b
        = ∑ b : n, ∑ a : m, ∑ k : m × n,
            hρ.eigenvalues k *
              ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
                (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 := by
          refine Finset.sum_congr rfl (fun b _ => ?_)
          exact (c36_marginal_sum_A hρ hB hA.eigenvectorBasis b).symm
      _ = ∑ a : m, ∑ b : n, ∑ k : m × n,
            hρ.eigenvalues k *
              ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
                (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 := by
          exact Finset.sum_comm
      _ = ∑ a : m, hA.eigenvalues a := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          exact c36_marginal_sum_B hρ hA hB.eigenvectorBasis a
      _ = 1 := hA_sum
  have h_supp : ∀ k a b, hA.eigenvalues a * hB.eigenvalues b = 0 →
      ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
        (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 *
        hρ.eigenvalues k = 0 := by
    intro k a b hab
    rcases mul_eq_zero.mp hab with ha0 | hb0
    · have hsum0 : ∑ b' : n, ∑ k' : m × n,
          hρ.eigenvalues k' *
            ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k')
              (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b'))‖ ^ 2 = 0 := by
        rw [c36_marginal_sum_B hρ hA hB.eigenvectorBasis a, ha0]
      have hb_sum0 : ∑ k' : m × n,
          hρ.eigenvalues k' *
            ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k')
              (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun b' _ =>
          Finset.sum_nonneg (fun k' _ => h_term_nonneg k' a b'))).mp hsum0 b (Finset.mem_univ b)
      have hk0 : hρ.eigenvalues k *
          ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
            (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k' _ => h_term_nonneg k' a b)).mp hb_sum0 k (Finset.mem_univ k)
      rw [mul_comm]
      exact hk0
    · have hsum0 : ∑ a' : m, ∑ k' : m × n,
          hρ.eigenvalues k' *
            ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k')
              (c22_prod_vec (hA.eigenvectorBasis a') (hB.eigenvectorBasis b))‖ ^ 2 = 0 := by
        rw [c36_marginal_sum_A hρ hB hA.eigenvectorBasis b, hb0]
      have ha_sum0 : ∑ k' : m × n,
          hρ.eigenvalues k' *
            ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k')
              (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun a' _ =>
          Finset.sum_nonneg (fun k' _ => h_term_nonneg k' a' b))).mp hsum0 a (Finset.mem_univ a)
      have hk0 : hρ.eigenvalues k *
          ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
            (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k' _ => h_term_nonneg k' a b)).mp ha_sum0 k (Finset.mem_univ k)
      rw [mul_comm]
      exact hk0
  exact ⟨hA_nonneg, hB_nonneg, hA_sum, hB_sum, h_supp⟩


theorem c39_target_6_full_exact :
    (∀ (G U A_val A' θ' σ_val T_kk S' S'' : ℝ) (A θ S_d : ℝ → ℝ),
        0 < G →
          0 < A_val →
            A U = A_val →
              HasDerivAt A A' U →
                (∀ (u : ℝ), θ u = if u = U then A' / A_val else θ u) →
                  HasDerivAt θ θ' U →
                    HasDerivAt S_d S'' U →
                      S_d U = S' →
                        θ' = -(A' / A_val) ^ 2 / 2 - σ_val ^ 2 - 8 * Real.pi * G * T_kk →
                          HasDerivAt (fun u => θ u + 4 * G * S_d u / A u)
                            (-(A' / A_val + 4 * G * S' / A_val) ^ 2 / 2 - σ_val ^ 2 -
                              4 * G / A_val * (2 * Real.pi * A_val * T_kk - S'' - 2 * G / A_val * S' ^ 2))
                            U) ∧
      (∀ (E C U_b : ℝ),
          0 < E →
            0 < C →
              let A := fun U => 2 * E * (U - U_b) ^ 2 + C / (4 * E);
              let L := fun U => √(A U);
              (∀ (U : ℝ), 0 < A U) ∧
                (∀ (U : ℝ), HasDerivAt L (2 * E * (U - U_b) / L U) U) ∧
                  (∀ (U : ℝ), 1 / 2 * (2 * E * (U - U_b) / L U) ^ 2 + C / (4 * L U ^ 2) = E) ∧
                    ∀ (G U : ℝ),
                      0 < G →
                        -(1 / (8 * Real.pi * G)) *
                            (4 * E / A U - (4 * E * (U - U_b) / A U) ^ 2 + (4 * E * (U - U_b) / A U) ^ 2 / 2) <
                          0) ∧
        (∀ (A₀ G N_c S' : ℝ), S' ≠ 0 → (A₀ ≥ 2 * G * N_c ↔ (A₀ - 2 * G * N_c) * S' ^ 2 ≥ 0)) ∧
          (∀ (A ε G c : ℝ), 0 < A → (3 * A * ε ^ 2 ≥ G * c * A ↔ 3 * ε ^ 2 ≥ G * c)) ∧
            ∀ (β x : ℝ), β ≠ 0 → 1 < x → 0 < 2 * β ^ 2 * x * (x - 1) := by
  have h28 := c28_target_6_exact 1 zero_lt_one (fun _ => 1) (fun _ => 0) (fun _ => 0) 0 0 0 0
    zero_lt_one (by simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ))
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)) (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    (by norm_num) (by norm_num)
  refine ⟨?_, ?_, c1_species_bound_1, c1_species_bound_2, c1_species_bound_3⟩
  · intro G U A_val A' θ' σ_val T_kk S' S'' A θ S_d _ hA_val hAU hA _ hθ hS hSU hRay
    have hA_ne : A_val ≠ 0 := ne_of_gt hA_val
    have hAU_ne : A U ≠ 0 := by rw [hAU]; exact hA_ne
    have h_comb := hθ.add ((hS.const_mul (4 * G)).div hA hAU_ne)
    convert h_comb using 1
    rw [hAU, hSU, hRay]
    field_simp [hA_ne]
    ring
  · intro E C U_b hE hC
    rcases h28.2.2.1 E C U_b hE hC with ⟨hpos, hderiv, henergy, hneg⟩
    refine ⟨hpos, hderiv, ?_, hneg⟩
    intro U
    have hU := henergy U
    linarith


lemma c41_subadd_lhs_zero {m n : Type _} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {ρ : Matrix (m × n) (m × n) ℂ}
    (hρ : ρ.IsHermitian) (hρ_dm : IsDensityMatrix ρ)
    (hA : (partialTraceB ρ).IsHermitian) (hB : (partialTraceA ρ).IsHermitian) :
    ∑ k : m × n, ∑ a : m, ∑ b : n,
      ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
        (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 *
        (hρ.eigenvalues k - hA.eigenvalues a * hB.eigenvalues b) = 0 := by
  have h1 : ∑ k : m × n, ∑ a : m, ∑ b : n,
      ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
        (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 *
        hρ.eigenvalues k = 1 := by
    have key : ∀ k : m × n, ∑ a : m, ∑ b : n,
        ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
          (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 *
          hρ.eigenvalues k = hρ.eigenvalues k := by
      intro k
      calc
        ∑ a : m, ∑ b : n,
            ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
              (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 *
              hρ.eigenvalues k
          = ∑ a : m, (∑ b : n,
              ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
                (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2) *
              hρ.eigenvalues k := by
            simp_rw [← Finset.sum_mul]
        _ = (∑ a : m, ∑ b : n,
              ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
                (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2) *
              hρ.eigenvalues k := by
            simp_rw [← Finset.sum_mul]
        _ = (∑ a : m, ∑ b : n,
              ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
                (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2) *
              hρ.eigenvalues k := rfl
        _ = 1 * hρ.eigenvalues k := by
            rw [c39_prod_overlap_sum_ab hρ.eigenvectorBasis hA.eigenvectorBasis
              hB.eigenvectorBasis k]
        _ = hρ.eigenvalues k := by ring
    calc
      ∑ k : m × n, ∑ a : m, ∑ b : n,
          ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
            (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 *
            hρ.eigenvalues k
        = ∑ k : m × n, hρ.eigenvalues k := by
          simp only [key]
      _ = 1 := c17_density_eigs_sum hρ hρ_dm
  have h2 : ∑ k : m × n, ∑ a : m, ∑ b : n,
      ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
        (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 *
        (hA.eigenvalues a * hB.eigenvalues b) = 1 := by
    have swap : ∑ k : m × n, ∑ a : m, ∑ b : n,
        ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
          (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 *
          (hA.eigenvalues a * hB.eigenvalues b)
        = ∑ a : m, ∑ b : n, hA.eigenvalues a * hB.eigenvalues b *
          ∑ k : m × n, ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _
            (hρ.eigenvectorBasis k)
            (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      ring
    rw [swap]
    have key2 : ∀ (a : m) (b : n), hA.eigenvalues a * hB.eigenvalues b *
        ∑ k : m × n, ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _
          (hρ.eigenvectorBasis k)
          (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2
        = hA.eigenvalues a * hB.eigenvalues b := by
      intro a b
      rw [c22_prod_overlap_sum_k hρ.eigenvectorBasis hA.eigenvectorBasis
        hB.eigenvectorBasis a b, mul_one]
    simp only [key2]
    have hprops := c39_marginal_props hρ hρ_dm hA hB
    calc
      ∑ a : m, ∑ b : n, hA.eigenvalues a * hB.eigenvalues b
        = ∑ a : m, hA.eigenvalues a * ∑ b : n, hB.eigenvalues b := by
          simp_rw [← Finset.mul_sum]
      _ = (∑ a : m, hA.eigenvalues a) * ∑ b : n, hB.eigenvalues b := by
          rw [← Finset.sum_mul]
      _ = 1 * 1 := by rw [hprops.2.2.1, hprops.2.2.2.1]
      _ = 1 := by ring
  have hsplit : ∑ k : m × n, ∑ a : m, ∑ b : n,
      ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
        (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 *
        (hρ.eigenvalues k - hA.eigenvalues a * hB.eigenvalues b)
      = (∑ k : m × n, ∑ a : m, ∑ b : n,
          ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
            (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 *
            hρ.eigenvalues k)
        - ∑ k : m × n, ∑ a : m, ∑ b : n,
          ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
            (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 *
            (hA.eigenvalues a * hB.eigenvalues b) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hsplit, h1, h2]
  ring


lemma c41_subadd_rhs_entropies {m n : Type _} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {ρ : Matrix (m × n) (m × n) ℂ}
    (hρ : ρ.IsHermitian) (hA : (partialTraceB ρ).IsHermitian)
    (hB : (partialTraceA ρ).IsHermitian) :
    ∑ k : m × n, ∑ a : m, ∑ b : n,
      (‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
          (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 *
          (hρ.eigenvalues k * Real.log (hρ.eigenvalues k)) -
        ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
          (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 *
          (hρ.eigenvalues k * Real.log (hA.eigenvalues a)) -
        ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
          (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 *
          (hρ.eigenvalues k * Real.log (hB.eigenvalues b))) =
      -vnEntropy ρ hρ + vnEntropy (partialTraceB ρ) hA +
        vnEntropy (partialTraceA ρ) hB := by
  have h_t1 : ∑ k : m × n, ∑ a : m, ∑ b : n,
      ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
        (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 *
        (hρ.eigenvalues k * Real.log (hρ.eigenvalues k)) = -vnEntropy ρ hρ := by
    have key : ∀ k : m × n, ∑ a : m, ∑ b : n,
        ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
          (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 *
          (hρ.eigenvalues k * Real.log (hρ.eigenvalues k))
        = hρ.eigenvalues k * Real.log (hρ.eigenvalues k) := by
      intro k
      calc
        ∑ a : m, ∑ b : n,
            ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
              (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 *
              (hρ.eigenvalues k * Real.log (hρ.eigenvalues k))
          = ∑ a : m, (∑ b : n,
              ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
                (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2) *
              (hρ.eigenvalues k * Real.log (hρ.eigenvalues k)) := by
            simp_rw [← Finset.sum_mul]
        _ = (∑ a : m, ∑ b : n,
              ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
                (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2) *
              (hρ.eigenvalues k * Real.log (hρ.eigenvalues k)) := by
            simp_rw [← Finset.sum_mul]
        _ = 1 * (hρ.eigenvalues k * Real.log (hρ.eigenvalues k)) := by
            rw [c39_prod_overlap_sum_ab hρ.eigenvectorBasis hA.eigenvectorBasis
              hB.eigenvectorBasis k]
        _ = hρ.eigenvalues k * Real.log (hρ.eigenvalues k) := by ring
    calc
      ∑ k : m × n, ∑ a : m, ∑ b : n,
          ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
            (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 *
            (hρ.eigenvalues k * Real.log (hρ.eigenvalues k))
        = ∑ k : m × n, hρ.eigenvalues k * Real.log (hρ.eigenvalues k) := by
          simp only [key]
      _ = -vnEntropy ρ hρ := by
          simp only [vnEntropy]
          ring
  have h_t2 : ∑ k : m × n, ∑ a : m, ∑ b : n,
      ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
        (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 *
        (hρ.eigenvalues k * Real.log (hA.eigenvalues a)) =
      -vnEntropy (partialTraceB ρ) hA := by
    have swap : ∑ k : m × n, ∑ a : m, ∑ b : n,
        ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
          (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 *
          (hρ.eigenvalues k * Real.log (hA.eigenvalues a))
        = ∑ a : m, ∑ b : n, ∑ k : m × n,
          (hρ.eigenvalues k *
            ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
              (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2) *
          Real.log (hA.eigenvalues a) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun _ _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
    rw [swap]
    have key2 : ∀ a : m, ∑ b : n, ∑ k : m × n,
        (hρ.eigenvalues k *
          ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
            (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2) *
        Real.log (hA.eigenvalues a)
        = hA.eigenvalues a * Real.log (hA.eigenvalues a) := by
      intro a
      calc
        ∑ b : n, ∑ k : m × n,
            (hρ.eigenvalues k *
              ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
                (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2) *
            Real.log (hA.eigenvalues a)
          = ∑ b : n, (∑ k : m × n,
              hρ.eigenvalues k *
                ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
                  (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2) *
              Real.log (hA.eigenvalues a) := by
            simp_rw [← Finset.sum_mul]
        _ = (∑ b : n, ∑ k : m × n,
              hρ.eigenvalues k *
                ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
                  (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2) *
              Real.log (hA.eigenvalues a) := by
            simp_rw [← Finset.sum_mul]
        _ = hA.eigenvalues a * Real.log (hA.eigenvalues a) := by
            rw [c36_marginal_sum_B hρ hA hB.eigenvectorBasis a]
    calc
      ∑ a : m, ∑ b : n, ∑ k : m × n,
          (hρ.eigenvalues k *
            ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
              (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2) *
          Real.log (hA.eigenvalues a)
        = ∑ a : m, hA.eigenvalues a * Real.log (hA.eigenvalues a) := by
          simp only [key2]
      _ = -vnEntropy (partialTraceB ρ) hA := by
          simp only [vnEntropy]
          ring
  have h_t3 : ∑ k : m × n, ∑ a : m, ∑ b : n,
      ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
        (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 *
        (hρ.eigenvalues k * Real.log (hB.eigenvalues b)) =
      -vnEntropy (partialTraceA ρ) hB := by
    have swap : ∑ k : m × n, ∑ a : m, ∑ b : n,
        ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
          (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 *
          (hρ.eigenvalues k * Real.log (hB.eigenvalues b))
        = ∑ b : n, ∑ a : m, ∑ k : m × n,
          (hρ.eigenvalues k *
            ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
              (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2) *
          Real.log (hB.eigenvalues b) := by
      calc
        ∑ k : m × n, ∑ a : m, ∑ b : n,
            ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
              (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 *
              (hρ.eigenvalues k * Real.log (hB.eigenvalues b))
          = ∑ k : m × n, ∑ b : n, ∑ a : m,
              ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
                (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 *
                (hρ.eigenvalues k * Real.log (hB.eigenvalues b)) := by
            refine Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ b : n, ∑ k : m × n, ∑ a : m,
              ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
                (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 *
                (hρ.eigenvalues k * Real.log (hB.eigenvalues b)) := Finset.sum_comm
        _ = ∑ b : n, ∑ a : m, ∑ k : m × n,
              ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
                (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 *
                (hρ.eigenvalues k * Real.log (hB.eigenvalues b)) := by
            refine Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ b : n, ∑ a : m, ∑ k : m × n,
              (hρ.eigenvalues k *
                ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
                  (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2) *
                Real.log (hB.eigenvalues b) := by
            refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
              Finset.sum_congr rfl (fun _ _ => by ring)))
    rw [swap]
    have key2 : ∀ b : n, ∑ a : m, ∑ k : m × n,
        (hρ.eigenvalues k *
          ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
            (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2) *
        Real.log (hB.eigenvalues b)
        = hB.eigenvalues b * Real.log (hB.eigenvalues b) := by
      intro b
      calc
        ∑ a : m, ∑ k : m × n,
            (hρ.eigenvalues k *
              ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
                (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2) *
            Real.log (hB.eigenvalues b)
          = ∑ a : m, (∑ k : m × n,
              hρ.eigenvalues k *
                ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
                  (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2) *
              Real.log (hB.eigenvalues b) := by
            simp_rw [← Finset.sum_mul]
        _ = (∑ a : m, ∑ k : m × n,
              hρ.eigenvalues k *
                ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
                  (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2) *
              Real.log (hB.eigenvalues b) := by
            simp_rw [← Finset.sum_mul]
        _ = hB.eigenvalues b * Real.log (hB.eigenvalues b) := by
            rw [c36_marginal_sum_A hρ hB hA.eigenvectorBasis b]
    calc
      ∑ b : n, ∑ a : m, ∑ k : m × n,
          (hρ.eigenvalues k *
            ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
              (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2) *
          Real.log (hB.eigenvalues b)
        = ∑ b : n, hB.eigenvalues b * Real.log (hB.eigenvalues b) := by
          simp only [key2]
      _ = -vnEntropy (partialTraceA ρ) hB := by
          simp only [vnEntropy]
          ring
  have hsplit : ∑ k : m × n, ∑ a : m, ∑ b : n,
      (‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
          (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 *
          (hρ.eigenvalues k * Real.log (hρ.eigenvalues k)) -
        ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
          (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 *
          (hρ.eigenvalues k * Real.log (hA.eigenvalues a)) -
        ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
          (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 *
          (hρ.eigenvalues k * Real.log (hB.eigenvalues b)))
      = (∑ k : m × n, ∑ a : m, ∑ b : n,
          ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
            (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 *
            (hρ.eigenvalues k * Real.log (hρ.eigenvalues k)))
        - ∑ k : m × n, ∑ a : m, ∑ b : n,
          ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
            (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 *
            (hρ.eigenvalues k * Real.log (hA.eigenvalues a))
        - ∑ k : m × n, ∑ a : m, ∑ b : n,
          ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
            (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 *
            (hρ.eigenvalues k * Real.log (hB.eigenvalues b)) := by
    simp_rw [Finset.sum_sub_distrib]
  rw [hsplit, h_t1, h_t2, h_t3]
  ring


theorem c41_bipartite_subadditivity {m n : Type _} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {ρ : Matrix (m × n) (m × n) ℂ}
    (hρ : ρ.IsHermitian) (hρ_dm : IsDensityMatrix ρ)
    (hA : (partialTraceB ρ).IsHermitian) (hB : (partialTraceA ρ).IsHermitian) :
    vnEntropy ρ hρ ≤ vnEntropy (partialTraceB ρ) hA +
      vnEntropy (partialTraceA ρ) hB := by
  have hprops := c39_marginal_props hρ hρ_dm hA hB
  have h_sum_le :
      (∑ k : m × n, ∑ a : m, ∑ b : n,
        ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
          (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 *
          (hρ.eigenvalues k - hA.eigenvalues a * hB.eigenvalues b)) ≤
      (∑ k : m × n, ∑ a : m, ∑ b : n,
        (‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
            (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 *
            (hρ.eigenvalues k * Real.log (hρ.eigenvalues k)) -
          ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
            (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 *
            (hρ.eigenvalues k * Real.log (hA.eigenvalues a)) -
          ‖@inner ℂ (EuclideanSpace ℂ (m × n)) _ (hρ.eigenvectorBasis k)
            (c22_prod_vec (hA.eigenvectorBasis a) (hB.eigenvectorBasis b))‖ ^ 2 *
            (hρ.eigenvalues k * Real.log (hB.eigenvalues b)))) := by
    refine Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun a _ =>
      Finset.sum_le_sum (fun b _ =>
        c38_pointwise_subadd_term (sq_nonneg _)
          (c19_density_eigs_nonneg hρ hρ_dm k) (hprops.1 a) (hprops.2.1 b)
          (hprops.2.2.2.2 k a b))))
  rw [c41_subadd_lhs_zero hρ hρ_dm hA hB,
    c41_subadd_rhs_entropies hρ hA hB] at h_sum_le
  linarith


lemma c42_log2_pow (n : ℕ) : Real.log ((2:ℝ) ^ n) / Real.log 2 = (n : ℝ) := by
  rw [Real.log_pow]
  field_simp


lemma c43_rtCutBond_0_01 : rtCutBond (c2_TN 0) {0, 1} = 1 := by
  have h := (c5_rtCutBond_c2_TN).1 0
  norm_num at h ⊢
  exact h


lemma c43_rtCutBond_0_014 : rtCutBond (c2_TN 0) {0, 1, 4} = 256 := by
  have h := (c5_rtCutBond_c2_TN).2 0
  norm_num at h ⊢
  exact h


lemma c43_rtCutBond_1_01 : rtCutBond (c2_TN 1) {0, 1} = 4 := by
  have h := (c5_rtCutBond_c2_TN).1 1
  norm_num at h ⊢
  exact h


lemma c43_rtCutBond_1_014 : rtCutBond (c2_TN 1) {0, 1, 4} = 64 := by
  have h := (c5_rtCutBond_c2_TN).2 1
  norm_num at h ⊢
  exact h


lemma c43_rtCutBond_2_01 : rtCutBond (c2_TN 2) {0, 1} = 16 := by
  have h := (c5_rtCutBond_c2_TN).1 2
  norm_num at h ⊢
  exact h


lemma c43_rtCutBond_2_014 : rtCutBond (c2_TN 2) {0, 1, 4} = 16 := by
  have h := (c5_rtCutBond_c2_TN).2 2
  norm_num at h ⊢
  exact h


lemma c43_rtCutBond_3_01 : rtCutBond (c2_TN 3) {0, 1} = 64 := by
  have h := (c5_rtCutBond_c2_TN).1 3
  norm_num at h ⊢
  exact h


lemma c43_rtCutBond_3_014 : rtCutBond (c2_TN 3) {0, 1, 4} = 4 := by
  have h := (c5_rtCutBond_c2_TN).2 3
  norm_num at h ⊢
  exact h


lemma c43_rtCutBond_4_01 : rtCutBond (c2_TN 4) {0, 1} = 256 := by
  have h := (c5_rtCutBond_c2_TN).1 4
  norm_num at h ⊢
  exact h


lemma c43_rtCutBond_4_014 : rtCutBond (c2_TN 4) {0, 1, 4} = 1 := by
  have h := (c5_rtCutBond_c2_TN).2 4
  norm_num at h ⊢
  exact h


lemma c44_sInf_pair_real (a b : ℝ) : sInf ({a, b} : Set ℝ) = min a b := by
  apply le_antisymm
  · apply csInf_le
    · exact ⟨min a b, by
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with (rfl | rfl)
        · exact min_le_left _ _
        · exact min_le_right _ _⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases le_total a b with hab | hab
      · left; exact min_eq_left hab
      · right; exact min_eq_right hab
  · apply le_csInf
    · exact ⟨a, by simp⟩
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with (rfl | rfl)
      · exact min_le_left _ _
      · exact min_le_right _ _


lemma c44_rtMinCutArea_c2_TN_gen (k : ℕ) (v1 v2 : ℝ)
    (h2 : (rtCutBond (c2_TN k) {0, 1} : ℝ) = v1)
    (h3 : (rtCutBond (c2_TN k) {0, 1, 4} : ℝ) = v2) :
    rtMinCutArea (c2_TN k) {0, 1} =
      min (Real.log v1 / Real.log 2) (Real.log v2 / Real.log 2) := by
  have himg : (fun A => Real.log (rtCutBond (c2_TN k) A : ℝ) / Real.log 2) ''
      (↑(homologousCuts (c2_TN k) {0, 1}) : Set (Finset (Fin 5))) =
      {Real.log v1 / Real.log 2, Real.log v2 / Real.log 2} := by
    rw [c5_homologousCuts_c2_TN k]
    ext x
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨A, hA, rfl⟩
      have hAmem : A ∈ ({{0, 1}, {0, 1, 4}} : Finset (Finset (Fin 5))) := Finset.mem_coe.mp hA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hAmem
      rcases hAmem with rfl | rfl
      · left
        show Real.log (rtCutBond (c2_TN k) {0, 1} : ℝ) / Real.log 2 = Real.log v1 / Real.log 2
        rw [h2]
      · right
        show Real.log (rtCutBond (c2_TN k) {0, 1, 4} : ℝ) / Real.log 2 = Real.log v2 / Real.log 2
        rw [h3]
    · intro hx
      rcases hx with rfl | rfl
      · exact ⟨{0, 1}, Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inl rfl)), by rw [h2]⟩
      · exact ⟨{0, 1, 4}, Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))), by rw [h3]⟩
  simp only [rtMinCutArea, himg, c44_sInf_pair_real]


lemma c44_rtMinCutArea_c2_TN_0 : rtMinCutArea (c2_TN 0) {0, 1} = 0 := by
  have h := c44_rtMinCutArea_c2_TN_gen 0 (1 : ℝ) (256 : ℝ)
    (by exact_mod_cast c43_rtCutBond_0_01) (by exact_mod_cast c43_rtCutBond_0_014)
  rw [h]
  have h1 : Real.log (1 : ℝ) / Real.log 2 = 0 := by
    rw [Real.log_one, zero_div]
  have h2 : Real.log (256 : ℝ) / Real.log 2 = (8 : ℝ) := by
    have hpow : (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
    rw [hpow, c42_log2_pow]
    <;> norm_num
  rw [h1, h2]
  norm_num


lemma c44_rtMinCutArea_c2_TN_1 : rtMinCutArea (c2_TN 1) {0, 1} = 2 := by
  have h := c44_rtMinCutArea_c2_TN_gen 1 (4 : ℝ) (64 : ℝ)
    (by exact_mod_cast c43_rtCutBond_1_01) (by exact_mod_cast c43_rtCutBond_1_014)
  rw [h]
  have h1 : Real.log (4 : ℝ) / Real.log 2 = (2 : ℝ) := by
    have hpow : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [hpow, c42_log2_pow]
    <;> norm_num
  have h2 : Real.log (64 : ℝ) / Real.log 2 = (6 : ℝ) := by
    have hpow : (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
    rw [hpow, c42_log2_pow]
    <;> norm_num
  rw [h1, h2]
  norm_num


lemma c44_rtMinCutArea_c2_TN_2 : rtMinCutArea (c2_TN 2) {0, 1} = 4 := by
  have h := c44_rtMinCutArea_c2_TN_gen 2 (16 : ℝ) (16 : ℝ)
    (by exact_mod_cast c43_rtCutBond_2_01) (by exact_mod_cast c43_rtCutBond_2_014)
  rw [h]
  have h1 : Real.log (16 : ℝ) / Real.log 2 = (4 : ℝ) := by
    have hpow : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [hpow, c42_log2_pow]
    <;> norm_num
  rw [h1]
  norm_num


lemma c44_rtMinCutArea_c2_TN_3 : rtMinCutArea (c2_TN 3) {0, 1} = 2 := by
  have h := c44_rtMinCutArea_c2_TN_gen 3 (64 : ℝ) (4 : ℝ)
    (by exact_mod_cast c43_rtCutBond_3_01) (by exact_mod_cast c43_rtCutBond_3_014)
  rw [h]
  have h1 : Real.log (64 : ℝ) / Real.log 2 = (6 : ℝ) := by
    have hpow : (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
    rw [hpow, c42_log2_pow]
    <;> norm_num
  have h2 : Real.log (4 : ℝ) / Real.log 2 = (2 : ℝ) := by
    have hpow : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [hpow, c42_log2_pow]
    <;> norm_num
  rw [h1, h2]
  norm_num


lemma c44_rtMinCutArea_c2_TN_4 : rtMinCutArea (c2_TN 4) {0, 1} = 0 := by
  have h := c44_rtMinCutArea_c2_TN_gen 4 (256 : ℝ) (1 : ℝ)
    (by exact_mod_cast c43_rtCutBond_4_01) (by exact_mod_cast c43_rtCutBond_4_014)
  rw [h]
  have h1 : Real.log (256 : ℝ) / Real.log 2 = (8 : ℝ) := by
    have hpow : (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) := by norm_num
    rw [hpow, c42_log2_pow]
    <;> norm_num
  have h2 : Real.log (1 : ℝ) / Real.log 2 = 0 := by
    rw [Real.log_one, zero_div]
  rw [h1, h2]
  norm_num


lemma c45_deriv_linear_approx {f' : ℝ → ℝ} {f'' u₀ ε : ℝ}
    (hf2 : HasDerivAt f' f'' u₀) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x, |x - u₀| < δ → |f' x - f' u₀ - (x - u₀) * f''| ≤ ε * |x - u₀| := by
  have h_ev := Metric.tendsto_nhds.mp (hasDerivAt_iff_tendsto.mp hf2) ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp h_ev
  refine ⟨δ, hδ, fun x hx => ?_⟩
  by_cases hxu : x = u₀
  · subst hxu
    simp only [sub_self, abs_zero, zero_mul, mul_zero, le_refl]
  · have hdist : dist x u₀ < δ := by rwa [Real.dist_eq]
    have hlt := hδ' hdist
    rw [Real.dist_eq, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul,
        abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (abs_nonneg _))] at hlt
    have hpos : 0 < |x - u₀| := abs_pos.mpr (sub_ne_zero.mpr hxu)
    have h1 := mul_lt_mul_of_pos_left hlt hpos
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_comm |x - u₀| ε] at h1
    exact le_of_lt h1


lemma c45_secondDiff_mvt_step {f f' : ℝ → ℝ} {u₀ h : ℝ}
    (hf1 : ∀ x, HasDerivAt f (f' x) x) (hh : 0 < h) :
    ∃ c ∈ Set.Ioo u₀ (u₀ + h),
      (f (u₀ + 2 * h) - 2 * f (u₀ + h) + f u₀) / h ^ 2 = (f' (c + h) - f' c) / h := by
  have h_diff : ∀ t ∈ Set.Icc u₀ (u₀ + h),
      HasDerivAt (fun s => f (s + h) - f s) (f' (t + h) - f' t) t := by
    intro t _
    have h1 : HasDerivAt (fun s => f (s + h)) (f' (t + h)) t := by
      simpa [Function.comp_def, mul_one] using (hf1 (t + h)).comp t ((hasDerivAt_id t).add_const h)
    exact h1.sub (hf1 t)
  have h_cont : ContinuousOn (fun s => f (s + h) - f s) (Set.Icc u₀ (u₀ + h)) :=
    fun t ht => (h_diff t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope (fun s => f (s + h) - f s)
    (fun t => f' (t + h) - f' t) (by linarith) h_cont
    (fun t ht => h_diff t (Set.Ioo_subset_Icc_self ht))
  refine ⟨c, hc, ?_⟩
  have hba : (u₀ + h) - u₀ = h := by ring
  have h2h : u₀ + h + h = u₀ + 2 * h := by ring
  rw [hba, h2h] at hc'
  have hga : (f (u₀ + 2 * h) - f (u₀ + h)) - (f (u₀ + h) - f u₀) =
      f (u₀ + 2 * h) - 2 * f (u₀ + h) + f u₀ := by ring
  rw [hga] at hc'
  rw [hc', div_div, sq]


theorem c46_target_8_part1 :
    (∃ TN : ℕ → TensorNetwork (Fin 5) (Fin 4) (fun _ => 2),
      (∀ (k : ℕ), Function.Injective (TN k).bdry) ∧
      rtMinCutArea (TN 0) {0, 1} < rtMinCutArea (TN 2) {0, 1} ∧
      rtMinCutArea (TN 4) {0, 1} < rtMinCutArea (TN 2) {0, 1} ∧
      ∀ k ≤ 2, secondDiff (fun j => rtMinCutArea (TN j) {0, 1}) k ≤ 0) := by
  refine ⟨c2_TN, ?_, ?_, ?_, ?_⟩
  · intro k
    have hb : (c2_TN k).bdry = Fin.castSucc := rfl
    rw [hb]
    exact Fin.castSucc_injective 4
  · rw [c44_rtMinCutArea_c2_TN_0, c44_rtMinCutArea_c2_TN_2]
    norm_num
  · rw [c44_rtMinCutArea_c2_TN_4, c44_rtMinCutArea_c2_TN_2]
    norm_num
  · intro k hk
    interval_cases k
    · simp only [secondDiff]
      norm_num [c44_rtMinCutArea_c2_TN_0, c44_rtMinCutArea_c2_TN_1,
        c44_rtMinCutArea_c2_TN_2]
    · simp only [secondDiff]
      norm_num [c44_rtMinCutArea_c2_TN_1, c44_rtMinCutArea_c2_TN_2,
        c44_rtMinCutArea_c2_TN_3]
    · simp only [secondDiff]
      norm_num [c44_rtMinCutArea_c2_TN_2, c44_rtMinCutArea_c2_TN_3,
        c44_rtMinCutArea_c2_TN_4]


theorem c47_t5_fixed :
    (∀ (n : Type) [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ)
      (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian),
      IsDensityMatrix ρ → IsDensityMatrix σ → (∀ j : n, 0 < hσ.eigenvalues j) →
      0 ≤ qRelEntropy ρ σ hρ hσ ∧ (qRelEntropy ρ σ hρ hσ = 0 ↔ ρ = σ)) ∧
    (∀ (m n : Type) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
      (ρ : Matrix (m × n) (m × n) ℂ) (hρ : ρ.IsHermitian)
      (hA : (partialTraceB ρ).IsHermitian) (hB : (partialTraceA ρ).IsHermitian),
      IsDensityMatrix ρ →
      (∀ i : m, 0 < hA.eigenvalues i) → (∀ j : n, 0 < hB.eigenvalues j) →
      vnEntropy ρ hρ ≤ vnEntropy (partialTraceB ρ) hA + vnEntropy (partialTraceA ρ) hB) := by
  refine ⟨?_, ?_⟩
  · intro n _ _ ρ σ hρ hσ hρ_dm hσ_dm hσ_pos
    exact c22_klein_inequality hρ hσ hρ_dm hσ_dm hσ_pos
  · intro m n _ _ _ _ ρ hρ hA hB hρ_dm _ _
    exact c41_bipartite_subadditivity hρ hρ_dm hA hB


lemma c47_secondDiff_div_sq_tendsto {f f' : ℝ → ℝ} {f'' u₀ : ℝ}
    (hf1 : ∀ x, HasDerivAt f (f' x) x) (hf2 : HasDerivAt f' f'' u₀) :
    Filter.Tendsto (fun h => (f (u₀ + 2 * h) - 2 * f (u₀ + h) + f u₀) / h ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds f'') := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, happrox⟩ := c45_deriv_linear_approx hf2 (by linarith : 0 < ε / 4)
  have hδ2 : (0 : ℝ) < δ / 2 := by linarith
  have h_witness : Set.Ioo (0 : ℝ) (δ / 2) ∈ nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)) := by
    have h1 : Set.Iio (δ / 2) ∈ nhds (0 : ℝ) :=
      IsOpen.mem_nhds isOpen_Iio (Set.mem_Iio.mpr (by linarith))
    have h2 : Set.Iio (δ / 2) ∈ nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)) :=
      nhdsWithin_le_nhds h1
    have h3 : Set.Ioi (0 : ℝ) ∈ nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)) :=
      self_mem_nhdsWithin
    exact Filter.mem_of_superset (Filter.inter_mem h2 h3)
      (fun x hx => Set.mem_Ioo.mpr ⟨hx.2, hx.1⟩)
  filter_upwards [h_witness] with x hx
  have hx0 : 0 < x := hx.1
  have hxlt : x < δ / 2 := hx.2
  obtain ⟨c, hc, h_mvt⟩ := c45_secondDiff_mvt_step hf1 hx0
  have hc1 : u₀ < c := hc.1
  have hc2 : c < u₀ + x := hc.2
  have hcx : |c + x - u₀| < δ := by
    rw [abs_of_pos (by linarith : 0 < c + x - u₀)]
    linarith
  have hcc : |c - u₀| < δ := by
    rw [abs_of_pos (by linarith : 0 < c - u₀)]
    linarith
  have h1 := happrox (c + x) hcx
  have h2 := happrox c hcc
  have h_id : (f' (c + x) - f' c) / x - f'' =
      ((f' (c + x) - f' u₀ - (c + x - u₀) * f'') - (f' c - f' u₀ - (c - u₀) * f'')) / x := by
    field_simp; ring
  have h5 : |c + x - u₀| = c + x - u₀ := abs_of_pos (by linarith)
  have h6 : |c - u₀| = c - u₀ := abs_of_pos (by linarith)
  have h_abs : |(f' (c + x) - f' c) / x - f''| < ε := by
    rw [h_id, abs_div, abs_of_pos hx0]
    rw [div_lt_iff₀ hx0]
    have hA : |f' (c + x) - f' u₀ - (c + x - u₀) * f''| ≤ ε / 4 * (c + x - u₀) := by
      calc |f' (c + x) - f' u₀ - (c + x - u₀) * f''|
          ≤ ε / 4 * |c + x - u₀| := h1
        _ = ε / 4 * (c + x - u₀) := by rw [h5]
    have hB : |f' c - f' u₀ - (c - u₀) * f''| ≤ ε / 4 * (c - u₀) := by
      calc |f' c - f' u₀ - (c - u₀) * f''|
          ≤ ε / 4 * |c - u₀| := h2
        _ = ε / 4 * (c - u₀) := by rw [h6]
    have hC : ε / 4 * (c + x - u₀) ≤ ε / 2 * x := by
      have hlin : c + x - u₀ ≤ 2 * x := by linarith
      nlinarith
    have hD : ε / 4 * (c - u₀) ≤ ε / 4 * x := by
      have hlin : c - u₀ ≤ x := by linarith
      nlinarith
    have hE : |f' (c + x) - f' u₀ - (c + x - u₀) * f''| ≤ ε / 2 * x := by linarith
    have hF : |f' c - f' u₀ - (c - u₀) * f''| ≤ ε / 4 * x := by linarith
    have hG : |f' (c + x) - f' u₀ - (c + x - u₀) * f''| +
        |f' c - f' u₀ - (c - u₀) * f''| ≤ ε / 2 * x + ε / 4 * x := by linarith
    have hH : ε / 2 * x + ε / 4 * x < ε * x := by nlinarith
    have hI : |f' (c + x) - f' u₀ - (c + x - u₀) * f''| +
        |f' c - f' u₀ - (c - u₀) * f''| < ε * x := by linarith
    have hJ : |(f' (c + x) - f' u₀ - (c + x - u₀) * f'') -
        (f' c - f' u₀ - (c - u₀) * f'')| ≤
        |f' (c + x) - f' u₀ - (c + x - u₀) * f''| +
        |f' c - f' u₀ - (c - u₀) * f''| := abs_sub _ _
    linarith
  rw [Real.dist_eq]
  rw [h_mvt]
  exact h_abs


theorem c48_target_5_verbatim :
    (∀ (n : Type) [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ)
      (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian),
      IsDensityMatrix ρ → IsDensityMatrix σ → (∀ j : n, 0 < hσ.eigenvalues j) →
      0 ≤ qRelEntropy ρ σ hρ hσ ∧ (qRelEntropy ρ σ hρ hσ = 0 ↔ ρ = σ)) ∧
    (∀ (m n : Type) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
      (ρ : Matrix (m × n) (m × n) ℂ) (hρ : ρ.IsHermitian)
      (hA : (partialTraceB ρ).IsHermitian) (hB : (partialTraceA ρ).IsHermitian),
      IsDensityMatrix ρ →
      (∀ i : m, 0 < hA.eigenvalues i) → (∀ j : n, 0 < hB.eigenvalues j) →
      vnEntropy ρ hρ ≤ vnEntropy (partialTraceB ρ) hA + vnEntropy (partialTraceA ρ) hB) :=
  c47_t5_fixed


theorem c49_t6_final :
    (∀ (G U A_val A' θ' σ_val T_kk S' S'' : ℝ) (A θ S_d : ℝ → ℝ),
        0 < G →
          0 < A_val →
            A U = A_val →
              HasDerivAt A A' U →
                (∀ (u : ℝ), θ u = if u = U then A' / A_val else θ u) →
                  HasDerivAt θ θ' U →
                    HasDerivAt S_d S'' U →
                      S_d U = S' →
                        θ' = -(A' / A_val) ^ 2 / 2 - σ_val ^ 2 - 8 * Real.pi * G * T_kk →
                          HasDerivAt (fun u => θ u + 4 * G * S_d u / A u)
                            (-(A' / A_val + 4 * G * S' / A_val) ^ 2 / 2 - σ_val ^ 2 -
                              4 * G / A_val * (2 * Real.pi * A_val * T_kk - S'' - 2 * G / A_val * S' ^ 2))
                            U) ∧
      (∀ (E C U_b : ℝ),
          0 < E →
            0 < C →
              (∀ U, 0 < 2 * E * (U - U_b) ^ 2 + C / (4 * E)) ∧
              (∀ U, HasDerivAt (fun x => Real.sqrt (2 * E * (x - U_b) ^ 2 + C / (4 * E)))
                (2 * E * (U - U_b) / Real.sqrt (2 * E * (U - U_b) ^ 2 + C / (4 * E))) U) ∧
              (∀ U, (2 * E * (U - U_b) / Real.sqrt (2 * E * (U - U_b) ^ 2 + C / (4 * E))) ^ 2 / 2 +
                C / (4 * (Real.sqrt (2 * E * (U - U_b) ^ 2 + C / (4 * E))) ^ 2) = E) ∧
              (∀ (G' U' : ℝ), 0 < G' →
                -(1 / (8 * Real.pi * G')) *
                  (4 * E / (2 * E * (U' - U_b) ^ 2 + C / (4 * E)) -
                    (4 * E * (U' - U_b) / (2 * E * (U' - U_b) ^ 2 + C / (4 * E))) ^ 2 +
                    (4 * E * (U' - U_b) / (2 * E * (U' - U_b) ^ 2 + C / (4 * E))) ^ 2 / 2) < 0)) ∧
      (∀ (A₀ G N_c S' : ℝ), S' ≠ 0 →
        (A₀ ≥ 2 * G * N_c ↔ (A₀ - 2 * G * N_c) * S' ^ 2 ≥ 0)) ∧
      (∀ (A ε G c : ℝ), 0 < A → (3 * A * ε ^ 2 ≥ G * c * A ↔ 3 * ε ^ 2 ≥ G * c)) ∧
      (∀ (β x : ℝ), β ≠ 0 → 1 < x → 0 < 2 * β ^ 2 * x * (x - 1)) := by
  have h := c39_target_6_full_exact
  refine ⟨h.1, ?_, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  · intro E C U_b hE hC
    have h2 := h.2.1 E C U_b hE hC
    refine ⟨h2.1, h2.2.1, ?_, h2.2.2.2⟩
    · intro U
      have h3 := h2.2.2.1 U
      ring_nf at h3 ⊢
      exact h3


theorem c51_target_5_final :
    (∀ (n : Type) [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ)
      (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian),
      IsDensityMatrix ρ → IsDensityMatrix σ → (∀ j : n, 0 < hσ.eigenvalues j) →
      0 ≤ qRelEntropy ρ σ hρ hσ ∧ (qRelEntropy ρ σ hρ hσ = 0 ↔ ρ = σ)) ∧
    (∀ (m n : Type) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
      (ρ : Matrix (m × n) (m × n) ℂ) (hρ : ρ.IsHermitian)
      (hA : (partialTraceB ρ).IsHermitian) (hB : (partialTraceA ρ).IsHermitian),
      IsDensityMatrix ρ →
      (∀ i : m, 0 < hA.eigenvalues i) → (∀ j : n, 0 < hB.eigenvalues j) →
      vnEntropy ρ hρ ≤ vnEntropy (partialTraceB ρ) hA + vnEntropy (partialTraceA ρ) hB) :=
  c48_target_5_verbatim


theorem qth_p2_target_5 :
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
  refine ⟨?_, ?_⟩
  · intro n _ _ ρ σ hρ hσ hρ_dm hσ_dm hσ_pos
    exact c22_klein_inequality hρ hσ hρ_dm hσ_dm hσ_pos
  · intro m n _ _ _ _ ρ hρ hA hB hρ_dm
    exact c41_bipartite_subadditivity hρ hρ_dm hA hB


theorem qth_p2_target_6 :
    (∀ (G U A_val A' θ' σ_val T_kk S' S'' : ℝ) (A θ S_d : ℝ → ℝ),
      0 < G → 0 < A_val → A U = A_val →
      HasDerivAt A A' U →
      (∀ (u : ℝ), θ u = if u = U then A' / A_val else θ u) →
      HasDerivAt θ θ' U → HasDerivAt S_d S'' U → S_d U = S' →
      θ' = -(A' / A_val) ^ 2 / 2 - σ_val ^ 2 - 8 * Real.pi * G * T_kk →
      HasDerivAt (fun u => θ u + 4 * G * S_d u / A u)
        (-(A' / A_val + 4 * G * S' / A_val) ^ 2 / 2 - σ_val ^ 2 -
          4 * G / A_val * (2 * Real.pi * A_val * T_kk - S'' - 2 * G / A_val * S' ^ 2)) U) ∧
    (∀ (E C U_b : ℝ), 0 < E → 0 < C →
      let A := fun U => 2 * E * (U - U_b) ^ 2 + C / (4 * E);
      let L := fun U => Real.sqrt (A U);
      (∀ (U : ℝ), 0 < A U) ∧
        (∀ (U : ℝ), HasDerivAt L (2 * E * (U - U_b) / L U) U) ∧
          (∀ (U : ℝ), 1 / 2 * (2 * E * (U - U_b) / L U) ^ 2 + C / (4 * L U ^ 2) = E) ∧
            ∀ (G U : ℝ),
              0 < G →
                -(1 / (8 * Real.pi * G)) *
                    (4 * E / A U - (4 * E * (U - U_b) / A U) ^ 2 +
                      (4 * E * (U - U_b) / A U) ^ 2 / 2) < 0) ∧
      (∀ (A₀ G N_c S' : ℝ), S' ≠ 0 →
        (A₀ ≥ 2 * G * N_c ↔ (A₀ - 2 * G * N_c) * S' ^ 2 ≥ 0)) ∧
        (∀ (A ε G c : ℝ), 0 < A → (3 * A * ε ^ 2 ≥ G * c * A ↔ 3 * ε ^ 2 ≥ G * c)) ∧
        ∀ (β x : ℝ), β ≠ 0 → 1 < x → 0 < 2 * β ^ 2 * x * (x - 1) := by
  refine ⟨c49_t6_final.1, ?_, c49_t6_final.2.2.1, c49_t6_final.2.2.2.1, c49_t6_final.2.2.2.2⟩
  intro E C U_b hE hC A L
  have h := c49_t6_final.2.1 E C U_b hE hC
  refine ⟨h.1, h.2.1, ?_, h.2.2.2⟩
  intro U
  dsimp only [L, A]
  linarith [h.2.2.1 U]


theorem qth_p2_target_7 :
    (∀ (κ : ℝ),
      0 < κ →
        0 < tPageFrac κ ∧
          tPageFrac κ < 1 ∧
            κ * (1 - (1 - tPageFrac κ) ^ (2 / 3 : ℝ)) = (1 - tPageFrac κ) ^ (2 / 3 : ℝ) ∧
              ∀ (κ' : ℝ), κ < κ' → tPageFrac κ' < tPageFrac κ) ∧
    (∀ (S_BH0 κ δ : ℝ) (S_rad : ℝ → ℝ),
        0 < S_BH0 →
          0 < κ →
            0 ≤ δ →
              δ < pageCurve S_BH0 κ (tPageFrac κ) →
                (∀ (τ : ℝ), 0 ≤ τ → τ ≤ 1 → max 0 (pageCurve S_BH0 κ τ - δ) ≤ S_rad τ ∧ S_rad τ ≤ pageCurve S_BH0 κ τ) →
                  S_rad 0 = 0 ∧
                    S_rad 1 = 0 ∧
                      S_rad 0 < S_rad (tPageFrac κ) ∧
                        S_rad 1 < S_rad (tPageFrac κ) ∧
                          ∀ (τ_star : ℝ),
                            0 ≤ τ_star →
                              τ_star ≤ 1 →
                                (∀ (τ : ℝ), 0 ≤ τ → τ ≤ 1 → S_rad τ ≤ S_rad τ_star) →
                                  pageCurve S_BH0 κ (tPageFrac κ) - δ ≤ pageCurve S_BH0 κ τ_star) ∧
      646 / 1000 < tPageFrac 1 ∧
        tPageFrac 1 < 647 / 1000 ∧
          567 / 1000 < tPageFrac (4 / 3) ∧
            tPageFrac (4 / 3) < 569 / 1000 ∧
              564 / 1000 < tPageFrac (135 / 100) ∧
                tPageFrac (135 / 100) < 566 / 1000 ∧
                  537 / 1000 < tPageFrac (1484 / 1000) ∧
                    tPageFrac (1484 / 1000) < 539 / 1000 ∧
                      534 / 1000 < tPageFrac (3 / 2) ∧
                        tPageFrac (3 / 2) < 536 / 1000 ∧
                          512 / 1000 < tPageFrac (1623 / 1000) ∧ tPageFrac (1623 / 1000) < 514 / 1000 := by
  have hpart1 :
      ∀ (κ : ℝ),
        0 < κ →
          0 < tPageFrac κ ∧
            tPageFrac κ < 1 ∧
              κ * (1 - (1 - tPageFrac κ) ^ (2 / 3 : ℝ)) = (1 - tPageFrac κ) ^ (2 / 3 : ℝ) ∧
                ∀ (κ' : ℝ), κ < κ' → tPageFrac κ' < tPageFrac κ := by
    intro κ hκ
    have hlo : ∀ τ, 0 ≤ τ → τ ≤ 1 → max 0 (pageCurve 1 κ τ - 1) ≤ pageCurve 1 κ τ := by
      intro τ hτ0 hτ1
      have h1 : 0 ≤ (1 - τ) ^ (2 / 3 : ℝ) := Real.rpow_nonneg (by linarith) _
      have h2 : (1 - τ) ^ (2 / 3 : ℝ) ≤ 1 :=
        Real.rpow_le_one (by linarith) (by linarith) (by norm_num)
      have h3 : 0 ≤ 1 - (1 - τ) ^ (2 / 3 : ℝ) := by linarith
      have hpc : 0 ≤ pageCurve 1 κ τ := by
        unfold pageCurve
        positivity
      exact max_le hpc (by linarith)
    have h := c28_target_7_exact 1 κ 1 zero_lt_one hκ zero_lt_one (pageCurve 1 κ)
      hlo (fun _ _ _ => le_refl _)
    exact ⟨h.1.1, h.1.2, h.2.2.1, fun κ' hκκ' => h.2.1 κ κ' hκ (by linarith) hκκ'⟩
  have hsq : ∀ κ : ℝ, 0 < κ → (1 - tPageFrac κ) ^ 2 = (κ / (1 + κ)) ^ 3 := by
    intro κ hκ
    have hp := hpart1 κ hκ
    have hx : 0 < 1 - tPageFrac κ := by linarith [hp.2.1]
    have hr : (1 - tPageFrac κ) ^ (2 / 3 : ℝ) = κ / (1 + κ) := by
      have h1k : (1 : ℝ) + κ ≠ 0 := by linarith
      rw [eq_div_iff h1k]
      linear_combination -hp.2.2.1
    have h1 : ((1 - tPageFrac κ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = (1 - tPageFrac κ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le,
        show (2 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [← h1, hr]
  have hgt : ∀ κ a : ℝ, 0 < κ → a < 1 → (κ / (1 + κ)) ^ 3 < (1 - a) ^ 2 → a < tPageFrac κ := by
    intro κ a hκ ha hlt
    have hx : 0 < 1 - tPageFrac κ := by linarith [(hpart1 κ hκ).2.1]
    have hs := hsq κ hκ
    nlinarith
  have hlt : ∀ κ b : ℝ, 0 < κ → b < 1 → (1 - b) ^ 2 < (κ / (1 + κ)) ^ 3 → tPageFrac κ < b := by
    intro κ b hκ hb hlt
    have hx : 0 < 1 - tPageFrac κ := by linarith [(hpart1 κ hκ).2.1]
    have hs := hsq κ hκ
    nlinarith
  refine ⟨hpart1, ?_,
    hgt 1 (646 / 1000) (by norm_num) (by norm_num) (by norm_num),
    hlt 1 (647 / 1000) (by norm_num) (by norm_num) (by norm_num),
    hgt (4 / 3) (567 / 1000) (by norm_num) (by norm_num) (by norm_num),
    hlt (4 / 3) (569 / 1000) (by norm_num) (by norm_num) (by norm_num),
    hgt (135 / 100) (564 / 1000) (by norm_num) (by norm_num) (by norm_num),
    hlt (135 / 100) (566 / 1000) (by norm_num) (by norm_num) (by norm_num),
    hgt (1484 / 1000) (537 / 1000) (by norm_num) (by norm_num) (by norm_num),
    hlt (1484 / 1000) (539 / 1000) (by norm_num) (by norm_num) (by norm_num),
    hgt (3 / 2) (534 / 1000) (by norm_num) (by norm_num) (by norm_num),
    hlt (3 / 2) (536 / 1000) (by norm_num) (by norm_num) (by norm_num),
    hgt (1623 / 1000) (512 / 1000) (by norm_num) (by norm_num) (by norm_num),
    hlt (1623 / 1000) (514 / 1000) (by norm_num) (by norm_num) (by norm_num)⟩
  intro S_BH0 κ δ S_rad hS hκ hδ hδlt hbounds
  have hlo' : ∀ τ, 0 ≤ τ → τ ≤ 1 → max 0 (pageCurve S_BH0 κ τ - (δ + 1)) ≤ S_rad τ := by
    intro τ hτ0 hτ1
    have h := (hbounds τ hτ0 hτ1).1
    exact le_trans (max_le (le_max_left 0 _) (le_trans (by linarith) (le_max_right 0 _))) h
  have hhi' : ∀ τ, 0 ≤ τ → τ ≤ 1 → S_rad τ ≤ pageCurve S_BH0 κ τ :=
    fun τ hτ0 hτ1 => (hbounds τ hτ0 hτ1).2
  have h9 := c28_target_7_exact S_BH0 κ (δ + 1) hS hκ (by linarith) S_rad hlo' hhi'
  have ht0 : 0 ≤ tPageFrac κ := h9.1.1.le
  have ht1 : tPageFrac κ ≤ 1 := h9.1.2.le
  have hrad_lo : pageCurve S_BH0 κ (tPageFrac κ) - δ ≤ S_rad (tPageFrac κ) :=
    le_trans (le_max_right 0 _) (hbounds (tPageFrac κ) ht0 ht1).1
  refine ⟨h9.2.2.2.1, h9.2.2.2.2.1, ?_, ?_, ?_⟩
  · linarith [h9.2.2.2.1]
  · linarith [h9.2.2.2.2.1]
  · intro τ_star hτ0 hτ1 hmax
    have h1 := hmax (tPageFrac κ) ht0 ht1
    have h2 := (hbounds τ_star hτ0 hτ1).2
    linarith


theorem qth_p2_target_8 :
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
  refine ⟨c46_target_8_part1, ?_⟩
  intro G_N u₀ A'' S'' A A_d S_out S_d _hG_N hA hAd hS hSd
  show Filter.Tendsto
      (fun h : ℝ => (A (u₀ + 2 * h) / (4 * G_N) + S_out (u₀ + 2 * h) -
          2 * (A (u₀ + h) / (4 * G_N) + S_out (u₀ + h)) +
          (A u₀ / (4 * G_N) + S_out u₀)) / h ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (A'' / (4 * G_N) + S'')) ∧
    ((∀ᶠ h in nhdsWithin 0 (Set.Ioi 0),
        A (u₀ + 2 * h) / (4 * G_N) + S_out (u₀ + 2 * h) -
          2 * (A (u₀ + h) / (4 * G_N) + S_out (u₀ + h)) +
          (A u₀ / (4 * G_N) + S_out u₀) ≤ 0) →
      A'' / (4 * G_N) + S'' ≤ 0)
  have hf1 : ∀ x : ℝ,
      HasDerivAt (fun u => A u / (4 * G_N) + S_out u) (A_d x / (4 * G_N) + S_d x) x := by
    intro x
    exact ((hA x).div_const (4 * G_N)).add (hS x)
  have hf2 : HasDerivAt (fun x => A_d x / (4 * G_N) + S_d x)
      (A'' / (4 * G_N) + S'') u₀ := (hAd.div_const (4 * G_N)).add hSd
  have hlim := c47_secondDiff_div_sq_tendsto hf1 hf2
  refine ⟨hlim, ?_⟩
  intro h
  apply le_of_tendsto (f := fun h => (A (u₀ + 2 * h) / (4 * G_N) + S_out (u₀ + 2 * h) -
      2 * (A (u₀ + h) / (4 * G_N) + S_out (u₀ + h)) + (A u₀ / (4 * G_N) + S_out u₀)) / h ^ 2) hlim
  filter_upwards [h] with x hx
  exact div_nonpos_of_nonpos_of_nonneg hx (sq_nonneg x)


end QTH
